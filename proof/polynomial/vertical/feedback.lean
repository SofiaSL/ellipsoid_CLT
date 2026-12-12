import proof.polynomial.vertical.diagonal_response
import proof.polynomial.vertical.double
import proof.ridge.dual_gap
import proof.ridge.fourth_moment
import graph.offdiag.schur.polynomial.source_diagonal_scalar_probability
import model.invariance

/-!
# Feedback

This module collects the following parts, each in its own section:

- `double`: The centered double-coordinate collision at the calibrated polynomial degree
- `feedback_gates`: Joint Gaussian gates for the polynomial diagonal feedback
- `feedback`: Negligibility of the actual projected-identity feedback scalar
-/

/-! ## `double` -/

section

/-! # The centered double-coordinate collision at the calibrated polynomial degree -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.DoubleHit CompressedLiftGram VerticalRawEvaluation
  MPInverse WrapTelescope MPForcedRecurrence

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The centered double-coordinate response across all vertical depths has operator
radius inverse fourth power of the degree at the actual logarithmic depth. -/
theorem double_collision_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (doubleCounterterm (horizontalSource c d) v (aspect d (m d)) (T d))
      (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+12
  let P := 4*(2:ℝ)^145*primitiveFrobConstant^2*2^5*C^2*(4*C)^14*15^2*5^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hlim (p : ℕ) (hp : p+3< polynomialRoot) :
      Tendsto (fun d => (K d:ℝ)^p/(d:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (polynomialDegree.pow_div_dimension p (t:=1) (by rw [polynomialExponent, ← div_eq_mul_one_div, div_lt_one (by norm_num [polynomialRoot])]; exact_mod_cast hp)).trans_tendsto
        (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hrate := (hlim 47 (by decide)).const_mul (1+P)
  simp only [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_offdiagGram_window_failure_le,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    ha.aspect_range,hc,hv,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with d hgate hcap hg hc hv hk hd
  let k : ℝ := K d
  let N := T d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let W := 3*D*S+1+3*(N+2)
  let γ := aspect d (m d)
  let μ := gaussianSample d (m d)
  let H := horizontalSource c d
  let f := retained (c d) (K d) D S
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d)))
    (2*Real.sqrt γ*(1001/1000 : ℝ))
  let F := fun v : Fin (m d) → Fin d → ℝ => QFBound (doubleCounterterm H v γ N)
    (finiteForcingRadius d)
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect; ring
  have hk' : 1 ≤ k := by dsimp [k];exact_mod_cast hk
  have hkp : 0 < k := zero_lt_one.trans_le hk'
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := zero_lt_one.trans_le hd1
  have hD : (D:ℝ)+1 ≤ 15*k := by dsimp [D,k];push_cast;linarith
  have hN : (N:ℝ) ≤ k := by dsimp only [N,k];exact_mod_cast hcap.2.2
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ) ≤ polynomialSizeCutoff*k+1 at hS
  have hS' : (S:ℝ) ≤ (polynomialSizeCutoff+1)*k := by linarith
  have hD' : (D:ℝ) ≤ 15*k := by linarith
  have hW : (W:ℝ)+1 ≤ C*k^2 := by
    dsimp only [W,C]
    push_cast
    nlinarith only [mul_le_mul hD' hS' (Nat.cast_nonneg _) (by positivity),
      hN, hk', one_le_pow₀ hk' (n:=2),mul_nonneg (sub_nonneg.mpr hk') hkp.le]
  let V := 3*(D*S)+1
  let W' := V+N+3
  have hV : (V:ℝ)+1 ≤ C*k^2 := by
    apply le_trans _ hW
    exact_mod_cast (show V+1 ≤ W+1 by dsimp only [V,W]; simp only [Nat.mul_assoc]; omega)
  have hW' : (W':ℝ) ≤ (4*C)*k^2 := by
    have h : W' ≤ 4*(W+1) := by dsimp only [W',V,W]; simp only [Nat.mul_assoc]; omega
    have h' : (W':ℝ) ≤ 4*((W:ℝ)+1) := by exact_mod_cast h
    linarith only [h',hW]
  have hR : 0 < finiteForcingRadius d := by change 0 < 1/k^4; positivity
  have hM := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hM
  have hG : μ {v | ¬G v} ≤ ENNReal.ofReal (1/(4*(d:ℝ)^2)) :=
    hgate (m d) γ hcal hg.1 hg.2
  have hF : μ {v | G v ∧ ¬F v} ≤ ENNReal.ofReal (P*(k^47/d)) := by
    have hmd : (m d:ℝ)/(d:ℝ)^2 ≤ 1 := by linarith only [hcal,hg.2]
    have hm' : m d ≤ d^2 := by exact_mod_cast ((div_le_iff₀ (sq_pos_of_pos hd')).mp hmd).trans_eq (one_mul _)
    apply (double_response_mass_failure hd hm' hg.1 hg.2 (by linarith only [hcal])
      f (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hM
      _ (activationCoefficients_abs_le _) hR).trans
    apply ENNReal.ofReal_le_ofReal
    have hN' : (N:ℝ)+1 ≤ 2*k := by linarith
    change 4*(2:ℝ)^145*primitiveFrobConstant^2*(N+1:ℝ)^5*(V+1:ℝ)^2*(W':ℝ)^14*(D+1:ℝ)^2*5^2/d/(1/k^4)^2 ≤ _
    calc
      _ = 4*(2:ℝ)^145*primitiveFrobConstant^2*(N+1:ℝ)^5*(V+1:ℝ)^2*(W':ℝ)^14*(D+1:ℝ)^2*5^2*k^8/d := by field_simp
      _ ≤ 4*(2:ℝ)^145*primitiveFrobConstant^2*(2*k)^5*(C*k^2)^2*((4*C)*k^2)^14*(15*k)^2*5^2*k^8/d := by gcongr
      _ = _ := by dsimp [P]; ring
  have hsub : {v | ¬F v} ⊆ {v | ¬G v} ∪ {v | G v ∧ ¬F v} := fun v h => by
    by_cases hh : G v
    · exact Or.inr ⟨hh,h⟩
    · exact Or.inl hh
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add hG hF).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by dsimp [P]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk47 := one_le_pow₀ hk' (n:=47)
  change 1/(4*(d:ℝ)^2)+P*(k^47/d) ≤ (1+P)*(k^47/d)
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le hk47 hd1]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `feedback_gates` -/

section

/-! # Joint Gaussian gates for the polynomial diagonal feedback -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram MPInverse
  GramRankOne PolynomialDiagonal ProjectedIdentityFeedback ProjectedIdentityRotation RemainingScaffold

local notation "K" => polynomialDegree

def feedbackWindow {d m : ℕ} (γ : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ))

theorem feedback_good_of_rate {m : ℕ → ℕ} {E : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop}
    {r : ℕ → ENNReal} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ d in atTop, gaussianSample d (m d) {v | ¬E d v} ≤ r d) : GaussianSampleGood E :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr (.of_forall fun _ => zero_le) h

theorem feedback_rate_square (a : ℝ) : Tendsto (fun d : ℕ => ENNReal.ofReal (1/(a*(d:ℝ)^2))) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul a⁻¹
  simpa only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,
    one_div,mul_inv, mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

private theorem rate_degree (a : ℝ) : Tendsto (fun d => ENNReal.ofReal (a/(K d:ℝ)^2)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp polynomialDegree.tendsto_degree)).const_mul a
  simpa only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,
    div_eq_mul_inv,mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

theorem feedback_dimensions {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^2/8 ≤ m d ∧ m d ≤ d^2 ∧ 0 < m d := by
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd
  have hp : 0<(d:ℝ) := by exact_mod_cast hd
  have hl := (le_div_iff₀ (sq_pos_of_pos hp)).mp hg.1
  have hu := (div_le_iff₀ (sq_pos_of_pos hp)).mp hg.2
  have hh : (d:ℝ)^2/8≤ m d := by linarith only [hl]
  refine ⟨hh,by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)]),?_⟩
  exact_mod_cast (lt_of_lt_of_le (by positivity) hh : (0:ℝ)< m d)

theorem feedback_centered_kernel_gate {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖centeredPolynomialKernel v (aspect d (m d)) (verticalDiagonalPolynomial (d:=d) (aspect d (m d)))‖ ≤ (d:ℝ)^(-1/3:ℝ)) := by
  apply feedback_good_of_rate (feedback_rate_square 4)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 7
  filter_upwards [eventually_schurPaddedFixedCenteredInverse_failure_le 0 1280 (by norm_num),ha.aspect_range,
    feedback_dimensions ha,diagonal_kernel_rate,hlog,eventually_ge_atTop (1:ℕ)] with d h hg hdim hrate hlog hd
  apply (measure_mono (fun v hh => ?_)).trans (h (m d) 0 0 _ hdim.2.2 (by unfold aspect;ring) hg.1 hg.2
    (by simpa only [rawVertexBudget,Nat.zero_add,Nat.mul_zero,Nat.cast_ofNat,Function.comp_apply] using hlog))
  simpa only [Set.mem_ofPred_eq,centeredPolynomialKernel,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max]
    using lt_of_le_of_lt hrate (lt_of_not_ge hh)

theorem feedback_source_gates {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let p := verticalDiagonalPolynomial (d:=d) γ
      let X := evaluateFramed v (horizontalSource c d)
      feedbackWindow γ v ∧ ‖H2Covariance.h2Gram v‖ ≤ 2 ∧ ‖centeredPolynomialKernel v γ p‖ ≤ 1 ∧
        frobInner X X ≤ (d:ℝ)*(K d:ℝ)^4) := by
  have hcal (d : ℕ) : 2*((m d:ℝ)/(d:ℝ)^2)=aspect d (m d) := by unfold aspect;ring
  apply GaussianSampleGood.and
  · apply feedback_good_of_rate (feedback_rate_square 4)
    filter_upwards [eventually_offdiagGram_window_failure_le,ha.aspect_range] with d h hg
    exact h _ _ (hcal d) hg.1 hg.2
  apply GaussianSampleGood.and
  · apply feedback_good_of_rate (feedback_rate_square 16)
    filter_upwards [H2Covariance.eventually_h2Gram_norm_failure_le,ha.aspect_range] with d h hg
    simpa only [not_le] using h _ _ (hcal d) (by linarith only [hg.1]) hg.2
  apply GaussianSampleGood.and
  · apply (feedback_centered_kernel_gate ha).mono
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
    exact h.trans (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num))
  · apply feedback_good_of_rate (rate_degree 11250)
    filter_upwards [hc,hv,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1]
      with d hc hv hd hk
    simpa only [not_le] using diagonal_input_energy_failure hd hk c hc hv

/-- The actual trace-free projected identity, at every admissible aspect. -/
theorem feedback_identity_gate {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      feedbackWindow (aspect d (m d)) v → QFBound (traceFreeIdentity v) (ridgeGapRadius d)) := by
  let μ := fun d => gaussianSample d (m d)
  let X := fun d (v : Fin (m d) → Fin d → ℝ) => QFBound (cappedRidgeResidual v (ridgeParameter d)) (ridgeTestRadius d)
  let G := fun d (v : Fin (m d) → Fin d → ℝ) => let γ := aspect d (m d)
    QFBound (traceFreeGram v-(1+γ) • (1 : Mat (m d))) (2*Real.sqrt γ*(1001/1000:ℝ))
  let W := fun d (v : Fin (m d) → Fin d → ℝ) => WishartProjection.wishartStatistic v≤4096
  have hX : GaussianSampleGood X := by
    apply feedback_good_of_rate (ridgeFourthTail_tendsto_zero ((10:ℝ)^34))
    filter_upwards [feedback_dimensions ha,eventually_ge_atTop (1:ℕ)] with d hdim hd
    have h := ridgeParameter_bounds hd
    have hr : 0 < ridgeTestRadius d :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _
    apply (cappedRidgeResidual_failure_le_trace_four (d:=d) (m:=m d) h.1 (r:=ridgeTestRadius d) hr).trans
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (integral_cappedRidgeResidual_fourth_le hd hdim.2.1 h.1 h.2) (by positivity) |>.trans_eq (by ring))
  have hG : GaussianSampleGood G := by
    apply feedback_good_of_rate (feedback_rate_square 16)
    filter_upwards [ha.aspect_range,eventually_traceFreeGram_window_failure_le] with d hg h
    exact h _ _ (by unfold aspect;ring) hg.1 hg.2
  have hW : GaussianSampleGood W := by
    apply feedback_good_of_rate (feedback_rate_square 128)
    filter_upwards [feedback_dimensions ha,eventually_ge_atTop (1:ℕ)] with d hdim hd
    simpa only [W,not_le] using WishartProjection.wishartStatistic_tail_le hd hdim.1
  apply (hX.and (hG.and hW)).mono
  filter_upwards [feedback_dimensions ha,ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hdim hg hd v h hof
  have hreg := ridgeParameter_bounds hd
  have hr : 0 < ridgeTestRadius d := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _
  have hy := truncatedTraceFreeIdentity_qfBound_of_capped_ridge v hd hdim.1 h.2.2 hg.1 hg.2 h.2.1 hreg.1 hreg.2 hr.le h.1
  rwa [truncatedTraceFreeIdentity_eq_of_good v ⟨(gramMatrix_inverse_of_offdiag_window v hg.1 hg.2 hof).1,h.2.2⟩] at hy

theorem feedback_diagonal_gate {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      feedbackWindow (aspect d (m d)) v → traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v ≤
        (1024*(K d:ℝ))^2/(d:ℝ)) := by
  have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/16) (by norm_num)).comp polynomialDegree.tendsto_degree
  have hh := (feedback_rate_square 128).add (ENNReal.tendsto_ofReal hgeom)
  simp only [ENNReal.ofReal_zero,add_zero] at hh
  apply feedback_good_of_rate hh
  filter_upwards [feedback_dimensions ha,ha.aspect_range,eventually_ge_atTop (1:ℕ),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hdim hg hd hk
  have hb := identityDiagonalEnergy_failure_on_window_le (m:=m d) hd hdim.1 (K d) hk hg.1 hg.2
  simpa only [not_imp,not_le,feedbackWindow,one_div,inv_pow,Function.comp_apply] using hb

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `feedback` -/

section

/-! # Negligibility of the actual projected-identity feedback scalar -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram MPInverse
  GramRankOne PolynomialDiagonal ProjectedIdentityFeedback ProjectedIdentityRotation RemainingScaffold
  NonrootSourceSurrogate

local notation "K" => polynomialDegree

/-- The trace-free scalar feedback of the full two-step Schur trial. -/
noncomputable def verticalFeedbackTerm {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)
  ((1-γ)⁻¹*sourceScalar v (trialWeights v γ p w)) • traceFreeIdentity v

noncomputable def verticalFeedbackRadius (d : ℕ) : ℝ :=
  (4*1286*(3*120801*1024+9)*808)*((K d:ℝ)^3/(d:ℝ)^(1/14:ℝ))

theorem verticalFeedbackRadius_small : verticalFeedbackRadius =o[atTop] inverseDegreeCube K :=
  (polynomialDegree.pow_div_dimension 3 (t:=1/14) (by norm_num)).const_mul_left _

theorem feedback_ridge_radius {d : ℕ} (hd : 1≤ d) :
    ridgeGapRadius d ≤ 1286*(d:ℝ)^(-(1/14):ℝ) := by
  have hd' : (1:ℝ)≤ d := by exact_mod_cast hd
  have h := Real.rpow_le_rpow_of_exponent_le hd' (le_refl (-(1/14):ℝ))
  rw [ridgeGapRadius,ridgeTestRadius,ridgeParameter,Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg _),
    show (-(1/7):ℝ)*(1/2)= -(1/14) by norm_num]
  linarith only [h]

private theorem feedback_on_gates {d m : ℕ} (hd : 2≤ d) (hk : 1≤ K d) (hm : m≤ d^2) (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4) (hG : feedbackWindow γ v)
    (hJ : ‖H2Covariance.h2Gram v‖≤2) (hD : ‖centeredPolynomialKernel v γ (verticalDiagonalPolynomial (d:=d) γ)‖≤1)
    (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (d:ℝ)*(K d:ℝ)^4)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    (hY : QFBound (traceFreeIdentity v) (ridgeGapRadius d))
    (hdiag : traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v ≤ (1024*(K d:ℝ))^2/(d:ℝ)) :
    QFBound (verticalFeedbackTerm v γ H) (verticalFeedbackRadius d) := by
  let k : ℝ := K d
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let D := centeredPolynomialKernel v γ p
  let q := trialCoordinates v γ p w
  let B := 808*(Real.sqrt d*k^2)
  let L : ℝ := 3*120801*1024
  have hk' : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  have hd' : 1≤(d:ℝ) := by exact_mod_cast (show 1≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd'
  have hB : 0≤ B := by dsimp only [B];positivity
  have hu : euclidean u ≤ 404*(Real.sqrt d*k^2) :=
    (diagonal_trial_source_gates (by omega) v hγ hγ' H hG hJ hP (by positivity)
      (by simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] using hE)).2.2.1
  have hr0 : 0≤1-γ := by linarith
  have hr1 : 1-γ≤1 := by linarith
  have hq : euclidean q ≤ B := by
    apply (euclidean_sub ((1-γ) • u) ((1-γ)^2 • (D *ᵥ u))).trans
    rw [euclidean_smul,euclidean_smul,abs_of_nonneg hr0,abs_of_nonneg (sq_nonneg _)]
    have he := (euclidean_mulVec D u).trans (mul_le_mul hD hu (euclidean_nonneg _) zero_le_one)
    have h₁ := mul_le_mul hr1 hu (euclidean_nonneg _) zero_le_one
    have h₂ := mul_le_mul (pow_le_one₀ hr0 hr1 (n:=2)) he (euclidean_nonneg _) zero_le_one
    dsimp only [B]
    linarith only [h₁,h₂]
  have he : q ⬝ᵥ q ≤ 9*B^2 := by
    rw [←euclidean_sq]
    exact (pow_le_pow_left₀ (euclidean_nonneg _) hq 2).trans (by nlinarith only [sq_nonneg B])
  have hI := identityFeedbackScalar_abs_le_of_diagonal_energy (by omega) hm v hγ hγ' hG hJ (K d) q hB hdiag he
  have hS := (polynomialFeedback_abs_le_inverse_add_tail_of_h2 hd hm v hJ hB p hP q he).trans (add_le_add hI (le_refl _))
  have hdim : (d:ℝ)^(-(1/2):ℝ)*Real.sqrt d=1 := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hd0,neg_add_cancel,Real.rpow_zero]
  have hδ : ((d:ℝ)⁻¹)^2 ≤ (d:ℝ)^(-(1/2):ℝ) := by
    rw [←Real.rpow_neg_one,←Real.rpow_ofNat ((d:ℝ)^(-1:ℝ)),←Real.rpow_mul hd0.le]
    exact Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
  rw [show (-(1/2):ℝ) = -1/2 by norm_num] at hdim hδ
  have hS' : |sourceScalar v (trialWeights v γ p w)| ≤ (L+9)*808*k^3 := by
    apply hS.trans
    change L*k*(d:ℝ)^(-1/2:ℝ)*B+9*((d:ℝ)⁻¹)^2*B ≤ _
    calc
      _ ≤ L*k*(d:ℝ)^(-1/2:ℝ)*B+9*(d:ℝ)^(-1/2:ℝ)*B := by gcongr
      _ = L*808*k^3+9*808*k^2 := by dsimp only [B];linear_combination (L*808*k^3+9*808*k^2)*hdim
      _ ≤ _ := by nlinarith only [pow_le_pow_right₀ hk' (by decide : 2≤3)]
  have ha : |(1-γ)⁻¹|≤4 := by
    rw [abs_inv,abs_of_pos (by linarith : 0<1-γ),←one_div,div_le_iff₀ (by linarith)];linarith
  apply (hY.smul ((1-γ)⁻¹*sourceScalar v (trialWeights v γ p w))).mono
  rw [abs_mul]
  apply (mul_le_mul (mul_le_mul ha hS' (abs_nonneg _) (by norm_num))
    (feedback_ridge_radius (by omega)) (ridgeGapRadius_nonneg d) (by dsimp only [L];positivity)).trans_eq
  dsimp only [verticalFeedbackRadius,L]
  rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
  change _ = _*(k^3*((d:ℝ)^(1/14:ℝ))⁻¹)
  ring_nf

/-- For either sample, the entire projected-identity feedback scalar of the
actual horizontal witness vanishes at the inverse-cubic activation scale. -/
theorem vertical_feedback_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalFeedbackTerm v (aspect d (m d)) (horizontalSource c d)) (verticalFeedbackRadius d)) := by
  apply ((feedback_source_gates c ha hc hv).and ((feedback_identity_gate ha).and (feedback_diagonal_gate ha))).mono
  filter_upwards [ha.aspect_range,SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),
    eventually_ge_atTop (2:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hg hP hd hk v h
  have hd0 : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
  have hm : m d≤ d^2 := by exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  exact feedback_on_gates hd hk hm v _ hg.1 hg.2 h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2
    (by simpa only [verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hP (m d) 0 _ v hg.1 hg.2 h.1.1)
    (h.2.1 h.1.1) (h.2.2 h.1.1)

/-- Replacing the direct sample-norm scalar by the constant sample vector costs
only the radial fluctuation of the Gaussian observations. -/
noncomputable def verticalRadialTerm {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)
  ((1-γ)⁻¹*(sourceScalar v w-((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ))) • traceFreeIdentity v

noncomputable def verticalRadialRadius (d : ℕ) : ℝ :=
  (4*404*1286)*((K d:ℝ)^2/(d:ℝ)^(1/14:ℝ))

theorem verticalRadialRadius_small : verticalRadialRadius =o[atTop] inverseDegreeCube K :=
  (polynomialDegree.pow_div_dimension 2 (t:=1/14) (by norm_num)).const_mul_left _

private theorem radial_on_gates {d m : ℕ} (hd : 1≤ d) (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4) (hG : feedbackWindow γ v)
    (hJ : ‖H2Covariance.h2Gram v‖≤2)
    (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (d:ℝ)*(K d:ℝ)^4)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    (hY : QFBound (traceFreeIdentity v) (ridgeGapRadius d)) :
    QFBound (verticalRadialTerm v γ H) (verticalRadialRadius d) := by
  let w := aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ) *ᵥ constraintMap v (evaluateFramed v H)
  have hdp : (0:ℝ)< d := by exact_mod_cast hd
  have hw : euclidean w ≤ 202*(Real.sqrt d*(K d:ℝ)^2) :=
    (diagonal_trial_source_gates hd v hγ hγ' H hG hJ hP (by positivity)
      (by simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] using hE)).2.2.2
  have hη := scaffold_eta_energy_le_of_h2 (by omega) v hJ
  have hcs : (eta v ⬝ᵥ w)^2 ≤ (eta v ⬝ᵥ eta v)*(w ⬝ᵥ w) := by
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (eta v) w
  have hws := pow_le_pow_left₀ (euclidean_nonneg _) hw 2
  rw [euclidean_sq] at hws
  have hp := hcs.trans (mul_le_mul hη hws (by rw [←euclidean_sq];positivity) (by positivity))
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] at hp
  have hscalar : |sourceScalar v w-((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)| ≤ 404*(K d:ℝ)^2 := by
    rw [sourceScalar_apply,sampleNormVector,add_dotProduct,add_div]
    change |((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)+(eta v ⬝ᵥ w)/(d:ℝ)-((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)|≤_
    rw [add_sub_cancel_left]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,div_pow,div_le_iff₀ (sq_pos_of_pos hdp)]
    apply hp.trans
    calc
      _ = (2*202^2)*((d:ℝ)^2*(K d:ℝ)^4) := by ring
      _ ≤ 404^2*((d:ℝ)^2*(K d:ℝ)^4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have ha : |(1-γ)⁻¹|≤4 := by
    rw [abs_inv,abs_of_pos (by linarith : 0<1-γ),←one_div,div_le_iff₀ (by linarith)];linarith
  apply (hY.smul ((1-γ)⁻¹*(sourceScalar v w-((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)))).mono
  rw [abs_mul]
  apply (mul_le_mul (mul_le_mul ha hscalar (abs_nonneg _) (by norm_num)) (feedback_ridge_radius hd)
    (ridgeGapRadius_nonneg _) (by positivity)).trans_eq
  unfold verticalRadialRadius
  rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv ((K d:ℝ)^2)]
  ring

theorem vertical_radial_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalRadialTerm v (aspect d (m d)) (horizontalSource c d)) (verticalRadialRadius d)) := by
  apply ((feedback_source_gates c ha hc hv).and (feedback_identity_gate ha)).mono
  filter_upwards [ha.aspect_range,SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with d hg hP hd v h
  exact radial_on_gates hd v _ hg.1 hg.2 h.1.1 h.1.2.1 h.1.2.2.2
    (by simpa only [verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hP (m d) 0 _ v hg.1 hg.2 h.1.1)
    (h.2 h.1.1)

end EllipsoidFitting.Quantitative.polynomialWitness

end
