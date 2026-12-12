import proof.polynomial.vertical.recurrent.prefix_probability
import graph.mp.inverse_insertion
import proof.polynomial.horizontal_profiles
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.diagonal_response

/-!
# Shared

This module collects the following parts, each in its own section:

- `recurrent`: The full newest-root forcing at the calibrated polynomial degree
- `shared`: The shared-coordinate estimate in the polynomial vertical comparison
-/

/-! ## `recurrent` -/

section

/-! # The full newest-root forcing at the calibrated polynomial degree -/

open Matrix Filter Topology MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion VerticalTailVariance OriginalEstimatesProof
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied RadialGaussianStein MPInverse
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.RadialCoefficientTransfer
  EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
  MPInsertion.GaussianIBP CompressedLiftGram

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

set_option linter.constructorNameAsVariable false in
private theorem root_prefix_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    Tendsto (fun d => gaussianSample d (m d) {v | finiteForcingRadius d <
      rootPrefixErrors (horizontalSource c d) v (aspect d (m d)) (T d-1)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+4
  let P := (2:ℝ)^136*100000^2*15^2*5^2*(1+C^12)
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hP : 0< P := by dsimp [P]; positivity
  have hlim : Tendsto (fun d => (K d:ℝ)^42/(d:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (polynomialDegree.pow_div_dimension 42 (t:=1) (by norm_num)).trans_tendsto
      (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hrate := hlim.const_mul (1+40^10+P)
  simp only [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_offdiagGram_window_failure_le,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    MPInsertion.eventually_mpInsertion_cubic_tail_sub_two_le 1280 (by norm_num),ha.aspect_range,hc,hv,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with d hgate hcap htail hg hc hv hk hd
  let k : ℝ := K d
  let N := T d
  let L := T d-1
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1+L
  let γ := aspect d (m d)
  let H := horizontalSource c d
  let f := retained (c d) (K d) D S
  let μ := gaussianSample d (m d)
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1:Mat (m d)))
    (2*Real.sqrt γ*(1001/1000:ℝ))
  let Ann := fun v : Fin (m d) → Fin d → ℝ => ∀i,sqRadius (v i)∈Set.Icc (1/2:ℝ) 2
  let Fail := fun v : Fin (m d) → Fin d → ℝ => finiteForcingRadius d < rootPrefixErrors H v γ L
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := zero_lt_one.trans_le hd1
  have hk1 : 1≤ k := by dsimp only [k]; exact_mod_cast hk
  have hk0 : 0< k := zero_lt_one.trans_le hk1
  have hD : (D:ℝ)+1≤15*k := by dsimp [D,k]; push_cast; linarith
  have hN : 2≤ N := hcap.2.1
  have hNL : L+1=N := by dsimp only [L,N] at *; omega
  have hL : (L:ℝ)+1≤ k := by dsimp only [k]; exact_mod_cast (show L+1 ≤ K d by rw [hNL]; exact hcap.2.2)
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ) ≤ polynomialSizeCutoff*k+1 at hS
  have hS' : (S:ℝ)≤(polynomialSizeCutoff+1)*k := by linarith
  have hV : (V:ℝ)+2 ≤ C*k^2 := by
    dsimp only [V,C]; push_cast
    nlinarith only [mul_le_mul (by linarith : (D:ℝ)≤15*k) hS' (Nat.cast_nonneg _) (by positivity),
      hk1,hL,one_le_pow₀ hk1 (n:=2),mul_nonneg (sub_nonneg.mpr hk1) hk0.le]
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect; ring
  have hm : m d ≤ d^2 := by
    have hh : (m d:ℝ)/(d:ℝ)^2 ≤ 1 := by linarith only [hcal,hg.2]
    exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp hh
  have hmp : 0 < m d := by
    by_contra! hh
    have hz : m d=0 := by omega
    simp [hz] at hcal
    linarith only [hg.1,hcal]
  have hm' := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hm'
  have hgeom : (15/16:ℝ)^L ≤ 1/(d:ℝ)^10 := by
    have ht := htail 0
    simp only [mpLongInverseCap,zero_max] at ht
    change 50000*((N-2+2:ℕ):ℝ)^3*(15/16:ℝ)^(N-2) ≤ (d:ℝ)^(-10:ℝ) at ht
    rw [show (-10:ℝ)=-(10:ℝ) by norm_num,Real.rpow_neg hd0.le,Real.rpow_ofNat,←one_div] at ht
    apply le_trans _ ht
    calc
      _ ≤ (15/16:ℝ)^(N-2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by
        apply le_mul_of_one_le_left (by positivity)
        have hi : 1≤((N-2+2:ℕ):ℝ) := by exact_mod_cast (show 1≤ N-2+2 by omega)
        nlinarith only [one_le_pow₀ hi (n:=3)]
  have hdim : (d:ℝ)^3*(15/16:ℝ)^(2*L) ≤ 1/(d:ℝ) := by
    have hgeo' : (15/16:ℝ)^(2*L)≤1/(d:ℝ)^10 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : L≤2*L)).trans hgeom
    apply (mul_le_mul_of_nonneg_left hgeo' (by positivity)).trans
    field_simp
    exact one_le_pow₀ hd1
  have hR : 0< finiteForcingRadius d := by change 0<1/k^4; positivity
  have hF : μ {v | G v ∧ Ann v ∧ Fail v} ≤ ENNReal.ofReal (P*(k^42/d)) := by
    apply (root_prefix_errors_failure_pos (D:=D) hd hmp hg.1 hg.2 (by linarith only [hcal]) hm f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hm' _ (activationCoefficients_abs_le _) L hR).trans
    apply ENNReal.ofReal_le_ofReal
    have hbr : (d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d ≤ ((1+C^12)*k^24)/d := by
      apply (add_le_add hdim (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hV 12) hd0.le)).trans
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ hd0.le
      nlinarith only [one_le_pow₀ hk1 (n:=24)]
    change (2:ℝ)^136*100000^2*(L+1:ℝ)^8*(D+1:ℝ)^2*5^2*((d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d)/(1/k^4)^2 ≤ _
    calc
      _ ≤ (2:ℝ)^136*100000^2*k^8*(15*k)^2*5^2*(((1+C^12)*k^24)/d)/(1/k^4)^2 := by
        have hc0 : (0:ℝ) ≤ (2:ℝ)^136*100000^2 := by positivity
        generalize (2:ℝ)^136*100000^2 = c0 at hc0 ⊢
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ hbr (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hD 2) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 8) hc0
      _ = _ := by dsimp only [P]; field_simp
  have hG := hgate (m d) γ hcal hg.1 hg.2
  have hA : μ {v | ¬Ann v} ≤ ENNReal.ofReal ((40:ℝ)^10/(d:ℝ)^3) := by
    simpa only [Ann,not_forall] using gaussianSample_annulus_failure_le_cubic hd hm
  have hsub : {v | Fail v} ⊆ {v | ¬G v} ∪ {v | ¬Ann v} ∪ {v | G v ∧ Ann v ∧ Fail v} := by
    intro v hv
    by_cases hg : G v
    · by_cases ha : Ann v
      · exact Or.inr ⟨hg,ha,hv⟩
      · exact Or.inl (Or.inr ha)
    · exact Or.inl (Or.inl hg)
  apply ((((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add (measure_union_le _ _) le_rfl)).trans (add_le_add (add_le_add hG hA) hF)).trans
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : 1/(4*(d:ℝ)^2) ≤ k^42/d := div_le_div₀ (by positivity) (one_le_pow₀ hk1) hd0
    (by nlinarith only [mul_le_mul_of_nonneg_left hd1 hd0.le, hd0])
  have he' : (40:ℝ)^10/(d:ℝ)^3 ≤ 40^10*(k^42/d) := calc
    _ ≤ (40:ℝ)^10/d := div_le_div_of_nonneg_left (by positivity) hd0
      (by simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1≤3))
    _ ≤ _ := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk1)) hd0.le
  exact (add_le_add (add_le_add he he') le_rfl).trans_eq (by ring)

/-- The actual signed, finite-prefix newest-root forcing, including the initial
term and all used-column corrections, has radius twice the inverse fourth power
of the degree and vanishing failure probability. -/
theorem root_forcing_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (rootSingleCombinedRawResponse (horizontalSource c d) v (aspect d (m d)) (T d))
      (2*finiteForcingRadius d)}) atTop (𝓝 0) := by
  let A := fun d (v : Fin (m d) → Fin d → ℝ) r => ‖∑i,(sqRadius (v i)-1) •
    initialFreshInverseRootCoefficient (sourceMap (horizontalSource c d) (newestRootDepth r)) v i‖
  let Z := fun d (v : Fin (m d) → Fin d → ℝ) =>
    rootPrefixErrors (horizontalSource c d) v (aspect d (m d)) (T d-1)
  have hr := radial_inverse_forcing_probability c ha hc hv (fun _ j => newestRootDepth j.val)
    (fun d j => by rw [newestRootDepth_cost]; omega)
  have h := hr.add (root_prefix_probability c ha hc hv)
  simp only [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => zero_le)
  filter_upwards [PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),eventually_ge_atTop (1:ℕ)]
    with d hcap hd
  let L := T d-1
  have hN : L+1=T d := by dsimp only [L]; have := hcap.2.1; omega
  apply (measure_mono (show _ ⊆ {v | finiteForcingRadius d < ∑ j : Fin (T d+1), A d v j.val} ∪
    {v | finiteForcingRadius d < Z d v} from ?_)).trans (measure_union_le _ _)
  intro v hbad
  by_contra hn
  have hA : (∑j : Fin (T d+1),A d v j.val)≤ finiteForcingRadius d :=
    le_of_not_gt (fun h => hn (Or.inl h))
  have hZ : Z d v ≤ finiteForcingRadius d := le_of_not_gt (fun h => hn (Or.inr h))
  have hsub : (∑j : Fin (L+1),A d v j.val) ≤ ∑j : Fin (T d+1),A d v j.val := by
    rw [Fin.sum_univ_eq_sum_range (A d v),Fin.sum_univ_eq_sum_range (A d v),hN,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hb := root_response_norm_le (by omega : d≠0) (horizontalSource c d) v (aspect d (m d)) L
  have hnorm : ‖rootSingleCombinedRawResponse (horizontalSource c d) v (aspect d (m d)) (T d)‖ ≤ 2*finiteForcingRadius d := by
    rw [←hN]
    exact (hb.trans (add_le_add (hsub.trans hA) hZ)).trans_eq (by ring)
  apply hbad (qfBound_of_symmetric_operatorNorm _ hnorm)
  have he := root_response_eq_prefix (horizontalSource c d) v (aspect d (m d)) L
  rw [hN] at he
  rw [he]
  show (∑r∈Finset.range _,_)ᵀ=_
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.transpose_smul,(offdiagLift_isSymm _ _).eq]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `shared` -/

section

/-! # The shared-coordinate estimate in the polynomial vertical comparison

All matrices below are evaluated on the same Gaussian sample. The single-hit
response contains both orientations and two finite leading terms. -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong CompressedLiftGram MPForcedRecurrence

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The signed single-coordinate and root responses, including the diagonal
computed from their common sample. -/
noncomputable def verticalSharedRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (sourceDerivativeInitialRawResponse H v γ (T d) +
    rootSingleCombinedRawResponse H v γ (T d) + singleARaw H v γ (T d) +
    singleBRaw H v γ (T d) - (2 : ℝ) • boundaryPairLeadingRawResponse H v γ (T d) -
    (1-γ)⁻¹ • verticalDiagonalTrial v γ H)

theorem trial_sub_shared_eq {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) :
    verticalDiagonalTrialRemainder v γ H - verticalSharedRemainder v γ H =
      verticalTraceFreePart (normalOccupiedRawResponse H v γ (T d)-doubleCounterterm H v γ (T d)) := by
  unfold verticalDiagonalTrialRemainder verticalSharedRemainder
  rw [←verticalTraceFreePart_sub]
  congr 1
  have hf := funext (collisionForcing_eq_normal_add_other H v)
  have hsplit : rawPrimitiveConvolution v γ
      (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) (T d) =
      normalOccupiedRawResponse H v γ (T d) + otherCollisionRawResponse H v γ (T d) := by
    rw [collisionInitial_eq_normal_add_other,hf]
    simp only [normalOccupiedRawResponse,otherCollisionRawResponse,rawPrimitiveConvolution,
      forcingPrimitive_add,map_add,smul_add,Finset.sum_add_distrib]
  rw [hsplit,otherCollisionRawResponse_eq_initial_root_fullFresh_sub_leading,
    actualFreshCoordinateRawResponse_eq_single_add_single_sub_double,doubleCounterterm]
  module

private theorem qf_failure_add {d m : ℕ} (M N : (Fin m → Fin d → ℝ) → Mat d) (a b : ℝ) :
    gaussianSample d m {v | ¬QFBound (M v+N v) (a+b)} ≤
      gaussianSample d m {v | ¬QFBound (M v) a}+gaussianSample d m {v | ¬QFBound (N v) b} := by
  apply (measure_mono _).trans (measure_union_le _ _)
  intro v h
  by_cases hM : QFBound (M v) a
  · exact Or.inr fun hN => h (hM.add hN)
  · exact Or.inl hM

theorem trial_sub_shared_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalDiagonalTrialRemainder v (aspect d (m d)) (horizontalSource c d) -
        verticalSharedRemainder v (aspect d (m d)) (horizontalSource c d)) (4*finiteForcingRadius d)})
      atTop (𝓝 0) := by
  apply failure_tendsto_zero_of_le_add (normal_forcing_probability c ha hc hv)
    (double_collision_probability c ha hc hv)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  apply (measure_mono _).trans (measure_union_le _ _)
  intro v h
  by_cases hn : QFBound (normalOccupiedRawResponse (horizontalSource c d) v (aspect d (m d)) (T d)) (finiteForcingRadius d)
  · refine Or.inr fun hD => h ?_
    rw [trial_sub_shared_eq]
    exact (verticalTraceFreePart_qf hd (hn.sub hD)).mono (by linarith)
  · exact Or.inl hn

/-- The full correction and the explicit shared-coordinate field agree to
a radius below the polynomial activation slack, at either calibrated sample. -/
theorem vertical_sub_shared_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalTraceFreeRemainder v (aspect d (m d)) (horizontalSource c d) -
        verticalSharedRemainder v (aspect d (m d)) (horizontalSource c d))
      (verticalInverseRadius d+verticalDiagonalTrialRadius d+4*finiteForcingRadius d)}) atTop (𝓝 0) := by
  apply failure_tendsto_zero_of_le_add (vertical_diagonal_total_probability c ha hc hv)
    (trial_sub_shared_probability c ha hc hv)
  apply Eventually.of_forall
  intro d
  let γ := aspect d (m d)
  let H := horizontalSource c d
  simpa only [sub_add_sub_cancel] using qf_failure_add
    (fun v : Fin (m d) → Fin d → ℝ => verticalTraceFreeRemainder v γ H-verticalDiagonalTrialRemainder v γ H)
    (fun v => verticalDiagonalTrialRemainder v γ H-verticalSharedRemainder v γ H) _ _

/-- A bound on the single-coordinate field, with its original diagonal,
finishes the vertical comparison used by the two threshold theorems. -/
noncomputable def verticalComparisonOfShared {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalSharedRemainder v (aspect d (m d)) (horizontalSource c d)) (r d)}) atTop (𝓝 0)) :
    VerticalComparison m c where
  verticalRadius d := verticalInverseRadius d+verticalDiagonalTrialRadius d+4*finiteForcingRadius d+r d
  vertical_small := (vertical_diagonal_total_radius_small.add (finiteForcingRadius_small.const_mul_left 4)).add hs
  vertical := by
    apply failure_tendsto_zero_of_le_add (vertical_sub_shared_probability c ha hc hv) hr
    apply Eventually.of_forall
    intro d
    let γ := aspect d (m d)
    let H := horizontalSource c d
    simpa only [sub_add_cancel] using qf_failure_add
      (fun v : Fin (m d) → Fin d → ℝ => verticalTraceFreeRemainder v γ H-verticalSharedRemainder v γ H)
      (fun v => verticalSharedRemainder v γ H) _ _

end EllipsoidFitting.Quantitative.polynomialWitness

end
