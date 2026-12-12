import proof.polynomial.vertical
import graph.polynomial.terminal_chain
import graph.vertical.offdiag.witness
import graph.vertical.finite.forcing
import graph.wishart.projected_identity_event

/-!
# Trace

This module collects the following parts, each in its own section:

- `inverse`: Removing the inverse approximation from the polynomial vertical estimate
- `trace`: The scalar part of the polynomial-degree vertical correction
-/

/-! ## `inverse` -/

section

/-! # Removing the inverse approximation from the polynomial vertical estimate

The second moment of each nonlinear horizontal mode controls the size of the
actual signed source. At logarithmic path depth, this pays for the compressed
inverse and the three terminal modes on the same sample. -/

open Filter Topology MeasureTheory Asymptotics Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram VerticalRawEvaluation MPInverse

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The source-dependent collision response including the projected diagonal. -/
noncomputable def verticalSignedCollisionError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  horizontalRawMPError H v γ (T d) -
    (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))

/-- Radius of the inverse and terminal correction at the logarithmic cutoff. -/
noncomputable def verticalInverseRadius (d : ℕ) : ℝ :=
  400000000 * ((K d : ℝ)/(d : ℝ))

theorem verticalInverseRadius_small : verticalInverseRadius =o[atTop] inverseDegreeCube K := by
  change (fun d : ℕ => (400000000:ℝ) * ((K d:ℝ)/(d:ℝ))) =o[atTop] inverseDegreeCube K
  simpa only [pow_one, Real.rpow_one] using
    (polynomialDegree.pow_div_dimension 1 (t:=1) (by norm_num)).const_mul_left (400000000:ℝ)

/-- A uniform quadratic-form gate for the polynomial horizontal source. -/
theorem horizontal_source_qf_failure {d m : ℕ} (hd : 0 < d) (hk : 1 ≤ K d)
    (c : ℕ → ℕ → ℝ) (hc : c d 1=0)
    (hv : leadingVariance (aspect d m)
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    gaussianSample d m {v | ¬QFBound (evaluateFramed v (horizontalSource c d))
      (75*(K d:ℝ)*(d:ℝ))} ≤ ENNReal.ofReal (30*((K d:ℝ)/(d:ℝ))) := by
  let D := 12*K d+2
  let f := retained (c d) (K d) D (polynomialWitness.size d)
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let bad := fun j : Fin (D+1) => {v : Fin m → Fin d → ℝ |
    (d:ℝ) < ‖evaluateFramed v (properHorizontalChain f j.val)‖}
  have hcard : (s.card : ℝ) ≤ 15*(K d:ℝ) := by
    have hs : s.card ≤ D+1 := by simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (D+1)))))
    have hs' : (s.card:ℝ) ≤ (D+1:ℕ) := by exact_mod_cast hs
    dsimp [D] at hs'
    push_cast at hs'
    linarith only [hs', show (1:ℝ) ≤ K d by exact_mod_cast hk]
  have hsub : {v : Fin m → Fin d → ℝ | ¬QFBound (evaluateFramed v (horizontalSource c d))
      (75*(K d:ℝ)*(d:ℝ))} ⊆ ⋃ j ∈ s, bad j := by
    intro v hv'
    by_contra hn
    apply hv'
    rw [horizontalSource, evaluate_properHorizontalPolynomial]
    apply (QFBound.sum s (e := fun _ => 5*(d:ℝ)) ?_).mono
    · simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) d)]
    · intro j hj
      have hn' : ‖evaluateFramed v (properHorizontalChain f j.val)‖ ≤ d :=
        le_of_not_gt (fun h => hn (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, h⟩⟩))
      have h := RemainingScaffold.RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
        (evaluateFramed_horizontal_isSymm f j.val v) hn'
      exact (h.smul _).mono (mul_le_mul_of_nonneg_right (activationCoefficients_abs_le _ _) (Nat.cast_nonneg d))
  have hγ : 0 ≤ aspect d m := by unfold aspect; positivity
  have he : (m:ℝ)/(d:ℝ)^2 ≤ aspect d m/2 := by unfold aspect; apply le_of_eq; ring
  calc
    _ ≤ ∑ j ∈ s, gaussianSample d m (bad j) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal (2/(d:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact TerminalChain.retained_terminal_norm_failure hd hγ he _ _ _ _ hc hv _ (Finset.mem_filter.mp hj).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2/(d:ℝ) by positivity)
      linarith only [h, show 15*(K d:ℝ)*(2/(d:ℝ)) = 30*((K d:ℝ)/(d:ℝ)) by ring]

private theorem source_rows {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (hγ : ∀ᶠ d in atTop, 1/4 ≤ aspect d (m d)) :
    ∀ᶠ d in atTop, ∀ q ∈ (horizontalSource c d).support, q.squares+T d ≤ m d := by
  let C := 45*(polynomialSizeCutoff+1)
  have hC : 0 < C := by norm_num [C, polynomialSizeCutoff]
  have hlim := (polynomialDegree.pow_div_dimension 2 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [hlim.eventually_le_const (inv_pos.mpr hC), hγ,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1, eventually_ge_atTop (20000:ℕ)] with d hK hg hk hd q hq
  have hdR : (20000:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by linarith
  have hk1 : (1:ℝ) ≤ K d := by exact_mod_cast hk
  rw [Real.rpow_one] at hK
  have hKd : C*(K d:ℝ)^2 ≤ d := by
    have hh := (div_le_iff₀ hdp).mp hK
    have hr := mul_le_mul_of_nonneg_left hh hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hr
  have hs := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (polynomialWitness.size d:ℝ) ≤ polynomialSizeCutoff*(K d:ℝ)+1 at hs
  have hS : (polynomialWitness.size d:ℝ) ≤ (polynomialSizeCutoff+1)*(K d:ℝ) := by linarith
  have hD : (12*(K d:ℝ)+2) ≤ 15*(K d:ℝ) := by linarith
  have hv := properHorizontalPolynomial_support_vertexCount _ _ _ _ (retained_support_cost _ _ _ _) q hq
  have hsq : q.squares ≤ 3*((12*K d+2)*polynomialWitness.size d)+1 :=
    (Nat.le_add_right q.squares q.toShape.circles).trans hv
  have hsq' : (q.squares:ℝ) ≤ (3*((12*K d+2)*polynomialWitness.size d)+1 : ℕ) := by exact_mod_cast hsq
  push_cast at hsq'
  have hb := mul_le_mul hD hS (Nat.cast_nonneg _) (by positivity)
  have hqr : (q.squares:ℝ) ≤ (d:ℝ)+1 := by
    dsimp only [C] at hKd
    nlinarith only [hKd, hb, hsq']
  have hlog : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by linarith)
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 1280*Real.log (d:ℝ) by positivity)).le
  have hT : (T d:ℝ) ≤ 1280*(d:ℝ)+1 := by linarith only [hceil, Real.log_le_sub_one_of_pos hdp]
  unfold aspect at hg
  have hm := (le_div_iff₀ (sq_pos_of_pos hdp)).mp hg
  have hrows : (q.squares:ℝ) + (T d:ℝ) ≤ m d := by
    nlinarith only [hm,hqr,hT,hdR,mul_nonneg (by linarith : 0 ≤ (d:ℝ)-20000) hdp.le]
  exact_mod_cast hrows

/-- The actual raw correction differs from its signed graph comparison by a
negligible matrix. The estimate holds without a bound on the absolute sum
of the coefficients of the horizontal source. -/
theorem vertical_inverse_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    ∀ᶠ d in atTop, gaussianSample d (m d) {v | ¬QFBound
      (rawVerticalError v (aspect d (m d)) (horizontalSource c d) -
        verticalSignedCollisionError v (aspect d (m d)) (horizontalSource c d))
      (verticalInverseRadius d)} ≤ ENNReal.ofReal (31*((K d:ℝ)/(d:ℝ))) := by
  filter_upwards [eventually_offdiagActualVerticalWitness_failure_le 1280 (by norm_num),
    ha.aspect_range, source_rows c (ha.aspect_range.mono fun _ h => h.1), hc, hv,
    eventually_ge_atTop (1 : ℕ), polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    tendsto_log_dimension.eventually_ge_atTop 1] with d htail hγ hrow hc hv hd hk hlog
  let H := horizontalSource c d
  let γ := aspect d (m d)
  let R : ℝ := 75*(K d:ℝ)*(d:ℝ)
  let L := T d-2
  let S := {v : Fin (m d) → Fin d → ℝ | ¬QFBound (evaluateFramed v H) R}
  let A := {v : Fin (m d) → Fin d → ℝ | QFBound (evaluateFramed v H) R ∧ ¬QFBound
    (offdiagActualVerticalWitness v γ L (evaluateFramed v H)+corrPrimal v γ (evaluateFramed v H))
    (4000000*(1+R)/(d:ℝ)^2)}
  have hh : (2:ℝ) ≤ T d := (by linarith only [hlog] : (2:ℝ) ≤ 1280*Real.log (d:ℝ)) |>.trans (Nat.le_ceil _)
  have hT : 2 ≤ T d := by exact_mod_cast hh
  have hL : L+2 = T d := Nat.sub_add_cancel hT
  have hcal : (m d:ℝ)/(d:ℝ)^2 = γ/2 := by dsimp [γ,aspect]; ring
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ hc)
  have hp (v : Fin (m d) → Fin d → ℝ) :
      rawVerticalError v γ H - verticalSignedCollisionError v γ H =
      offdiagActualVerticalWitness v γ L (evaluateFramed v H)+corrPrimal v γ (evaluateFramed v H) := by
    have he := rawVerticalLeading_sub_offdiagActualVerticalWitness H v
      (show γ ≠ 1 by change aspect d (m d) ≠ 1; linarith only [hγ.2]) hH hcal L
      (fun q hq => by rw [hL]; exact hrow _ hq)
    rw [hL] at he
    dsimp only [rawVerticalError,verticalSignedCollisionError]
    linear_combination (norm := module) he
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hk1 : 1 ≤ (K d:ℝ) := by exact_mod_cast hk
  have hdp : 0 < (d:ℝ) := by linarith
  have hR : 4000000*(1+R)/(d:ℝ)^2 ≤ verticalInverseRadius d := by
    unfold verticalInverseRadius
    dsimp only [R]
    field_simp
    nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hd1]
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬QFBound (rawVerticalError v γ H -
      verticalSignedCollisionError v γ H) (verticalInverseRadius d)} ⊆ S ∪ A := by
    intro v hbad
    by_cases hs : QFBound (evaluateFramed v H) R
    · exact Or.inr ⟨hs, fun hg => hbad (by rw [hp]; exact hg.mono hR)⟩
    · exact Or.inl hs
  have hS := horizontal_source_qf_failure hd hk c hc hv
  have hA : gaussianSample d (m d) A ≤ ENNReal.ofReal (3/(8*(d:ℝ)^2)) := by
    have he := htail (m d) 0 γ R (fun v => evaluateFramed v H) (by rw [hcal]; ring)
      hγ.1 hγ.2 (by dsimp [R]; positivity)
    simpa only [A, L, mpLongInverseCap, Nat.zero_max] using he
  apply ((measure_mono hsub).trans (measure_union_le S A)).trans ((add_le_add hS hA).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hd1]

/-- Only the signed source-dependent comparison is needed to control the
raw vertical error at the polynomial witness. -/
theorem raw_vertical_of_signed_collision {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ)
    (hr : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalSignedCollisionError v (aspect d (m d)) (horizontalSource c d)) (r d)}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (rawVerticalError v (aspect d (m d)) (horizontalSource c d)) (r d+verticalInverseRadius d)}) atTop (𝓝 0) := by
  have hlim := (polynomialDegree.pow_div_dimension 1 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hzero : Tendsto (fun d => ENNReal.ofReal (31*((K d:ℝ)/(d:ℝ)))) atTop (𝓝 0) := by
    simpa only [pow_one, Real.rpow_one, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hlim.const_mul 31)
  apply failure_tendsto_zero_of_le_add hr hzero
  filter_upwards [vertical_inverse_probability c ha hc hv] with d hd
  let H := horizontalSource c d
  let γ := aspect d (m d)
  let B := fun v : Fin (m d) → Fin d → ℝ => rawVerticalError v γ H
  let C := fun v : Fin (m d) → Fin d → ℝ => verticalSignedCollisionError v γ H
  have hsub : {v | ¬QFBound (B v) (r d+verticalInverseRadius d)} ⊆
      {v | ¬QFBound (C v) (r d)} ∪ {v | ¬QFBound (B v-C v) (verticalInverseRadius d)} := by
    intro v hbad
    by_cases h : QFBound (C v) (r d)
    · exact Or.inr (fun he => hbad (by simpa only [add_sub_cancel] using h.add he))
    · exact Or.inl h
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hd)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `trace` -/

section

/-! # The scalar part of the polynomial-degree vertical correction

The trace of the raw vertical graph sum is zero. Its only scalar error
comes from pairing its horizontal input with the projected identity.
The latter has bounded Frobenius energy on the Wishart event. -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalRawEvaluation
  CompressedLiftGram WishartProjection VerticalLongFiniteCoefficients

local notation "K" => polynomialDegree
local notation "δ" => inverseDegreeCube polynomialDegree

/-- Energy bound for a full signed horizontal polynomial with a coefficient bound. -/
theorem horizontal_source_energy {d m D : ℕ} (hd : 0 < d) {γ B : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : VerticalTailVariance.orderedMass γ f ≤ 1) (b : ℕ → ℝ) (_hB : 0 ≤ B)
    (hb : ∀ j, |b j| ≤ B) :
    (∫ v, frobInner (evaluateFramed v (properHorizontalPolynomial b D f))
      (evaluateFramed v (properHorizontalPolynomial b D f)) ∂gaussianSample d m) ≤
      2*(D+1:ℝ)^2 * B^2 * d := by
  let μ := gaussianSample d m
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let X := fun j (v : Fin m → Fin d → ℝ) => evaluateFramed v (properHorizontalChain f j)
  let E := fun j v => frobInner (X j v) (X j v)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hI (j : ℕ) : Integrable (E j) μ := by
    simp only [E, X, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
      ((evaluateFramed_isPolyFn (properHorizontalChain f j) i k).pow 2).integrable))
  have hM (j : ℕ) (hj : 2 ≤ j) : ∫ v, E j v ∂μ ≤ 2*d := by
    have he := TerminalChain.chain_energy_le hd hγ hcal f hf j hj
    have hnon : 0 ≤ VerticalTailVariance.orderedMass γ f := Finset.sum_nonneg fun _ _ => by positivity
    apply (div_le_iff₀ hd').mp
    exact he.trans (by linarith only [pow_le_one₀ hnon hm (n:=j)])
  have hcard : (s.card:ℝ) ≤ D+1 := by
    exact_mod_cast (by simpa [s] using
      (Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (D+1)) ))) : s.card ≤ D+1)
  let U := fun v => (s.card:ℝ)*∑ j ∈ s, b j.val ^2 * E j.val v
  have hU : Integrable U μ :=
    (integrable_finsetSum s (fun j _ => (hI j.val).const_mul _)).const_mul _
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => frobInner_self_nonneg _) hU
    (Eventually.of_forall (fun v => ?_))).trans
  · dsimp only [U]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hI j.val).const_mul _)]
    simp_rw [integral_const_mul]
    have hsum : (∑ j ∈ s, b j.val ^2 * ∫ v, E j.val v ∂μ) ≤ s.card*(B^2*(2*d)) := by
      calc (∑ j ∈ s, b j.val ^2 * ∫ v, E j.val v ∂μ) ≤ ∑ _j ∈ s, B^2*(2*(d:ℝ)) := by
            apply Finset.sum_le_sum
            intro j hj
            have h1 : b j.val ^2 ≤ B^2 := by
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb j.val) 2
            have h2 : ∫ v, E j.val v ∂μ ≤ 2*d :=
              hM j.val (by simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hj)
            exact mul_le_mul h1 h2 (integral_nonneg fun _ => frobInner_self_nonneg _) (sq_nonneg _)
        _ = s.card*(B^2*(2*d)) := by simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans (by
      calc
        _ ≤ ((D:ℝ)+1)*(((D:ℝ)+1)*(B^2*(2*d))) := by gcongr
        _ = _ := by ring)
  · simp only [evaluate_properHorizontalPolynomial]
    simpa only [U, s, E, X, frob_smul_self] using
      frob_sum_le_card s (fun j => b j.val • X j.val v)

private theorem raw_trace {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    (rawVerticalError v γ H).trace = -(1-γ)⁻¹ * (projS v (evaluateFramed v H)).trace := by
  have ht : ((rawVerticalLeading v γ ⌈1280*Real.log (d:ℝ)⌉₊) H).trace=0 := by
    simp only [rawVerticalLeading, LinearMap.sum_apply, LinearMap.smul_apply,
      verticalLevel, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    simp [Matrix.trace, Matrix.diag, FramedShape.matrix_diag_eq_zero]
  simp only [rawVerticalError, Matrix.trace_add, ht, zero_add, corrPrimal, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
    VerticalMPCollision.evaluateFramed_trace_eq_zero, mul_zero, zero_sub, mul_neg, neg_mul]

private theorem raw_trace_sq_le {d m : ℕ} (v : Fin m → Fin d → ℝ) (hm : m≠0)
    {γ : ℝ} (hu : γ ≤ 3/4) (H : FramedCombination) (hw : wishartStatistic v ≤ 4096) :
    (rawVerticalError v γ H).trace^2 ≤
      65536*frobInner (evaluateFramed v H) (evaluateFramed v H) := by
  rw [raw_trace]
  by_cases hM : IsUnit (gramMatrix v).det
  · let X := evaluateFramed v H
    have hpair : (projS v X).trace = -frobInner (projPerp v 1) X := by
      have hT := VerticalMPCollision.evaluateFramed_trace_eq_zero v H
      have hh := frobInner_projS_comm v hM (1 : Mat d) X
      rw [frobInner_one_left] at hh
      rw [←hh, projPerp_apply, frobInner_comm (1 - projS v 1) X, frobInner_sub_right,
        frobInner_comm X 1, frobInner_one_left, show X.trace = 0 from hT,
        frobInner_comm X _, zero_sub, neg_neg]
    rw [hpair, neg_mul_neg, mul_pow]
    have hi : (1-γ)⁻¹ ≤ 4 := by rw [←one_div, div_le_iff₀ (by linarith)]; linarith
    apply mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hi 2)
      ((frobInner_sq_le_self_mul_self _ _).trans (mul_le_mul_of_nonneg_right
        ((frob_projected_identity_le_wishartStatistic hm v hM).trans hw) (frobInner_self_nonneg _)))
      (sq_nonneg _) (by norm_num) |>.trans_eq
    ring
  · rw [projS_apply, Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.zero_mulVec, map_zero,
      Matrix.trace_zero, mul_zero, zero_pow (by decide)]
    exact mul_nonneg (by norm_num) (frobInner_self_nonneg _)

private noncomputable def rawTraceRadius (d : ℕ) : ℝ := 1/(K d:ℝ)^4

private theorem raw_trace_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v |
      rawTraceRadius d < |(rawVerticalError v (aspect d (m d)) (horizontalSource c d)).trace / d|})
      atTop (𝓝 0) := by
  have hlim := (polynomialDegree.pow_div_dimension 10 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have ht := hlim.const_mul 1000000000
  simp only [mul_zero, Real.rpow_one] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht) (.of_forall fun _ => zero_le)
  filter_upwards [ha.aspect_range, hc, hv, eventually_ge_atTop (1:ℕ),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hg hc hv hd hk
  let k : ℝ := K d
  let μ := gaussianSample d (m d)
  let D := 12*K d+2
  let γ := aspect d (m d)
  let H := horizontalSource c d
  let E := fun v : Fin (m d) → Fin d → ℝ => frobInner (evaluateFramed v H) (evaluateFramed v H)
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0< d)
  have hk' : 1 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hkp : 0 < k := zero_lt_one.trans_le hk'
  have hr : 0 < rawTraceRadius d := by change 0 < 1/k^4; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ γ/2 := by dsimp only [γ,aspect]; apply le_of_eq; ring
  have hm : (d:ℝ)^2/8 ≤ m d := by
    have h := (le_div_iff₀ (sq_pos_of_pos hd')).mp hg.1
    linarith only [h]
  have hmn : m d ≠ 0 := Nat.ne_of_gt (by exact_mod_cast (lt_of_lt_of_le (by positivity) hm : (0:ℝ) < m d))
  have hM := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hM
  have hE : ∫ v, E v ∂μ ≤ 2*(D+1:ℝ)^2 * 5^2 * d :=
    horizontal_source_energy (by omega) (by dsimp [γ,aspect]; positivity) hcal _
      (retained_support_proper _ _ _ _ hc) hM _ (by norm_num) (activationCoefficients_abs_le _)
  have hI : Integrable E μ := by
    simp only [E, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      ((evaluateFramed_isPolyFn H i j).pow 2).integrable))
  let R := ((d:ℝ)*rawTraceRadius d)^2
  let W := {v : Fin (m d) → Fin d → ℝ | 4096 < wishartStatistic v}
  let A := {v : Fin (m d) → Fin d → ℝ | R < 65536*E v}
  have hR : 0 < R := by dsimp only [R]; positivity
  have hA : μ A ≤ ENNReal.ofReal (65536*(2*(D+1:ℝ)^2 * 5^2 * d)/R) := by
    have he := ((hI.const_mul 65536).div_const R).measure_le_integral
      (Eventually.of_forall fun v => div_nonneg (mul_nonneg (by norm_num) (frobInner_self_nonneg _)) hR.le)
      (s := A) (fun v h => (le_div_iff₀ hR).mpr (by simpa only [one_mul] using h.le))
    apply he.trans
    rw [integral_div, integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) hR.le)
  have hsub : {v | rawTraceRadius d < |(rawVerticalError v γ H).trace/d|} ⊆ W ∪ A := by
    intro v h
    by_cases hw : v ∈ W
    · exact Or.inl hw
    · right
      change R < 65536*E v
      have hs := raw_trace_sq_le v hmn hg.2 H (le_of_not_gt hw)
      apply lt_of_lt_of_le _ hs
      change ((d:ℝ)*rawTraceRadius d)^2 < _
      rw [←sq_abs (rawVerticalError v γ H).trace]
      apply (sq_lt_sq₀ (mul_nonneg hd'.le hr.le) (abs_nonneg _)).mpr
      rw [mul_comm]
      apply (lt_div_iff₀ hd').mp
      simpa only [Set.mem_ofPred_eq, abs_div, abs_of_pos hd'] using h
  have hW := wishartStatistic_tail_le (by omega : 0 < d) hm
  apply ((measure_mono hsub).trans (measure_union_le W A)).trans ((add_le_add hW hA).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hD : (D:ℝ)+1 ≤ 15*k := by dsimp [D,k]; push_cast; linarith only [hk']
  have hD2 := pow_le_pow_left₀ (by positivity : 0 ≤ (D:ℝ)+1) hD 2
  change 1/(128*(d:ℝ)^2)+65536*(2*(D+1:ℝ)^2*5^2*d)/((d:ℝ)*(1/k^4))^2 ≤ 1000000000*(k^10/d)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hD2 (show 0 ≤ (d:ℝ)*k^8 by positivity),
    mul_le_mul_of_nonneg_right (one_le_pow₀ hk' (n:=10)) hd'.le,
    show (1:ℝ) ≤ d by exact_mod_cast hd]

/-- Vertical error after subtracting its empirically observed scalar part. -/
noncomputable def verticalTraceFreeCollisionError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let E := verticalSignedCollisionError v γ H
  E - (E.trace/d) • (1 : Mat d)

noncomputable def verticalTraceRadius (d : ℕ) : ℝ :=
  rawTraceRadius d + 2*verticalInverseRadius d

theorem verticalTraceRadius_small : verticalTraceRadius =o[atTop] δ := by
  have h := quadraticDegree.neg_power polynomialDegree.tendsto_degree (by norm_num : (3:ℝ)<4)
  have hr : rawTraceRadius =o[atTop] δ := by
    unfold rawTraceRadius
    simpa only [ Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, one_div] using h
  exact hr.add (verticalInverseRadius_small.const_mul_left 2)

private theorem scalar_id_qf {d : ℕ} (a : ℝ) :
    QFBound (a • (1 : Mat d)) |a| := by
  refine ⟨Matrix.isSymm_one.smul a, ?_⟩
  intro x
  have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  simp [Matrix.smul_mulVec, dotProduct_smul, abs_of_nonneg hx]

/-- Only the traceless signed collision matrix requires an operator estimate. -/
theorem raw_vertical_of_traceFree_collision {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ)
    (hr : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalTraceFreeCollisionError v (aspect d (m d)) (horizontalSource c d)) (r d)}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (rawVerticalError v (aspect d (m d)) (horizontalSource c d)) (r d+verticalTraceRadius d)}) atTop (𝓝 0) := by
  have hlim := (polynomialDegree.pow_div_dimension 1 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hzero : Tendsto (fun d => ENNReal.ofReal (31*((K d:ℝ)/(d:ℝ)))) atTop (𝓝 0) := by
    simpa only [pow_one, Real.rpow_one, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hlim.const_mul 31)
  have hsum := (raw_trace_probability c ha hc hv).add hzero
  rw [zero_add] at hsum
  apply failure_tendsto_zero_of_le_add hr hsum
  · filter_upwards [vertical_inverse_probability c ha hc hv, eventually_gt_atTop (0:ℕ)] with d hi hd
    let A := fun v : Fin (m d) → Fin d → ℝ => rawVerticalError v (aspect d (m d)) (horizontalSource c d)
    let B := fun v : Fin (m d) → Fin d → ℝ => verticalSignedCollisionError v (aspect d (m d)) (horizontalSource c d)
    let F := fun v : Fin (m d) → Fin d → ℝ => verticalTraceFreeCollisionError v (aspect d (m d)) (horizontalSource c d)
    let U := {v | ¬QFBound (F v) (r d)}
    let V := {v | rawTraceRadius d < |(A v).trace/d|}
    let W := {v | ¬QFBound (A v-B v) (verticalInverseRadius d)}
    have hd' : (0:ℝ)< d := by exact_mod_cast hd
    have hsub : {v | ¬ QFBound (A v) (r d+verticalTraceRadius d)} ⊆ U ∪ (V ∪ W) := by
      intro v h
      by_cases hF : QFBound (F v) (r d)
      · right
        by_cases hV : v ∈ V
        · exact Or.inl hV
        · apply Or.inr
          intro hW
          apply h
          have hdiff := MiddleTailSourceVariance.abs_trace_le_of_qfBound hW
          have hdiff' : |(A v).trace/d-(B v).trace/d| ≤ verticalInverseRadius d := by
            rw [←sub_div, abs_div, abs_of_pos hd', div_le_iff₀ hd', mul_comm]
            simpa only [Matrix.trace_sub] using hdiff
          have htrace : |(B v).trace/d| ≤ rawTraceRadius d + verticalInverseRadius d :=
            (show |(B v).trace/d| ≤ |(A v).trace/d|+|(A v).trace/d-(B v).trace/d| by
              simpa only [sub_zero, add_comm, abs_sub_comm ((B v).trace/d)] using
                abs_sub_le ((B v).trace/d) ((A v).trace/d) 0).trans
              (add_le_add (le_of_not_gt hV) hdiff')
          have hp := ((hF.add ((scalar_id_qf ((B v).trace/d)).mono htrace))).add hW
          have hmat : F v + ((B v).trace/d) • 1 + (A v-B v) = A v := by dsimp [F,verticalTraceFreeCollisionError,B]; abel
          rwa [hmat, show r d+(rawTraceRadius d+verticalInverseRadius d)+verticalInverseRadius d =
            r d+verticalTraceRadius d by unfold verticalTraceRadius; ring] at hp
      · exact Or.inl hF
    exact ((measure_mono hsub).trans (measure_union_le U (V∪W))).trans
      (add_le_add le_rfl ((measure_union_le V W).trans (add_le_add le_rfl hi)))

end EllipsoidFitting.Quantitative.polynomialWitness

end
