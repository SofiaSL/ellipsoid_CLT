import graph.vertical.normal.vector_moment_tools
import graph.vertical.finite.forcing_eventual
import graph.vertical.finite.coefficient_initial
import graph.vertical.fresh.boundary
import graph.vertical.fresh.boundary_linear_probability

/-!
# Boundary unrestricted response

This module collects the following parts, each in its own section:

- `boundary_source_gate`
- `boundary_weighted_source_gate`
- `boundary_root_weight`
- `boundary_unrestricted_algebra`
- `boundary_unrestricted_response`
-/

/-! ## `boundary_source_gate` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HorizontalStemExpansion HorizontalSourceMoments
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients CompressedLiftGram GramRankOne MiddleMomentTools HorizontalMPEvolution
variable {d m Dv T : ℕ}

theorem fixedWord128_small_mono {D R : ℕ} (hDR : D ≤ R)
    (hsmall : (2*(fixedWordCoreBase (128*R) : ℝ))/d ≤ 1/2) :
    (2*(fixedWordCoreBase (128*D) : ℝ))/d ≤ 1/2 := by
  have hm := fixedWordCoreBase_mono (Nat.mul_le_mul_left 128 hDR)
  have hc : (2 : ℝ)*(fixedWordCoreBase (128*D) : ℝ) ≤
      2*(fixedWordCoreBase (128*R) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hm
  exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg d)).trans hsmall

/-- The same literal original source and every actual signed later stem
have a fixed128 operator moment; no exponential in the stem depth is paid. -/
theorem integral_sourceMap_norm128_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T) :
    (∫v : Fin m → Fin d → ℝ, ‖evaluateFramed v (sourceMap H depth)‖^128
      ∂gaussianSample d m) ≤ (d : ℝ)*(4*(A*4^Dv))^128 := by
  have hfour : (1 : ℝ) ≤ 4^Dv := one_le_pow₀ (by norm_num)
  cases depth with
  | none =>
    rw [sourceMap_none]
    have hsm := fixedWord128_small_mono (d:=d) (by omega : Dv ≤ Dv+T+2) hsmall
    have hsm' : (fixedWordCoreBase (128*Dv) : ℝ)/d ≤ 1/2 := by
      apply le_trans _ hsm
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      linarith [Nat.cast_nonneg (fixedWordCoreBase (128*Dv)) (α:=ℝ)]
    have hh := integral_horizontalSpace_norm_even_le H hH hd (by decide : 0 < 64)
      hsize hL1 hcal hγ (by linarith : γ ≤ 1) hsm'
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_nonneg hA (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) Dv)]
  | some r =>
    have hr : r ≤ T := hdepth r rfl
    let f := horizontalStemExpansion H r
    have hfL : finiteCoefficientL1 f ≤ A := (horizontalStemExpansion_l1_le H r).trans hL1
    have hcost : ∀t ∈ f.support, t.cost ≤ Dv+r+1 := by
      intro t ht
      have hv := horizontalStemExpansion_support_vertexCount H hH Dv r hsize t ht
      rw [Cactus.encode_vertexCount] at hv
      omega
    have hmass : (∑t ∈ f.support, |f t| *(7/8 : ℝ)^t.cost) ≤ A := by
      apply le_trans _ hfL
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    have htrace := geometric_proper_trace_moment (by decide : 0 < 128) hd f
      (horizontalStemExpansion_support_proper H r) hcost hcal hγ hγ1
      (fixedWord128_small_mono (by omega : Dv+r+1 ≤ Dv+T+2) hsmall)
    have hnorm : (∫v : Fin m → Fin d → ℝ, ‖evaluate v f‖^128 ∂gaussianSample d m) ≤
        (d : ℝ)*(4*A)^128 := by
      apply le_trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) 128))
        (evaluate_trace_pow_integrable f 128) (Filter.Eventually.of_forall (fun v => by
          have h := norm_even_le_symmetric_trace (q := 64) (evaluate_isSymm f v) (by norm_num)
          rwa [show 2 * 64 = 128 by norm_num] at h)))
      exact (le_abs_self _).trans (htrace.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmass (by norm_num)) 128)
        (Nat.cast_nonneg d)))
    have he (v : Fin m → Fin d → ℝ) :
        evaluateFramed v (sourceMap H (some r)) = evaluate v f := by
      rw [evaluate_sourceMap_some]
      exact (evaluate_horizontalStemExpansion H hH v r).symm
    simp_rw [he]
    apply hnorm.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA hfour) (by norm_num)

/-- The actual source Frobenius moment needed for the unrestricted
boundary multiplier. The only dimension loss is written explicitly. -/
theorem integral_sourceMap_frob64_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))^64
      ∂gaussianSample d m) ≤ (d : ℝ)^65*(4*(A*4^Dv))^128 := by
  have hpoint (v : Fin m → Fin d → ℝ) :
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))^64 ≤
        (d : ℝ)^64*‖evaluateFramed v (sourceMap H depth)‖^128 := by
    have hh := pow_le_pow_left₀ (frobInner_self_nonneg _)
      (frobInner_self_le_dim_mul_opNorm_sq (evaluateFramed v (sourceMap H depth))) 64
    simpa only [mul_pow, ←pow_mul] using hh
  have hint := (integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v (sourceMap H depth))
    (evaluateFramed_isPolyFn _) 128).const_mul ((d : ℝ)^64)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
    hint (Filter.Eventually.of_forall hpoint)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (integral_sourceMap_norm128_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall depth hdepth)
    (by positivity : 0 ≤ (d : ℝ)^64)).trans_eq
  ring

/-- A genuine d^(-5) source gate, leaving the stated1/64 exponent slack
when multiplied by the offdiagonal covariance entry gate d^(-15/16). -/
theorem sourceMap_frob_gate_failure_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T) :
    gaussianSample d m {v | (4*(A*4^Dv))^2*(d : ℝ)^(35/32 : ℝ) <
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))} ≤
      ENNReal.ofReal (1/(d : ℝ)^5) := by
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    simp [hHz, hAz, sourceMap, frobInner_eq_sum]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let F : ℝ := 4*(A*4^Dv)
  let R : ℝ := F^2*(d : ℝ)^(35/32 : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hint := (frob_pow_integrable
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v (sourceMap H depth))
    (evaluateFramed_isPolyFn _) 64).div_const (R^64)
  have hsub (v : Fin m → Fin d → ℝ) (hv : R <
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))) :
      1 ≤ frobInner (evaluateFramed v (sourceMap H depth))
        (evaluateFramed v (sourceMap H depth))^64/R^64 := by
    have h : R ^ 64 ≤ frobInner (evaluateFramed v (sourceMap H depth))
        (evaluateFramed v (sourceMap H depth)) ^ 64 := pow_le_pow_left₀ hR.le hv.le 64
    rw [le_div_iff₀ (pow_pos hR _), one_mul]
    exact h
  have hmeasure := hint.measure_le_integral (s := {v | R <
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))})
    (Filter.Eventually.of_forall (fun v => div_nonneg (by positivity) (pow_nonneg hR.le 64))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  have hm := integral_sourceMap_frob64_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall depth hdepth
  apply (div_le_div_of_nonneg_right hm (pow_nonneg hR.le 64)).trans_eq
  have hpow : ((d : ℝ)^(35/32 : ℝ))^64 = (d : ℝ)^70 := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hdR.le]
    norm_num
  have hR64 : R^64 = F^128*(d : ℝ)^70 := by
    dsimp only [R]
    rw [mul_pow, hpow, ←pow_mul]
  change (d : ℝ)^65*F^128/R^64 = 1/(d : ℝ)^5
  rw [hR64]
  field_simp [hF.ne', hdR.ne']

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end

/-! ## `boundary_weighted_source_gate` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HorizontalStemExpansion HorizontalSourceMoments
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients CompressedLiftGram GramRankOne MiddleMomentTools HorizontalMPEvolution
variable {d m Dv T : ℕ}

/-- The same literal original source and every actual signed later stem
have a fixed128 operator moment; no exponential in the stem depth is paid. -/
theorem integral_sourceMap_norm128_of_support_le (hd : 0 < d)
    (H : FramedCombination)
    (hgrammar : ∀τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T) :
    (∫v : Fin m → Fin d → ℝ, ‖evaluateFramed v (sourceMap H depth)‖^128
      ∂gaussianSample d m) ≤ (d : ℝ)*(4*(A*4^Dv))^128 := by
  have hfour : (1 : ℝ) ≤ 4^Dv := one_le_pow₀ (by norm_num)
  cases depth with
  | none =>
    rw [sourceMap_none]
    have hsm := fixedWord128_small_mono (d:=d) (by omega : Dv ≤ Dv+T+2) hsmall
    have hsm' : (fixedWordCoreBase (128*Dv) : ℝ)/d ≤ 1/2 := by
      apply le_trans _ hsm
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      linarith [Nat.cast_nonneg (fixedWordCoreBase (128*Dv)) (α:=ℝ)]
    have htrace := abs_integral_horizontal_trace_pow_le H (by decide : 0 < 128) hd
      hgrammar hsize hcal hγ (by linarith : γ ≤ 1) hsm'
    have ht : Integrable (fun v : Fin m → Fin d → ℝ => (evaluateFramed v H^128).trace)
        (gaussianSample d m) := (IsPolyFn.trace_pow (evaluateFramed_isPolyFn H) 128).integrable
    have hh : (∫v : Fin m → Fin d → ℝ, ‖evaluateFramed v H‖^128 ∂gaussianSample d m) ≤
        (d : ℝ)*(A*4^Dv)^128 := by
      apply ((integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity)) ht
        (Filter.Eventually.of_forall (fun v => by
          have h := norm_even_le_symmetric_trace (q := 64) (hsymm v) (by norm_num)
          rwa [show 2 * 64 = 128 by norm_num] at h))).trans (le_abs_self _)).trans
      apply htrace.trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      apply pow_le_pow_left₀ (mul_nonneg (finiteCoefficientL1_nonneg H) (by positivity))
      exact mul_le_mul_of_nonneg_right hL1 (by positivity)
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_nonneg hA (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) Dv)]
  | some r =>
    have hr : r ≤ T := hdepth r rfl
    let f := horizontalStemExpansion H r
    have hfL : finiteCoefficientL1 f ≤ A := (horizontalStemExpansion_l1_le H r).trans hL1
    have hcost : ∀t ∈ f.support, t.cost ≤ Dv+r+1 := by
      intro t ht
      have hv := horizontalStemExpansion_support_vertexCount_of_support H hgrammar Dv r hsize t ht
      rw [Cactus.encode_vertexCount] at hv
      omega
    have hmass : (∑t ∈ f.support, |f t| *(7/8 : ℝ)^t.cost) ≤ A := by
      apply le_trans _ hfL
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    have htrace := geometric_proper_trace_moment (by decide : 0 < 128) hd f
      (horizontalStemExpansion_support_proper H r) hcost hcal hγ hγ1
      (fixedWord128_small_mono (by omega : Dv+r+1 ≤ Dv+T+2) hsmall)
    have hnorm : (∫v : Fin m → Fin d → ℝ, ‖evaluate v f‖^128 ∂gaussianSample d m) ≤
        (d : ℝ)*(4*A)^128 := by
      apply le_trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) 128))
        (evaluate_trace_pow_integrable f 128) (Filter.Eventually.of_forall (fun v => by
          have h := norm_even_le_symmetric_trace (q := 64) (evaluate_isSymm f v) (by norm_num)
          rwa [show 2 * 64 = 128 by norm_num] at h)))
      exact (le_abs_self _).trans (htrace.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmass (by norm_num)) 128)
        (Nat.cast_nonneg d)))
    have he (v : Fin m → Fin d → ℝ) :
        evaluateFramed v (sourceMap H (some r)) = evaluate v f := by
      rw [evaluate_sourceMap_some]
      exact (evaluate_horizontalStemExpansion_of_support H hgrammar v r).symm
    simp_rw [he]
    apply hnorm.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA hfour) (by norm_num)

/-- The actual source Frobenius moment needed for the unrestricted
boundary multiplier. The only dimension loss is written explicitly. -/
theorem integral_sourceMap_frob64_of_support_le (hd : 0 < d)
    (H : FramedCombination)
    (hgrammar : ∀τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))^64
      ∂gaussianSample d m) ≤ (d : ℝ)^65*(4*(A*4^Dv))^128 := by
  have hpoint (v : Fin m → Fin d → ℝ) :
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))^64 ≤
        (d : ℝ)^64*‖evaluateFramed v (sourceMap H depth)‖^128 := by
    have hh := pow_le_pow_left₀ (frobInner_self_nonneg _)
      (frobInner_self_le_dim_mul_opNorm_sq (evaluateFramed v (sourceMap H depth))) 64
    simpa only [mul_pow, ←pow_mul] using hh
  have hint := (integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v (sourceMap H depth))
    (evaluateFramed_isPolyFn _) 128).const_mul ((d : ℝ)^64)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
    hint (Filter.Eventually.of_forall hpoint)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (integral_sourceMap_norm128_of_support_le hd H hgrammar hsymm hsize hA hL1 hγ hγ1 hcal hsmall depth hdepth)
    (by positivity : 0 ≤ (d : ℝ)^64)).trans_eq
  ring

/-- A genuine d^(-5) source gate, leaving the stated1/64 exponent slack
when multiplied by the offdiagonal covariance entry gate d^(-15/16). -/
theorem sourceMap_frob_gate_failure_of_support_le (hd : 0 < d)
    (H : FramedCombination)
    (hgrammar : ∀τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T) :
    gaussianSample d m {v | (4*(A*4^Dv))^2*(d : ℝ)^(35/32 : ℝ) <
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))} ≤
      ENNReal.ofReal (1/(d : ℝ)^5) := by
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    simp [hHz, hAz, sourceMap, frobInner_eq_sum]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let F : ℝ := 4*(A*4^Dv)
  let R : ℝ := F^2*(d : ℝ)^(35/32 : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hint := (frob_pow_integrable
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v (sourceMap H depth))
    (evaluateFramed_isPolyFn _) 64).div_const (R^64)
  have hsub (v : Fin m → Fin d → ℝ) (hv : R <
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))) :
      1 ≤ frobInner (evaluateFramed v (sourceMap H depth))
        (evaluateFramed v (sourceMap H depth))^64/R^64 := by
    have h : R ^ 64 ≤ frobInner (evaluateFramed v (sourceMap H depth))
        (evaluateFramed v (sourceMap H depth)) ^ 64 := pow_le_pow_left₀ hR.le hv.le 64
    rw [le_div_iff₀ (pow_pos hR _), one_mul]
    exact h
  have hmeasure := hint.measure_le_integral (s := {v | R <
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))})
    (Filter.Eventually.of_forall (fun v => div_nonneg (by positivity) (pow_nonneg hR.le 64))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  have hm := integral_sourceMap_frob64_of_support_le hd H hgrammar hsymm hsize hA hL1 hγ hγ1 hcal hsmall depth hdepth
  apply (div_le_div_of_nonneg_right hm (pow_nonneg hR.le 64)).trans_eq
  have hpow : ((d : ℝ)^(35/32 : ℝ))^64 = (d : ℝ)^70 := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hdR.le]
    norm_num
  have hR64 : R^64 = F^128*(d : ℝ)^70 := by
    dsimp only [R]
    rw [mul_pow, hpow, ←pow_mul]
  change (d : ℝ)^65*F^128/R^64 = 1/(d : ℝ)^5
  rw [hR64]
  field_simp [hF.ne', hdR.ne']

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end

/-! ## `boundary_root_weight` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HorizontalSourceMoments
  VerticalLongNormalOccupied VerticalRepeatedRowSplit
variable {d m : ℕ}

noncomputable def rootBoundaryWeight (d : ℕ) (depth : Option ℕ) (τ : FramedShape) : ℝ :=
  rootPairCoefficient (sourceShape depth τ) d

noncomputable def rootBoundaryWeightedSource (H : FramedCombination)
    (d : ℕ) (depth : Option ℕ) : FramedCombination :=
  weightedSourceCombination (rootBoundaryWeight d depth) H

private theorem stem_interior_congr (n : ℕ) {ν μ : FramedShape}
    (h : ν.interior=μ.interior) :
    (FramedShape.stem n ν).interior=(FramedShape.stem n μ).interior := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change (FramedShape.stem n ν).interior+2=(FramedShape.stem n μ).interior+2
    omega

theorem rootBoundaryWeight_transposeIso (depth : Option ℕ)
    (ν μ : FramedShape) (e : BipartiteShape.Iso ν.toShape.transpose μ.toShape) :
    rootBoundaryWeight d depth ν = rootBoundaryWeight d depth μ := by
  have hc := Fintype.card_congr e.circle
  simp only [Fintype.card_fin] at hc
  change ν.interior+2=μ.interior+2 at hc
  have h : ν.interior=μ.interior := by omega
  have hs : (sourceShape depth ν).interior=(sourceShape depth μ).interior := by
    cases depth with
    | none => exact h
    | some r =>
      apply stem_interior_congr r
      change ν.interior+2=μ.interior+2
      omega
  simp only [rootBoundaryWeight, rootPairCoefficient, hs]

/-- Exact original signed root coefficient weighting of each actual
source/stem. Map-domain aggregation retains every coefficient collision. -/
theorem rootBoundaryWeightedSource_evaluate (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d depth) depth) =
      ∑τ ∈ H.support, H τ • (rootPairCoefficient (sourceShape depth τ) d •
        (sourceShape depth τ).toShape.matrix v) := by
  unfold sourceMap evaluateFramed
  rw [Finsupp.linearCombination_mapDomain]
  simp only [rootBoundaryWeightedSource, weightedSourceCombination, map_sum,
    Finsupp.linearCombination_single, smul_smul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [rootBoundaryWeight, mul_comm]
  rfl

/-- The actual root coefficient is bounded by one at the original finite
source capacity; its reweighted source needs no horizontal-span claim. -/
theorem rootBoundaryWeightedSource_frob_gate_failure_le {Dv T : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A gamma : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hgamma : 0 ≤ gamma) (hgamma1 : gamma ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2=gamma/2)
    (hsmall : (2*(OriginalEstimatesProof.CorePhysical.fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T)
    (hroom : ∀τ ∈ H.support, (sourceShape depth τ).interior+3 ≤ d) :
    gaussianSample d m {v | (4*(A*4^Dv))^2*(d : ℝ)^(35/32 : ℝ) <
      frobInner (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d depth) depth))
        (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d depth) depth))} ≤
      ENNReal.ofReal (1/(d : ℝ)^5) := by
  let G := rootBoundaryWeightedSource H d depth
  have hsub : G.support ⊆ H.support := weightedSourceCombination_support _ H
  have hgrammar : ∀τ ∈ G.support, ProperHorizontalShape τ :=
    fun τ hτ => horizontalSpace_support hH τ (hsub hτ)
  have hsymm (v : Fin m → Fin d → ℝ) : (evaluateFramed v G).IsSymm := by
    rw [show G=weightedSourceCombination (rootBoundaryWeight d depth) H from rfl,
      evaluate_weightedSourceCombination]
    exact weightedHorizontalEvaluation_isSymm v _ (rootBoundaryWeight_transposeIso depth) H hH
  have hw : ∀τ ∈ H.support, |rootBoundaryWeight d depth τ| ≤ 1 := by
    intro τ hτ
    rw [rootBoundaryWeight, abs_of_nonneg (rootPairCoefficient_nonneg _ d)]
    exact rootPairCoefficient_le_one _ (hroom τ hτ)
  have hsizeG : ∀τ ∈ G.support, τ.toShape.vertexCount ≤ Dv :=
    fun τ hτ => hsize τ (hsub hτ)
  have hL : finiteCoefficientL1 G ≤ A :=
    (weightedSourceCombination_l1_le (rootBoundaryWeight d depth) H hw).trans (by simpa using hL1)
  exact sourceMap_frob_gate_failure_of_support_le hd G hgrammar hsymm hsizeG hA hL
    hgamma hgamma1 hcal hsmall depth hdepth

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end

/-! ## `boundary_unrestricted_algebra` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied VerticalRepeatedRowSplit MPForcedRecurrence H2Covariance HorizontalSourceMoments
variable {d m : ℕ}

noncomputable def unrestrictedBoundaryPairLinear (v : Fin m → Fin d → ℝ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => unrestrictedBoundaryPair τ v)

def boundarySourceDepth : ℕ → Option ℕ
  | 0 => none
  | n+1 => some n

private theorem shape_wrap_depth (n : ℕ) (τ : FramedShape) :
    (sourceShape (boundarySourceDepth n) τ).wrap=sourceShape (some n) τ := by
  cases n <;> rfl

theorem unrestrictedBoundaryPairLinear_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    unrestrictedBoundaryPairLinear v H =
      boundaryPairKernel v ⊙ (evaluateFramed v H+(evaluateFramed v H)ᵀ) := by
  change (∑τ ∈ H.support, H τ • unrestrictedBoundaryPair τ v)=_
  rw [←source_sum_eq_evaluateFramed H v]
  ext i j
  simp only [unrestrictedBoundaryPair, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.hadamard_apply, Matrix.add_apply, Matrix.transpose_apply,
    mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem unrestrictedBoundaryPairLinear_sourceMap (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    unrestrictedBoundaryPairLinear v (sourceMap H depth)=
      ∑τ ∈ H.support, H τ • unrestrictedBoundaryPair (sourceShape depth τ) v := by
  unfold unrestrictedBoundaryPairLinear sourceMap
  rw [Finsupp.linearCombination_mapDomain]
  rfl

theorem unrestrictedBoundaryPairLinear_rootWeighted (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    unrestrictedBoundaryPairLinear v (sourceMap (rootBoundaryWeightedSource H d depth) depth)=
      ∑τ ∈ H.support, H τ • (rootPairCoefficient (sourceShape depth τ) d •
        unrestrictedBoundaryPair (sourceShape depth τ) v) := by
  unfold unrestrictedBoundaryPairLinear sourceMap
  rw [Finsupp.linearCombination_mapDomain]
  simp only [rootBoundaryWeightedSource, weightedSourceCombination, map_sum,
    Finsupp.linearCombination_single, smul_smul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [rootBoundaryWeight, mul_comm]
  rfl

@[simp] theorem unrestrictedBoundaryPairInitial_eq (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    unrestrictedBoundaryPairInitial H v = -unrestrictedBoundaryPairLinear v H := rfl

/-- The complete exact later unrestricted boundary forcing consists of
one actual root-coefficient-weighted source and the actual next wrap. -/
theorem unrestrictedBoundaryPairForcing_eq (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    unrestrictedBoundaryPairForcing H v n =
      -(unrestrictedBoundaryPairLinear v
          (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth n)) (boundarySourceDepth n)) +
        unrestrictedBoundaryPairLinear v (sourceMap H (some n))) := by
  rw [unrestrictedBoundaryPairLinear_rootWeighted, unrestrictedBoundaryPairLinear_sourceMap]
  simp only [←Finset.sum_add_distrib, ←smul_add]
  cases n <;> rfl

theorem boundaryPairKernel_offdiag_le (v : Fin m → Fin d → ℝ) {delta : ℝ}
    (hcov : ∀i j : Fin d, i≠j → |centeredH2Gram v i j| ≤ delta)
    (hlinear : ∀i : Fin d, |(d : ℝ)⁻¹*columnH2Fluctuation v i| ≤ delta)
    (i j : Fin d) (hij : i≠j) : |boundaryPairKernel v i j| ≤ 3*delta := by
  have hk := congrArg (fun M : Mat d => M i j) (boundaryPairKernel_eq_h2Gram_add_linear v)
  have hc := congrArg (fun M : Mat d => M i j) (centeredH2Gram_eq v)
  simp only [Matrix.add_apply, Matrix.of_apply] at hk
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right hij,
    smul_eq_mul, mul_zero, sub_zero] at hc
  have he : boundaryPairKernel v i j=centeredH2Gram v i j+
      (d : ℝ)⁻¹*columnH2Fluctuation v i+(d : ℝ)⁻¹*columnH2Fluctuation v j := by rw [hk, hc]; ring
  rw [he]
  apply (abs_add_le _ _).trans
  have hh := add_le_add ((abs_add_le _ _).trans (add_le_add (hcov i j hij) (hlinear i))) (hlinear j)
  convert hh using 1; ring

private theorem hadamard_frob_entry_le (A S : Mat d) {delta : ℝ} (hd : 0≤ delta)
    (hS : ∀i, S i i=0) (hA : ∀i j, i≠j → |A i j| ≤ delta) :
    frobInner (A ⊙ S) (A ⊙ S) ≤ delta^2*frobInner S S := by
  have hp (i j : Fin d) : (A i j)^2*(S i j)^2 ≤ delta^2*(S i j)^2 := by
    by_cases hij : i=j
    · subst j
      simp only [hS, zero_pow (by decide : (2 : ℕ)≠0), mul_zero, le_refl]
    · have hh : (A i j)^2≤ delta^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hd).mpr (hA i j hij)
      exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  calc
    _ = ∑i : Fin d, ∑j : Fin d, (A i j)^2*(S i j)^2 := by
      simp only [frobInner_eq_sum, Matrix.hadamard_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑i : Fin d, ∑j : Fin d, delta^2*(S i j)^2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hp i j))
    _ = _ := by simp only [frobInner_eq_sum, Finset.mul_sum, pow_two]

private theorem frob_symmetrized_le (S : Mat d) :
    frobInner (S+Sᵀ) (S+Sᵀ) ≤ 4*frobInner S S := by
  have ht : frobInner Sᵀ Sᵀ=frobInner S S := by
    simp only [frobInner_eq_sum, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hh := frob_scaled_sub_young (1 : ℝ) S (-Sᵀ)
  rw [sub_neg_eq_add, frob_neg_self, ht] at hh
  norm_num at hh
  linarith

/-- The whole unrestricted boundary-pair matrix, including its linear H₂
branches, is Frobenius-small on the actual entry and source gates. -/
theorem unrestrictedBoundaryPairLinear_frob_le (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {delta : ℝ} (hd : 0≤ delta)
    (hcov : ∀i j : Fin d, i≠j → |centeredH2Gram v i j| ≤ delta)
    (hlinear : ∀i : Fin d, |(d : ℝ)⁻¹*columnH2Fluctuation v i| ≤ delta) :
    frobInner (unrestrictedBoundaryPairLinear v H) (unrestrictedBoundaryPairLinear v H) ≤
      36*delta^2*frobInner (evaluateFramed v H) (evaluateFramed v H) := by
  have hdiag (i : Fin d) : evaluateFramed v H i i=0 := by
    simp only [evaluateFramed, Finsupp.linearCombination_apply, Finsupp.sum,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, FramedShape.matrix_diag_eq_zero,
      mul_zero, Finset.sum_const_zero]
  rw [unrestrictedBoundaryPairLinear_eq]
  apply (hadamard_frob_entry_le _ _ (by positivity : 0≤3*delta)
    (fun i => by simp only [Matrix.add_apply, Matrix.transpose_apply, hdiag, add_zero])
    (boundaryPairKernel_offdiag_le v hcov hlinear)).trans
  have hh := mul_le_mul_of_nonneg_left (frob_symmetrized_le (evaluateFramed v H))
    (sq_nonneg (3*delta))
  convert hh using 1; ring

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end

/-! ## `boundary_unrestricted_response` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied VerticalRepeatedRowSplit MPForcedRecurrence H2Covariance
  FreshBoundaryEntryProbability FreshBoundaryLinearProbability CompressedLiftGram
variable {d m : ℕ}

private theorem unrestricted_linear_diag (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : unrestrictedBoundaryPairLinear v H i i=0 := by
  rw [unrestrictedBoundaryPairLinear_eq]
  simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.transpose_apply]
  have hh : evaluateFramed v H i i=0 := by
    simp only [evaluateFramed, Finsupp.linearCombination_apply, Finsupp.sum,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, FramedShape.matrix_diag_eq_zero,
      mul_zero, Finset.sum_const_zero]
  rw [hh, add_zero, mul_zero]

private theorem unrestricted_linear_frob_actual (hd : 0< d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {F : ℝ}
    (hc : offdiagEntryGood v) (hl : normalizedColumnGood v)
    (hs : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤
      F^2*(d : ℝ)^(35/32 : ℝ)) :
    frobInner (unrestrictedBoundaryPairLinear v H) (unrestrictedBoundaryPairLinear v H) ≤
      36*F^2*(d : ℝ)^(-25/32 : ℝ) := by
  have hdR : 0<(d : ℝ) := by exact_mod_cast hd
  have hb := unrestrictedBoundaryPairLinear_frob_le H v
    (entryRadius_pos hd).le hc hl
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0≤36*(entryRadius d)^2)).trans_eq
  unfold entryRadius
  rw [←Real.rpow_mul_natCast hdR.le]
  calc
    _ = 36*F^2*((d : ℝ)^((-15/16 : ℝ)*2)*(d : ℝ)^(35/32 : ℝ)) := by ring!
    _ = _ := by rw [←Real.rpow_add hdR]; norm_num

private theorem frob_add_two_le (A B : Mat d) {C : ℝ}
    (hA : frobInner A A≤ C) (hB : frobInner B B≤ C) :
    frobInner (A+B) (A+B)≤4*C := by
  have hh := frob_scaled_sub_young (1 : ℝ) A (-B)
  rw [sub_neg_eq_add, frob_neg_self] at hh
  norm_num at hh
  linarith

/-- The actual complete unrestricted boundary primitive on its numerical
entry/source gates, including all initial/later terms and endpoint modes. -/
theorem unrestrictedBoundaryPairRawResponse_frob_on_gates (hd : 0< d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {gamma F : ℝ}
    (hgamma : 1/4≤ gamma) (hgamma1 : gamma≤3/4)
    (hG : QFBound (offdiagGram v-(1+gamma) • (1 : Mat m))
      (2*Real.sqrt gamma*(1001/1000 : ℝ)))
    (hc : offdiagEntryGood v) (hl : normalizedColumnGood v) (T : ℕ)
    (hi : frobInner (evaluateFramed v H) (evaluateFramed v H)≤ F^2*(d : ℝ)^(35/32 : ℝ))
    (hs : ∀n≤ T, frobInner (evaluateFramed v (sourceMap H (some n)))
      (evaluateFramed v (sourceMap H (some n)))≤ F^2*(d : ℝ)^(35/32 : ℝ))
    (hw : ∀n≤ T, frobInner
      (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth n)) (boundarySourceDepth n)))
      (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth n)) (boundarySourceDepth n)))≤
      F^2*(d : ℝ)^(35/32 : ℝ)) :
    frobInner (unrestrictedBoundaryPairRawResponse H v gamma T)
      (unrestrictedBoundaryPairRawResponse H v gamma T) ≤
      144*primitiveFrobConstant^2*(T+1 : ℝ)^4*F^2*(d : ℝ)^(-25/32 : ℝ) := by
  let B : ℝ := 144*F^2*(d : ℝ)^(-25/32 : ℝ)
  have hB : 0≤ B := by dsimp [B]; positivity
  have hib : frobInner (unrestrictedBoundaryPairInitial H v) (unrestrictedBoundaryPairInitial H v)≤ B := by
    rw [unrestrictedBoundaryPairInitial_eq, frob_neg_self]
    apply (unrestricted_linear_frob_actual hd H v hc hl hi).trans
    dsimp [B]
    nlinarith [mul_nonneg (sq_nonneg F) (Real.rpow_nonneg (Nat.cast_nonneg d) (-25/32 : ℝ))]
  have heb (n : ℕ) (hn : n≤ T) :
      frobInner (unrestrictedBoundaryPairForcing H v n) (unrestrictedBoundaryPairForcing H v n)≤ B := by
    rw [unrestrictedBoundaryPairForcing_eq, frob_neg_self]
    have ha := unrestricted_linear_frob_actual hd _ v hc hl (hw n hn)
    have hb := unrestricted_linear_frob_actual hd _ v hc hl (hs n hn)
    apply (frob_add_two_le _ _ ha hb).trans_eq
    dsimp [B]
    ring!
  have hio : offdiagProjection d (unrestrictedBoundaryPairInitial H v)=unrestrictedBoundaryPairInitial H v := by
    apply offdiagProjection_eq_self_of_diag_zero
    intro i
    simp only [unrestrictedBoundaryPairInitial_eq, Matrix.neg_apply, unrestricted_linear_diag, neg_zero]
  have heo (n : ℕ) : offdiagProjection d (unrestrictedBoundaryPairForcing H v n)=unrestrictedBoundaryPairForcing H v n := by
    apply offdiagProjection_eq_self_of_diag_zero
    intro i
    simp only [unrestrictedBoundaryPairForcing_eq, Matrix.neg_apply, Matrix.add_apply,
      unrestricted_linear_diag, add_zero, neg_zero]
  have hp (j : ℕ) (hj : j≤ T) :
      frobInner (forcingPrimitive (unrestrictedBoundaryPairInitial H v) (unrestrictedBoundaryPairForcing H v) j)
        (forcingPrimitive (unrestrictedBoundaryPairInitial H v) (unrestrictedBoundaryPairForcing H v) j) ≤
        (T+1 : ℝ)^2*B := by
    apply (forcingPrimitive_frob_le _ _ j hB hib (fun r hr => heb r (by omega))).trans
    apply mul_le_mul_of_nonneg_right _ hB
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.succ_le_succ hj
  have hh := rawPrimitiveConvolution_frob_le v hgamma hgamma1 hG
    (forcingPrimitive (unrestrictedBoundaryPairInitial H v) (unrestrictedBoundaryPairForcing H v)) T
    (fun j _ => forcingPrimitive_offdiag _ _ j hio (fun r _ => heo r)) hp
  change frobInner (unrestrictedBoundaryPairRawResponse H v gamma T)
    (unrestrictedBoundaryPairRawResponse H v gamma T)≤_ at hh
  apply hh.trans_eq
  dsimp [B]
  ring!

/-- The extra1/64 exponent precisely funds the true primitive's
polynomial cutoff factors at the original coarse radius. -/
theorem unrestrictedBoundaryPairRawResponse_coarse_on_gates (hd : 0< d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {gamma A : ℝ} (_hA : 0≤ A)
    (hgamma : 1/4≤ gamma) (hgamma1 : gamma≤3/4)
    (hG : QFBound (offdiagGram v-(1+gamma) • (1 : Mat m))
      (2*Real.sqrt gamma*(1001/1000 : ℝ)))
    (hc : offdiagEntryGood v) (hl : normalizedColumnGood v) (T : ℕ)
    (hi : frobInner (evaluateFramed v H) (evaluateFramed v H)≤(4*A)^2*(d : ℝ)^(35/32 : ℝ))
    (hs : ∀n≤ T, frobInner (evaluateFramed v (sourceMap H (some n)))
      (evaluateFramed v (sourceMap H (some n)))≤(4*A)^2*(d : ℝ)^(35/32 : ℝ))
    (hw : ∀n≤ T, frobInner
      (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth n)) (boundarySourceDepth n)))
      (evaluateFramed v (sourceMap (rootBoundaryWeightedSource H d (boundarySourceDepth n)) (boundarySourceDepth n)))≤
      (4*A)^2*(d : ℝ)^(35/32 : ℝ))
    (hnumeric : 2304*primitiveFrobConstant^2*(T+1 : ℝ)^4≤(d : ℝ)^(1/32 : ℝ)) :
    frobInner (unrestrictedBoundaryPairRawResponse H v gamma T)
      (unrestrictedBoundaryPairRawResponse H v gamma T) ≤ (A*(d : ℝ)^(-3/8 : ℝ))^2 := by
  have hdR : 0<(d : ℝ) := by exact_mod_cast hd
  have hh := unrestrictedBoundaryPairRawResponse_frob_on_gates hd H v hgamma hgamma1 hG hc hl T
    (by simpa using hi) hs hw
  apply hh.trans
  have hn := mul_le_mul_of_nonneg_right hnumeric
    (show 0≤ A^2*(d : ℝ)^(-25/32 : ℝ) by positivity)
  calc
    _ = (2304*primitiveFrobConstant^2*(T+1 : ℝ)^4)*(A^2*(d : ℝ)^(-25/32 : ℝ)) := by ring!
    _ ≤ (d : ℝ)^(1/32 : ℝ)*(A^2*(d : ℝ)^(-25/32 : ℝ)) := hn
    _ = (A*(d : ℝ)^(-3/8 : ℝ))^2 := by
      rw [mul_pow, ←Real.rpow_mul_natCast hdR.le]
      calc
        _ = A^2*((d : ℝ)^(1/32 : ℝ)*(d : ℝ)^(-25/32 : ℝ)) := by ring!
        _ = _ := by rw [←Real.rpow_add hdR]; norm_num

theorem boundaryPairKernel_isSymm (v : Fin m → Fin d → ℝ) : (boundaryPairKernel v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, boundaryPairKernel]
  apply Finset.sum_congr rfl
  intro r _
  simp only [PairLinearization.pairRemainder, mul_comm, add_comm]

theorem unrestrictedBoundaryPairLinear_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : (unrestrictedBoundaryPairLinear v H).IsSymm := by
  rw [unrestrictedBoundaryPairLinear_eq]
  have hs : (evaluateFramed v H+(evaluateFramed v H)ᵀ).IsSymm := by
    change (evaluateFramed v H+(evaluateFramed v H)ᵀ)ᵀ=_
    rw [Matrix.transpose_add, Matrix.transpose_transpose]
    exact add_comm _ _
  exact ((isHermitian_iff_isSymm.mpr (boundaryPairKernel_isSymm v)).hadamard
    (isHermitian_iff_isSymm.mpr hs)).isSymm

theorem unrestrictedBoundaryPairRawResponse_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (gamma : ℝ) (T : ℕ) :
    (unrestrictedBoundaryPairRawResponse H v gamma T).IsSymm := by
  apply rawPrimitiveConvolution_isSymm
  intro j _
  apply forcingPrimitive_isSymm
  · rw [unrestrictedBoundaryPairInitial_eq]
    exact (unrestrictedBoundaryPairLinear_isSymm H v).neg
  · intro r _
    rw [unrestrictedBoundaryPairForcing_eq]
    exact ((unrestrictedBoundaryPairLinear_isSymm _ v).add
      (unrestrictedBoundaryPairLinear_isSymm _ v)).neg

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end
