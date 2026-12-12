import graph.vertical.finite.forcing
import Mathlib.Analysis.MeanInequalities

/-!
# Forcing eventual

This module collects the following parts, each in its own section:

- `forcing_probability`
- `forcing_eventual`
-/

/-! ## `forcing_probability` -/

section

open Matrix MeasureTheory Filter Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical MiddleMomentTools
  CompressedLiftGram MPInverse WrapTelescope MPForcedRecurrence

theorem finiteCoefficientForcing_isPolyFn {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (γ : ℝ) (r : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => finiteCoefficientForcing H v γ r i j) := by
  cases r with
  | zero =>
    have hY : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
        weightedHorizontalEvaluation v (fun τ => previousCoefficient τ d γ) H i j) := by
      simpa only [evaluate_weightedSourceCombination] using
        evaluateFramed_isPolyFn (m := m)
          (weightedSourceCombination (fun τ => previousCoefficient τ d γ) H) i j
    exact (evaluate_isPolyFn (weightedStem H 0 (fun τ => currentCoefficient τ d γ)) i j).add hY
  | succ r =>
    simpa only [laterFiniteCombination_evaluate H hH, finiteCoefficientForcing] using
      evaluate_isPolyFn (m := m) (laterFiniteCombination H r d γ) i j

theorem finiteCoefficientComponent_isPolyFn {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (γ : ℝ) (N : ℕ) (a : Fin (N + 1)) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => finiteCoefficientComponent H v γ N a i j) := by
  unfold finiteCoefficientComponent
  by_cases ha : a.val = 0
  · simp only [ha, ite_true]
    exact usedRowCorrection_isPolyFn H i j
  · simp only [ha, ite_false]
    exact finiteCoefficientForcing_isPolyFn H hH γ (a.val - 1) i j

theorem frob_pow_integrable {d m : ℕ} (X : (Fin m → Fin d → ℝ) → Mat d)
    (hX : ∀ i j, IsPolyFn (fun v => X v i j)) (q : ℕ) :
    Integrable (fun v => frobInner (X v) (X v) ^ q) (gaussianSample d m) := by
  have hf : IsPolyFn (fun v => frobInner (X v) (X v)) := by
    simp only [frobInner_eq_sum]
    exact IsPolyFn.sum Finset.univ (fun i _ =>
      IsPolyFn.sum Finset.univ (fun j _ => (hX i j).mul (hX i j)))
  exact (hf.pow q).integrable

theorem fixedWord_small_mono {d D R : ℕ} (hDR : D ≤ R)
    (hsmall : (2 * (fixedWordCoreBase (32 * R) : ℝ)) / d ≤ 1 / 2) :
    (2 * (fixedWordCoreBase (32 * D) : ℝ)) / d ≤ 1 / 2 := by
  have hm := fixedWordCoreBase_mono (Nat.mul_le_mul_left 32 hDR)
  have hc : (2 : ℝ) * (fixedWordCoreBase (32 * D) : ℝ) ≤
      2 * (fixedWordCoreBase (32 * R) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hm
  exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg d)).trans hsmall

theorem integral_usedRowCorrection_frob_sixteen_le
    {d m Dv T : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (usedRowCorrection v H)
      (usedRowCorrection v H) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (64 * (Dv + 3 * (T + 2) : ℝ) * A * 4 ^ Dv / d) ^ 32 := by
  have hsmall0 := fixedWord_small_mono (d := d) (by omega : Dv ≤ Dv + T + 2) hsmall
  have hsmallY : (fixedWordCoreBase (32 * Dv) : ℝ) / d ≤ 1 / 2 := by
    apply le_trans _ hsmall0
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    linarith [Nat.cast_nonneg (fixedWordCoreBase (32 * Dv)) (α := ℝ)]
  have hm := integral_usedRowCorrection_norm_even_le H hH hd (q := 16) (by decide)
    hsize hL1 hcal hγ (by linarith : γ ≤ 1) hsmallY
  have hpoint (v : Fin m → Fin d → ℝ) :
      frobInner (usedRowCorrection v H) (usedRowCorrection v H) ^ 16 ≤
        (d : ℝ) ^ 16 * ‖usedRowCorrection v H‖ ^ 32 := by
    have hh := pow_le_pow_left₀ (frobInner_self_nonneg (usedRowCorrection v H))
      (frobInner_self_le_dim_mul_opNorm_sq (usedRowCorrection v H)) 16
    simpa only [mul_pow, ← pow_mul] using hh
  have hi := integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => usedRowCorrection v H) (usedRowCorrection_isPolyFn H) 32
  have hmain : (∫ v : Fin m → Fin d → ℝ, frobInner (usedRowCorrection v H)
        (usedRowCorrection v H) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (2 * (Dv : ℝ) * A * 4 ^ Dv / (d : ℝ) ^ 2) ^ 32 := by
    apply le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun v => pow_nonneg (frobInner_self_nonneg _) 16))
      (hi.const_mul _) (Filter.Eventually.of_forall hpoint))
    rw [integral_const_mul]
    have hh := mul_le_mul_of_nonneg_left hm (pow_nonneg (Nat.cast_nonneg d) 16)
    convert hh using 1
    rw [pow_succ]
    ring
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hnum : 2 * (Dv : ℝ) / d ≤ 64 * (Dv + 3 * (T + 2) : ℝ) := by
    have hh := div_le_self (show (0 : ℝ) ≤ 2 * Dv by positivity) hdR
    have hDv : (0 : ℝ) ≤ Dv := Nat.cast_nonneg _
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    nlinarith only [hh, hDv, hT]
  have hrad : 2 * (Dv : ℝ) * A * 4 ^ Dv / (d : ℝ) ^ 2 ≤
      64 * (Dv + 3 * (T + 2) : ℝ) * A * 4 ^ Dv / d := by
    have hh := mul_le_mul_of_nonneg_right hnum
      (show (0 : ℝ) ≤ A * 4 ^ Dv / d by positivity)
    convert hh using 1 <;> ring
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hrad 32) (pow_nonneg (Nat.cast_nonneg d) 17))

theorem integral_finiteCoefficientForcing_frob_sixteen_le
    {d m Dv T : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 3 * (T + 2) + 1 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (n : ℕ) (hn : n ≤ T) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (finiteCoefficientForcing H v γ n)
      (finiteCoefficientForcing H v γ n) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (64 * (Dv + 3 * (T + 2) : ℝ) * A * 4 ^ Dv / d) ^ 32 := by
  cases n with
  | zero =>
    have hm := integral_initialFiniteCoefficientSector_frob_sixteen_le hd H hH hsize hA hL1
      hγ hγ1 (by omega) hcal
      (fixedWord_small_mono (by omega : Dv + 2 ≤ Dv + T + 2) hsmall)
    have hrad : 64 * (Dv + 6 : ℝ) * A * 4 ^ Dv / d ≤
        64 * (Dv + 3 * (T + 2) : ℝ) * A * 4 ^ Dv / d := by
      gcongr
      nlinarith only [Nat.cast_nonneg T (α := ℝ)]
    exact hm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hrad 32) (pow_nonneg (Nat.cast_nonneg d) 17))
  | succ r =>
    have hm := integral_laterFiniteCoefficientSector_frob_pow_le hd (q := 16) (by decide)
      H hH r hsize hA hL1 hγ hγ1 (by omega) hcal
      (fixedWord_small_mono (by omega : Dv + r + 2 ≤ Dv + T + 2) hsmall)
    have hfour : (1 : ℝ) ≤ 4 ^ Dv := one_le_pow₀ (by norm_num)
    have hrad : 64 * (Dv + 3 * (r + 2) : ℝ) * A / d ≤
        64 * (Dv + 3 * (T + 2) : ℝ) * A * 4 ^ Dv / d := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      apply (mul_le_mul_of_nonneg_right (show 64 * (Dv + 3 * (r + 2) : ℝ) ≤
        64 * (Dv + 3 * (T + 2) : ℝ) by gcongr; omega) hA).trans
      exact le_mul_of_one_le_right (by positivity) hfour
    exact hm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hrad 32) (pow_nonneg (Nat.cast_nonneg d) 17))

theorem integral_finiteCoefficientComponent_frob_sixteen_le
    {d m Dv T : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 3 * (T + 2) + 1 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (j : Fin (T + 1)) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (finiteCoefficientComponent H v γ T j)
      (finiteCoefficientComponent H v γ T j) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (64 * (Dv + 3 * (T + 2) : ℝ) * A * 4 ^ Dv / d) ^ 32 := by
  unfold finiteCoefficientComponent
  by_cases hj : j.val = 0
  · simp only [hj, ite_true]
    exact integral_usedRowCorrection_frob_sixteen_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall
  · simp only [hj, ite_false]
    exact integral_finiteCoefficientForcing_frob_sixteen_le hd H hH hsize hA hL1 hγ hγ1
      hdim hcal hsmall (j.val - 1) (by omega)

noncomputable def finiteCoefficientMomentSum {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : ℝ :=
  ∑ j : Fin (T + 1), frobInner (finiteCoefficientComponent H v γ T j)
    (finiteCoefficientComponent H v γ T j) ^ 16

theorem finiteCoefficientMomentSum_nonneg {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    0 ≤ finiteCoefficientMomentSum H v γ T :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg (frobInner_self_nonneg _) 16)

theorem finiteCoefficientMomentSum_integrable {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (γ : ℝ) (T : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => finiteCoefficientMomentSum H v γ T)
      (gaussianSample d m) :=
  integrable_finsetSum _ (fun j _ => frob_pow_integrable _
    (finiteCoefficientComponent_isPolyFn H hH γ T j) 16)

theorem integral_finiteCoefficientMomentSum_le
    {d m Dv T : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 3 * (T + 2) + 1 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ, finiteCoefficientMomentSum H v γ T ∂gaussianSample d m) ≤
      (T + 1 : ℝ) * (d : ℝ) ^ 17 *
        (64 * (Dv + 3 * (T + 2) : ℝ) * A * 4 ^ Dv / d) ^ 32 := by
  rw [show (fun v : Fin m → Fin d → ℝ => finiteCoefficientMomentSum H v γ T) =
      fun v => ∑ j : Fin (T + 1), frobInner (finiteCoefficientComponent H v γ T j)
        (finiteCoefficientComponent H v γ T j) ^ 16 by rfl, integral_finsetSum]
  · have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T + 1))))
      (fun j _ => integral_finiteCoefficientComponent_frob_sixteen_le hd H hH hsize
        hA hL1 hγ hγ1 hdim hcal hsmall j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_assoc] using hh
  · intro j _
    exact frob_pow_integrable _ (finiteCoefficientComponent_isPolyFn H hH γ T j) 16

theorem finiteCoefficientRawResponse_frob_sixteen_le_on_gate
    {d m : ℕ} (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ))) (T : ℕ) :
    frobInner (finiteCoefficientRawResponse H v γ T) (finiteCoefficientRawResponse H v γ T) ^ 16 ≤
      primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 79 * finiteCoefficientMomentSum H v γ T := by
  have he := finiteCoefficientRawResponse_frob_le_component_sum H hH v hγ hγ1 hG T
  have hp := pow_le_pow_left₀ (frobInner_self_nonneg _) he 16
  have hj := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Fin (T + 1)))) (p := (16 : ℝ)) (by norm_num)
    (fun j _ => frobInner_self_nonneg (finiteCoefficientComponent H v γ T j))
  norm_num only [show (16 : ℝ) - 1 = 15 by norm_num, Real.rpow_ofNat,
    Finset.card_univ, Fintype.card_fin] at hj
  simp only [Nat.cast_add, Nat.cast_one] at hj
  have hh := mul_le_mul_of_nonneg_left hj
    (show (0 : ℝ) ≤ (primitiveFrobConstant ^ 2 * (T + 1 : ℝ) ^ 4) ^ 16 by positivity)
  apply hp.trans
  generalize (T + 1 : ℝ) = t at hh ⊢
  convert hh using 1 <;> simp only [mul_pow, ← pow_mul, finiteCoefficientMomentSum]
  ring

theorem finite_forcing_moment_quotient {d F C : ℝ} (hd : 0 < d) (hF : 0 < F) :
    d ^ 17 * (C * F / d) ^ 32 / (F * d ^ (-3 / 8 : ℝ)) ^ 32 = C ^ 32 * d ^ (-3 : ℝ) := by
  have hp : (d ^ (-3 / 8 : ℝ)) ^ 32 = d ^ (-12 : ℝ) := by
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  have h12 : d ^ (-12 : ℝ) = 1 / d ^ 12 := by
    rw [show (-12 : ℝ) = -(12 : ℝ) by norm_num, Real.rpow_neg hd.le, Real.rpow_ofNat]
    simp only [one_div]
  have h3 : d ^ (-3 : ℝ) = 1 / d ^ 3 := by
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hd.le, Real.rpow_ofNat]
    simp only [one_div]
  simp only [div_pow, mul_pow, hp, h12, h3]
  field_simp [hd.ne', hF.ne']

theorem eq_zero_of_finiteCoefficientL1_le_zero {α : Type*} (f : α →₀ ℝ)
    (hf : finiteCoefficientL1 f ≤ 0) : f = 0 := by
  ext a
  by_cases ha : a ∈ f.support
  · have hs := Finset.single_le_sum (s := f.support) (f := fun a => |f a|)
      (fun a _ => abs_nonneg (f a)) ha
    have hz : |f a| = 0 := le_antisymm (hs.trans hf) (abs_nonneg _)
    exact abs_eq_zero.mp hz
  · exact Finsupp.notMem_support_iff.mp ha

theorem finiteCoefficientRawResponse_zero {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    finiteCoefficientRawResponse 0 v γ T = 0 := by
  have hi : usedRowCorrection v (0 : FramedCombination) = 0 := by
    simp [usedRowCorrection, weightedHorizontalEvaluation]
  have he : finiteCoefficientForcing (0 : FramedCombination) v γ = fun _ => (0 : Mat d) := by
    funext r
    cases r <;> simp [finiteCoefficientForcing, initialFiniteCoefficientSector, weightedStem,
      horizontalStemExpansion, weightedSourceCombination, weightedHorizontalEvaluation,
      laterFiniteCoefficientSector]
  have hp (r : ℕ) : finiteCoefficientPrimitive 0 v γ r = 0 := by
    unfold finiteCoefficientPrimitive
    rw [hi, he]
    induction r with
    | zero => rfl
    | succ r ih => simp only [forcingPrimitive_succ, ih, sub_zero]
  simp only [finiteCoefficientRawResponse, rawPrimitiveConvolution, hp, map_zero,
    smul_zero, Finset.sum_const_zero]

/-- Complete actual finite-label forcing response on the genuine MP gate.
All hypotheses after the source budget are explicit numerical dimension
conditions; no collision moment or response estimate is supplied by the caller. -/
theorem finiteCoefficientRawResponse_coarse_failure_le
    {d m Dv T : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 3 * (T + 2) + 1 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (hnumeric : primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 *
      (64 * (Dv + 3 * (T + 2) : ℝ)) ^ 32 ≤ (d : ℝ) / 32) :
    gaussianSample d m {v | QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (finiteCoefficientRawResponse H v γ T)
        (A * 4 ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ))} ≤
      ENNReal.ofReal (1 / (32 * (d : ℝ) ^ 2)) := by
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    have he : {v : Fin m → Fin d → ℝ | QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ¬QFBound (finiteCoefficientRawResponse H v γ T)
          (A * 4 ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv.2
      simp only [hHz, finiteCoefficientRawResponse_zero, hAz, zero_mul]
      exact QFBound.zero le_rfl
    rw [he, measure_empty]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let F : ℝ := A * 4 ^ Dv
  let C : ℝ := 64 * (Dv + 3 * (T + 2) : ℝ)
  let R : ℝ := F * (d : ℝ) ^ (-3 / 8 : ℝ)
  let K : ℝ := primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 79
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := mul_pos hF (Real.rpow_pos_of_pos hdR _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hi := ((finiteCoefficientMomentSum_integrable (d := d) (m := m) H hH γ T).const_mul K).div_const (R ^ 32)
  have hMean := integral_finiteCoefficientMomentSum_le hd H hH hsize hA hL1
    (by linarith : 0 ≤ γ) hγ1 hdim hcal hsmall
  have hsub (v : Fin m → Fin d → ℝ) (hv :
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (finiteCoefficientRawResponse H v γ T) R) :
      1 ≤ K * finiteCoefficientMomentSum H v γ T / R ^ 32 := by
    have hbad : R ^ 2 < frobInner (finiteCoefficientRawResponse H v γ T)
        (finiteCoefficientRawResponse H v γ T) := by
      apply lt_of_not_ge
      intro hh
      exact hv.2 (QFBound_of_frobInner_self_le
        (finiteCoefficientRawResponse_isSymm H hH v γ T) hR.le hh)
    have hp := pow_le_pow_left₀ (sq_nonneg R) hbad.le 16
    have hresp := finiteCoefficientRawResponse_frob_sixteen_le_on_gate H hH v hγ hγ1 hv.1 T
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul, ← pow_mul] using hp.trans hresp
  have hmeasure : gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (finiteCoefficientRawResponse H v γ T) R} ≤
      ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ,
        K * finiteCoefficientMomentSum H v γ T / R ^ 32 ∂gaussianSample d m) :=
    hi.measure_le_integral
      (Filter.Eventually.of_forall (fun v => div_nonneg
        (mul_nonneg hK (finiteCoefficientMomentSum_nonneg H v γ T)) (pow_nonneg hR.le 32))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div, integral_const_mul]
  have hMean' : (∫ v : Fin m → Fin d → ℝ,
      finiteCoefficientMomentSum H v γ T ∂gaussianSample d m) ≤
      (T + 1 : ℝ) * (d : ℝ) ^ 17 * (C * F / d) ^ 32 := by
    simpa only [C, F, mul_assoc] using hMean
  have hupper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMean' hK)
    (pow_nonneg hR.le 32)
  apply hupper.trans
  calc
    _ = primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 *
        ((d : ℝ) ^ 17 * (C * F / d) ^ 32 / (F * (d : ℝ) ^ (-3 / 8 : ℝ)) ^ 32) := by
      dsimp only [K, R]
      rw [show (T + 1 : ℝ) ^ 80 = (T + 1 : ℝ) ^ 79 * (T + 1 : ℝ) from pow_succ _ _]
      simp only [div_eq_mul_inv, mul_assoc]
    _ = (primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 * C ^ 32) * (d : ℝ) ^ (-3 : ℝ) := by
      rw [finite_forcing_moment_quotient hdR hF]
      simp only [mul_assoc]
    _ ≤ ((d : ℝ) / 32) * (d : ℝ) ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right hnumeric (Real.rpow_nonneg hdR.le _)
    _ = 1 / (32 * (d : ℝ) ^ 2) := by
      rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
        Real.rpow_neg hdR.le, Real.rpow_ofNat]
      field_simp [hdR.ne']

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end

/-! ## `forcing_eventual` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical MiddleMomentTools
  CompressedLiftGram MPInverse WrapTelescope MPForcedRecurrence VerticalCoarseEnvelope

/-- The complete literal finite-coefficient sector of the actual raw
primitive is controlled at the original noise plus a geometric tail. -/
theorem eventually_finiteCoefficientRawResponse_failure_le (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      H ∈ horizontalSpace → (∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv) →
      0 ≤ A → finiteCoefficientL1 H ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      gaussianSample d m {v | QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ¬QFBound (finiteCoefficientRawResponse H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (32 * (d : ℝ) ^ 2)) := by
  filter_upwards [eventually_finiteCoefficient_metadata κ hκ] with d hd H N Dv q A γ
    hH hsize hA hL1 hq hbudget m hcal hγ hγ1
  obtain ⟨hdpos, hdimension, hsmall, hnumeric⟩ := hd N Dv hbudget
  have hradius : A * 4 ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  refine (measure_mono ?_).trans
    (finiteCoefficientRawResponse_coarse_failure_le hdpos H hH hsize hA hL1 hγ hγ1
      hdimension hcal hsmall hnumeric)
  intro v hv
  exact ⟨hv.1, fun hh => hv.2 (hh.mono hradius)⟩

/-- Removing the proved finite sector costs one thirty-second of the
dimension-squared failure budget. The other response is left as its actual
signed collision expression, with any retained lift and source gate. -/
theorem eventually_actualRawMPError_failure_le_collisionRemainder
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      H ∈ horizontalSpace → (∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv) →
      0 ≤ A → finiteCoefficientL1 H ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (S : Set (Fin m → Fin d → ℝ)) (P : (Fin m → Fin d → ℝ) → Mat d) (R : ℝ),
      gaussianSample d m {v | v ∈ S ∧
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ¬QFBound (horizontalRawMPError H v γ (mpLongInverseCap κ d N) + P v)
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N + R)} ≤
        ENNReal.ofReal (1 / (32 * (d : ℝ) ^ 2)) +
        gaussianSample d m {v | v ∈ S ∧
          QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
            (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
          ¬QFBound (rawPrimitiveConvolution v γ
            (forcingPrimitive (-horizontalPositiveInitialCollision H v)
              (collisionRemainderForcing H v)) (mpLongInverseCap κ d N) + P v) R} := by
  filter_upwards [eventually_finiteCoefficientRawResponse_failure_le κ hκ] with d hd
    H N Dv q A γ hH hsize hA hL1 hq hbudget m hcal hγ hγ1 S P R
  have hfinite := hd H N Dv q A γ hH hsize hA hL1 hq hbudget m hcal hγ hγ1
  let Ef : Set (Fin m → Fin d → ℝ) := {v |
    QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
    ¬QFBound (finiteCoefficientRawResponse H v γ (mpLongInverseCap κ d N))
      (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)}
  let Er : Set (Fin m → Fin d → ℝ) := {v | v ∈ S ∧
    QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
    ¬QFBound (rawPrimitiveConvolution v γ
      (forcingPrimitive (-horizontalPositiveInitialCollision H v)
        (collisionRemainderForcing H v)) (mpLongInverseCap κ d N) + P v) R}
  calc
    _ ≤ gaussianSample d m (Ef ∪ Er) := by
      apply measure_mono
      intro v hv
      by_cases hf : QFBound (finiteCoefficientRawResponse H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)
      · right
        refine ⟨hv.1, hv.2.1, fun hr => hv.2.2 ?_⟩
        simpa only [actual_horizontalRawMPError_eq_finite_add_remainder H hH, add_assoc]
          using hf.add hr
      · exact Or.inl ⟨hv.2.1, hf⟩
    _ ≤ gaussianSample d m Ef + gaussianSample d m Er := measure_union_le _ _
    _ ≤ _ := add_le_add hfinite le_rfl

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end
