import graph.vertical.actual.mp_recurrence
import graph.horizontal.stem_proper_expansion
import graph.horizontal.initial_collision_decomposition
import graph.middle.tail_moments
import graph.offdiag.graph_terminal_decay
import graph.vertical.initial.mp_defect

/-!
# Coefficient initial

This module collects the following parts, each in its own section:

- `exclusion_bounds`: Explicit finite-exclusion coefficients in the vertical recurrence
- `coefficient_later`
- `coefficient_initial`
-/

/-! ## `exclusion_bounds` -/

section

/-! # Explicit finite-exclusion coefficients in the vertical recurrence -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

/-- The falling factorial is the literal two-label exclusion coefficient. -/
theorem rootPairCoefficient_eq (τ : FramedShape) {d : ℕ}
    (hd : τ.interior + 3 ≤ d) :
    rootPairCoefficient τ d =
      ((d : ℝ) - (τ.interior + 2 : ℕ)) *
        ((d : ℝ) - (τ.interior + 3 : ℕ)) / (d : ℝ) ^ 2 := by
  have h0 : τ.interior + 2 ≤ d := by omega
  have hsub : ((d - (τ.interior + 2) : ℕ) : ℝ) =
      (d : ℝ) - (τ.interior + 2 : ℕ) := Nat.cast_sub h0
  have hsub' : ((d - (τ.interior + 3) : ℕ) : ℝ) =
      (d : ℝ) - (τ.interior + 3 : ℕ) := Nat.cast_sub hd
  unfold rootPairCoefficient
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    Nat.sub_zero, Nat.sub_sub, Nat.cast_mul, hsub, hsub']
  ring

theorem rootPairCoefficient_nonneg (τ : FramedShape) (d : ℕ) :
    0 ≤ rootPairCoefficient τ d := by
  exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Each of the two available coordinate counts is at most the dimension. -/
theorem rootPairCoefficient_le_one (τ : FramedShape) {d : ℕ}
    (hd : τ.interior + 3 ≤ d) : rootPairCoefficient τ d ≤ 1 := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn : (0 : ℝ) ≤ (τ.interior + 2 : ℕ) := Nat.cast_nonneg _
  have hn' : (0 : ℝ) ≤ (τ.interior + 3 : ℕ) := Nat.cast_nonneg _
  have hsmall : (τ.interior + 3 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [rootPairCoefficient_eq τ hd]
  apply (div_le_one (sq_pos_of_pos hd0)).2
  simpa only [pow_two] using
    mul_le_mul (sub_le_self (d : ℝ) hn) (sub_le_self (d : ℝ) hn')
      (sub_nonneg.mpr hsmall) hd0.le

/-- The loss is linear in the old circle count, divided by dimension. -/
theorem one_sub_rootPairCoefficient_le (τ : FramedShape) {d : ℕ}
    (hd : τ.interior + 3 ≤ d) :
    1 - rootPairCoefficient τ d ≤ (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [rootPairCoefficient_eq τ hd]
  have hsucc : ((τ.interior + 3 : ℕ) : ℝ) = (τ.interior + 2 : ℕ) + 1 := by
    push_cast
    ring
  rw [hsucc]
  apply (le_div_iff₀ hd0).2
  have hid :
      (1 - ((d : ℝ) - (τ.interior + 2 : ℕ)) *
        ((d : ℝ) - ((τ.interior + 2 : ℕ) + 1)) / (d : ℝ) ^ 2) * d =
      2 * (τ.interior + 2 : ℕ) + 1 -
        ((τ.interior + 2 : ℕ) * ((τ.interior + 2 : ℕ) + 1) : ℝ) / d := by
    field_simp [ne_of_gt hd0]
    ring
  rw [hid]
  have hn : (0 : ℝ) ≤ (τ.interior + 2 : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤
      ((τ.interior + 2 : ℕ) * ((τ.interior + 2 : ℕ) + 1) : ℝ) / d :=
    div_nonneg (mul_nonneg hn (by positivity)) hd0.le
  linarith

/-- Both finite corrections to the current MP coefficient have fixed sign. -/
theorem current_mp_coefficient_correction (τ : FramedShape) {d : ℕ} (γ : ℝ)
    (hd : τ.interior + 3 ≤ d) :
    0 ≤ 1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ) ∧
      1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ) ≤
        (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d +
          (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
  have hα := rootPairCoefficient_le_one τ hd
  have hα' := one_sub_rootPairCoefficient_le τ hd
  have hq : (0 : ℝ) ≤ (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 :=
    div_nonneg (by positivity) (sq_nonneg _)
  have hs : τ.wrap.squares = τ.squares + 1 := rfl
  simp only [boundaryPairCoefficient, hs]
  constructor <;> linarith

/-- The preceding MP coefficient loses at most the same circle exclusion
and the exact used-sample exclusion. -/
theorem previous_mp_coefficient_correction (τ : FramedShape) {d : ℕ} {γ : ℝ}
    (hd : τ.interior + 3 ≤ d) (hγ : 0 ≤ γ) :
    0 ≤ γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ ∧
      γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ ≤
        γ * ((2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d) +
          (2 * τ.squares : ℝ) / (d : ℝ) ^ 2 := by
  have hα := rootPairCoefficient_le_one τ hd
  have hα0 := rootPairCoefficient_nonneg τ d
  have hα' := one_sub_rootPairCoefficient_le τ hd
  have hq : (0 : ℝ) ≤ (2 * τ.squares : ℝ) / (d : ℝ) ^ 2 :=
    div_nonneg (by positivity) (sq_nonneg _)
  have hmain := mul_le_mul_of_nonneg_left hα' hγ
  have hsmall := mul_le_mul_of_nonneg_right hα hq
  have hγloss := mul_nonneg hγ (sub_nonneg.mpr hα)
  have hαq := mul_nonneg hα0 hq
  simp only [boundaryPairCoefficient]
  constructor <;> nlinarith

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit

end

/-! ## `coefficient_later` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical MiddleMomentTools

noncomputable def currentCoefficient (τ : FramedShape) (d : ℕ) (γ : ℝ) : ℝ :=
  1 + γ - (rootPairCoefficient τ d + boundaryPairCoefficient τ.wrap d γ)

noncomputable def previousCoefficient (τ : FramedShape) (d : ℕ) (γ : ℝ) : ℝ :=
  γ - rootPairCoefficient τ d * boundaryPairCoefficient τ d γ

theorem finiteCoefficients_abs_le {d W : ℕ} (hW : 1 ≤ W) (hd : W + 1 ≤ d)
    (τ : FramedShape) (hsize : τ.toShape.vertexCount ≤ W)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    |currentCoefficient τ d γ| ≤ 8 * (W : ℝ) / d ∧
      |previousCoefficient τ d γ| ≤ 8 * (W : ℝ) / d := by
  have hc : τ.interior + 2 ≤ W := by
    simp only [BipartiteShape.vertexCount, FramedShape.toShape_squares,
      FramedShape.toShape_circles] at hsize
    omega
  have hs : τ.squares ≤ W := by
    simp only [BipartiteShape.vertexCount, FramedShape.toShape_squares,
      FramedShape.toShape_circles] at hsize
    omega
  have hroot : τ.interior + 3 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hWR : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hcR : (τ.interior + 2 : ℕ) ≤ (W : ℝ) := by exact_mod_cast hc
  have hsR : (τ.squares : ℝ) ≤ W := by exact_mod_cast hs
  have hcur := current_mp_coefficient_correction τ γ hroot
  have hprev := previous_mp_coefficient_correction (γ := γ) τ hroot hγ
  have hmain : 0 ≤ (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d := by positivity
  have hmainPrev : γ * ((2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d) ≤
      (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 hmain
  have hfinite : (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d +
      (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 ≤ 8 * (W : ℝ) / d := by
    have hC : (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) ≤ 3 * W := by linarith
    have hS : (2 * (τ.squares + 1 : ℕ) : ℝ) ≤ 4 * W := by
      push_cast
      linarith
    have hCd := mul_le_mul_of_nonneg_right hC hdR.le
    have hWd := mul_le_mul_of_nonneg_left hd1 (show (0 : ℝ) ≤ 4 * W by positivity)
    apply (le_div_iff₀ hdR).mpr
    have he : ((2 * (τ.interior + 2 : ℕ) + 1 : ℝ) / d +
        (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2) * d =
        (2 * (τ.interior + 2 : ℕ) + 1 : ℝ) +
          (2 * (τ.squares + 1 : ℕ) : ℝ) / d := by field_simp
    rw [he]
    have hSd : (2 * (τ.squares + 1 : ℕ) : ℝ) / d ≤ 4 * W := by
      apply (div_le_iff₀ hdR).mpr
      exact hS.trans (by simpa only [mul_one] using hWd)
    linarith
  have hprevFinite : (2 * τ.squares : ℝ) / (d : ℝ) ^ 2 ≤
      (2 * (τ.squares + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    push_cast
    linarith
  constructor
  · rw [currentCoefficient, abs_of_nonneg hcur.1]
    exact hcur.2.trans hfinite
  · rw [previousCoefficient, abs_of_nonneg hprev.1]
    exact hprev.2.trans ((add_le_add hmainPrev hprevFinite).trans hfinite)

noncomputable def weightedStem (H : FramedCombination) (n : ℕ)
    (w : FramedShape → ℝ) : DerivationTree →₀ ℝ :=
  horizontalStemExpansion (weightedSourceCombination w H) n

theorem weightedStem_evaluate {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (n : ℕ)
    (w : FramedShape → ℝ) :
    evaluate v (weightedStem H n w) =
      ∑ τ ∈ H.support, H τ • (w τ • actualStemMatrix τ v n) := by
  simp only [weightedStem, horizontalStemExpansion, weightedSourceCombination,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, map_sum, evaluate_derivation_single]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [horizontalStemTree_encode n (horizontalSpace_support hH τ hτ)]
  change (w τ * H τ) • actualStemMatrix τ v n = _
  rw [smul_smul, mul_comm]

theorem weightedStem_l1_le (H : FramedCombination) (n : ℕ)
    (w : FramedShape → ℝ) {B : ℝ} (hw : ∀ τ ∈ H.support, |w τ| ≤ B) :
    finiteCoefficientL1 (weightedStem H n w) ≤ B * finiteCoefficientL1 H :=
  (horizontalStemExpansion_l1_le _ n).trans (weightedSourceCombination_l1_le w H hw)

theorem weightedStem_proper (H : FramedCombination) (n : ℕ) (w : FramedShape → ℝ) :
    ∀ t ∈ (weightedStem H n w).support, Cactus.Proper t :=
  horizontalStemExpansion_support_proper _ n

theorem weightedStem_vertexCount (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (Dv n : ℕ) (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    (w : FramedShape → ℝ) :
    ∀ t ∈ (weightedStem H n w).support,
      (Cactus.encode t).toShape.vertexCount ≤ Dv + 3 * (n + 1) := by
  apply horizontalStemExpansion_support_vertexCount_of_support
  · intro τ hτ
    exact horizontalSpace_support hH τ (weightedSourceCombination_support w H hτ)
  · intro τ hτ
    exact hsize τ (weightedSourceCombination_support w H hτ)

/-- The complete finite-exclusion part of the actual later MP error,
aggregated at the original signed source coefficients. -/
noncomputable def laterFiniteCoefficientSector {d m : ℕ} (H : FramedCombination)
    (r : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  ∑ τ ∈ H.support, H τ •
    (currentCoefficient (FramedShape.stem r τ.wrap) d γ • actualStemMatrix τ v (r + 1) +
      previousCoefficient (FramedShape.stem r τ.wrap) d γ • actualStemMatrix τ v r)

noncomputable def laterFiniteCombination (H : FramedCombination) (r d : ℕ) (γ : ℝ) :
    DerivationTree →₀ ℝ :=
  weightedStem H (r + 1) (fun τ => currentCoefficient (FramedShape.stem r τ.wrap) d γ) +
    weightedStem H r (fun τ => previousCoefficient (FramedShape.stem r τ.wrap) d γ)

theorem laterFiniteCombination_evaluate {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (r : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    evaluate v (laterFiniteCombination H r d γ) = laterFiniteCoefficientSector H r v γ := by
  rw [laterFiniteCombination, map_add, weightedStem_evaluate H hH,
    weightedStem_evaluate H hH]
  simp only [laterFiniteCoefficientSector, smul_add, Finset.sum_add_distrib]

theorem laterFiniteCoefficientSector_isSymm {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (r : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    (laterFiniteCoefficientSector H r v γ).IsSymm := by
  rw [← laterFiniteCombination_evaluate H hH r v γ]
  exact evaluate_isSymm _ v

theorem laterFiniteCoefficientSector_trace_integrable {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (r k : ℕ) (γ : ℝ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (laterFiniteCoefficientSector H r v γ ^ k).trace) (gaussianSample d m) := by
  simpa only [laterFiniteCombination_evaluate H hH] using
    evaluate_trace_pow_integrable (d := d) (m := m) (laterFiniteCombination H r d γ) k

theorem actual_laterMPError_eq_finite_sub_remainder {d m : ℕ} (H : FramedCombination)
    (r : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    (∑ τ ∈ H.support, H τ • verticalMPError (FramedShape.stem r τ.wrap) v γ) =
      laterFiniteCoefficientSector H r v γ -
        ∑ τ ∈ H.support, H τ • verticalContractionRemainder (FramedShape.stem r τ.wrap) v := by
  simp only [verticalMPError, laterFiniteCoefficientSector, currentCoefficient,
    previousCoefficient, actualStemMatrix, FramedShape.stem, smul_sub, smul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem integral_laterFiniteCoefficientSector_trace_even_le
    {d m q Dv : ℕ} (hd : 0 < d) (hq : 0 < q)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (r : ℕ)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (_hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 3 * (r + 2) + 1 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase ((2 * q) * (Dv + r + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ,
      (laterFiniteCoefficientSector H r v γ ^ (2 * q)).trace ∂gaussianSample d m) ≤
      (d : ℝ) * (64 * (Dv + 3 * (r + 2) : ℝ) * A / d) ^ (2 * q) := by
  let W := Dv + 3 * (r + 2)
  let B : ℝ := 8 * (W : ℝ) / d
  let wa := fun τ : FramedShape => currentCoefficient (FramedShape.stem r τ.wrap) d γ
  let wb := fun τ : FramedShape => previousCoefficient (FramedShape.stem r τ.wrap) d γ
  let fa := weightedStem H (r + 1) wa
  let fb := weightedStem H r wb
  let f := laterFiniteCombination H r d γ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hw (τ : FramedShape) (hτ : τ ∈ H.support) : |wa τ| ≤ B ∧ |wb τ| ≤ B := by
    apply finiteCoefficients_abs_le (by omega) hdim
    · rw [← horizontalStemTree_encode r (horizontalSpace_support hH τ hτ),
        horizontalStemTree_vertexCount r (horizontalSpace_support hH τ hτ)]
      have hh := hsize τ hτ
      omega
    · exact hγ
    · linarith
  have hfa := (weightedStem_l1_le H (r + 1) wa (fun τ hτ => (hw τ hτ).1)).trans
    (mul_le_mul_of_nonneg_left hL1 hB)
  have hfb := (weightedStem_l1_le H r wb (fun τ hτ => (hw τ hτ).2)).trans
    (mul_le_mul_of_nonneg_left hL1 hB)
  have hfL : finiteCoefficientL1 f ≤ 2 * B * A := by
    have hh := finiteCoefficientL1_add_le fa fb
    change finiteCoefficientL1 f ≤ _ at hh
    linarith only [hh, hfa, hfb]
  have hfProper : ∀ t ∈ f.support, Cactus.Proper t := by
    intro t ht
    change t ∈ (fa + fb).support at ht
    rcases Finset.mem_union.mp (Finsupp.support_add ht) with ha | hb
    · exact weightedStem_proper H (r + 1) wa t ha
    · exact weightedStem_proper H r wb t hb
  have hfCost : ∀ t ∈ f.support, t.cost ≤ Dv + r + 2 := by
    intro t ht
    change t ∈ (fa + fb).support at ht
    rcases Finset.mem_union.mp (Finsupp.support_add ht) with ha | hb
    · have hh := weightedStem_vertexCount H hH Dv (r + 1) hsize wa t ha
      rw [Cactus.encode_vertexCount] at hh
      omega
    · have hh := weightedStem_vertexCount H hH Dv r hsize wb t hb
      rw [Cactus.encode_vertexCount] at hh
      omega
  have hmass : (∑ t ∈ f.support, |f t| * (7 / 8 : ℝ) ^ t.cost) ≤ 2 * B * A := by
    apply le_trans _ hfL
    change _ ≤ ∑ t ∈ f.support, |f t|
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hm := geometric_proper_trace_moment (by omega : 0 < 2 * q) hd f hfProper hfCost
    hcal hγ hγ1 hsmall
  have hradius : 4 * (∑ t ∈ f.support, |f t| * (7 / 8 : ℝ) ^ t.cost) ≤
      64 * (Dv + 3 * (r + 2) : ℝ) * A / d := by
    have hh := mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 4)
    convert hh using 1
    dsimp [B, W]
    push_cast
    ring
  have hresult := (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hradius _) (Nat.cast_nonneg d)))
  simpa only [f, laterFiniteCombination_evaluate H hH] using hresult

/-- The same actual sector is small in Frobenius norm, which remains
useful when the later propagation is only bounded on matrix-space energy. -/
theorem integral_laterFiniteCoefficientSector_frob_pow_le
    {d m q Dv : ℕ} (hd : 0 < d) (hq : 0 < q)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (r : ℕ)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 3 * (r + 2) + 1 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase ((2 * q) * (Dv + r + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ,
      frobInner (laterFiniteCoefficientSector H r v γ)
        (laterFiniteCoefficientSector H r v γ) ^ q ∂gaussianSample d m) ≤
      (d : ℝ) ^ (q + 1) * (64 * (Dv + 3 * (r + 2) : ℝ) * A / d) ^ (2 * q) := by
  have hmom := integral_laterFiniteCoefficientSector_trace_even_le hd hq H hH r hsize
    hA hL1 hγ hγ1 hdim hcal hsmall
  have hpoint (v : Fin m → Fin d → ℝ) :
      frobInner (laterFiniteCoefficientSector H r v γ)
        (laterFiniteCoefficientSector H r v γ) ^ q ≤
      (d : ℝ) ^ q * (laterFiniteCoefficientSector H r v γ ^ (2 * q)).trace := by
    let M := laterFiniteCoefficientSector H r v γ
    have hf := pow_le_pow_left₀ (frobInner_self_nonneg M)
      (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq M) q
    rw [mul_pow, ← pow_mul] at hf
    exact hf.trans (mul_le_mul_of_nonneg_left
      (norm_even_le_symmetric_trace (laterFiniteCoefficientSector_isSymm H hH r v γ) hq)
      (pow_nonneg (Nat.cast_nonneg d) q))
  calc
    _ ≤ ∫ v : Fin m → Fin d → ℝ, (d : ℝ) ^ q *
        (laterFiniteCoefficientSector H r v γ ^ (2 * q)).trace ∂gaussianSample d m :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v =>
        pow_nonneg (frobInner_self_nonneg _) q))
        ((laterFiniteCoefficientSector_trace_integrable H hH r _ γ).const_mul _)
        (Filter.Eventually.of_forall hpoint)
    _ = (d : ℝ) ^ q * (∫ v : Fin m → Fin d → ℝ,
        (laterFiniteCoefficientSector H r v γ ^ (2 * q)).trace ∂gaussianSample d m) :=
      integral_const_mul _ _
    _ ≤ (d : ℝ) ^ q * ((d : ℝ) *
        (64 * (Dv + 3 * (r + 2) : ℝ) * A / d) ^ (2 * q)) :=
      mul_le_mul_of_nonneg_left hmom (pow_nonneg (Nat.cast_nonneg d) q)
    _ = _ := by rw [pow_succ]; ring

/-- An actual fixed-32-copy estimate gives an inverse fifteenth-power
failure probability for the complete finite-label coefficient sector. -/
theorem laterFiniteCoefficientSector_failure_le
    {d m Dv : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (r : ℕ)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 3 * (r + 2) + 1 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + r + 2)) : ℝ)) / d ≤ 1 / 2) :
    gaussianSample d m {v | ¬QFBound (laterFiniteCoefficientSector H r v γ)
      (64 * (Dv + 3 * (r + 2) : ℝ) * A / Real.sqrt d)} ≤
      ENNReal.ofReal ((d : ℝ) ^ (-15 : ℝ)) := by
  by_cases hAz : A = 0
  · have hHz : H = 0 := by
      ext τ
      by_cases ht : τ ∈ H.support
      · have hs := Finset.single_le_sum (s := H.support) (f := fun τ => |H τ|)
          (fun τ _ => abs_nonneg (H τ)) ht
        have hsum : (∑ τ ∈ H.support, |H τ|) ≤ 0 := by
          simpa only [finiteCoefficientL1, Finsupp.sum, hAz] using hL1
        have hz : |H τ| = 0 := le_antisymm (hs.trans hsum) (abs_nonneg _)
        exact abs_eq_zero.mp hz
      · exact Finsupp.notMem_support_iff.mp ht
    have he : {v : Fin m → Fin d → ℝ | ¬QFBound (laterFiniteCoefficientSector H r v γ)
        (64 * (Dv + 3 * (r + 2) : ℝ) * A / Real.sqrt d)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv
      simp only [hHz, laterFiniteCoefficientSector, Finsupp.support_zero, Finset.sum_empty,
        hAz, mul_zero, zero_div]
      exact QFBound.zero le_rfl
    rw [he, measure_empty]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let B : ℝ := 64 * (Dv + 3 * (r + 2) : ℝ) * A / d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : 0 < B := by dsimp [B]; positivity
  have hmom := integral_laterFiniteCoefficientSector_trace_even_le hd (q := 16)
    (by decide) H hH r hsize hA hL1 hγ hγ1 hdim hcal hsmall
  have hsym (v : Fin m → Fin d → ℝ) : (laterFiniteCoefficientSector H r v γ).IsSymm := by
    rw [← laterFiniteCombination_evaluate H hH r v γ]
    exact evaluate_isSymm _ v
  have hint : Integrable (fun v : Fin m → Fin d → ℝ =>
      (laterFiniteCoefficientSector H r v γ ^ 32).trace) (gaussianSample d m) := by
    simpa only [laterFiniteCombination_evaluate H hH] using
      evaluate_trace_pow_integrable (d := d) (m := m) (laterFiniteCombination H r d γ) 32
  have hp := EllipsoidFitting.trace_to_norm (gaussianSample d m)
    (fun v => laterFiniteCoefficientSector H r v γ) hsym (q := 16) (by decide) hB
    ((1 / 2 : ℝ) * Real.log d) hint hmom
  have hsqrt : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hdR.le
  have hsqpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  have hexp : Real.exp ((1 / 2 : ℝ) * Real.log d) = Real.sqrt (d : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdR]
    congr 1
    ring
  have hradius : Real.exp ((1 / 2 : ℝ) * Real.log d) * B =
      64 * (Dv + 3 * (r + 2) : ℝ) * A / Real.sqrt d := by
    rw [hexp]
    apply (eq_div_iff hsqpos.ne').mpr
    dsimp [B]
    calc
      _ = (64 * (Dv + 3 * (r + 2) : ℝ) * A) * (Real.sqrt (d : ℝ) ^ 2 / d) := by ring
      _ = _ := by rw [hsqrt, div_self hdR.ne', mul_one]
  have hfailure : (d : ℝ) * Real.exp (-(2 * (16 : ℝ) * ((1 / 2 : ℝ) * Real.log d))) =
      (d : ℝ) ^ (-15 : ℝ) := by
    rw [show -(2 * (16 : ℝ) * ((1 / 2 : ℝ) * Real.log d)) =
      Real.log d * (-16) by ring, ← Real.rpow_def_of_pos hdR]
    calc
      _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-16 : ℝ) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ ((1 : ℝ) + (-16)) := (Real.rpow_add hdR _ _).symm
      _ = _ := by norm_num
  simpa only [hradius, Nat.cast_ofNat, hfailure] using hp

theorem laterFiniteCoefficientSector_coarse_failure_le
    {d m Dv : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (r : ℕ)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 3 * (r + 2) + 1 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + r + 2)) : ℝ)) / d ≤ 1 / 2)
    (hsizeSmall : 64 * (Dv + 3 * (r + 2) : ℝ) ≤ (d : ℝ) ^ (1 / 8 : ℝ)) :
    gaussianSample d m {v | ¬QFBound (laterFiniteCoefficientSector H r v γ)
      (A * (d : ℝ) ^ (-3 / 8 : ℝ))} ≤ ENNReal.ofReal ((d : ℝ) ^ (-15 : ℝ)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrad : 64 * (Dv + 3 * (r + 2) : ℝ) * A / Real.sqrt d ≤
      A * (d : ℝ) ^ (-3 / 8 : ℝ) := by
    calc
      _ ≤ ((d : ℝ) ^ (1 / 8 : ℝ)) * A / Real.sqrt d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsizeSmall hA) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hdR.le]
        rw [mul_right_comm, ← Real.rpow_add hdR]
        norm_num
        ring
  apply (measure_mono (show {v : Fin m → Fin d → ℝ | ¬QFBound
      (laterFiniteCoefficientSector H r v γ) (A * (d : ℝ) ^ (-3 / 8 : ℝ))} ⊆
      {v | ¬QFBound (laterFiniteCoefficientSector H r v γ)
        (64 * (Dv + 3 * (r + 2) : ℝ) * A / Real.sqrt d)} from ?_)).trans
    (laterFiniteCoefficientSector_failure_le hd H hH r hsize hA hL1 hγ hγ1 hdim hcal hsmall)
  intro v hv hh
  exact hv (hh.mono hrad)

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end

/-! ## `coefficient_initial` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongFiniteCoefficients
open Quantitative ProperRecursion HorizontalMPEvolution HorizontalStemExpansion
  HorizontalSpaceSupport HorizontalSourceMoments VerticalRepeatedRowSplit
  OriginalEstimatesProof OriginalEstimatesProof.CorePhysical MiddleMomentTools

theorem previousCoefficient_transposeIso (ν μ : FramedShape)
    (e : BipartiteShape.Iso ν.toShape.transpose μ.toShape) (d : ℕ) (γ : ℝ) :
    previousCoefficient ν d γ = previousCoefficient μ d γ := by
  have hs : ν.squares = μ.squares := by
    have hh := Fintype.card_congr e.square
    change Fintype.card (Fin ν.squares) = Fintype.card (Fin μ.squares) at hh
    simpa only [Fintype.card_fin] using hh
  have hc0 := Fintype.card_congr e.circle
  simp only [Fintype.card_fin] at hc0
  change ν.interior + 2 = μ.interior + 2 at hc0
  have hc : ν.interior = μ.interior := by omega
  simp only [previousCoefficient, rootPairCoefficient, boundaryPairCoefficient, hs, hc]

noncomputable def initialFiniteCoefficientSector {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  evaluate v (weightedStem H 0 (fun τ => currentCoefficient τ d γ)) +
    weightedHorizontalEvaluation v (fun τ => previousCoefficient τ d γ) H

theorem initialFiniteCoefficientSector_eq_literal {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    initialFiniteCoefficientSector H v γ =
      ∑ τ ∈ H.support, H τ •
        (currentCoefficient τ d γ • τ.wrap.toShape.matrix v +
          (previousCoefficient τ d γ / 2) •
            (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ)) := by
  let Y := weightedHorizontalEvaluation v (fun τ => previousCoefficient τ d γ) H
  have hY := weightedHorizontalEvaluation_isSymm v (fun τ => previousCoefficient τ d γ)
    (fun ν μ e => previousCoefficient_transposeIso ν μ e d γ) H hH
  have hcur := weightedStem_evaluate H hH v 0 (fun τ => currentCoefficient τ d γ)
  have hy : Y = ∑ τ ∈ H.support, H τ • (previousCoefficient τ d γ • τ.toShape.matrix v) := by
    simp only [Y, weightedHorizontalEvaluation, Finsupp.linearCombination_apply, Finsupp.sum,
      smul_smul, mul_comm]
  have hh : (1 / 2 : ℝ) • (Y + Yᵀ) = Y := by
    have hYs : Yᵀ = Y := hY.eq
    rw [hYs]
    module
  unfold initialFiniteCoefficientSector
  rw [hcur]
  change (∑ τ ∈ H.support, H τ • (currentCoefficient τ d γ • actualStemMatrix τ v 0)) + Y = _
  rw [← hh, hy]
  simp only [actualStemMatrix, FramedShape.stem, smul_add, Matrix.transpose_sum,
    Matrix.transpose_smul, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]
  have hc (τ : FramedShape) : (1 / 2 : ℝ) * (H τ * previousCoefficient τ d γ) =
      H τ * (previousCoefficient τ d γ / 2) := by ring
  simp only [hc]

theorem actual_initialMPError_eq_finite_sub_remainder {d m : ℕ} (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    (∑ τ ∈ H.support, H τ • generalInitialMPError τ v γ) =
      initialFiniteCoefficientSector H v γ -
        ∑ τ ∈ H.support, H τ • verticalContractionRemainder τ v := by
  rw [initialFiniteCoefficientSector_eq_literal H hH v γ]
  simp only [generalInitialMPError, currentCoefficient, previousCoefficient,
    smul_sub, Finset.sum_sub_distrib]

theorem integral_initialFiniteCoefficientSector_frob_sixteen_le
    {d m Dv : ℕ} (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hdim : Dv + 7 ≤ d)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (initialFiniteCoefficientSector H v γ)
      (initialFiniteCoefficientSector H v γ) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (64 * (Dv + 6 : ℝ) * A * 4 ^ Dv / d) ^ 32 := by
  let W := Dv + 6
  let B : ℝ := 8 * (W : ℝ) / d
  let wa := fun τ : FramedShape => currentCoefficient τ d γ
  let wb := fun τ : FramedShape => previousCoefficient τ d γ
  let f := weightedStem H 0 wa
  let X := fun v : Fin m → Fin d → ℝ => evaluate v f
  let Y := fun v : Fin m → Fin d → ℝ => weightedHorizontalEvaluation v wb H
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hwa : ∀ τ ∈ H.support, |wa τ| ≤ B := by
    intro τ hτ
    exact (finiteCoefficients_abs_le (by omega : 1 ≤ W) hdim τ
      ((hsize τ hτ).trans (by dsimp [W]; omega)) hγ (by linarith)).1
  have hwb : ∀ τ ∈ H.support, |wb τ| ≤ B := by
    intro τ hτ
    exact (finiteCoefficients_abs_le (by omega : 1 ≤ W) hdim τ
      ((hsize τ hτ).trans (by dsimp [W]; omega)) hγ (by linarith)).2
  have hcost : ∀ t ∈ f.support, t.cost ≤ Dv + 2 := by
    intro t ht
    have hh := weightedStem_vertexCount H hH Dv 0 hsize wa t ht
    rw [Cactus.encode_vertexCount] at hh
    omega
  have hL : finiteCoefficientL1 f ≤ B * A :=
    (weightedStem_l1_le H 0 wa hwa).trans (mul_le_mul_of_nonneg_left hL1 hB)
  have hmass : (∑ t ∈ f.support, |f t| * (7 / 8 : ℝ) ^ t.cost) ≤ B * A := by
    apply le_trans _ hL
    change _ ≤ ∑ t ∈ f.support, |f t|
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have htraceX := geometric_proper_trace_moment (by decide : 0 < 32) hd f
    (weightedStem_proper H 0 wa) hcost hcal hγ hγ1 hsmall
  have hnormX : (∫ v : Fin m → Fin d → ℝ, ‖X v‖ ^ 32 ∂gaussianSample d m) ≤
      (d : ℝ) * (4 * B * A) ^ 32 := by
    apply le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) 32))
      (evaluate_trace_pow_integrable f 32) (Filter.Eventually.of_forall (fun v =>
        (by have h := norm_even_le_symmetric_trace (q := 16) (evaluate_isSymm f v) (by norm_num); rwa [show 2 * 16 = 32 by norm_num] at h))))
    exact (le_abs_self _).trans (htraceX.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith only [hmass] :
        4 * (∑ t ∈ f.support, |f t| * (7 / 8 : ℝ) ^ t.cost) ≤ 4 * B * A) 32)
      (Nat.cast_nonneg d)))
  have hsmallY : (fixedWordCoreBase (32 * Dv) : ℝ) / d ≤ 1 / 2 := by
    have hm := fixedWordCoreBase_mono (Nat.mul_le_mul_left 32 (by omega : Dv ≤ Dv + 2))
    have hh : (fixedWordCoreBase (32 * Dv) : ℝ) ≤
        2 * (fixedWordCoreBase (32 * (Dv + 2)) : ℝ) := by
      have hcast : (fixedWordCoreBase (32 * Dv) : ℝ) ≤
          (fixedWordCoreBase (32 * (Dv + 2)) : ℝ) := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (fixedWordCoreBase (32 * (Dv + 2))) (α := ℝ)]
    exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg d)).trans hsmall
  have hnormY := integral_weightedHorizontal_norm_even_le H hH hd (q := 16)
    (by decide) hsize wb hB hwb
    (fun v => weightedHorizontalEvaluation_isSymm v wb
      (fun ν μ e => previousCoefficient_transposeIso ν μ e d γ) H hH)
    hL1 hcal hγ (by linarith : γ ≤ 1) hsmallY
  have hiX : Integrable (fun v : Fin m → Fin d → ℝ => ‖X v‖ ^ 32) (gaussianSample d m) :=
    integrable_polynomial_matrix_norm_pow X (evaluate_isPolyFn f) 32
  have hiY : Integrable (fun v : Fin m → Fin d → ℝ => ‖Y v‖ ^ 32) (gaussianSample d m) := by
    have he (v : Fin m → Fin d → ℝ) : Y v = evaluateFramed v (weightedSourceCombination wb H) :=
      (evaluate_weightedSourceCombination v wb H).symm
    simp_rw [he]
    exact integrable_polynomial_matrix_norm_pow _ (evaluateFramed_isPolyFn _) 32
  have hpoint (v : Fin m → Fin d → ℝ) :
      frobInner (initialFiniteCoefficientSector H v γ) (initialFiniteCoefficientSector H v γ) ^ 16 ≤
      (d : ℝ) ^ 16 * (2 ^ 31 * (‖X v‖ ^ 32 + ‖Y v‖ ^ 32)) := by
    have hf := pow_le_pow_left₀ (frobInner_self_nonneg (initialFiniteCoefficientSector H v γ))
      (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq (initialFiniteCoefficientSector H v γ)) 16
    rw [mul_pow, ← pow_mul] at hf
    have hsum : ‖initialFiniteCoefficientSector H v γ‖ ^ 32 ≤
        2 ^ 31 * (‖X v‖ ^ 32 + ‖Y v‖ ^ 32) := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X v) (Y v)) 32).trans
        (add_pow_le (norm_nonneg (X v)) (norm_nonneg (Y v)) 32)
    exact hf.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg (Nat.cast_nonneg d) 16))
  have hmain : (∫ v : Fin m → Fin d → ℝ, frobInner (initialFiniteCoefficientSector H v γ)
        (initialFiniteCoefficientSector H v γ) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (2 ^ 31 * ((4 * B * A) ^ 32 + (B * A * 4 ^ Dv) ^ 32)) := by
    apply le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun v => pow_nonneg (frobInner_self_nonneg _) 16))
      ((hiX.add hiY).const_mul (2 ^ 31) |>.const_mul ((d : ℝ) ^ 16))
      (Filter.Eventually.of_forall hpoint))
    rw [integral_const_mul, integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hiX hiY]
    have hh := mul_le_mul_of_nonneg_left (add_le_add hnormX hnormY)
      (show (0 : ℝ) ≤ (d : ℝ) ^ 16 * 2 ^ 31 by positivity)
    convert hh using 1 <;> rw [pow_succ] <;> ring
  have hfour : (1 : ℝ) ≤ 4 ^ Dv := one_le_pow₀ (by norm_num)
  have hXrad : 4 * B * A ≤ 4 * B * A * 4 ^ Dv :=
    le_mul_of_one_le_right (by positivity) hfour
  have hYrad : B * A * 4 ^ Dv ≤ 4 * B * A * 4 ^ Dv := by nlinarith [mul_nonneg hB hA]
  have hnum : 2 ^ 31 * ((4 * B * A) ^ 32 + (B * A * 4 ^ Dv) ^ 32) ≤
      (8 * B * A * 4 ^ Dv) ^ 32 := by
    have hx := pow_le_pow_left₀ (by positivity) hXrad 32
    have hy := pow_le_pow_left₀ (by positivity) hYrad 32
    nlinarith only [hx, hy]
  apply hmain.trans
  have hh := mul_le_mul_of_nonneg_left hnum (pow_nonneg (Nat.cast_nonneg d) 17)
  convert hh using 1
  dsimp [B, W]
  push_cast
  congr 1
  ring

end EllipsoidFitting.Graph.VerticalLongFiniteCoefficients

end
