import graph.vertical.normal.occupied
import graph.vertical.signed_normal_occupied_high_moment
import graph.horizontal.stem_proper_expansion
import graph.vertical.finite.forcing_eventual

/-!
# Vector moment tools

This module collects the following parts, each in its own section:

- `source_transport`
- `source_hilbert_moment`
- `vector_moment_tools`
-/

/-! ## `source_transport` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalSpaceSupport HorizontalStemExpansion HomogeneousSourceSlices
  MPInsertion.GaussianIBP GaussianGraphChaos GaussianMehler GaussianPolynomialEnergy

variable {d m : ℕ}

def sourceDepthCost : Option ℕ → ℕ
  | none => 0
  | some r => r + 1

def sourceShape : Option ℕ → FramedShape → FramedShape
  | none, τ => τ
  | some r, τ => FramedShape.stem r τ.wrap

noncomputable def sourceMap (H : FramedCombination) (depth : Option ℕ) : FramedCombination :=
  Finsupp.mapDomain (sourceShape depth) H

noncomputable def normalSourceLinear (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    FramedCombination →ₗ[ℝ] (Fin m → ℝ) :=
  Finsupp.linearCombination ℝ (fun τ => normalOccupiedSampleWeight (sourceShape depth τ) v)

theorem normalSourceLinear_map (H : FramedCombination) (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    normalSourceLinear v depth H = signedNormalOccupiedSampleWeight (sourceMap H depth) v := by
  rw [signedNormalWeight_eq_sum]
  change _ = Finsupp.linearCombination ℝ (fun τ => normalOccupiedSampleWeight τ v) (sourceMap H depth)
  rw [sourceMap, Finsupp.linearCombination_mapDomain]
  rfl

@[simp] theorem normalSourceLinear_none (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    normalSourceLinear v none H = signedNormalOccupiedSampleWeight H v := by
  rw [signedNormalWeight_eq_sum]
  rfl

@[simp] theorem normalSourceLinear_some (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : ℕ) :
    normalSourceLinear v (some r) H = normalStemSampleWeight H v r := rfl

@[simp] theorem sourceMap_none (H : FramedCombination) : sourceMap H none = H := by
  change Finsupp.mapDomain id H = H
  exact Finsupp.mapDomain_id

theorem evaluate_sourceMap_some (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : ℕ) :
    evaluateFramed v (sourceMap H (some r)) = horizontalStem H v r := by
  unfold sourceMap evaluateFramed
  rw [Finsupp.linearCombination_mapDomain]
  rfl

theorem sourceMap_degreeFourRows (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (depth : Option ℕ) :
    ∀ σ ∈ (sourceMap H depth).support, σ.DegreeFourRows := by
  intro σ hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  have hh := InitialWrapHermite.degreeFourRows_of_horizontalShape (hH τ hτ)
  cases depth with
  | none => exact hh
  | some r => exact FramedShape.stem_degreeFourRows r (FramedShape.wrap_degreeFourRows hh)

theorem sourceMap_squares (H : FramedCombination) (n : ℕ)
    (hH : ∀ τ ∈ H.support, τ.squares = n) (depth : Option ℕ) :
    ∀ σ ∈ (sourceMap H depth).support, σ.squares = n + sourceDepthCost depth := by
  intro σ hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  have hh := hH τ hτ
  cases depth with
  | none => simpa only [sourceShape, sourceDepthCost, Nat.add_zero] using hh
  | some r =>
    change (FramedShape.stem r τ.wrap).squares = n + (r + 1)
    rw [FramedShape.stem_squares]
    change r + (τ.squares + 1) = _
    omega

theorem framedPolynomial_mem_chaos_of_rows_squares (H : FramedCombination)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows) (n : ℕ)
    (hsq : ∀ τ ∈ H.support, τ.squares = n) (i j : Fin d) :
    framedPolynomial d m H i j ∈ chaosSubmodule d (4 * n) := by
  simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply]
  apply Submodule.sum_mem
  intro τ hτ
  apply Submodule.smul_mem
  have hh := matrixPolynomial_mem_chaosSubmodule τ.toShape d m i j
  rw [degreeFourRows_graphChaosDegree τ (hrow τ hτ), hsq τ hτ] at hh
  exact hh

theorem sourceMap_squareSlice_chaos (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (n : ℕ) (depth : Option ℕ) (i j : Fin d) :
    framedPolynomial d m (sourceMap (framedSquareSlice H n) depth) i j ∈
      chaosSubmodule d (4 * (n + sourceDepthCost depth)) := by
  apply framedPolynomial_mem_chaos_of_rows_squares
  · exact sourceMap_degreeFourRows _
      (fun τ hτ => hH τ (framedSquareSlice_support_subset H n hτ)) depth
  · apply sourceMap_squares
    intro τ hτ
    exact (Finset.mem_filter.mp hτ).2

theorem normalSourceLinear_sum_slices (H : FramedCombination) (S : ℕ)
    (hS : ∀ τ ∈ H.support, τ.squares ≤ S)
    (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    normalSourceLinear v depth H =
      ∑ n ∈ Finset.range (S + 1), normalSourceLinear v depth (framedSquareSlice H n) := by
  rw [← map_sum, sum_framedSquareSlice H S hS]

theorem sourceMap_normal_moment_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (n : ℕ) (depth : Option ℕ) (hd : 0 < d) (q : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      (normalSourceLinear v depth (framedSquareSlice H n) ⬝ᵥ
        normalSourceLinear v depth (framedSquareSlice H n)) ^ q ∂gaussianSample d m) ≤
      (128 * (q : ℝ) ^ 3 * (4 * (n + sourceDepthCost depth : ℕ) + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2) ^ q *
        ∫ v : Fin m → Fin d → ℝ,
          frobInner (evaluateFramed v (sourceMap (framedSquareSlice H n) depth))
            (evaluateFramed v (sourceMap (framedSquareSlice H n) depth)) ^ q ∂gaussianSample d m := by
  have hrow := sourceMap_degreeFourRows (framedSquareSlice H n)
    (fun τ hτ => hH τ (framedSquareSlice_support_subset H n hτ)) depth
  have hh := signedNormalOccupied_energy_moment_le (m := m) (sourceMap (framedSquareSlice H n) depth)
    hrow (4 * (n + sourceDepthCost depth))
    (fun i j => sourceMap_squareSlice_chaos (m := m) H hH n depth i j) hd q
  simpa only [normalSourceLinear_map, expectation, LinearMap.coe_mk, AddHom.coe_mk,
    map_pow, map_sum, map_mul, signedNormalOccupiedEnergyPolynomial,
    signedNormalOccupiedPolynomial, signedNormalOccupiedSampleWeight, normalOccupiedSampleWeight,
    MvPolynomial.smul_eval, smul_eq_mul, dotProduct, frobInner_eq_sum,
    framedPolynomial_eval, pow_two, Nat.cast_mul, Nat.cast_ofNat] using hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `source_hilbert_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalSpaceSupport HorizontalStemExpansion HomogeneousSourceSlices HorizontalSourceMoments
  MPInsertion.GaussianIBP GaussianGraphChaos GaussianMehler MiddleMomentTools
  VerticalLongFiniteCoefficients CompressedLiftGram OriginalEstimatesProof.CorePhysical

variable {d m Dv T : ℕ}

theorem original_fixedWord_small
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2) :
    (fixedWordCoreBase (32 * Dv) : ℝ) / d ≤ 1 / 2 := by
  have hh := fixedWord_small_mono (d := d) (by omega : Dv ≤ Dv + T + 2) hsmall
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  linarith [Nat.cast_nonneg (fixedWordCoreBase (32 * Dv)) (α := ℝ)]

theorem integral_sourceMap_squareSlice_norm32_le
    (hd : 0 < d) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (n : ℕ) (depth : Option ℕ) (hdepth : ∀ r, depth = some r → r ≤ T) :
    (∫ v : Fin m → Fin d → ℝ,
      ‖evaluateFramed v (sourceMap (framedSquareSlice H n) depth)‖ ^ 32 ∂gaussianSample d m) ≤
      (d : ℝ) * (4 * (A * 4 ^ Dv)) ^ 32 := by
  let G := framedSquareSlice H n
  have hgrammar : ∀ τ ∈ G.support, ProperHorizontalShape τ :=
    fun τ hτ => horizontalSpace_support hH τ (framedSquareSlice_support_subset H n hτ)
  have hsizeG : ∀ τ ∈ G.support, τ.toShape.vertexCount ≤ Dv :=
    fun τ hτ => hsize τ (framedSquareSlice_support_subset H n hτ)
  have hL : finiteCoefficientL1 G ≤ A := (framedSquareSlice_l1_le H n).trans hL1
  have hfour : (1 : ℝ) ≤ 4 ^ Dv := one_le_pow₀ (by norm_num)
  cases depth with
  | none =>
    let w : FramedShape → ℝ := fun τ => if τ.squares = n then 1 else 0
    have hsymm (v : Fin m → Fin d → ℝ) : (weightedHorizontalEvaluation v w H).IsSymm := by
      have hs := evaluate_framedSquareSlice_isSymm v H hH n
      rwa [framedSquareSlice_eq_weightedSourceCombination, evaluate_weightedSourceCombination] at hs
    have hh := integral_weightedHorizontal_norm_even_le H hH hd (q := 16) (by decide) hsize w
      (by norm_num : (0 : ℝ) ≤ 1) (by intro τ _; dsimp [w]; split_ifs <;> norm_num)
      hsymm hL1 hcal hγ (by linarith : γ ≤ 1) (original_fixedWord_small hsmall)
    have he (v : Fin m → Fin d → ℝ) :
        evaluateFramed v (sourceMap (framedSquareSlice H n) none) = weightedHorizontalEvaluation v w H := by
      rw [sourceMap_none, framedSquareSlice_eq_weightedSourceCombination, evaluate_weightedSourceCombination]
    simp_rw [he]
    have hh' : (∫ v : Fin m → Fin d → ℝ, ‖weightedHorizontalEvaluation v w H‖ ^ 32 ∂gaussianSample d m) ≤
        (d : ℝ) * (A * 4 ^ Dv) ^ 32 := by simpa only [one_mul] using hh
    apply hh'.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg hA (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) Dv)]
  | some r =>
    have hr : r ≤ T := hdepth r rfl
    let f := horizontalStemExpansion G r
    have hfL : finiteCoefficientL1 f ≤ A := (horizontalStemExpansion_l1_le G r).trans hL
    have hcost : ∀ t ∈ f.support, t.cost ≤ Dv + r + 1 := by
      intro t ht
      have hv := horizontalStemExpansion_support_vertexCount_of_support G hgrammar Dv r hsizeG t ht
      rw [Cactus.encode_vertexCount] at hv
      omega
    have hmass : (∑ t ∈ f.support, |f t| * (7 / 8 : ℝ) ^ t.cost) ≤ A := by
      apply le_trans _ hfL
      change _ ≤ ∑ t ∈ f.support, |f t|
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    have htrace := geometric_proper_trace_moment (by decide : 0 < 32) hd f
      (horizontalStemExpansion_support_proper G r) hcost hcal hγ hγ1
      (fixedWord_small_mono (by omega : Dv + r + 1 ≤ Dv + T + 2) hsmall)
    have hnorm : (∫ v : Fin m → Fin d → ℝ, ‖evaluate v f‖ ^ 32 ∂gaussianSample d m) ≤
        (d : ℝ) * (4 * A) ^ 32 := by
      apply le_trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) 32))
        (evaluate_trace_pow_integrable f 32) (Filter.Eventually.of_forall (fun v =>
          (by have h := norm_even_le_symmetric_trace (q := 16) (evaluate_isSymm f v) (by norm_num); rwa [show 2 * 16 = 32 by norm_num] at h))))
      exact (le_abs_self _).trans (htrace.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmass (by norm_num)) 32)
        (Nat.cast_nonneg d)))
    have he (v : Fin m → Fin d → ℝ) : evaluateFramed v (sourceMap (framedSquareSlice H n) (some r)) = evaluate v f := by
      rw [evaluate_sourceMap_some]
      exact (evaluate_horizontalStemExpansion_of_support G hgrammar v r).symm
    simp_rw [he]
    apply hnorm.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA hfour) (by norm_num)

theorem integral_sourceMap_squareSlice_frob16_le
    (hd : 0 < d) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (n : ℕ) (depth : Option ℕ) (hdepth : ∀ r, depth = some r → r ≤ T) :
    (∫ v : Fin m → Fin d → ℝ,
      frobInner (evaluateFramed v (sourceMap (framedSquareSlice H n) depth))
        (evaluateFramed v (sourceMap (framedSquareSlice H n) depth)) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (4 * (A * 4 ^ Dv)) ^ 32 := by
  let X := fun v : Fin m → Fin d → ℝ => evaluateFramed v (sourceMap (framedSquareSlice H n) depth)
  have hi := integrable_polynomial_matrix_norm_pow X (evaluateFramed_isPolyFn _) 32
  have hp (v : Fin m → Fin d → ℝ) : frobInner (X v) (X v) ^ 16 ≤ (d : ℝ) ^ 16 * ‖X v‖ ^ 32 := by
    have hh := pow_le_pow_left₀ (frobInner_self_nonneg _) (frobInner_self_le_dim_mul_opNorm_sq (X v)) 16
    simpa only [mul_pow, ← pow_mul] using hh
  have hh := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _ => pow_nonneg (frobInner_self_nonneg _) 16))
    (hi.const_mul ((d : ℝ) ^ 16)) (Filter.Eventually.of_forall hp)
  rw [integral_const_mul] at hh
  apply hh.trans
  have hm := mul_le_mul_of_nonneg_left
    (integral_sourceMap_squareSlice_norm32_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall n depth hdepth)
    (pow_nonneg (Nat.cast_nonneg d) 16)
  convert hm using 1
  rw [pow_succ]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `vector_moment_tools` -/

section

open Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied

variable {m : ℕ}

theorem vector_sum_energy_le {I : Type*} (s : Finset I) (w : I → Fin m → ℝ) :
    (∑ i ∈ s, w i) ⬝ᵥ (∑ i ∈ s, w i) ≤
      (s.card : ℝ) * ∑ i ∈ s, w i ⬝ᵥ w i := by
  have hp (r : Fin m) : (∑ i ∈ s, w i r) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (w i r) ^ 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => w i r) (fun _ => (1 : ℝ))
    simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm] using hh
  calc
    _ = ∑ r : Fin m, (∑ i ∈ s, w i r) ^ 2 := by simp only [dotProduct, Finset.sum_apply, pow_two]
    _ ≤ ∑ r : Fin m, (s.card : ℝ) * ∑ i ∈ s, (w i r) ^ 2 := Finset.sum_le_sum (fun r _ => hp r)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [dotProduct, pow_two]

theorem vector_sum_energy_sixteen_le {I : Type*} (s : Finset I) (w : I → Fin m → ℝ) :
    ((∑ i ∈ s, w i) ⬝ᵥ (∑ i ∈ s, w i)) ^ 16 ≤
      (s.card : ℝ) ^ 31 * ∑ i ∈ s, (w i ⬝ᵥ w i) ^ 16 := by
  have hp := pow_le_pow_left₀ (vector_energy_nonneg _) (vector_sum_energy_le s w) 16
  have hj := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (p := (16 : ℝ))
    (by norm_num) (fun i _ => vector_energy_nonneg (w i))
  norm_num only [show (16 : ℝ) - 1 = 15 by norm_num, Real.rpow_ofNat] at hj
  apply hp.trans
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left hj (pow_nonneg (Nat.cast_nonneg s.card) 16))
  rw [← mul_assoc, ← pow_add]

theorem integral_vector_sum_energy_sixteen_le
    {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset I)
    (w : I → Ω → Fin m → ℝ) (M R : ℝ)
    (hI : ∀ i ∈ s, Integrable (fun x => (w i x ⬝ᵥ w i x) ^ 16) μ)
    (hMom : ∀ i ∈ s, (∫ x, (w i x ⬝ᵥ w i x) ^ 16 ∂μ) ≤ M * R ^ 32) :
    (∫ x, ((∑ i ∈ s, w i x) ⬝ᵥ (∑ i ∈ s, w i x)) ^ 16 ∂μ) ≤
      M * ((s.card : ℝ) * R) ^ 32 := by
  have hh := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => pow_nonneg (vector_energy_nonneg _) 16))
    ((integrable_finsetSum s hI).const_mul ((s.card : ℝ) ^ 31))
    (Filter.Eventually.of_forall (fun x => vector_sum_energy_sixteen_le s (fun i => w i x)))
  rw [integral_const_mul, integral_finsetSum s hI] at hh
  have hs := Finset.sum_le_sum (s := s) hMom
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hmul := mul_le_mul_of_nonneg_left hs (pow_nonneg (Nat.cast_nonneg s.card) 31)
  apply hh.trans (hmul.trans_eq _)
  rw [mul_pow, pow_succ]
  ring

theorem normal_constant_le_square {u W : ℝ} (hu : 0 ≤ u) (_hW : 0 ≤ W) (h : u ≤ 4 * W) :
    128 * (16 : ℝ) ^ 3 * u ^ 4 ≤ (16384 * W ^ 2) ^ 2 := by
  have hh := pow_le_pow_left₀ hu h 4
  have hp := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 128 * (16 : ℝ) ^ 3)
  nlinarith [pow_nonneg _hW 4]

theorem normal_moment_prefactor_absorb {d S B F E H : ℝ}
    (hd : 0 ≤ d) (hS : 0 ≤ S) (hcoeff : S ≤ B ^ 2)
    (hE : E ≤ (S / d ^ 2) ^ 16 * H) (hH : H ≤ d ^ 17 * (4 * F) ^ 32) :
    E ≤ d ^ 17 * (4 * B * F / d) ^ 32 := by
  calc
    E ≤ (S / d ^ 2) ^ 16 * (d ^ 17 * (4 * F) ^ 32) :=
      hE.trans (mul_le_mul_of_nonneg_left hH (pow_nonneg (div_nonneg hS (sq_nonneg d)) 16))
    _ ≤ (B ^ 2 / d ^ 2) ^ 16 * (d ^ 17 * (4 * F) ^ 32) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hS (sq_nonneg d))
          (div_le_div_of_nonneg_right hcoeff (sq_nonneg d)) 16)
        (mul_nonneg (pow_nonneg hd 17) (Even.pow_nonneg (by decide : Even (32 : ℕ)) _))
    _ = _ := by
      simp only [div_pow, mul_pow, ← pow_mul]
      ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
