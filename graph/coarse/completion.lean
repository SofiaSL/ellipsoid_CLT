import graph.coarse.semicircle_bound
import graph.lifted_inverse_energy_event

/-!
# Completion

This module collects the following parts, each in its own section:

- `inverse_bound`
- `correction_bound`
- `completion`: Completion of the finite-budget graph-estimate record
-/

/-! ## `inverse_bound` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

theorem measurable_liftMap_entry {d m : ℕ}
    (w : (Fin m → Fin d → ℝ) → Fin m → ℝ)
    (hw : ∀ k, Measurable (fun v => w v k)) (i j : Fin d) :
    Measurable (fun v => liftMap v (w v) i j) := by
  simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  apply Finset.measurable_fun_sum
  intro k hk
  have hi : Measurable (fun v : Fin m → Fin d → ℝ => v k i) := by fun_prop
  have hj : Measurable (fun v : Fin m → Fin d → ℝ => v k j) := by fun_prop
  exact (hw k).fun_mul (hi.fun_mul hj)

theorem measurable_inverse_mulVec_entry {d m : ℕ}
    (w : (Fin m → Fin d → ℝ) → Fin m → ℝ)
    (hw : ∀ k, Measurable (fun v => w v k)) (i : Fin m) :
    Measurable (fun v => ((gramMatrix v)⁻¹ *ᵥ w v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.measurable_fun_sum
  intro j hj
  exact (measurable_gramMatrix_inv_entry d m i j).fun_mul (hw j)

theorem measurable_constraintMap_entry {d m : ℕ} (X : Mat d) (i : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ => constraintMap v X i) := by
  change Measurable (fun v : Fin m → Fin d → ℝ => v i ⬝ᵥ (X *ᵥ v i))
  exact (show Continuous (fun v : Fin m → Fin d → ℝ => v i ⬝ᵥ (X *ᵥ v i)) by fun_prop).measurable

@[fun_prop] theorem measurable_projS_entry {d m : ℕ} (X : Mat d) (i j : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => projS v X i j) := by
  change Measurable (fun v : Fin m → Fin d → ℝ =>
    liftMap v ((gramMatrix v)⁻¹ *ᵥ constraintMap v X) i j)
  apply measurable_liftMap_entry
  intro k
  exact measurable_inverse_mulVec_entry (fun v => constraintMap v X)
    (fun l => measurable_constraintMap_entry X l) k

@[fun_prop] theorem measurable_corrPrimal_entry {d m : ℕ} (z : ℝ) (X : Mat d) (i j : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => corrPrimal v z X i j) := by
  change Measurable (fun v : Fin m → Fin d → ℝ =>
    (1 - z)⁻¹ * (z * X i j - projS v X i j))
  exact measurable_const.fun_mul (measurable_const.fun_sub (measurable_projS_entry X i j))

@[fun_prop] theorem measurable_calR_entry {d m : ℕ} (i j : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => calR v i j) := by
  apply measurable_liftMap_entry
  intro k
  apply measurable_inverse_mulVec_entry
  intro l
  change Measurable (fun v : Fin m → Fin d → ℝ => constraintMap v 1 l - 1)
  exact (measurable_constraintMap_entry 1 l).fun_sub measurable_const

noncomputable def linearOperatorEntryEnvelope {d : ℕ} (L : Mat d →ₗ[ℝ] Mat d) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, |L (Matrix.single a b 1) i j|

theorem linearOperatorEntryEnvelope_nonneg {d : ℕ} (L : Mat d →ₗ[ℝ] Mat d) :
    0 ≤ linearOperatorEntryEnvelope L := by
  unfold linearOperatorEntryEnvelope
  positivity

theorem linearMap_entry_bound {d : ℕ} (L : Mat d →ₗ[ℝ] Mat d) (X : Mat d)
    {B : ℝ} (hB : 0 ≤ B) (hX : ∀ i j, |X i j| ≤ B) (i j : Fin d) :
    |L X i j| ≤ B * linearOperatorEntryEnvelope L := by
  have hXeq : X = ∑ a, ∑ b, X a b • Matrix.single a b (1 : ℝ) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single X
  have h1 : (∑ a, ∑ b, |L (Matrix.single a b 1) i j|) ≤
      ∑ k, ∑ a, ∑ b, |L (Matrix.single a b 1) i k| :=
    Finset.single_le_sum (f := fun k : Fin d => ∑ a, ∑ b, |L (Matrix.single a b 1) i k|)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have h2 : (∑ k, ∑ a, ∑ b, |L (Matrix.single a b 1) i k|) ≤
      linearOperatorEntryEnvelope L :=
    Finset.single_le_sum (f := fun l : Fin d => ∑ k, ∑ a, ∑ b, |L (Matrix.single a b 1) l k|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  conv_lhs => rw [hXeq]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    |∑ a, ∑ b, X a b * L (Matrix.single a b 1) i j| ≤
        ∑ a, ∑ b, |X a b * L (Matrix.single a b 1) i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a, ∑ b, B * |L (Matrix.single a b 1) i j| := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hX a b) (abs_nonneg _)
    _ = B * (∑ a, ∑ b, |L (Matrix.single a b 1) i j|) := by simp only [Finset.mul_sum]
    _ ≤ B * linearOperatorEntryEnvelope L := mul_le_mul_of_nonneg_left (h1.trans h2) hB

theorem corrOperatorEnvelope_measurable (d m : ℕ) (z : ℝ) :
    Measurable (fun v : Fin m → Fin d → ℝ => linearOperatorEntryEnvelope (corrPrimal v z)) := by
  unfold linearOperatorEntryEnvelope
  fun_prop

noncomputable def coarseSeedEnvelope {d m : ℕ} (z : ℝ) (N : ℕ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  1 + ∑ i, ∑ j, |rawSeedLeading v z N i j - calR v i j|

theorem coarseSeedEnvelope_measurable (d m : ℕ) (z : ℝ) (N : ℕ) :
    Measurable (coarseSeedEnvelope (d := d) (m := m) z N) := by
  unfold coarseSeedEnvelope
  apply Measurable.fun_add measurable_const
  apply Finset.measurable_fun_sum
  intro i hi
  apply Finset.measurable_fun_sum
  intro j hj
  exact ((isPolyFn_measurable (rawSeedLeading_isPolyFn z N i j)).fun_sub
    (measurable_calR_entry i j)).abs

theorem seed_entry_le_envelope {d m : ℕ} (z : ℝ) (N : ℕ)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    |(rawSeedLeading v z N - calR v) i j| ≤ coarseSeedEnvelope z N v := by
  have h1 : |rawSeedLeading v z N i j - calR v i j| ≤
      ∑ k, |rawSeedLeading v z N i k - calR v i k| :=
    Finset.single_le_sum (f := fun k => |rawSeedLeading v z N i k - calR v i k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ k, |rawSeedLeading v z N i k - calR v i k|) ≤
      ∑ l, ∑ k, |rawSeedLeading v z N l k - calR v l k| :=
    Finset.single_le_sum (f := fun l => ∑ k, |rawSeedLeading v z N l k - calR v l k|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  change |rawSeedLeading v z N i j - calR v i j| ≤ _
  unfold coarseSeedEnvelope
  linarith

theorem exists_coarse_seed_radius (d m : ℕ) (z : ℝ) (N : ℕ)
    (δ : ENNReal) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ gaussianSample d m
      {v | ¬ QFBound (rawSeedLeading v z N - calR v) R} ≤ δ := by
  obtain ⟨K, hK, hprob⟩ := exists_finite_quantile (gaussianSample d m)
    (coarseSeedEnvelope z N) (coarseSeedEnvelope_measurable d m z N) δ hδ
  refine ⟨(d : ℝ) ^ 2 * K, mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
  refine (measure_mono ?_).trans hprob
  intro v hv
  change K < coarseSeedEnvelope z N v
  by_contra hbad
  apply hv
  exact QFBound_of_entry_bound ((rawSeedLeading_isSymm v z N).sub (calR_isSymm v))
    (by linarith : 0 ≤ K) (fun i j =>
      (seed_entry_le_envelope z N v i j).trans (le_of_not_gt hbad))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `correction_bound` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph

namespace FramedShape

theorem wrap_vertexCount (τ : FramedShape) :
    τ.wrap.toShape.vertexCount = τ.toShape.vertexCount + 3 := by
  simp only [BipartiteShape.vertexCount, toShape_squares, toShape_circles, wrap]
  omega

theorem stem_vertexCount (l : ℕ) (τ : FramedShape) :
    (stem l τ).toShape.vertexCount = τ.toShape.vertexCount + 3 * l := by
  induction l with
  | zero => simp [stem]
  | succ l ih => rw [stem, wrap_vertexCount, ih]; omega

end FramedShape

namespace OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

noncomputable def rawMultiplierEnvelope (z : ℝ) (N : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), |rawPathCutMultiplier z N l|

theorem rawMultiplierEnvelope_nonneg (z : ℝ) (N : ℕ) : 0 ≤ rawMultiplierEnvelope z N := by
  unfold rawMultiplierEnvelope
  positivity

theorem verticalLevel_entry_coarse_bound {d m N D : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) {A : ℝ} (hA : finiteCoefficientL1 H ≤ A)
    (hH : ∀ τ ∈ H.support, τ.LowIndices)
    (hD : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ D)
    (l : ℕ) (hl : l ≤ N) (i j : Fin d) :
    |verticalLevel v l H i j| ≤ A * graphEntryEnvelope d m (rawVertexBudget N D) v := by
  apply finiteLinearCombination_entry_bound H _ (graphEntryEnvelope_nonneg _ _ _ _) hA
  intro τ hτ a b
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply matrix_entry_le_graphEntryEnvelope
  · intro s c
    exact FramedShape.stem_lowIndices l (FramedShape.wrap_lowIndices (hH τ hτ)) s c
  · rw [FramedShape.stem_vertexCount, FramedShape.wrap_vertexCount]
    have hsize := hD τ hτ
    unfold rawVertexBudget
    omega

theorem rawVertical_entry_coarse_bound {d m N D : ℕ} (v : Fin m → Fin d → ℝ)
    (z : ℝ) (H : FramedCombination) {A : ℝ} (hA : finiteCoefficientL1 H ≤ A)
    (hH : ∀ τ ∈ H.support, τ.LowIndices)
    (hD : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ D) (i j : Fin d) :
    |rawVerticalLeading v z N H i j| ≤
      rawMultiplierEnvelope z N * (A * graphEntryEnvelope d m (rawVertexBudget N D) v) := by
  simp only [rawVerticalLeading, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    |∑ l ∈ Finset.range (N + 1), rawPathCutMultiplier z N l * verticalLevel v l H i j| ≤
        ∑ l ∈ Finset.range (N + 1), |rawPathCutMultiplier z N l * verticalLevel v l H i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (N + 1),
        |rawPathCutMultiplier z N l| * (A * graphEntryEnvelope d m (rawVertexBudget N D) v) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (verticalLevel_entry_coarse_bound v H hA hH hD l
          (by have := Finset.mem_range.mp hl; omega) i j) (abs_nonneg _)
    _ = _ := by rw [rawMultiplierEnvelope, Finset.sum_mul]

noncomputable def coarseVerticalEnvelope (d m : ℕ) (z : ℝ) (N D : ℕ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  rawMultiplierEnvelope z N * graphEntryEnvelope d m (rawVertexBudget N D) v +
    graphEntryEnvelope d m D v * linearOperatorEntryEnvelope (corrPrimal v z)

theorem coarseVerticalEnvelope_nonneg (d m : ℕ) (z : ℝ) (N D : ℕ)
    (v : Fin m → Fin d → ℝ) : 0 ≤ coarseVerticalEnvelope d m z N D v :=
  add_nonneg (mul_nonneg (rawMultiplierEnvelope_nonneg _ _) (graphEntryEnvelope_nonneg _ _ _ _))
    (mul_nonneg (graphEntryEnvelope_nonneg _ _ _ _) (linearOperatorEntryEnvelope_nonneg _))

theorem coarseVerticalEnvelope_measurable (d m : ℕ) (z : ℝ) (N D : ℕ) :
    Measurable (coarseVerticalEnvelope d m z N D) := by
  exact (measurable_const.fun_mul (isPolyFn_measurable (graphEntryEnvelope_isPolyFn _ _ _))).fun_add
    ((isPolyFn_measurable (graphEntryEnvelope_isPolyFn _ _ _)).fun_mul
      (corrOperatorEnvelope_measurable d m z))

theorem verticalError_entry_coarse_bound {d m N D : ℕ} (v : Fin m → Fin d → ℝ)
    (z : ℝ) (H : FramedCombination) {A : ℝ} (hA : finiteCoefficientL1 H ≤ A)
    (hH : H ∈ horizontalSpace)
    (hD : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ D) (i j : Fin d) :
    |(rawVerticalLeading v z N H + corrPrimal v z (evaluateFramed v H)) i j| ≤
      A * coarseVerticalEnvelope d m z N D v := by
  have hA0 : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hA
  have hlow : ∀ τ ∈ H.support, τ.LowIndices := horizontalSpace_support_lowIndices hH
  have hentry (a b : Fin d) : |evaluateFramed v H a b| ≤ A * graphEntryEnvelope d m D v :=
    evaluateFramed_entry_coarse_bound v H hA hlow hD a b
  have hB : 0 ≤ A * graphEntryEnvelope d m D v :=
    mul_nonneg hA0 (graphEntryEnvelope_nonneg _ _ _ _)
  calc
    |(rawVerticalLeading v z N H + corrPrimal v z (evaluateFramed v H)) i j| ≤
        |rawVerticalLeading v z N H i j| + |corrPrimal v z (evaluateFramed v H) i j| := abs_add_le _ _
    _ ≤ rawMultiplierEnvelope z N * (A * graphEntryEnvelope d m (rawVertexBudget N D) v) +
        (A * graphEntryEnvelope d m D v) * linearOperatorEntryEnvelope (corrPrimal v z) :=
      add_le_add (rawVertical_entry_coarse_bound v z H hA hlow hD i j)
        (linearMap_entry_bound (corrPrimal v z) (evaluateFramed v H) hB hentry i j)
    _ = A * coarseVerticalEnvelope d m z N D v := by unfold coarseVerticalEnvelope; ring

/-- The coarse vertical failure bound is independent of every input budget. Its finite
radius may depend on the cutoff and vertex budget and scales with coefficient mass. -/
theorem exists_coarse_vertical_radius (d m : ℕ) (z : ℝ) (N D : ℕ)
    (δ : ENNReal) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (H : FramedCombination) (A RH : ℝ),
      H ∈ horizontalSpace →
      (∀ τ ∈ H.support, τ.toShape.vertexCount ≤ D) → finiteCoefficientL1 H ≤ A →
      gaussianSample d m {v | QFBound (evaluateFramed v H) RH ∧ ¬ QFBound
        (rawVerticalLeading v z N H + corrPrimal v z (evaluateFramed v H))
        (max 0 A * R)} ≤ δ := by
  obtain ⟨K, hK, hprob⟩ := exists_finite_quantile (gaussianSample d m)
    (coarseVerticalEnvelope d m z N D) (coarseVerticalEnvelope_measurable d m z N D) δ hδ
  let R : ℝ := (d : ℝ) ^ 2 * K
  refine ⟨R, mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
  intro H A RH hH hD hA
  have hA0 : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hA
  refine (measure_mono ?_).trans hprob
  intro v hv
  change K < coarseVerticalEnvelope d m z N D v
  by_contra hbad
  apply hv.2
  have he : ∀ i j, |(rawVerticalLeading v z N H + corrPrimal v z (evaluateFramed v H)) i j| ≤ A * K :=
    fun i j => (verticalError_entry_coarse_bound v z H hA hH hD i j).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt hbad) hA0)
  have hb := QFBound_of_entry_bound
    ((rawVerticalLeading_isSymm v z N H).add (corrPrimal_isSymm v z hv.1.1))
    (mul_nonneg hA0 (by linarith : 0 ≤ K)) he
  convert hb using 1
  rw [max_eq_right hA0]
  dsimp [R]
  ring

end OriginalEstimatesProof
end EllipsoidFitting.Graph

end

/-! ## `completion` -/

section

/-!
# Completion of the finite-budget graph-estimate record

Uniform polynomial envelopes give moment radii, and finite quantiles give
probability radii. Their sizes may depend on the fixed input budgets; their
failure probabilities do not. These coarse records supply the exceptional
cases when the asymptotic construction uses sharp rates on its main window.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

/-- Every dimension and trace order admits a coarse graph-estimate record at
any prescribed positive failure level, for finitely many SC arities. This
asserts existence of finite radii, without claiming an asymptotic rate. -/
theorem coarse_budget_envelopes_proved (d m q : ℕ) (z : ℝ) (J : ℕ)
    (δ : ENNReal) (hδ : 0 < δ) :
    ∃ I : OriginalGraphEstimates d m q z,
      (∀ j : ℕ, j ≤ J → I.semicircleFailure j ≤ δ) ∧
      (∀ N : ℕ, I.verticalFailure N ≤ δ) ∧
      (∀ N : ℕ, I.seedFailure N ≤ δ) := by
  classical
  let scRadius : ℕ → ℝ → ℝ := fun D A =>
    Classical.choose (exists_coarse_semicircle_radius d m D J A δ hδ)
  have hsc (D : ℕ) (A : ℝ) :=
    Classical.choose_spec (exists_coarse_semicircle_radius d m D J A δ hδ)
  let vRadius : ℕ → ℕ → ℝ := fun N D =>
    Classical.choose (exists_coarse_vertical_radius d m z N D δ hδ)
  have hv (N D : ℕ) :=
    Classical.choose_spec (exists_coarse_vertical_radius d m z N D δ hδ)
  let sRadius : ℕ → ℝ := fun N =>
    Classical.choose (exists_coarse_seed_radius d m z N δ hδ)
  have hs (N : ℕ) :=
    Classical.choose_spec (exists_coarse_seed_radius d m z N δ hδ)
  let I : OriginalGraphEstimates d m q z := {
    nonideal := fun D A => coarseMomentRadius d m q D A + scRadius D A
    nonideal_nonneg := fun D A =>
      add_nonneg (coarseMomentRadius_nonneg d m q D A) (hsc D A).1
    semicircleFailure := fun j => if j ≤ J then δ else 1
    verticalRadius := fun N D A _RH => max 0 A * vRadius N D
    verticalFailure := fun _ => δ
    seedRadius := sRadius
    seedFailure := fun _ => δ
    moment := by
      intro f D A _hp hD hA
      refine (coarseMoment_bound d m q D A z f hD hA).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      apply pow_le_pow_left₀
      · exact add_nonneg (by positivity) (coarseMomentRadius_nonneg d m q D A)
      · linarith [(hsc D A).1]
    semicircle := by
      intro f D A _hp hD hA _hvar j hj
      by_cases hjJ : j ≤ J
      · simp only [ite_eq_left hjJ]
        refine (measure_mono ?_).trans ((hsc D A).2 f hD hA j hj hjJ)
        intro v hvbad hvGood
        apply hvbad
        exact hvGood.mono (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (coarseMomentRadius_nonneg d m q D A)) (by positivity))
      · simp only [ite_eq_right hjJ]
        exact prob_le_one
    vertical := by
      intro H N D A RH hH hD hA
      exact (hv N D).2 H A RH hH hD hA
    seed := fun N => (hs N).2 }
  refine ⟨I, ?_, ?_, ?_⟩
  · intro j hj
    simp only [I, ite_eq_left hj, le_refl]
  · intro N
    exact le_refl δ
  · intro N
    exact le_refl δ

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
