import graph.exact_covariance
import graph.semicircle.recurrence
import graph.horizontal.terminal_norm
import graph.finite.matching_sparse_count

/-!
# Norm deficit

This module collects the following parts, each in its own section:

- `mean`: Exact Gaussian mean of the positive horizontal levels
- `norm_deficit`: Finite depletion of the exact backtrack norm coefficient
-/

/-! ## `mean` -/

section

/-!
# Exact Gaussian mean of the positive horizontal levels

Every nonempty injective horizontal chain retains a nonzero Hermite edge.
Its mean is therefore zero, even when different graph shapes are combined with
signed coefficients. Consequently the mean of the entire positive-arity
semicircle residual is exactly the mean of the matrix Chebyshev polynomial.
This identity includes all closed overlaps; it does not discard nonbacktracking
closures or replace them by an isolated finite-label deficit.
-/

open MeasureTheory Polynomial Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace BipartiteShape

theorem integral_matrix_entry_eq_zero_of_nonzero_index (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hne : ∃ a b, τ.index a b ≠ 0)
    {d m : ℕ} (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, τ.matrix v i j ∂gaussianSample d m) = 0 := by
  unfold matrix
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro s _
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro c _
      by_cases h : c τ.left = i ∧ c τ.right = j
      · simpa only [ite_eq_left h] using
          τ.integral_labelingWeight_eq_zero_of_nonzero_index hτ s c hne
      · simp only [ite_eq_right h, integral_zero]
    · intro c _
      by_cases h : c τ.left = i ∧ c τ.right = j
      · simpa only [ite_eq_left h] using (τ.labelingWeight_isPolyFn s c).integrable
      · simpa only [ite_eq_right h] using
          (IsPolyFn.const (d := d) (m := m) (0 : ℝ)).integrable
  · intro s _
    apply integrable_finsetSum
    intro c _
    by_cases h : c τ.left = i ∧ c τ.right = j
    · simpa only [ite_eq_left h] using (τ.labelingWeight_isPolyFn s c).integrable
    · simpa only [ite_eq_right h] using
          (IsPolyFn.const (d := d) (m := m) (0 : ℝ)).integrable

end BipartiteShape

namespace FramedShape

/-- A nonempty chain of encoded graphs has positive total square count. -/
theorem encoded_chain_squares_pos {ts : List Quantitative.DerivationTree}
    (hne : ts ≠ []) : 0 < (chain (ts.map Cactus.encode)).squares := by
  rw [chain_squares, List.map_map]
  cases ts with
  | nil => contradiction
  | cons t ts =>
    simp only [List.map_cons, List.sum_cons, Function.comp_def, Cactus.encode_squares]
    have ht : 0 < t.cost := Quantitative.DerivationTree.cost_pos t
    omega

/-- Every nonempty chain has a genuine positive Fourier index. -/
theorem encoded_chain_nonzero_index {ts : List Quantitative.DerivationTree}
    (hne : ts ≠ []) :
    ∃ a b, (chain (ts.map Cactus.encode)).toShape.index a b ≠ 0 := by
  let τ := chain (ts.map Cactus.encode)
  have hs : 0 < τ.squares := encoded_chain_squares_pos hne
  have hi : τ.SquareIncidence := by
    apply chain_squareIncidence (by simpa using hne)
    intro σ hσ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hσ
    exact Cactus.encode_squareIncidence t
  obtain ⟨c, hc, he⟩ := hi 0 hs
  refine ⟨⟨0, hs⟩, ⟨c, hc⟩, ?_⟩
  change τ.edge 0 c ≠ 0
  simpa only [value, hs, hc, and_self, ite_true] using he

theorem integral_encoded_chain_entry_eq_zero {ts : List Quantitative.DerivationTree}
    (hne : ts ≠ []) {d m : ℕ} (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (chain (ts.map Cactus.encode)).toShape.matrix v i j ∂gaussianSample d m) = 0 := by
  apply BipartiteShape.integral_matrix_entry_eq_zero_of_nonzero_index
  · have hb := chain_boundedIndex (ts.map Cactus.encode) (by
      intro τ hτ
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hτ
      exact Cactus.encode_boundedIndex t)
    exact fun a b => hb a b
  · exact encoded_chain_nonzero_index hne

end FramedShape

namespace OriginalEstimatesProof
open Quantitative ProperRecursion

theorem integral_horizontal_entry_eq_zero {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {j : ℕ} (hj : 0 < j) (i k : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      evaluateFramed v (properHorizontalChain f j) i k ∂gaussianSample d m) = 0 := by
  simp only [properHorizontalChain, map_sum, evaluateFramed,
    Finsupp.linearCombination_single, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro children _
    rw [integral_const_mul]
    have hn : List.ofFn (fun a : Fin j => (children a).val) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp only [List.length_ofFn, List.length_nil] at hl
      omega
    have hz := FramedShape.integral_encoded_chain_entry_eq_zero (d := d) (m := m) hn i k
    simp only [List.map_ofFn, Function.comp_def] at hz
    rw [hz, mul_zero]
  · intro children _
    exact ((FramedShape.chain (List.ofFn (fun a => Cactus.encode (children a).val))).toShape.matrix_isPolyFn i k).smul _ |>.integrable

/-- The full SC bias is a matrix polynomial moment; the injective horizontal
part has zero mean at every positive arity. -/
theorem semicircleBias_eq_polynomial_mean {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {j : ℕ} (hj : 0 < j) :
    semicircleBias d m f j = fun i k =>
      ∫ v : Fin m → Fin d → ℝ,
        aeval (evaluate v f) (varianceChebyshev 1 j) i k ∂gaussianSample d m := by
  ext i k
  change (∫ v, aeval (evaluate v f) (varianceChebyshev 1 j) i k -
      evaluateFramed v (properHorizontalChain f j) i k ∂gaussianSample d m) = _
  rw [integral_sub
    ((matrix_aeval_isPolyFn (fun a b => evaluate_isPolyFn f a b) _ i k).integrable)
    ((evaluateFramed_isPolyFn _ i k).integrable), integral_horizontal_entry_eq_zero f hj,
    sub_zero]

end OriginalEstimatesProof
end EllipsoidFitting.Graph

end

/-! ## `norm_deficit` -/

section

/-!
# Finite depletion of the exact backtrack norm coefficient

This scalar bound keeps the actual tail sizes. It applies to the exact norm
matrix proved in horizontal_norm_extension, prior to coefficient summation.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

noncomputable def backtrackPowerFactor (μ : FramedShape) (d m : ℕ) : ℝ :=
  (m:ℝ)^μ.toShape.squares*(d:ℝ)^(μ.toShape.circles-1)

noncomputable def backtrackExtensionRatio (μ ν : FramedShape) (d m : ℕ) : ℝ :=
  finiteExtensionRatio m ν.toShape.squares μ.toShape.squares *
    finiteExtensionRatio d ν.toShape.circles (μ.toShape.circles-1)

theorem backtrackExtensionFactor_eq_power_mul_ratio (μ ν : FramedShape)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    backtrackExtensionFactor μ ν d m =
      backtrackPowerFactor μ d m*backtrackExtensionRatio μ ν d m := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold backtrackExtensionFactor backtrackPowerFactor backtrackExtensionRatio finiteExtensionRatio
  field_simp [hdR,hmR]

theorem backtrackExtensionRatio_deficit_le (μ ν : FramedShape)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    0 ≤ 1-backtrackExtensionRatio μ ν d m ∧
      1-backtrackExtensionRatio μ ν d m ≤
        ((ν.toShape.circles+(μ.toShape.circles-1):ℕ):ℝ)^2/d +
        ((ν.toShape.squares+μ.toShape.squares:ℕ):ℝ)^2/m := by
  unfold backtrackExtensionRatio
  rw [mul_comm]
  exact finiteExtensionRatio_product_deficit_le hd hm _ _ _ _

/-- The absolute coefficient error is controlled by the actual total
sample/circle budgets of the matched piece and retained tail. -/
theorem backtrackExtensionFactor_abs_error_le (μ ν : FramedShape)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    |backtrackExtensionFactor μ ν d m-backtrackPowerFactor μ d m| ≤
      backtrackPowerFactor μ d m *
        (((ν.toShape.circles+(μ.toShape.circles-1):ℕ):ℝ)^2/d +
          ((ν.toShape.squares+μ.toShape.squares:ℕ):ℝ)^2/m) := by
  have hh := backtrackExtensionRatio_deficit_le μ ν hd hm
  have hp : 0 ≤ backtrackPowerFactor μ d m := by
    unfold backtrackPowerFactor
    positivity
  rw [backtrackExtensionFactor_eq_power_mul_ratio μ ν hd hm]
  have he : backtrackPowerFactor μ d m*backtrackExtensionRatio μ ν d m-
      backtrackPowerFactor μ d m =
      -(backtrackPowerFactor μ d m*(1-backtrackExtensionRatio μ ν d m)) := by ring
  rw [he,abs_neg,abs_of_nonneg (mul_nonneg hp hh.1)]
  exact mul_le_mul_of_nonneg_left hh.2 hp

/-- The norm matrix itself retains exactly the controlled scalar error,
rather than treating the tail as a deterministic expectation. -/
theorem normBacktrackFirstMatrix_sub_power (τ μ ν : FramedShape) {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (v : Fin m → Fin d → ℝ) :
    normBacktrackFirstMatrix τ μ ν v-
      ((Fintype.card (Iso τ.toShape.transpose μ.toShape):ℝ)*μ.toShape.hermiteNorm d*
        backtrackPowerFactor μ d m) • ν.toShape.matrix v =
      ((Fintype.card (Iso τ.toShape.transpose μ.toShape):ℝ)*μ.toShape.hermiteNorm d*
        backtrackPowerFactor μ d m*(backtrackExtensionRatio μ ν d m-1)) •
        ν.toShape.matrix v := by
  rw [normBacktrackFirstMatrix_eq,backtrackExtensionFactor_eq_power_mul_ratio μ ν hd hm,
    ← sub_smul]
  congr 1
  ring

end EllipsoidFitting.Graph.HorizontalJoin

end
