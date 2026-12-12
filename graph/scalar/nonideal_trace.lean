import graph.rectangular_collision_intervals
import graph.deficit_exceptional_tag
import graph.weighted.fiber_sum
import graph.scalar.count_budget
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.positive.deficit

/-!
# Nonideal trace

This module collects the following parts, each in its own section:

- `wick_count`: A deficit-indexed count of the actual aspect-weighted Wick overlaps
- `mass_envelope`: A uniform scalar envelope for actual deficit fibers
- `bias_entropy`: The scalar counting cost at square-root logarithmic arity
- `nonideal_trace`: The complete positive-deficit scalar trace contribution
-/

/-! ## `wick_count` -/

section

/-!
# A deficit-indexed count of the actual aspect-weighted Wick overlaps

The proof uses the constructed physical encoding. Each bounded exceptional
partition tag fixes its earlier-row exponent; its aspect weight cancels that
entire regular star multiplicity before the exceptional tags are summed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative


private theorem derivation_occurrence_pools_le {k : ℕ}
    (ts : Fin k → DerivationTree) (pool : ℕ) (hpool : 3 ≤ pool)
    (hseed : 4 * (∑ i, (Cactus.encode (ts i)).toShape.squares) ≤ pool) :
    Fintype.card (SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape)) + 1 ≤ pool ∧
    Fintype.card (CircleOccurrence (fun i => (Cactus.encode (ts i)).toShape)) + 1 ≤ pool := by
  have hs : Fintype.card (SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape)) =
      ∑ i, (Cactus.encode (ts i)).toShape.squares := by
    simp only [SquareOccurrence, Fintype.card_sigma, Fintype.card_fin]
  have hc : Fintype.card (CircleOccurrence (fun i => (Cactus.encode (ts i)).toShape)) ≤
      3 * ∑ i, (Cactus.encode (ts i)).toShape.squares := by
    simp only [CircleOccurrence, Fintype.card_sigma, Fintype.card_fin]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Cactus.encode_circles, FramedShape.toShape_squares, Cactus.encode_squares]
    have hcost := DerivationTree.cost_pos (ts i)
    omega
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `mass_envelope` -/

section

/-!
# A uniform scalar envelope for actual deficit fibers

The physical pool count is converted to the numerical entropy already shown
to fit the growing scalar-arity window. This bounds the actual Wick masses;
there is no independent reconstruction hypothesis in the result.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative NormalizedCoefficients

private theorem scalar_pool_fits {k Dv : ℕ} (ts : Fin k → DerivationTree)
    (hsize : ∀ i, (Cactus.encode (ts i)).toShape.vertexCount ≤ Dv) :
    4 * (∑ i, (Cactus.encode (ts i)).toShape.squares) ≤ 4 * (k + 1) * (Dv + 1) := by
  have hrows : ∑ i, (Cactus.encode (ts i)).toShape.squares ≤ k * Dv := by
    calc
      _ ≤ ∑ _i : Fin k, Dv := by
        apply Finset.sum_le_sum
        intro i _
        have hh := hsize i
        unfold BipartiteShape.vertexCount at hh
        omega
      _ = _ := by simp
  have hp : k * Dv ≤ (k + 1) * (Dv + 1) := by nlinarith
  calc
    _ ≤ 4 * ((k + 1) * (Dv + 1)) := Nat.mul_le_mul_left 4 (hrows.trans hp)
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `bias_entropy` -/

section

/-! # The scalar counting cost at square-root logarithmic arity

The physical labels occur with an exponent linear in the trace length and
deficit. The coefficient normalization costs a fixed quadratic exponential.
-/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative NormalizedCoefficients


/-- The coefficient factor and two copies of the actual Wick counting cost
share a single half-power of the dimension. -/
theorem eventually_linear_pool_entropy (J : ℕ → ℕ)
    (hJ : ∀ᶠ d : ℕ in atTop, 1024 * ((J d : ℝ) + 1)^2 ≤ Real.log (d : ℝ)) :
    ∀ᶠ d : ℕ in atTop, ∀ k V : ℕ, k ≤ J d → (V : ℝ) ≤ Real.log (d : ℝ) →
      let H := (4 * ((k : ℝ) + 1) * (V + 1))^(216 * (k+1))
      Real.exp (85 * ((k : ℝ) + 1)^2) * H^2 ≤ (d : ℝ)^(1/2 : ℝ) := by
  have hLL : (fun d : ℕ => Real.log (Real.log (d : ℝ))^2) =o[atTop]
      (fun d : ℕ => Real.log (d : ℝ)) := by
    simpa only [Function.comp_def, Real.rpow_ofNat, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
        tendsto_log_dimension
  filter_upwards [hJ, hLL.def (by norm_num : (0 : ℝ) < 1 / 10000000),
      eventually_gt_atTop 0, tendsto_log_dimension.eventually_ge_atTop 16]
    with d hj hll hd hl k V hk hV
  let X := (k : ℝ) + 1
  let L := Real.log (d : ℝ)
  let base := 4 * X * (V + 1)
  have hX : 1 ≤ X := by dsimp [X]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : 1024 * X^2 ≤ L := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by dsimp [X]; positivity)
      (show X ≤ (J d : ℝ)+1 by dsimp [X]; exact_mod_cast Nat.add_le_add_right hk 1) 2)
    (by norm_num : (0 : ℝ) ≤ 1024)).trans hj
  have hXL : X ≤ L := by nlinarith only [hsq, hX, sq_nonneg (X-1)]
  have hbase : 1 ≤ base := by
    dsimp [base]
    nlinarith only [hX, Nat.cast_nonneg (α := ℝ) V,
      mul_nonneg (by linarith : 0 ≤ X) (Nat.cast_nonneg (α := ℝ) V)]
  have hbaseL : base ≤ L^3 := by
    calc
      _ ≤ 4 * L * (2*L) := by dsimp [base]; gcongr; linarith only [hV, hl]
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg L) (show 0 ≤ L-8 by linarith only [hl])]
  have hlog : Real.log base ≤ 3 * Real.log L := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith) hbaseL
  have hll' : (Real.log L)^2 ≤ 1 / 10000000 * L := by
    simpa only [L, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ Real.log (d : ℝ) by linarith)] using hll
  change Real.exp (85 * X^2) * (base ^ (216 * (k+1)))^2 ≤ _
  rw [← Real.rpow_natCast base, Real.rpow_def_of_pos (by linarith : 0 < base),
    ← Real.exp_nat_mul, ← Real.exp_add, Real.rpow_def_of_pos (by exact_mod_cast hd : 0 < (d : ℝ)),
    Real.exp_le_exp]
  push_cast
  change 85 * X^2 + 2 * (Real.log base * (216*X)) ≤ L * (1/2)
  have hcross := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 432 * X by linarith)
  nlinarith only [hsq, hll', hcross, sq_nonneg (X - 648 * Real.log L)]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `nonideal_trace` -/

section

/-!
# The complete positive-deficit scalar trace contribution

Actual Wick compression, geometric deficit summation, and normalized word
coefficients give a uniform scalar trace-error bound. The remaining ideal
finite-label error and exact Catalan cancellation are separate obligations.
-/

open Filter Topology
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion NonnegativeMoments NormalizedCoefficients


end EllipsoidFitting.Graph.OriginalEstimatesProof

end
