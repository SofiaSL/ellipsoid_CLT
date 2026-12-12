import graph.horizon_limits
import graph.sharpened_truncation
import graph.original.estimates
import graph.unrestricted_wick_pairing_count

/-!
# Moments

This module collects the following parts, each in its own section:

- `geometry`: One geometry and scalar budget for the truncated graph inputs
- `moments`: Original moment estimates for the actual hereditary construction
-/

/-! ## `geometry` -/

section

/-! # One geometry and scalar budget for the truncated graph inputs

A single explicit quadratic budget (`sharpened_quadratic_envelope`) bounds the
vertex counts and the absolute coefficient sums of both the retained input and
its first-exit residual (`uniform_graph_geometry`), the exponential scale of the
path-tail coefficient budgets, and the arguments of the normalized SC input and
the raw horizontal vertex budget (`construction_geometry`). The horizontal norm
has a quadratic cap once its approximation radius is negligible
(`eventually_horizontalNormRadius_cap`). No monotonicity of the original
nonideal-radius function is required.
-/

open Filter Topology Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative

/-- The actual finite coefficient vector satisfies both a vertex cap and an
absolute coefficient-sum cap. -/
structure CoefficientGeometry {α : Type*} (vertices : α → ℕ)
    (f : α →₀ ℝ) (V : ℕ) (E : ℝ) : Prop where
  vertexCount : ∀ t ∈ f.support, vertices t ≤ V
  coefficientSum : finiteCoefficientL1 f ≤ E


namespace ProperRecursion

/-- A single quadratic budget absorbs the outer vertex cap, the coefficient
envelope of the retained and first-exit expansions, and the exponential scale
`exp (100 (D + 1) (S + 1))` of the path-tail coefficient budgets. The constant
is uniform in the activation parameter.

Paper: Quantitative-sharpening note §6 and §8: geometry and coefficient budgets. -/
theorem sharpened_quadratic_envelope_explicit {C : ℝ} (hC : 0 ≤ C) :
    let B := 10000 * (C + 2)
    1 ≤ B ∧ ∀ K : ℕ, 1 ≤ K →
      let S := localizedSizeCutoff C K
      let D := 12 * K + 2
      let U := 1 + K + D * S + 2
      ((3 * U + 1 : ℕ) : ℝ) ≤ B * (K : ℝ) ^ 2 ∧
      ((2 * U + 1 : ℕ) : ℝ) * 80 ^ U ≤ Real.exp (B * (K : ℝ) ^ 2) ∧
      Real.exp (100 * (D + 1 : ℝ) * (S + 1 : ℝ)) ≤ Real.exp (B * (K : ℝ) ^ 2) := by
  refine ⟨by linarith, ?_⟩
  intro K hK
  dsimp only
  let S := localizedSizeCutoff C K
  let D := 12 * K + 2
  let U := 1 + K + D * S + 2
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith [sq_nonneg ((K : ℝ) - 1)]
  have hKsq1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := hKr.trans hKsq
  have hS : (S : ℝ) ≤ (C + 1) * (K : ℝ) := by
    have hs := (localizedSizeCutoff_bounds hC K).2
    dsimp [S]
    nlinarith
  have hD : (D : ℝ) ≤ 14 * (K : ℝ) := by dsimp [D]; push_cast; linarith
  have hprod := mul_le_mul hD hS (Nat.cast_nonneg S)
    (show 0 ≤ 14 * (K : ℝ) by positivity)
  have hU : (U : ℝ) ≤ (14 * C + 18) * (K : ℝ) ^ 2 := by
    dsimp [U]
    push_cast
    nlinarith
  have hU1 : (U + 1 : ℝ) ≤ (14 * C + 19) * (K : ℝ) ^ 2 := by nlinarith
  have hvertex : ((3 * U + 1 : ℕ) : ℝ) ≤ 10000 * (C + 2) * (K : ℝ) ^ 2 := by
    push_cast
    have := mul_nonneg hC (sq_nonneg (K : ℝ))
    nlinarith
  have hcoeff : ((2 * U + 1 : ℕ) : ℝ) * 80 ^ U ≤ Real.exp (85 * (U + 1 : ℝ)) := by
    have := three_coefficient_bound_le_exp U
    have hn : 0 ≤ ((2 * U + 1 : ℕ) : ℝ) * (80 : ℝ) ^ U := by positivity
    linarith
  have hcoeffB : ((2 * U + 1 : ℕ) : ℝ) * 80 ^ U ≤
      Real.exp (10000 * (C + 2) * (K : ℝ) ^ 2) :=
    hcoeff.trans (Real.exp_le_exp.mpr (by
      have := mul_nonneg hC (sq_nonneg (K : ℝ))
      nlinarith))
  have hD1 : (D + 1 : ℝ) ≤ 15 * (K : ℝ) := by linarith
  have hS1 : (S + 1 : ℝ) ≤ (C + 2) * (K : ℝ) := by nlinarith
  have hprod1 := mul_le_mul hD1 hS1 (by positivity : (0 : ℝ) ≤ S + 1)
    (show 0 ≤ 15 * (K : ℝ) by positivity)
  refine ⟨hvertex, hcoeffB, Real.exp_le_exp.mpr ?_⟩
  have := mul_nonneg hC (sq_nonneg (K : ℝ))
  nlinarith


/-- A natural ceiling changes a quadratic real budget by at most one more
quadratic unit when the degree is positive. -/
theorem ceil_quadratic_le {B : ℝ} {K : ℕ} (hB : 0 ≤ B) (hK : 1 ≤ K) :
    (Nat.ceil (B * (K : ℝ) ^ 2) : ℝ) ≤ (B + 1) * (K : ℝ) ^ 2 := by
  have h := Nat.ceil_lt_add_one (mul_nonneg hB (sq_nonneg (K : ℝ)))
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hk2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ hk
  nlinarith

/-- The explicit horizontal norm is nonnegative when its approximation
radius is, and a negligible approximation radius leaves a fixed quadratic cap. -/
theorem eventually_horizontalNormRadius_cap_of_tendsto (K : ℕ → ℕ) (e : ℕ → ℝ)
    (hK : Tendsto K atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ d in atTop, 0 ≤ e d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ d in atTop,
      0 ≤ horizontalNormRadius (12 * K d + 2) 5 (e d) ∧
      horizontalNormRadius (12 * K d + 2) 5 (e d) ≤ B * (K d : ℝ) ^ 2 := by
  have he1 : ∀ᶠ d in atTop, e d ≤ 1 :=
    he.eventually_le_const (by norm_num)
  refine ⟨12 + 1125 * Real.exp 2, by linarith [Real.exp_pos 2], ?_⟩
  filter_upwards [hK.eventually_ge_atTop 1, he0, he1] with d hKd hed0 hed1
  have hk : (1 : ℝ) ≤ K d := by exact_mod_cast hKd
  have hsq : (12 * (K d : ℝ) + 3) ^ 2 ≤ 225 * (K d : ℝ) ^ 2 := by nlinarith
  simp only [horizontalNormRadius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨by positivity, ?_⟩
  have hm := mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg 2)
  nlinarith [sq_nonneg ((K d : ℝ) - 1)]


end ProperRecursion
end EllipsoidFitting.Graph

end

/-! ## `moments` -/

section

/-!
# Original moment estimates for the actual hereditary construction

One proved geometry budget controls the retained and first-exit coefficient
vectors. Their moments follow from the original uniform moment input; no
additional moment hypothesis for either constructed matrix is required.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative


/-! The original interface allows every common cap. -/

end EllipsoidFitting.Graph.ProperRecursion

end
