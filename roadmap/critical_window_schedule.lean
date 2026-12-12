import quantitative.escape_length
import graph.first.exit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Degree and radius of the critical-window schedule

These definitions determine the cutoff and normalization before imposing
the probabilistic estimates on a sample. Their public names agree with
the ones used by the two threshold constructions.
-/

namespace EllipsoidFitting.Roadmap
open Quantitative Graph.ProperRecursion

/-- The degree exponent `κ = 1/6 − ε/3` that makes `K⁻³ = d^(−1/2+ε)`. -/
noncomputable def exponent (ε : ℝ) : ℝ := 1 / 6 - ε / 3

/-- The degree schedule `K = ⌈d^κ⌉` of the near-optimal window. -/
noncomputable def degree (ε : ℝ) (d : ℕ) : ℕ := ⌈(d : ℝ) ^ exponent ε⌉₊

/-- Working radius for the per-level finite-label estimate. -/
noncomputable def collisionRadius (ε : ℝ) (d : ℕ) : ℝ := ((degree ε d : ℕ) : ℝ) ^ (-(4 + 6 * ε))

theorem exponent_pos {ε : ℝ} (hε' : ε < 1 / 2) : 0 < exponent ε := by
  unfold exponent; linarith

/-- Rounding up keeps the exponent, at a factor of at most two. -/
theorem degree_bounds {ε : ℝ} (hε' : ε < 1 / 2) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ exponent ε ≤ degree ε d ∧ (degree ε d : ℝ) ≤ 2 * (d : ℝ) ^ exponent ε := by
  have hr := Real.one_le_rpow (by exact_mod_cast hd : 1 ≤ (d : ℝ)) (exponent_pos hε').le
  refine ⟨Nat.le_ceil _, ?_⟩
  exact (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg d) (exponent ε))).le.trans
    (by linarith)

/-- The coefficient family with degree, offspring cutoff, and total cost
cutoff used by the critical-window construction. -/
noncomputable def retainedWith (ε : ℝ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (d : ℕ) : DerivationTree →₀ ℝ :=
  retained (c d) (degree ε d) (12 * degree ε d + 2) (S d)

/-- The number of horizontal levels `J = 12K + 2 + ⌈8(12K+2) log(d+1)⌉`. -/
noncomputable abbrev levels (ε : ℝ) : ℕ → ℕ := polynomialEscapeLength (degree ε)

namespace Backtrack

/-- The degree on the subsequence used to test the arbitrary-family estimate. -/
theorem degree_on_stem_subsequence (n : ℕ) : degree (1/12) (n^72) = n^10 := by
  have hpow : (((n^72:ℕ):ℝ) ^ exponent (1/12)) = (n^10:ℕ) := by
    simp only [Nat.cast_pow, exponent]
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), show ((72:ℕ):ℝ)*(1/6-1/12/3) = (10:ℕ) by norm_num]
    exact Real.rpow_natCast _ 10
  unfold degree
  rw [hpow, Nat.ceil_natCast]

/-- The prescribed collision radius on the same subsequence. -/
theorem radius_on_stem_subsequence (n : ℕ) :
    collisionRadius (1/12) (n^72) = ((n:ℝ)^45)⁻¹ := by
  unfold collisionRadius
  rw [degree_on_stem_subsequence, Nat.cast_pow, Real.rpow_neg (by positivity),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg n), show ((10:ℕ):ℝ)*(4+6*(1/12))=(45:ℕ) by norm_num]
  congr 1
  exact Real.rpow_natCast _ 45

end Backtrack
end EllipsoidFitting.Roadmap
