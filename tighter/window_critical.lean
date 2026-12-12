import tighter.window_predicate
import roadmap.critical_window_tasks

/-!
# Comparison with the roadmap's absolute critical-window predicate

This file isolates the only dependency of the relative-window development on `roadmap/`, so that
`tighter.main` (and the `challenge`/`solution` pair built from it) does not import the roadmap.

`RelativeWindow (f_K)` implies the existing absolute predicate `Roadmap.CriticalWindow ε` for
every `ε > 3/7` (the existing unconditional source has `ε > 13/30`).
-/

open Filter Topology

namespace EllipsoidFitting.TighterWindow

/-! ## Comparison with the existing absolute predicate -/

/-- A square-center window whose absolute half-width `g(d) d^2/4` is eventually at most
`d^(3/2+ε)` gives the existing `Roadmap.CriticalWindow ε`. -/
theorem criticalWindow_of_squareCenterWindow {g : ℕ → ℝ} {ε : ℝ} (h : SquareCenterWindow g)
    (hg : ∀ᶠ d : ℕ in atTop, g d * ((d : ℝ) ^ 2 / 4) ≤ (d : ℝ) ^ (3 / 2 + ε)) :
    Roadmap.CriticalWindow ε := by
  intro m
  refine ⟨fun hm => (h m).1 ?_, fun hm => (h m).2 ?_⟩
  · filter_upwards [hm, hg] with d h1 h2
    linarith
  · filter_upwards [hm, hg] with d h1 h2
    linarith

/-- `RelativeWindow (f_K)` implies the absolute window `d^2/4 ± d^(3/2+ε)` for every `ε > 3/7`
(half-width exponent `3/2 + ε > 27/14`). -/
theorem criticalWindow_of_fK {K ε : ℝ} (hK : 0 < K) (h : RelativeWindow (fK K))
    (hε : 3 / 7 < ε) : Roadmap.CriticalWindow ε := by
  refine criticalWindow_of_squareCenterWindow (squareCenterWindow_fK hK h) ?_
  filter_upwards [eventually_fK_le_rpow (2 * K) (show 1 / 2 - ε < 1 / 14 by linarith),
    eventually_ge_atTop 1] with d h1 hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (d : ℝ) ^ (3 / 2 + ε) = (d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hd0]; norm_num; ring_nf
  rw [e]
  have h2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have h3 : 0 ≤ (d : ℝ) ^ (-(1 / 2 - ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

end EllipsoidFitting.TighterWindow
