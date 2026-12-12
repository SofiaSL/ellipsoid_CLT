import tighter.alptj51_consumers_windows_conditional
import tighter.alptj_w3_final

/-!
# Tighter relative windows for random ellipsoid fitting (coordinator integration file)

The three window theorems of `tighter.alptj51_consumers_windows_conditional` take a single
hypothesis, `ALPTJ51c` (Adamczak–Litvak–Pajor–Tomczak-Jaegermann, Theorem 5.1, inequality (5.1),
r = 1, for centered ψ₁ rows). It is proved as `alptj51c` in `tighter.alptj_w3_final`. Here the two
are combined, giving the windows with no hypotheses.

`RelativeWindow f` (in `tighter.window_predicate`): for every deterministic sample-count sequence
`n : ℕ → ℕ`, if eventually `n d ≤ (1 - f d) * (d (d+1)/4)` then `fitProb d (n d) → 1`, and if eventually
`(1 + f d) * (d (d+1)/4) ≤ n d` then `fitProb d (n d) → 0`. Here `fitProb` is the repository's fitting
probability for `d`-dimensional Gaussian points with covariance `I_d/d` (`model/basic.lean`).
-/

namespace EllipsoidFitting.TighterWindow

/-- Relative slack `K · d^(-1/14) · log(e·d)^(5/14)` for some `K > 0`. -/
theorem relativeWindow_one_fourteenth_log : ∃ K, 0 < K ∧ RelativeWindow (fK K) :=
  two_sided_window_of_alptj51c alptj51c

/-- Relative slack `d^(-1/15)`. -/
theorem relativeWindow_one_fifteenth : RelativeWindow fun d => (d : ℝ) ^ (-(1 / 15 : ℝ)) :=
  two_sided_window_one_fifteenth_of_alptj51c alptj51c

/-- Relative slack `K' · d^(-1/8)` for some `K' > 0`. -/
theorem relativeWindow_one_eighth :
    ∃ K', 0 < K' ∧ RelativeWindow fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ)) :=
  stretch_window_of_alptj51c alptj51c

end EllipsoidFitting.TighterWindow
