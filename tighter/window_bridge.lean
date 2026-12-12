import tighter.window_predicate
import tighter.probability

/-!
# Bridge between `RelativeWindow` (A05) and `RelativeWindowSpec` (A07)

Both predicates use the center `d(d+1)/4` (`center` resp. `muDim`); they are the same statement.
-/

open Filter Topology

namespace EllipsoidFitting.TighterWindow

theorem center_eq_muDim (d : ℕ) : center d = muDim d := rfl

theorem mMinus_eq_floor (f : ℕ → ℝ) (d : ℕ) : mMinus f d = ⌊(1 - f d) * muDim d⌋₊ := rfl

theorem mPlus_eq_ceil (f : ℕ → ℝ) (d : ℕ) : mPlus f d = ⌈(1 + f d) * muDim d⌉₊ := rfl

/-- The two goal predicates are equivalent (definitionally). -/
theorem relativeWindow_iff_spec (f : ℕ → ℝ) : RelativeWindow f ↔ RelativeWindowSpec f := Iff.rfl

theorem RelativeWindow.toSpec {f : ℕ → ℝ} (h : RelativeWindow f) : RelativeWindowSpec f :=
  (relativeWindow_iff_spec f).mp h

theorem RelativeWindowSpec.toRelativeWindow {f : ℕ → ℝ} (h : RelativeWindowSpec f) :
    RelativeWindow f :=
  (relativeWindow_iff_spec f).mpr h

/-- Pure-power corollaries stated for A07's predicate. -/
theorem relativeWindowSpec_rpow_of_fK {K c : ℝ} (h : RelativeWindowSpec (fK K))
    (hc : c < 1 / 14) : RelativeWindowSpec (fun d => (d : ℝ) ^ (-c)) :=
  relativeWindow_rpow_of_fK h.toRelativeWindow hc

theorem relativeWindowSpec_one_fifteenth_of_fK {K : ℝ} (h : RelativeWindowSpec (fK K)) :
    RelativeWindowSpec (fun d => (d : ℝ) ^ (-(1 / 15 : ℝ))) :=
  relativeWindow_one_fifteenth_of_fK h.toRelativeWindow

end EllipsoidFitting.TighterWindow
