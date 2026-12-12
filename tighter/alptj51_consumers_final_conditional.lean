import tighter.alptj51_consumers_44_conditional

/-!
# The window theorems from the centered ALPTJ Theorem 5.1 (worker A16; conditional)

These combine A15's `two_sided_window_of_frob`, `two_sided_window_one_fifteenth_of_frob` and
`stretch_window_of_frob` (tighter/exact_ks44fix_conditional.lean) with
`ksFrobUpperHyp_of_alptj51c` and `ks44UniformLog2Hyp_of_alptj51c_col`.

The hypotheses are `ALPTJ51c` (ALPTJ Thm 5.1 for centered rows) and `ColBoundGaussianHyp` (the
Gaussian column half of KS (44), with no ALPTJ input).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

theorem two_sided_window_of_alptj51c_col (hA : ALPTJ51c) (hcol : ColBoundGaussianHyp) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) :=
  two_sided_window_of_frob (ksFrobUpperHyp_of_alptj51c hA)
    (ks44UniformLog2Hyp_of_alptj51c_col hA hcol)

theorem two_sided_window_one_fifteenth_of_alptj51c_col (hA : ALPTJ51c)
    (hcol : ColBoundGaussianHyp) : RelativeWindow (fun d => (d : ℝ) ^ (-(1 / 15 : ℝ))) :=
  two_sided_window_one_fifteenth_of_frob (ksFrobUpperHyp_of_alptj51c hA)
    (ks44UniformLog2Hyp_of_alptj51c_col hA hcol)

theorem stretch_window_of_alptj51c_col (hA : ALPTJ51c) (hcol : ColBoundGaussianHyp) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  stretch_window_of_frob (ksFrobUpperHyp_of_alptj51c hA)
    (ks44UniformLog2Hyp_of_alptj51c_col hA hcol)

end EllipsoidFitting.TighterWindow
