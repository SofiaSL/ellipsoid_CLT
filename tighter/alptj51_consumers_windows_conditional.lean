import tighter.alptj51_consumers_final_conditional
import tighter.alptj_w2_colbound

/-!
# The window theorems with the single hypothesis `ALPTJ51c` (worker A16; conditional)

`ColBoundGaussianHyp` is discharged by W2's unconditional `colBound_gaussian`
(tighter/alptj_w2_colbound.lean).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

theorem colBoundGaussianHyp_holds : ColBoundGaussianHyp := fun _ hC0 => colBound_gaussian hC0

theorem ks44UniformLog2Hyp_of_alptj51c (hA : ALPTJ51c) : KS44UniformLog2Hyp :=
  ks44UniformLog2Hyp_of_alptj51c_col hA colBoundGaussianHyp_holds

/-- **Two-sided window `K d^(-1/14) (log d)^(5/14)`, conditional only on ALPTJ Thm 5.1 (centered).** -/
theorem two_sided_window_of_alptj51c (hA : ALPTJ51c) : ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) :=
  two_sided_window_of_alptj51c_col hA colBoundGaussianHyp_holds

theorem two_sided_window_one_fifteenth_of_alptj51c (hA : ALPTJ51c) :
    RelativeWindow (fun d => (d : ℝ) ^ (-(1 / 15 : ℝ))) :=
  two_sided_window_one_fifteenth_of_alptj51c_col hA colBoundGaussianHyp_holds

/-- **Two-sided window `K' d^(-1/8)`, conditional only on ALPTJ Thm 5.1 (centered).** -/
theorem stretch_window_of_alptj51c (hA : ALPTJ51c) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  stretch_window_of_alptj51c_col hA colBoundGaussianHyp_holds

end EllipsoidFitting.TighterWindow
