import Mathlib
import Ellipsoid.Library.tighter.alptj51_consumers_44_conditional
import Ellipsoid.Library.tighter.alptj_w2_colbound

/-! # The window theorems with the single hypothesis `ALPTJ51c` (worker A16; conditional) -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

theorem colBoundGaussianHyp_holds : ColBoundGaussianHyp := fun _ hC0 => colBound_gaussian hC0

theorem ks44UniformLog2Hyp_of_alptj51c (hA : ALPTJ51c) : KS44UniformLog2Hyp :=
  ks44UniformLog2Hyp_of_alptj51c_col hA colBoundGaussianHyp_holds

end EllipsoidFitting.TighterWindow
