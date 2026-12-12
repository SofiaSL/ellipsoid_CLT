import Ellipsoid.CLT.row_phase
import Ellipsoid.CLT.row_radial_average

/-! # A length window shared by the characteristic function and fixed-level estimates -/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory Matrix
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral

variable {d : ℕ} {K : SectionCone (MatE d)}

open private PilotWidth.shift_budget from Ellipsoid.CLT.row_shift

theorem length_of_close (hd : 1 ≤ (d:ℝ)) (hp : 16 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension) {x : MatE d}
    (hx : |‖K.proj x‖-√K.dimension| ≤ log d+10) : x ∈ lengthWindow K := by
  have h := PilotWidth.shift_budget hd hp hl
  have h1 : 0 ≤ log d := by linarith
  exact hx.trans ((le_add_of_nonneg_right (by positivity)).trans h)

end EllipsoidFitting.CriticalCLT.PilotWidth
