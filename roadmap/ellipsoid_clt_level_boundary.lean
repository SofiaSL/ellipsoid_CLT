import roadmap.ellipsoid_clt_level_scalar
import roadmap.ellipsoid_clt_row_tail

/-! # Escape event for a fresh row at a fixed level -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
variable {d : ℕ} (a : ℝ) (K : SectionCone (MatE d))

def boundary (T : ℝ) (g : Fin d → ℝ) : Set (MatE d) :=
  {x | K.escapes T x (rowVector a g)}

def escapeProbability (T : ℝ) :=
  ((standardPointLaw d).prod (stdGaussian (MatE d))).real
    {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary a K T p.1}

theorem boundary_measurable (T : ℝ) :
    MeasurableSet {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary a K T p.1} :=
  K.measurableSet_escapes T continuous_snd ((continuous_rowVector a).comp continuous_fst)

theorem boundary_meas (T : ℝ) (g : Fin d → ℝ) : MeasurableSet (boundary a K T g) :=
  K.measurableSet_escapes T continuous_id (continuous_const (y:=rowVector a g))

end EllipsoidFitting.CriticalCLT.Level
