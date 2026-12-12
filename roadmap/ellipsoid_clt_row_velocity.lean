import roadmap.ellipsoid_clt_row_signed

/-!
# Velocity of a projected shifted objective

Use separate arguments for the point being projected and the Gaussian
point in the density. The coefficient of the linear Fourier shift is
their normalized pairing along the direction of projection.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow RowVariation

variable {d : ℕ} (K : SectionCone (MatE d))

def paired (z x : MatE d) (t : ℝ) :=
  (rowPart (toMat (K.proj z)) (symPart (toMat x)) t +
    rowPart (-(toMat (K.proj z))) (symPart (toMat x)) (-t)).re

def velocity (z x : MatE d) := ⟪x,K.proj z⟫ / (d*‖K.proj z‖)

def Segment (z x : MatE d) (T p e : ℝ) : Prop :=
  let X := endpointMatrix K z
  let G := symPart (toMat x)
  0 < ‖K.proj z‖ ∧ ‖X‖ ≤ 10*√d ∧
    ∀ t ∈ Ioc (0:ℝ) T, SegmentData X G t p e 1 ∧ SegmentData X G t p e (-1)

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
