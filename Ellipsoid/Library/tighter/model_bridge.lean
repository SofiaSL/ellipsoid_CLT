import Mathlib
import Ellipsoid.Library.model.monotone

/-! # Model bridge: standard Gaussian points versus the repository model -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

/-- The standard Gaussian law `𝒩(0, I_d)` on `ℝᵈ` (coordinates i.i.d. `𝒩(0, 1)`). -/
noncomputable def stdGaussianPoint (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

/-- The law of `m` i.i.d. standard Gaussian points in `ℝᵈ`. -/
noncomputable def stdGaussianSample (d m : ℕ) : Measure (Fin m → Fin d → ℝ) :=
  Measure.pi fun _ : Fin m => stdGaussianPoint d

instance (d : ℕ) : IsProbabilityMeasure (stdGaussianPoint d) := by
  unfold stdGaussianPoint; infer_instance

instance (d m : ℕ) : IsProbabilityMeasure (stdGaussianSample d m) := by
  unfold stdGaussianSample; infer_instance

end EllipsoidFitting.TighterWindow
