import roadmap.ellipsoid_clt_joint_rate
import roadmap.ellipsoid_clt_level_late
import roadmap.ellipsoid_clt_level_free_simultaneous

/-! # Good paths for the coupled and uncapped processes -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open PilotWidth (offset band cutoffTime inverseWidth)
open PilotWidth.Shift (D D_mono Regime regime)
variable {l : ℕ}


structure Regular (a : ℝ) (v : Offset.Cloud d m) (l : ℕ) : Prop where
  banded : |offset l (history a v)| ≤ band d
  mid : Middle d l → history a v ∉ GOE.Mixed.rare d m l
  late : PilotWidth.Late.start d ≤ (l:ℝ) →
    history a v ∉ PilotWidth.Late.rare d m l ∧ MixedBound (cone a v l) (log d^23)⁻¹

def Mean (a : ℝ) (K : SectionCone (MatE d)) :=
  ∫ g, increment a K g ∂standardPointLaw d

def CapControl (a : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m j l : ℕ} (v : Offset.Cloud d m), Stage d j l →
    Regular a v l → |Mean a (cone a v l) - bias a d| ≤ 100 * rate d j l

def FreeControl (a : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m j l : ℕ} (v : Offset.Cloud d m), Stage d j l →
    Regular a v l → Free.Band a v l →
    (PilotWidth.Late.start d ≤ (l:ℝ) → MixedBound (free a v l) (log d^23)⁻¹) →
    Mean a (free a v l) ≤ bias a d + 100 * rate d j l

def Routine (a : ℝ) (v : Offset.Cloud d m) : Prop :=
  ∀ l < pilotCount d m, Regular a v l

def Prepared (a : ℝ) (v : Offset.Cloud d m) : Prop :=
  Routine a v ∧ ∀ l < pilotCount d m, PilotWidth.Late.start d ≤ (l:ℝ) →
    (∀ k ≤ l, Free.Band a v k) → MixedBound (free a v l) (log d^23)⁻¹

end EllipsoidFitting.CriticalCLT.Level.Joint
