import roadmap.ellipsoid_clt_joint_drift
import roadmap.ellipsoid_clt_level_shift_simultaneous

/-! # Uniform transport and removal of the cap -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}


def bias (a : ℝ) (d : ℕ) := -2 * Level.drift a / d

def changeAt (a : ℝ) (l : ℕ) (v : Offset.Cloud d m) :=
  PilotWidth.offset l (history a v) - PilotWidth.offset l (history 4 v) -
    (l:ℝ)*(bias a d - bias 4 d)

def Transport (a : ℝ) (n : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε*d < |changeAt a (pilotCount d (n d)) v|}) atTop (𝓝 0)

def Uncap (a : ℝ) (n : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ∃ l ≤ pilotCount d (n d), ε*d < Free.gap a v l}) atTop (𝓝 0)

end EllipsoidFitting.CriticalCLT.Level.Joint
