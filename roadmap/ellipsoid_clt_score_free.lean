import roadmap.ellipsoid_clt_score_level
import roadmap.ellipsoid_clt_level_free

/-!
# Free-level hypotheses for the calibrated score test
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow PilotWidth.Shift

def FreeBounds {d n : ℕ} (v : Cloud d n) (x ε : ℝ) : Prop :=
  let j := pilotCount d n
  let K := CriticalCLT.Level.free (4+x) v j
  (∀ i s : Bool, CriticalCLT.Level.Free.U K i s 1 - 2*D d j ≤ D d j / log d ^ 108) ∧
    |K.dimension-D d j| ≤ 2*d*log d ^ 70 ∧
    |((lastBlockSize d:ℝ)-K.dimension)/d - levelDeficit v x| ≤ ε

def FreeEstimate (m : ℕ → ℕ) : Prop :=
  ∀ x : ℝ, |x| ≤ 1 → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ¬FreeBounds v x ε}) atTop (𝓝 0)

end EllipsoidFitting.CriticalCLT.Offset.Score
