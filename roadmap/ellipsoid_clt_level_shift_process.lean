import roadmap.ellipsoid_clt_level_scalar
import roadmap.ellipsoid_clt_shift_process

/-!
# Shifted one-step comparison at any fixed level

The cone is coded by an ordinary history. Only the fresh row is changed,
so the initial energy, backward transport and terminal tests are the
same for every level.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level.Shift
open TighterWindow Spectral RowVariation
open PilotWidth (cutoffTime band offset)
open PilotWidth.Shift (law probe U D prev)
variable {d m : ℕ}

def J (a : ℝ) (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) (g : Fin d → ℝ) :=
  2*∫ p, K.drop (cutoffTime K) (probe i s q p) (Level.rowVector a g) ∂law d

def Histories (a : ℝ) : Prop :=
  ∀ {d m : ℕ} (l : ℕ) (i s : Bool) (q : ℝ),
    Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
      J a (cone a p.1 l) i s q p.2)

def Step (a : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (l : ℕ) (v : Fin m → Fin d → ℝ),
    (d:ℝ)*log d^900 ≤ D d l → |offset l (history a v)| ≤ band d →
    ∀ (i s : Bool) (q : ℝ), q ∈ Icc (0:ℝ) 1 →
    let K := cone a v l
    let r := D d l
    (∀ g, U (K.cut (Level.rowVector a g)) i s q ≤ U K i s q - J a K i s q g) ∧
    Integrable (fun g => (J a K i s q g)^2) (standardPointLaw d) ∧
    (∫ g, (J a K i s q g)^2 ∂standardPointLaw d) ≤ log (d:ℝ)^5 ∧
    U K i s q - (∫ g, J a K i s q g ∂standardPointLaw d) - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(U K i s (prev r q) - r*(1+(prev r q)^2)) +
      d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^60

end EllipsoidFitting.CriticalCLT.Level.Shift
