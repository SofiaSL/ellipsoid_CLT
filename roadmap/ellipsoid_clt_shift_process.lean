import roadmap.ellipsoid_clt_mixed_polynomial

/-!
# A shifted projection energy for successive sections

The perturbation is zero outside the bounded spectral event. It is an
independent random shift of the first Gaussian, so the change of variables
in the row integral never differentiates the clipping operation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology Classical
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE.Mixed
variable {d m : ℕ}

def D (d l : ℕ) := haarCenter d - l
def prev (D q : ℝ) := q - q*(1+q^2)/(2*D)
def sign (s : Bool) : ℝ := if s then 1 else -1
def weight (d : ℕ) (s : Bool) := sign s / (log (d:ℝ)^32)

def test (i : Bool) (g : MatE d) := ofMat (if i then thirdTest g else secondTest g)

def clipped (i : Bool) : MatE d → MatE d := (Good d).indicator (test i)

def Z (i s : Bool) (g : MatE d) := g + weight d s • clipped i g

abbrev Pair (d : ℕ) := MatE d × MatE d
abbrev law (d : ℕ) := GaussianPath.pairLaw (MatE d)
def probe (i s : Bool) (q : ℝ) (p : Pair d) := p.1 + q • Z i s p.2

def U (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) :=
  ∫ p, K.energy (probe i s q p) ∂law d

def J (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) (g : Fin d → ℝ) :=
  2*∫ p, K.drop (cutoffTime K) (probe i s q p) (rowVector g) ∂law d

/-- Initial shifted energy after running backwards from a late terminal. -/
def Initial : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (v : Fin m → Fin d → ℝ) (i s : Bool) (q : ℝ),
    q ∈ Icc (0:ℝ) (log (d:ℝ)^80)⁻¹ →
    U (prefixCone v 0) i s q - D d 0*(1+q^2) ≤
      d*log (d:ℝ)^90 + D d 0*q^2/log (d:ℝ)^60

/-- One row of the shifted process. The weight in the comparison is
deterministic, with error summable over a late-ending trajectory.
Paper: Successive sections, equations (12) and (13). -/
def Step : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (l : ℕ) (v : Fin m → Fin d → ℝ),
    (d:ℝ)*log d^900 ≤ D d l → |offset l v| ≤ band d →
    ∀ (i s : Bool) (q : ℝ), q ∈ Icc (0:ℝ) 1 →
    let K := prefixCone v l
    let r := D d l
    (∀ g, U (K.cut (rowVector g)) i s q ≤ U K i s q - J K i s q g) ∧
    Integrable (fun g => (J K i s q g)^2) (standardPointLaw d) ∧
    (∫ g, (J K i s q g)^2 ∂standardPointLaw d) ≤ log (d:ℝ)^5 ∧
    U K i s q - (∫ g, J K i s q g ∂standardPointLaw d) - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(U K i s (prev r q) - r*(1+(prev r q)^2)) +
      d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^60

/-- Terminal comparison gives the two signed angular estimates.
Paper: Successive sections, equation (11). -/
def Terminal : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} (l : ℕ) (v : Fin m → Fin d → ℝ),
    (d:ℝ)*log d^900 ≤ D d l → |offset l v| ≤ band d →
    (∀ i s, U (prefixCone v l) i s 1 - 2*D d l ≤ D d l/log (d:ℝ)^56) →
    MixedBound (prefixCone v l) (log (d:ℝ)^23)⁻¹

theorem test_cont (i : Bool) : Continuous (test (d:=d) i) := by
  have ht := continuous_toMat (d:=d)
  unfold test
  cases i
  · simp only [Bool.false_eq_true,↓reduceIte];unfold ofMat secondTest GOE.normalized symPart;fun_prop
  · simp only [↓reduceIte];unfold ofMat thirdTest GOE.normalized symPart;fun_prop

theorem clipped_meas (i : Bool) : Measurable (clipped (d:=d) i) :=
  (test_cont i).measurable.indicator (good_meas d)

theorem Z_meas (i s : Bool) : Measurable (Z (d:=d) i s) :=
  by have hc := clipped_meas (d:=d) i;unfold Z;fun_prop

theorem probe_meas (i s : Bool) (q : ℝ) : Measurable (probe (d:=d) i s q) :=
  by have hc := Z_meas (d:=d) i s;unfold probe;fun_prop

def Histories : Prop :=
  ∀ {d m : ℕ} (l : ℕ) (i s : Bool) (q : ℝ),
    Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) => J (prefixCone p.1 l) i s q p.2)

def Nested : Prop :=
  ∀ {d m : ℕ} (k l : ℕ) (v : Fin m → Fin d → ℝ) (i s : Bool) (q : ℝ), k ≤ l →
    U (prefixCone v l) i s q ≤ U (prefixCone v k) i s q

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
