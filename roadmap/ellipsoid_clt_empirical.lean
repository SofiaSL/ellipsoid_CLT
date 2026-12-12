import roadmap.ellipsoid_clt_support_uniform
import roadmap.ellipsoid_clt_goe_semicircle
/-!
# Empirical Stieltjes transforms on the spectral rectangle

Both spectra have semicircle scaling. The signed sample uses the weights
before multiplication by the square root of the dimension.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ}

def stieltjes (a : Fin d → ℝ) (z : ℂ) : ℂ := (∑ i, (z - a i)⁻¹) / d

def transform (d : ℕ) (w : Fin m → ℝ) (s : ℂ) : ℂ :=
  s⁻¹ + ∑ i, (w i : ℂ)^2*s/(1-((√d*w i:ℝ):ℂ)*s)

def Empirical (a : Fin d → ℝ) (K : ℂ → ℂ) (η ε : ℝ) : Prop :=
  ∀ z : ℂ, η ≤ z.im → z.im ≤ 10 → |z.re| ≤ 10 → ‖stieltjes a z‖ ≤ 2 →
    ‖K (stieltjes a z)-z‖ ≤ ε

theorem sample_sym (w : Fin m → ℝ) (c : ℝ) (v : Fin m → Fin d → ℝ) :
    (sampleMatrix w c v).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  simp [sampleMatrix,transpose_sum,transpose_sub,transpose_vecMulVec]

def scaledEigen {A : Mat d} (hA : A.IsHermitian) (i : Fin d) :=
  √2 / √d * hA.eigenvalues i

def sampleSpectrum (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) :=
  scaledEigen (sample_sym w 1 v)

def goeSpectrum (g : MatE d) := scaledEigen (symPart_isHermitian (toMat g))

def sampleLawEstimate : Prop :=
  ∀ k : ℕ, ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ}, m ≤ d^2 → ∀ (s : Finset (Fin m)),
    s.card = lastBlockSize d → ∀ (w : Fin m → ℝ), (∀ i ∉ s, w i = 0) →
    (∑ i, w i^2 = 1) → (∀ i, |√d*w i| ≤ 1/8) →
    let η := (log d ^ k)⁻¹
    (pilotLawMeasure d m).real {v | ¬ Empirical (sampleSpectrum w v) (transform d w) η (η^4) ∨
      η < |(∑ i, sampleSpectrum w v i) / d|} ≤ 1/(d:ℝ)^12

def goeLawEstimate : Prop :=
  ∀ k : ℕ, ∀ᶠ d : ℕ in atTop,
    let η := (log d ^ k)⁻¹
    (stdGaussian (MatE d)).real {g | ¬ Empirical (goeSpectrum g) (fun s => s⁻¹+s) η (η^4) ∨
      ∃ i, 2+η < |goeSpectrum g i|} ≤ 1/(d:ℝ)^12

end EllipsoidFitting.CriticalCLT.Spectral
