import roadmap.ellipsoid_clt_support_grid

/-!
# Uniform support along discretized block weights
-/

noncomputable section
open Real Finset MeasureTheory Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow

def UniformGain {m d : ℕ} (T : Set (MatE d)) (s : Finset (Fin m))
    (t : ℝ) (N : ℕ) (B : Finset ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ w ∈ gridPoints s (grid t N), ∀ z ∈ gridPoints s (grid t N),
    (∀ i, w i = 0 ∨ z i = 0) → (∀ i, |w i| ≤ 1 / √d) →
    ∀ b : Fin m → ℝ, (∀ i, b i ∈ B) →
    (∫ y, support T (sampleMatrix (binMean b w) (1-4/(d:ℝ)) y) ∂pilotLawMeasure d m) -
      (∑ i, |z i|) - √s.card / log d ^ 1500 ≤
      support T (sampleMatrix (w+z) (1-4/(d:ℝ)) v)

def UniformGainEstimate : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ}, m ≤ d^2 → ∀ (s : Finset (Fin m)), s.card = lastBlockSize d →
    ∀ (T : Set (MatE d)), 0 ∈ T → (∀ Y ∈ T, ‖Y‖ ≤ (log d ^ 3500)⁻¹) →
    ∀ (t : ℝ) (N : ℕ), N ≤ d^10 → ∀ (B : Finset ℝ), (B.card:ℝ) ≤ log d ^ 2500 →
      (pilotLawMeasure d m).real {v | ¬ UniformGain T s t N B v} ≤ 1/(d:ℝ)

end EllipsoidFitting.CriticalCLT.Spectral
