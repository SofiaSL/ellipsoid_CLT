import roadmap.ellipsoid_clt_support_bridge

/-!
# The reverse comparison for signed sample weights
-/
noncomputable section
open Real Finset MeasureTheory Matrix Filter ProbabilityTheory
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling

def Outward {m : ℕ} (d : ℕ) (w : Fin m → ℝ) (C a : ℝ) : Prop :=
  let q := cubic (√d) w
  let p := fourth (√d) w
  ∃ c δ : ℝ, 0 < c ∧ 0 ≤ δ ∧ δ ≤ c ∧ δ/c ≤ C * loss (2*a) (unitScale d) (√d) w ∧
    ∃ E : Set (MatE d × Cloud m d),
      (∀ z ∉ E, EdgeBounds (blockMatrix w (1-4/(d:ℝ)) z.2)
        (correctedGOE q p z.1) c δ) ∧
      ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real E ≤ ((d:ℝ)^10)⁻¹

def OutwardEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ d : ℕ in atTop,
    ∀ {m : ℕ}, m ≤ d^2 → ∀ (s : Finset (Fin m)), s.card = lastBlockSize d →
    ∀ (w : Fin m → ℝ), (∀ i ∉ s, w i = 0) → (∑ i, w i^2 = 1) →
    (∀ i, |√d*w i| ≤ 8*a) → Outward d w C a
end EllipsoidFitting.CriticalCLT.Spectral
