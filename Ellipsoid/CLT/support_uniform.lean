import Ellipsoid.Library.support_bins
import Ellipsoid.CLT.support_design

/-!
# Uniform support along discretized block weights
-/

noncomputable section
open Real Finset MeasureTheory Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow

/-- The finite set of admissible light and heavy parts of a rounded test. -/
def weightPairs {m : ℕ} (s : Finset (Fin m)) (d : ℕ) (t : ℝ) (N : ℕ) :=
  let F := gridPoints s (grid t N)
  (F ×ˢ F).filter fun p => (∀ i, p.1 i = 0 ∨ p.2 i = 0) ∧ (∀ i, |p.1 i| ≤ 1/√d)

lemma weightPairs_supported {m d N : ℕ} {s : Finset (Fin m)} {t : ℝ} {w z : Fin m → ℝ}
    (hp : (w,z) ∈ weightPairs s d t N) : ∀ i ∉ s, (w+z) i = 0 := by
  obtain ⟨hw,hz⟩ := mem_product.mp (mem_filter.mp hp).1
  dsimp only at hw hz
  intro i hi
  rw [Pi.add_apply,(mem_gridPoints.mp hw).2 i hi,(mem_gridPoints.mp hz).2 i hi,add_zero]

def UniformGain {m d : ℕ} (T : Set (MatE d)) (s : Finset (Fin m))
    (t : ℝ) (N : ℕ) (B : Type) [DecidableEq B] (v : Fin m → Fin d → ℝ) : Prop :=
  designGood s v ∧ ∀ p ∈ weightPairs s d t N, ∀ b : Fin m → B,
    (∫ y, support T (sampleMatrix (binMean b p.1) (1-4/(d:ℝ)) y) ∂pilotLawMeasure d m) -
      (∑ i, |p.2 i|) - √s.card / log d ^ 1500 ≤
      support T (sampleMatrix (p.1+p.2) (1-4/(d:ℝ)) v)

def UniformGainEstimate : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ}, m ≤ d^2 → ∀ (s : Finset (Fin m)), s.card = lastBlockSize d →
    ∀ (T : Set (MatE d)), 0 ∈ T → (∀ Y ∈ T, ‖Y‖ ≤ (log d ^ 3500)⁻¹) →
    ∀ (t : ℝ) (N : ℕ), N ≤ d^10 → ∀ (B : Type) [Fintype B] [DecidableEq B], (Fintype.card B : ℝ) ≤ log d ^ 2500 →
      (pilotLawMeasure d m).real {v | ¬ UniformGain T s t N B v} ≤ 1/(d:ℝ)

end EllipsoidFitting.CriticalCLT.Spectral
