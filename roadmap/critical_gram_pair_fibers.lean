import roadmap.critical_gram_pair_indices

/-! # Collecting distinct horizontal levels at each collision index -/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open Graph Quantitative Graph.ProperRecursion Graph.OriginalEstimatesProof
open private sum_left from roadmap.critical_chain_orthogonality

def lowerLevels (n k b : ℕ) : Finset ℕ :=
  ((gramPairIndices n k).filter (fun p => p.2=b)).image Prod.fst

def upperLevels (n k a : ℕ) : Finset ℕ :=
  ((gramPairIndices n k).filter (fun p => p.1=a)).image Prod.snd

theorem lowerLevels_subset (n k b : ℕ) : lowerLevels n k b ⊆ Finset.Icc 1 n := by
  intro a ha
  obtain ⟨⟨a',b'⟩,hp,h⟩ := Finset.mem_image.mp ha
  have hh := gramPairIndices_bounds (Finset.mem_filter.mp hp).1
  change a'=a at h
  exact h ▸ Finset.mem_Icc.mpr ⟨hh.1,hh.2.1⟩

theorem upperLevels_subset (n k a : ℕ) : upperLevels n k a ⊆ Finset.Icc (k+1) (k+2*n) := by
  intro b hb
  obtain ⟨⟨a',b'⟩,hp,h⟩ := Finset.mem_image.mp hb
  have hh := gramPairIndices_bounds (Finset.mem_filter.mp hp).1
  change b'=b at h
  exact h ▸ Finset.mem_Icc.mpr hh.2.2.2

/-- The antisymmetric pairings in one Gram entry, grouped in each orientation
by the collision level. Each horizontal sum contains distinct frequencies. -/
theorem collisionDiagonal_grouped {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    (n k : ℕ) :
    let H := fun j => horizontalRecurrenceLevel f j v
    let C := fun j => semicircleCollision f j v
    collisionDiagonal f v n k =
      (∑ r∈Finset.range n, (C (k+2*(n-1-r)+1)).trace) +
      (∑ b∈Finset.Icc (k+1) (k+2*n), frobInner (∑ a∈lowerLevels n k b, H a) (C b)) -
      (∑ a∈Finset.Icc 1 n, frobInner (∑ b∈upperLevels n k a, H b) (C a)) := by
  intro H C
  let P := gramPairIndices n k
  have hlo : ∀ p∈P,p.1∈Finset.Icc 1 n := by
    rintro ⟨a,b⟩ h; have h' := gramPairIndices_bounds h; exact Finset.mem_Icc.mpr ⟨h'.1,h'.2.1⟩
  have hhi : ∀ p∈P,p.2∈Finset.Icc (k+1) (k+2*n) := by
    rintro ⟨a,b⟩ h; exact Finset.mem_Icc.mpr (gramPairIndices_bounds h).2.2.2
  have pos : (∑ p∈P,frobInner (H p.1) (C p.2)) =
      ∑ b∈Finset.Icc (k+1) (k+2*n), frobInner (∑ a∈lowerLevels n k b,H a) (C b) := by
    rw [←Finset.sum_fiberwise_of_maps_to (g:=Prod.snd) hhi]
    apply Finset.sum_congr rfl
    intro b _
    rw [sum_left,lowerLevels,Finset.sum_image (by
      rintro ⟨a,b₁⟩ h₁ ⟨a',b₂⟩ h₂ he
      exact Prod.ext he ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  have neg : (∑ p∈P,frobInner (C p.1) (H p.2)) =
      ∑ a∈Finset.Icc 1 n, frobInner (∑ b∈upperLevels n k a,H b) (C a) := by
    rw [←Finset.sum_fiberwise_of_maps_to (g:=Prod.fst) hlo]
    apply Finset.sum_congr rfl
    intro a _
    rw [sum_left,upperLevels,Finset.sum_image (by
      rintro ⟨a₁,b⟩ h₁ ⟨a₂,b'⟩ h₂ he
      exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) he)]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2,frobInner_comm]
  rw [collisionDiagonal_eq_pairs,Finset.sum_sub_distrib]
  change _+((∑p∈P, frobInner (H p.1) (C p.2))-(∑p∈P, frobInner (C p.1) (H p.2))) = _
  rw [pos,neg]; ring

end EllipsoidFitting.Roadmap.CriticalGram
