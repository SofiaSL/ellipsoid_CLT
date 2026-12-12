import roadmap.critical_chain_orthogonality

/-! # Distinct recurrence levels in a fixed Gram entry -/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open Graph Quantitative Graph.ProperRecursion Graph.OriginalEstimatesProof

private def triangle (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.2 < p.1)

private theorem triangle_mem {n r u : ℕ} :
    (r,u) ∈ triangle n ↔ r< n ∧ u< r := by
  simp only [triangle, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Ordered pair of levels at a pairing in the entry indexed by `n,n+k`. -/
private def pairIndex (n k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2+1, p.2+(k+2*(n-1-p.1))+2)

def gramPairIndices (n k : ℕ) : Finset (ℕ × ℕ) := (triangle n).image (pairIndex n k)

private theorem pairIndex_inj (n k : ℕ) : Set.InjOn (pairIndex n k) (triangle n) := by
  rintro ⟨r,u⟩ hr ⟨t,w⟩ ht h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [pairIndex] at h₁ h₂
  have := triangle_mem.mp hr
  have := triangle_mem.mp ht
  exact Prod.ext (by omega) (by omega)

/-- The smaller level is at most the smaller original mode. The larger
level lies in an interval of length twice that mode. -/
theorem gramPairIndices_bounds {n k a b : ℕ} (h : (a,b)∈gramPairIndices n k) :
    1≤ a ∧ a≤ n ∧ a< b ∧ k+1≤ b ∧ b≤ k+2*n := by
  obtain ⟨⟨r,u⟩,ht,he⟩ := Finset.mem_image.mp h
  have := triangle_mem.mp ht
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [pairIndex] at h₁ h₂
  omega

private theorem sum_triangle {n : ℕ} (F : ℕ × ℕ → ℝ) :
    ∑ p∈triangle n, F p = ∑ r∈Finset.range n, ∑ u∈Finset.range r, F (r,u) := by
  rw [triangle,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [←Finset.sum_filter]
  have he : (Finset.range n).filter (fun u => u< r) = Finset.range r := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_range] at *
    omega
  rw [he]

/-- Each ordered pair occurs once. In particular, collecting terms at a
fixed collision level pairs that matrix with a sum of distinct levels. -/
theorem collisionDiagonal_eq_pairs {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    (n k : ℕ) :
    collisionDiagonal f v n k =
      (∑ r∈Finset.range n, (semicircleCollision f (k+2*(n-1-r)+1) v).trace) +
      ∑ p∈gramPairIndices n k,
        (frobInner (horizontalRecurrenceLevel f p.1 v) (semicircleCollision f p.2 v) -
         frobInner (semicircleCollision f p.1 v) (horizontalRecurrenceLevel f p.2 v)) := by
  rw [gramPairIndices,Finset.sum_image (pairIndex_inj n k),sum_triangle]
  simp only [collisionDiagonal, collisionIncrement, pairIndex, Finset.sum_add_distrib]

end EllipsoidFitting.Roadmap.CriticalGram
