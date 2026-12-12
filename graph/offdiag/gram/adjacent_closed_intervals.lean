import graph.offdiag.gram.closed.interval

/-!
# Adjacent closed intervals

This module collects the following parts, each in its own section:

- `nested_closed_intervals`: Original raw restrictions commute with genuine nested intervals
- `adjacent_closed_intervals`: Genuine adjacent original intervals
-/

/-! ## `nested_closed_intervals` -/

section

/-! # Original raw restrictions commute with genuine nested intervals

A nonwrapping subinterval inside a larger literal interval has exactly
the same original edges, factor colors and slots as its composite chart.
Actual mate closure transfers both ways, and restricting twice is the
same original colored raw matching as restricting once.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k N n : ℕ} (hk : 0 < k) (hN0 : 0 < N) (a : Fin k) (hN : N ≤ k)
variable (b : Fin N) (hn : n ≤ N) (hbound : b.val+n ≤ N)
include hbound

 theorem gramLocalCyclicEdge_nested (i : Fin n) :
    gramLocalCyclicEdge hk a hN (gramLocalCyclicEdge hN0 b hn i) =
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) i := by
  apply Fin.ext
  have hi := i.isLt
  change (a.val+((b.val+i.val)%N))%k = (((a.val+b.val)%k)+i.val)%k
  rw [Nat.mod_eq_of_lt (show b.val+i.val < N by omega),Nat.mod_add_mod]
  congr 1
  omega

 theorem gramLocalCyclicSlot_nested (x : GramWickSlot n) :
    gramLocalCyclicSlot hk a hN (gramLocalCyclicSlot hN0 b hn x) =
      gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) x := by
  apply Sigma.ext
  · apply Prod.ext
    · exact gramLocalCyclicEdge_nested hk hN0 a hN b hn hbound x.1.1
    · rfl
  · exact heq_of_eq (Subsingleton.elim _ _)

 theorem gramLocalCyclicEdges_nested_mem (i : Fin N) :
    gramLocalCyclicEdge hk a hN i ∈
        gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) ↔
      i ∈ gramLocalCyclicEdges hN0 b hn := by
  constructor
  · intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
    apply (gramLocalCyclicEdge hk a hN).injective
    exact (gramLocalCyclicEdge_nested hk hN0 a hN b hn hbound j).trans hj
  · intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
    exact (gramLocalCyclicEdge_nested hk hN0 a hN b hn hbound j).symm.trans
      (congrArg (gramLocalCyclicEdge hk a hN) hj)

variable (P : GramRawPairing k) (hclosed : GramLocalIntervalMateClosed hk a hN P)
local notation "R" => gramLocalClosedRawPairing hk a hN P hclosed

 theorem gramLocalIntervalMateClosed_nested_of_original
    (hsmall : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) P) :
    GramLocalIntervalMateClosed hN0 b hn R := by
  intro x hx
  have hx' := (gramLocalCyclicEdges_nested_mem hk hN0 a hN b hn hbound x.1.1).mpr hx
  have hm := hsmall (gramLocalCyclicSlot hk a hN x) hx'
  have ho := gramLocalClosedRawPairing_original hk a hN P hclosed x
  have hm' : gramLocalCyclicEdge hk a hN (((R).val x).1.1) ∈
      gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) := by
    change (gramLocalCyclicSlot hk a hN ((R).val x)).1.1 ∈ _
    rw [ho]
    exact hm
  exact (gramLocalCyclicEdges_nested_mem hk hN0 a hN b hn hbound _).mp hm'

 theorem gramLocalIntervalMateClosed_original_of_nested
    (hsmall : GramLocalIntervalMateClosed hN0 b hn R) :
    GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) P := by
  intro x hx
  obtain ⟨z,rfl⟩ := (gramLocalCyclicSlot_range_iff hk
    (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) x).mpr hx
  rw [←gramLocalCyclicSlot_nested hk hN0 a hN b hn hbound z]
  have hz : (gramLocalCyclicSlot hN0 b hn z).1.1 ∈ gramLocalCyclicEdges hN0 b hn :=
    Finset.mem_image.mpr ⟨z.1.1,Finset.mem_univ _,rfl⟩
  have hm := hsmall (gramLocalCyclicSlot hN0 b hn z) hz
  have ho := gramLocalClosedRawPairing_original hk a hN P hclosed
    (gramLocalCyclicSlot hN0 b hn z)
  rw [←ho]
  exact (gramLocalCyclicEdges_nested_mem hk hN0 a hN b hn hbound _).mpr hm

 theorem gramLocalClosedRawPairing_nested
    (hsmall : GramLocalIntervalMateClosed hN0 b hn R)
    (horiginal : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) P) :
    gramLocalClosedRawPairing hN0 b hn R hsmall =
      gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) P horiginal := by
  apply Wick.Pairing.ext
  intro x
  apply gramLocalCyclicSlot_injective hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN)
  rw [←gramLocalCyclicSlot_nested hk hN0 a hN b hn hbound,
    gramLocalClosedRawPairing_original hN0 b hn R hsmall,
    gramLocalClosedRawPairing_original hk a hN P hclosed,
    gramLocalCyclicSlot_nested hk hN0 a hN b hn hbound,
    gramLocalClosedRawPairing_original hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) P horiginal]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `adjacent_closed_intervals` -/

section

/-! # Genuine adjacent original intervals

Consecutive nonwrapping subintervals partition the literal original image.
Their actual mate closures therefore combine, and the original restricted
raw mate is exactly their glued raw restriction. Empty images are handled
without inventing an empty cyclic sample class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramLocalCyclicEdges_append {k N n : ℕ} (hk : 0< k) (a : Fin k)
    (hN : N≤ k) (hn : n≤ N) :
    gramLocalCyclicEdges hk a hN=
      gramLocalCyclicEdges hk a (hn.trans hN) ∪
        gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n)
          ((Nat.sub_le N n).trans hN) := by
  apply Finset.ext
  intro e
  rw [Finset.mem_union]
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hi' : gramChronologicalEdgeAt hk a i.val=e := hi
    by_cases hin : i.val < n
    · exact Or.inl (Finset.mem_image.mpr ⟨⟨i.val,hin⟩,Finset.mem_univ _,hi'⟩)
    · apply Or.inr
      apply Finset.mem_image.mpr
      refine ⟨⟨i.val-n,by have := i.isLt;omega⟩,Finset.mem_univ _,?_⟩
      change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) (i.val-n)=e
      have hni : n ≤ i.val := Nat.le_of_not_gt hin
      rw [gramChronologicalEdgeAt_add,Nat.add_sub_of_le hni]
      exact hi'
  · intro he
    rcases he with he|he
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hn⟩,Finset.mem_univ _,hi⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      apply Finset.mem_image.mpr
      refine ⟨⟨n+i.val,by have := i.isLt;omega⟩,Finset.mem_univ _,?_⟩
      change gramChronologicalEdgeAt hk a (n+i.val)=e
      have hi' : gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) i.val=e := hi
      rw [gramChronologicalEdgeAt_add] at hi'
      exact hi'

theorem gramLocalIntervalMateClosed_zero {k : ℕ} (hk : 0< k) (a : Fin k)
    (P : GramRawPairing k) : GramLocalIntervalMateClosed hk a (Nat.zero_le k) P := by
  intro x hx
  obtain ⟨i,_,_⟩ := Finset.mem_image.mp hx
  exact Fin.elim0 i

theorem gramLocalIntervalMateClosed_append {k N n : ℕ} (hk : 0< k) (a : Fin k)
    (hN : N≤ k) (hn : n≤ N) (P : GramRawPairing k)
    (hfirst : GramLocalIntervalMateClosed hk a (hn.trans hN) P)
    (htail : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a n)
      ((Nat.sub_le N n).trans hN) P) : GramLocalIntervalMateClosed hk a hN P := by
  intro x hx
  rw [gramLocalCyclicEdges_append hk a hN hn,Finset.mem_union] at hx ⊢
  exact hx.elim (fun h => Or.inl (hfirst x h)) (fun h => Or.inr (htail x h))

theorem gramLocalClosedRawPairing_start_congr {k n : ℕ} (hk : 0< k)
    (a b : Fin k) (hn : n≤ k) (P : GramRawPairing k)
    (ha : GramLocalIntervalMateClosed hk a hn P)
    (hb : GramLocalIntervalMateClosed hk b hn P) (hab : a=b) :
    gramLocalClosedRawPairing hk a hn P ha=gramLocalClosedRawPairing hk b hn P hb := by
  cases hab
  rfl

/-- Two positive neighboring original restrictions reconstruct the actual
restriction of their union, retaining all original factor colors. -/
theorem gramLocalClosedRawPairing_append {k N n : ℕ} (hk : 0< k) (a : Fin k)
    (hN0 : 0< N) (hN : N≤ k) (hn : n≤ N) (hnlt : n< N) (P : GramRawPairing k)
    (hfull : GramLocalIntervalMateClosed hk a hN P)
    (hfirst : GramLocalIntervalMateClosed hk a (hn.trans hN) P)
    (htail : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a n)
      ((Nat.sub_le N n).trans hN) P) :
    gramClosedIntervalGlue hN0 ⟨0,hN0⟩ hn
      (gramLocalClosedRawPairing hk a (hn.trans hN) P hfirst)
      (gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n)
        ((Nat.sub_le N n).trans hN) P htail)=
      gramLocalClosedRawPairing hk a hN P hfull := by
  let z : Fin N := ⟨0,hN0⟩
  let j : Fin N := ⟨n,hnlt⟩
  have hj : gramChronologicalEdgeAt hN0 z n=j := by
    apply Fin.ext
    change (0+n)%N=n
    simpa only [zero_add] using Nat.mod_eq_of_lt hnlt
  have hzero : gramChronologicalEdgeAt hk a z.val=a := gramChronologicalEdgeAt_zero hk a
  have hsmall (x : GramWickSlot n) :
      gramLocalCyclicSlot hk a hN (gramLocalCyclicSlot hN0 z hn x)=
        gramLocalCyclicSlot hk a (hn.trans hN) x := by
    have h := gramLocalCyclicSlot_nested hk hN0 a hN z hn (by dsimp [z];omega) x
    simpa only [hzero] using h
  have hlarge (x : GramWickSlot (N-n)) :
      gramLocalCyclicSlot hk a hN
        (gramLocalCyclicSlot hN0 (gramChronologicalEdgeAt hN0 z n) (Nat.sub_le N n) x)=
        gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n)
          ((Nat.sub_le N n).trans hN) x := by
    rw [hj]
    exact gramLocalCyclicSlot_nested hk hN0 a hN j (Nat.sub_le N n) (by dsimp [j];omega) x
  apply Wick.Pairing.ext
  intro x
  apply gramLocalCyclicSlot_injective hk a hN
  obtain ⟨y,rfl⟩ := (gramClosedIntervalSlotEquiv hN0 z hn).surjective x
  cases y with
  | inl y =>
    simp only [gramClosedIntervalSlotEquiv_inl]
    change gramLocalCyclicSlot hk a hN
      (gramClosedIntervalGluedPerm hN0 z hn _ _ (gramLocalCyclicSlot hN0 z hn y))=_
    rw [gramClosedIntervalGluedPerm_local,hsmall,gramLocalClosedRawPairing_original,
      gramLocalClosedRawPairing_original,hsmall]
  | inr y =>
    simp only [gramClosedIntervalSlotEquiv_inr]
    change gramLocalCyclicSlot hk a hN
      (gramClosedIntervalGluedPerm hN0 z hn _ _
        (gramLocalCyclicSlot hN0 (gramChronologicalEdgeAt hN0 z n) (Nat.sub_le N n) y))=_
    rw [gramClosedIntervalGluedPerm_exterior,hlarge,gramLocalClosedRawPairing_original,
      gramLocalClosedRawPairing_original,hlarge]

end EllipsoidFitting.Graph.CompressedLiftGram

end
