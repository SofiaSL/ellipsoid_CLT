import graph.offdiag.gram.local.closed_interval

/-!
# Interval

This module collects the following parts, each in its own section:

- `interval_complement`: The actual exterior complementary to a closed original interval
- `interval_gluing`: Exact original-slot gluing across a closed interval cut
-/

/-! ## `interval_complement` -/

section

/-! # The actual exterior complementary to a closed original interval

Deleting a closed consecutive word leaves the consecutive complementary
word starting at its final edge. The two literal slot images partition the
original slots, and restricting the same original matching to both pieces
is faithful. The length-zero exterior retains its boundary separately; no
zeroth-length sample quotient is used to infer a false Euler identity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramChronologicalEdgeAt_add {k : ℕ} (hk : 0 < k) (a : Fin k) (n r : ℕ) :
    gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) r=
      gramChronologicalEdgeAt hk a (n+r) := by
  apply Fin.ext
  change (((a.val+n)%k)+r)%k=(a.val+(n+r))%k
  rw [Nat.mod_add_mod]
  congr 1
  omega

theorem gramLocalCyclicEdges_mem_at {k n : ℕ} (hk : 0 < k) (a : Fin k)
    (hn : n ≤ k) (t : Fin k) :
    gramChronologicalEdgeAt hk a t.val∈gramLocalCyclicEdges hk a hn ↔ t.val < n := by
  constructor
  · intro h
    change gramChronologicalEdgeAt hk a t.val∈Finset.univ.image (gramLocalCyclicEdge hk a hn) at h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have hi_lt : i.val < n := i.isLt
    have hh : (⟨i.val,by omega⟩ : Fin k)=t := gramChronologicalEdgeAt_injective hk a
      (show gramChronologicalEdgeAt hk a (⟨i.val,by omega⟩ : Fin k).val=
        gramChronologicalEdgeAt hk a t.val from hi)
    have hv : i.val=t.val := congrArg (fun z : Fin k => z.val) hh
    omega
  · intro ht
    exact Finset.mem_image.mpr ⟨⟨t.val,ht⟩,Finset.mem_univ _,rfl⟩

theorem gramLocalCyclicComplementEdges_mem_at {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (t : Fin k) :
    gramChronologicalEdgeAt hk a t.val∈
      gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) ↔ n ≤ t.val := by
  constructor
  · intro h
    change gramChronologicalEdgeAt hk a t.val∈Finset.univ.image
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) at h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have hi_lt : i.val < k-n := i.isLt
    change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) i.val=
      gramChronologicalEdgeAt hk a t.val at hi
    rw [gramChronologicalEdgeAt_add] at hi
    have hh : (⟨n+i.val,by omega⟩ : Fin k)=t := gramChronologicalEdgeAt_injective hk a
      (show gramChronologicalEdgeAt hk a (⟨n+i.val,by omega⟩ : Fin k).val=
        gramChronologicalEdgeAt hk a t.val from hi)
    have hv : n+i.val=t.val := congrArg (fun z : Fin k => z.val) hh
    omega
  · intro ht
    have hi : t.val-n < k-n := by omega
    refine Finset.mem_image.mpr ⟨⟨t.val-n,hi⟩,Finset.mem_univ _,?_⟩
    change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) (t.val-n)=_
    rw [gramChronologicalEdgeAt_add,Nat.add_sub_of_le ht]

/-- Exact complement of the literal original edge image, including n=0,k. -/
theorem gramLocalCyclicComplementEdges {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) :
    gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)=
      Finset.univ\gramLocalCyclicEdges hk a hn := by
  apply Finset.ext
  intro i
  obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective i
  change gramChronologicalEdgeAt hk a t.val=i at ht
  simp only [←ht,gramLocalCyclicComplementEdges_mem_at hk a hn,
    Finset.mem_sdiff,Finset.mem_univ,true_and,gramLocalCyclicEdges_mem_at hk a hn]
  omega

/-- Involutivity derives closure of the exterior from closure of the word. -/
theorem gramLocalIntervalMateClosed_complement {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing k)
    (hclosed : GramLocalIntervalMateClosed hk a hn P) :
    GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) P := by
  intro x hx
  rw [gramLocalCyclicComplementEdges hk a hn] at hx ⊢
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and] at hx ⊢
  intro hy
  have hh := hclosed (P.val x) hy
  rw [P.property.1 x] at hh
  exact hx hh

/-- The complementary word closes at precisely the same sample class. -/
theorem gramLocalInterval_closing_complement {k n : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a) :
    p.sample.r
      (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) (k-n))
      (gramChronologicalEdgeAt hk a n) := by
  rw [gramChronologicalEdgeAt_add,Nat.add_sub_of_le hn,gramChronologicalEdgeAt_period]
  exact p.sample.symm hclose

/-- The exterior is itself the literal restricted actual colored matching,
with both pulled-back kernels and its actual closing relation. -/
noncomputable def gramLocalExteriorPairing {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) :
    GramPatternPairing (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n)) :=
  gramLocalClosedPairing p W hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
    (gramLocalInterval_closing_complement p hk a hn hclose)
    (gramLocalIntervalMateClosed_complement hk a hn W.val hclosed)

/-- Two original matchings agree once their actual local and exterior
restrictions agree. No independent matching multiplicities are introduced. -/
theorem gramClosedIntervalTwoRestrictions_injective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P Q : GramRawPairing k)
    (hP : GramLocalIntervalMateClosed hk a hn P)
    (hQ : GramLocalIntervalMateClosed hk a hn Q)
    (hlocal : gramLocalClosedRawPairing hk a hn P hP=gramLocalClosedRawPairing hk a hn Q hQ)
    (hexterior :
      gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) P
        (gramLocalIntervalMateClosed_complement hk a hn P hP)=
      gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) Q
        (gramLocalIntervalMateClosed_complement hk a hn Q hQ)) : P=Q := by
  apply Wick.Pairing.ext
  intro x
  by_cases hx : x.1.1∈gramLocalCyclicEdges hk a hn
  · obtain ⟨y,hy⟩ := (gramLocalCyclicSlot_range_iff hk a hn x).mpr hx
    subst x
    rw [←gramLocalClosedRawPairing_original hk a hn P hP y,
      ←gramLocalClosedRawPairing_original hk a hn Q hQ y,hlocal]
  · have hx' : x.1.1∈gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) := by
      rw [gramLocalCyclicComplementEdges hk a hn]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
    obtain ⟨y,hy⟩ := (gramLocalCyclicSlot_range_iff hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n) x).mpr hx'
    subst x
    rw [←gramLocalClosedRawPairing_original hk (gramChronologicalEdgeAt hk a n) _ P
      (gramLocalIntervalMateClosed_complement hk a hn P hP) y,
      ←gramLocalClosedRawPairing_original hk (gramChronologicalEdgeAt hk a n) _ Q
      (gramLocalIntervalMateClosed_complement hk a hn Q hQ) y,hexterior]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_gluing` -/

section

/-! # Exact original-slot gluing across a closed interval cut

The two complementary literal slot images form a disjoint partition.
Every pair of original-color local matchings glues to a unique matching
on the original slots, and actual restriction and insertion are inverse.
These are original mate identities; stability of a canonical graph scheme
under insertion remains a separate geometric obligation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def gramClosedIntervalSlotMap {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    GramWickSlot n ⊕ GramWickSlot (k-n) → GramWickSlot k :=
  Sum.elim (gramLocalCyclicSlot hk a hn)
    (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))

theorem gramClosedIntervalSlotMap_injective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : Function.Injective (gramClosedIntervalSlotMap hk a hn) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (gramLocalCyclicSlot_injective hk a hn h)
    | inr y =>
      have hx := (gramLocalCyclicSlot_range_iff hk a hn _).mp ⟨x,rfl⟩
      have hy := (gramLocalCyclicSlot_range_iff hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) _).mp ⟨y,rfl⟩
      change gramLocalCyclicSlot hk a hn x=
        gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) y at h
      rw [gramLocalCyclicComplementEdges hk a hn] at hy
      have hnot := (Finset.mem_sdiff.mp hy).2
      exact False.elim (hnot (congrArg (fun z : GramWickSlot k => z.1.1) h ▸ hx))
  | inr x =>
    cases y with
    | inl y =>
      have hx := (gramLocalCyclicSlot_range_iff hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) _).mp ⟨x,rfl⟩
      have hy := (gramLocalCyclicSlot_range_iff hk a hn _).mp ⟨y,rfl⟩
      change gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x=
        gramLocalCyclicSlot hk a hn y at h
      rw [gramLocalCyclicComplementEdges hk a hn] at hx
      have hnot := (Finset.mem_sdiff.mp hx).2
      exact False.elim (hnot ((congrArg (fun z : GramWickSlot k => z.1.1) h).symm ▸ hy))
    | inr y =>
      apply congrArg Sum.inr
      exact gramLocalCyclicSlot_injective hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) h

theorem gramClosedIntervalSlotMap_surjective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : Function.Surjective (gramClosedIntervalSlotMap hk a hn) := by
  intro x
  by_cases hx : x.1.1∈gramLocalCyclicEdges hk a hn
  · obtain ⟨y,hy⟩ := (gramLocalCyclicSlot_range_iff hk a hn x).mpr hx
    exact ⟨.inl y,hy⟩
  · have hx' : x.1.1∈gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) := by
      rw [gramLocalCyclicComplementEdges hk a hn]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
    obtain ⟨y,hy⟩ := (gramLocalCyclicSlot_range_iff hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n) x).mpr hx'
    exact ⟨.inr y,hy⟩

noncomputable def gramClosedIntervalSlotEquiv {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) :
    GramWickSlot n ⊕ GramWickSlot (k-n) ≃ GramWickSlot k :=
  Equiv.ofBijective (gramClosedIntervalSlotMap hk a hn)
    ⟨gramClosedIntervalSlotMap_injective hk a hn,gramClosedIntervalSlotMap_surjective hk a hn⟩

@[simp] theorem gramClosedIntervalSlotEquiv_inl {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (x : GramWickSlot n) :
    gramClosedIntervalSlotEquiv hk a hn (.inl x)=gramLocalCyclicSlot hk a hn x := rfl

@[simp] theorem gramClosedIntervalSlotEquiv_inr {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (x : GramWickSlot (k-n)) :
    gramClosedIntervalSlotEquiv hk a hn (.inr x)=
      gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x := rfl

noncomputable def gramClosedIntervalGluedPerm {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Equiv.Perm (GramWickSlot k) :=
  (gramClosedIntervalSlotEquiv hk a hn).symm.trans
    ((Equiv.sumCongr P.val Q.val).trans (gramClosedIntervalSlotEquiv hk a hn))

@[simp] theorem gramClosedIntervalGluedPerm_local {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (x : GramWickSlot n) :
    gramClosedIntervalGluedPerm hk a hn P Q (gramLocalCyclicSlot hk a hn x)=
      gramLocalCyclicSlot hk a hn (P.val x) := by
  change gramClosedIntervalSlotEquiv hk a hn (Equiv.sumCongr P.val Q.val
    ((gramClosedIntervalSlotEquiv hk a hn).symm
      (gramClosedIntervalSlotEquiv hk a hn (.inl x))))=_
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem gramClosedIntervalGluedPerm_exterior {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (x : GramWickSlot (k-n)) :
    gramClosedIntervalGluedPerm hk a hn P Q
      (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x)=
      gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) (Q.val x) := by
  change gramClosedIntervalSlotEquiv hk a hn (Equiv.sumCongr P.val Q.val
    ((gramClosedIntervalSlotEquiv hk a hn).symm
      (gramClosedIntervalSlotEquiv hk a hn (.inr x))))=_
  rw [Equiv.symm_apply_apply]
  rfl

/-- Gluing retains original Gaussian factor colors, as well as mates. -/
noncomputable def gramClosedIntervalGlue {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    GramRawPairing k := by
  refine ⟨gramClosedIntervalGluedPerm hk a hn P Q,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := (gramClosedIntervalSlotEquiv hk a hn).surjective x
    cases y with
    | inl y => simp only [gramClosedIntervalSlotEquiv_inl,gramClosedIntervalGluedPerm_local,P.property.1]
    | inr y => simp only [gramClosedIntervalSlotEquiv_inr,gramClosedIntervalGluedPerm_exterior,Q.property.1]
  · intro x h
    obtain ⟨y,rfl⟩ := (gramClosedIntervalSlotEquiv hk a hn).surjective x
    cases y with
    | inl y =>
      rw [gramClosedIntervalSlotEquiv_inl,gramClosedIntervalGluedPerm_local] at h
      exact P.property.2 y (gramLocalCyclicFactor_injective hk a hn h)
    | inr y =>
      rw [gramClosedIntervalSlotEquiv_inr,gramClosedIntervalGluedPerm_exterior] at h
      exact Q.property.2 y (gramLocalCyclicFactor_injective hk
        (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) h)

/-- The inserted local word is genuinely closed under its glued mates. -/
theorem gramClosedIntervalGlue_mateClosed {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    GramLocalIntervalMateClosed hk a hn (gramClosedIntervalGlue hk a hn P Q) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (gramLocalCyclicSlot_range_iff hk a hn x).mpr hx
  change (gramClosedIntervalGluedPerm hk a hn P Q (gramLocalCyclicSlot hk a hn y)).1.1∈_
  rw [gramClosedIntervalGluedPerm_local]
  exact (gramLocalCyclicSlot_range_iff hk a hn _).mp ⟨P.val y,rfl⟩

/-- Actual local restriction after insertion is exactly the inserted mate. -/
theorem gramClosedIntervalGlue_restrict_local {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramLocalClosedRawPairing hk a hn (gramClosedIntervalGlue hk a hn P Q)
      (gramClosedIntervalGlue_mateClosed hk a hn P Q)=P := by
  apply Wick.Pairing.ext
  intro x
  apply gramLocalCyclicSlot_injective hk a hn
  rw [gramLocalClosedRawPairing_original]
  exact gramClosedIntervalGluedPerm_local hk a hn P Q x

theorem gramClosedIntervalGlue_restrict_exterior {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
      (gramClosedIntervalGlue hk a hn P Q)
      (gramLocalIntervalMateClosed_complement hk a hn _
        (gramClosedIntervalGlue_mateClosed hk a hn P Q))=Q := by
  apply Wick.Pairing.ext
  intro x
  apply gramLocalCyclicSlot_injective hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
  rw [gramLocalClosedRawPairing_original]
  exact gramClosedIntervalGluedPerm_exterior hk a hn P Q x

/-- Erasing and reinserting the literal original mate restrictions recovers
precisely the original colored configuration. -/
theorem gramClosedIntervalGlue_restrictions_eq {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing k)
    (hP : GramLocalIntervalMateClosed hk a hn P) :
    gramClosedIntervalGlue hk a hn
      (gramLocalClosedRawPairing hk a hn P hP)
      (gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) P
        (gramLocalIntervalMateClosed_complement hk a hn P hP))=P := by
  apply gramClosedIntervalTwoRestrictions_injective hk a hn
    _ P (gramClosedIntervalGlue_mateClosed hk a hn _ _) hP
  · exact gramClosedIntervalGlue_restrict_local hk a hn _ _
  · exact gramClosedIntervalGlue_restrict_exterior hk a hn _ _

end EllipsoidFitting.Graph.CompressedLiftGram

end
