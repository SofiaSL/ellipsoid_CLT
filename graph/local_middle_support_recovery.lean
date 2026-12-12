import graph.varying.word
import graph.actual.local_middle_support
import graph.core.prefix_raw_state

/-!
# Local middle support recovery

This module collects the following parts, each in its own section:

- `known_tree_raw_slot_transport`: One known source tree transports its actual literal slots
- `local_middle_support_recovery`: Local middle tokens recover actual raw row and saved-source supports
-/

/-! ## `known_tree_raw_slot_transport` -/

section

/-! # One known source tree transports its actual literal slots -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `local_middle_support_recovery` -/

section

/-! # Local middle tokens recover actual raw row and saved-source supports

Equal grouped tokens recover both local middle supports. A known S tree then
recovers every actual saved source slot, including the double-boundary rule.
Only the local positions are stored; no global source-address word is needed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem fin_mem_val_image_iff {n : ℕ} (A : Finset (Fin n)) (a : Fin n) :
    a.val ∈ A.image Fin.val ↔ a ∈ A := by
  constructor
  · rintro h
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp h
    exact Fin.ext hba ▸ hb
  · intro ha
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩

private theorem localMiddleTokenList_inl {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (D : ℕ) (hr : (Shapes ts i).squares ≤ D) (hc : (Shapes ts i).circles ≤ D)
    (x : Fin D) :
    Sum.inl x ∈ localMiddleTokenList ts p i D hr hc ↔
      x.val ∈ (middleSquares p i).image Fin.val := by
  simp only [localMiddleTokenList,List.mem_append,List.mem_map,Finset.mem_sort]
  constructor
  · rintro (⟨a,ha,he⟩ | ⟨c,hc,he⟩)
    · exact Finset.mem_image.mpr ⟨a,ha,congrArg (fun z : LocalMiddleToken D =>
        match z with | .inl v => v.val | .inr v => v.val) he⟩
    · cases he
  · rintro hh
    obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hh
    exact Or.inl ⟨a,ha,congrArg Sum.inl (Fin.ext hax)⟩

private theorem localMiddleTokenList_inr {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (D : ℕ) (hr : (Shapes ts i).squares ≤ D) (hc : (Shapes ts i).circles ≤ D)
    (x : Fin D) :
    Sum.inr x ∈ localMiddleTokenList ts p i D hr hc ↔
      x.val ∈ (middleCircles p i).image Fin.val := by
  simp only [localMiddleTokenList,List.mem_append,List.mem_map,Finset.mem_sort]
  constructor
  · rintro (⟨a,ha,he⟩ | ⟨c,hc,he⟩)
    · cases he
    · exact Finset.mem_image.mpr ⟨c,hc,congrArg (fun z : LocalMiddleToken D =>
        match z with | .inl v => v.val | .inr v => v.val) he⟩
  · rintro hh
    obtain ⟨c,hc,hcx⟩ := Finset.mem_image.mp hh
    exact Or.inr ⟨c,hc,congrArg Sum.inr (Fin.ext hcx)⟩

theorem localMiddleTokenList_eq_recovers_supports {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (i : Fin k) (D : ℕ)
    (hrp : (Shapes ts i).squares ≤ D) (hcp : (Shapes ts i).circles ≤ D)
    (hrq : (Shapes us i).squares ≤ D) (hcq : (Shapes us i).circles ≤ D)
    (he : localMiddleTokenList ts p i D hrp hcp = localMiddleTokenList us q i D hrq hcq) :
    (middleSquares p i).image Fin.val = (middleSquares q i).image Fin.val ∧
      (middleCircles p i).image Fin.val = (middleCircles q i).image Fin.val := by
  have hboundRow (n : ℕ) (hn : n ∈ (middleSquares p i).image Fin.val ∨
      n ∈ (middleSquares q i).image Fin.val) : n < D := by
    rcases hn with hn | hn
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hn
      exact lt_of_lt_of_le a.isLt hrp
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hn
      exact lt_of_lt_of_le a.isLt hrq
  have hboundCircle (n : ℕ) (hn : n ∈ (middleCircles p i).image Fin.val ∨
      n ∈ (middleCircles q i).image Fin.val) : n < D := by
    rcases hn with hn | hn
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hn
      exact lt_of_lt_of_le a.isLt hcp
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hn
      exact lt_of_lt_of_le a.isLt hcq
  constructor
  · ext n
    by_cases hn : n < D
    · exact (localMiddleTokenList_inl ts p i D hrp hcp ⟨n,hn⟩).symm.trans
        ((by rw [he] : (Sum.inl (⟨n,hn⟩ : Fin D) ∈ localMiddleTokenList ts p i D hrp hcp) ↔
          (Sum.inl (⟨n,hn⟩ : Fin D) ∈ localMiddleTokenList us q i D hrq hcq)).trans
            (localMiddleTokenList_inl us q i D hrq hcq ⟨n,hn⟩))
    · constructor <;> intro hh <;> exact (hn (hboundRow n (by aesop))).elim
  · ext n
    by_cases hn : n < D
    · exact (localMiddleTokenList_inr ts p i D hrp hcp ⟨n,hn⟩).symm.trans
        ((by rw [he] : (Sum.inr (⟨n,hn⟩ : Fin D) ∈ localMiddleTokenList ts p i D hrp hcp) ↔
          (Sum.inr (⟨n,hn⟩ : Fin D) ∈ localMiddleTokenList us q i D hrq hcq)).trans
            (localMiddleTokenList_inr us q i D hrq hcq ⟨n,hn⟩))
    · constructor <;> intro hh <;> exact (hn (hboundCircle n (by aesop))).elim

/-- Equality of the finite local support code determines each S-local
numeric support, including across words whose other trees are unrevealed. -/
theorem actualLocalMiddleSupportCode_eq_recovers_supports {k s : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (S : Finset (Fin k)) (e : Fin s ≃ S)
    (hSp : ∀ i, i ∈ S ↔ MiddleBlockStep p i) (hSq : ∀ i, i ∈ S ↔ MiddleBlockStep q i)
    (D L : ℕ)
    (hrp : ∀ i ∈ S, (Shapes ts i).squares ≤ D) (hcp : ∀ i ∈ S, (Shapes ts i).circles ≤ D)
    (hrq : ∀ i ∈ S, (Shapes us i).squares ≤ D) (hcq : ∀ i ∈ S, (Shapes us i).circles ≤ D)
    (hcapP : middleStepWeight p ≤ L) (hcapQ : middleStepWeight q ≤ L)
    (he : actualLocalMiddleSupportCode ts p S e hSp D L hrp hcp hcapP =
      actualLocalMiddleSupportCode us q S e hSq D L hrq hcq hcapQ) :
    ∀ i ∈ S, (middleSquares p i).image Fin.val = (middleSquares q i).image Fin.val ∧
      (middleCircles p i).image Fin.val = (middleCircles q i).image Fin.val := by
  have hlist := congrArg Subtype.val he
  change List.ofFn _ = List.ofFn _ at hlist
  have hfn := List.ofFn_injective hlist
  intro i hi
  obtain ⟨r,hr⟩ := e.surjective ⟨i,hi⟩
  have hrval : (e r).val = i := congrArg Subtype.val hr
  subst i
  exact localMiddleTokenList_eq_recovers_supports ts us p q (e r).val D _ _ _ _ (congrFun hfn r)

/-- All square middles lie in S; consequently the local support tokens
recover the complete raw middle-row domain of the joint packet. -/
theorem raw_middle_support_eq_of_local_supports {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (S : Finset (Fin k))
    (hSp : ∀ i, i ∈ S ↔ MiddleBlockStep p i) (hSq : ∀ i, i ∈ S ↔ MiddleBlockStep q i)
    (hrows : ∀ i ∈ S, (middleSquares p i).image Fin.val = (middleSquares q i).image Fin.val) :
    (middleOccurrences p.square Sigma.fst).image rawRow =
      (middleOccurrences q.square Sigma.fst).image rawRow := by
  have hsub (ts us : Fin k → Quantitative.DerivationTree)
      (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
      (hSp : ∀ i, i ∈ S ↔ MiddleBlockStep p i)
      (hrows : ∀ i ∈ S, (middleSquares p i).image Fin.val = (middleSquares q i).image Fin.val) :
      (middleOccurrences p.square Sigma.fst).image rawRow ⊆
        (middleOccurrences q.square Sigma.fst).image rawRow := by
    intro z hz
    obtain ⟨⟨i,a⟩,ha,rfl⟩ := Finset.mem_image.mp hz
    have ha' : BlockMiddleSquare p i a := (Finset.mem_filter.mp ha).2
    have hi : i ∈ S := (hSp i).mpr (middleSquare_forces_middleBlock p i a ha')
    have hn : a.val ∈ (middleSquares q i).image Fin.val := by
      rw [← hrows i hi]
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩,rfl⟩
    obtain ⟨b,hb,hbn⟩ := Finset.mem_image.mp hn
    exact Finset.mem_image.mpr ⟨⟨i,b⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩,
      Prod.ext rfl hbn⟩
  exact Finset.Subset.antisymm (hsub ts us p q hSp hrows)
    (hsub us ts q p hSq (fun i hi => (hrows i hi).symm))

private theorem referenceCircle_mem_iff_of_local_tree {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (i : Fin k) (ht : ts i = us i)
    (hC : (middleCircles p i).image Fin.val = (middleCircles q i).image Fin.val)
    (c : Fin (Shapes ts i).circles) (d : Fin (Shapes us i).circles) (hcd : c.val = d.val) :
    c ∈ criticalReferenceCircles p i ↔ d ∈ criticalReferenceCircles q i := by
  have hleft : (Shapes ts i).left.val = (Shapes us i).left.val :=
    congrArg (fun t : Quantitative.DerivationTree => (Cactus.encode t).toShape.left.val) ht
  have hright : (Shapes ts i).right.val = (Shapes us i).right.val :=
    congrArg (fun t : Quantitative.DerivationTree => (Cactus.encode t).toShape.right.val) ht
  have hmem : ∀ (a : Fin (Shapes ts i).circles) (b : Fin (Shapes us i).circles),
      a.val = b.val → (a ∈ middleCircles p i ↔ b ∈ middleCircles q i) := by
    intro a b hab
    rw [← fin_mem_val_image_iff,← fin_mem_val_image_iff,hC,hab]
  have hdouble : DoubleMiddleBoundary p i ↔ DoubleMiddleBoundary q i := by
    simpa only [DoubleMiddleBoundary,middleCircles,Finset.mem_filter,Finset.mem_univ,true_and] using
      and_congr (hmem _ _ hleft) (hmem _ _ hright)
  have hl : c = (Shapes ts i).left ↔ d = (Shapes us i).left := by
    rw [Fin.ext_iff,Fin.ext_iff,hcd,hleft]
  have hr : c = (Shapes ts i).right ↔ d = (Shapes us i).right := by
    rw [Fin.ext_iff,Fin.ext_iff,hcd,hright]
  simp only [criticalReferenceCircles,internalMiddleCircles,Finset.mem_union,Finset.mem_filter,
    criticalBoundaryCircles]
  by_cases hp : DoubleMiddleBoundary p i
  · have hq := hdouble.mp hp
    simp only [hp,hq,ite_true,Finset.mem_insert,Finset.mem_singleton,Ne,hl,hr,hmem c d hcd]
  · have hq := mt hdouble.mpr hp
    simp only [hp,hq,ite_false,Finset.notMem_empty,Ne,hl,hr,hmem c d hcd]

/-- The saved source support is determined by local middle circles and
already initialized S trees. Global target addresses are counted separately. -/
theorem raw_reference_support_eq_of_local_supports {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (S : Finset (Fin k))
    (hSp : ∀ i, i ∈ S ↔ MiddleBlockStep p i) (hSq : ∀ i, i ∈ S ↔ MiddleBlockStep q i)
    (htrees : ∀ i ∈ S, ts i = us i)
    (hcircles : ∀ i ∈ S, (middleCircles p i).image Fin.val = (middleCircles q i).image Fin.val) :
    (criticalReferenceSlots p).image rawSlot = (criticalReferenceSlots q).image rawSlot := by
  have hsub (ts us : Fin k → Quantitative.DerivationTree)
      (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
      (hSp : ∀ i, i ∈ S ↔ MiddleBlockStep p i) (hSq : ∀ i, i ∈ S ↔ MiddleBlockStep q i)
      (htrees : ∀ i ∈ S, ts i = us i)
      (hcircles : ∀ i ∈ S, (middleCircles p i).image Fin.val = (middleCircles q i).image Fin.val) :
      (criticalReferenceSlots p).image rawSlot ⊆ (criticalReferenceSlots q).image rawSlot := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hS,hc⟩ := (Finset.mem_filter.mp ha).2
    have hi := (hSp a.1.1).mpr hS
    obtain ⟨b,hab⟩ := rawSlot_exists_of_local_tree_eq ts us a (htrees _ hi)
    have hblock : a.1.1 = b.1.1 := congrArg Prod.fst hab
    have hcircle : a.1.2.2.val = b.1.2.2.val := congrArg (fun z : RawSlot k => z.2.2.1) hab
    have hb : b ∈ criticalReferenceSlots q := by
      rcases a with ⟨⟨i,⟨r,c⟩⟩,n⟩
      rcases b with ⟨⟨j,⟨r',c'⟩⟩,n'⟩
      change i = j at hblock
      subst j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hSq i).mp hi,(referenceCircle_mem_iff_of_local_tree ts us p q i
          (htrees i hi) (hcircles i hi) c c' hcircle).mp hc⟩
    exact Finset.mem_image.mpr ⟨b,hb,hab.symm⟩
  exact Finset.Subset.antisymm (hsub ts us p q hSp hSq htrees hcircles)
    (hsub us ts q p hSq hSp (fun i hi => (htrees i hi).symm)
      (fun i hi => (hcircles i hi).symm))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
