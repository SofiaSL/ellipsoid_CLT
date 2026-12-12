import graph.stationary.source_leading_interval_hereditary
import graph.vertical.root.pair.independent.gap_builder
import graph.stationary.source_singleton_containing_slots
import graph.vertical.root.pair.chronological

/-!
# Source maximal forest gap arrays

This module collects the following parts, each in its own section:

- `source_native_gap_raw`: Independent native all-M arrays act on arbitrary stationary source raw words. Only the genuine local leading minima are stored. The old source factors and every Hermite ordinal are retained literally.
- `source_maximal_forest_gap_arrays`: Every nonempty computed gap is exactly one actual maximal leading interval. Thus the full native gap array is computed from the original matching, including empty M0 gaps, without addresses or selecto
-/

/-! ## `source_native_gap_raw` -/

section

/-! Independent native all-M arrays act on arbitrary stationary source
raw words. Only the genuine local leading minima are stored. The old
source factors and every Hermite ordinal are retained literally. -/

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n N : ℕ}

 theorem rawLengthCast_mate (dgr : F → ℕ) (h : n=N) (P : RawPairing dgr n)
    (z : GlobalSlots (degree dgr n)) :
    (rawLengthCast dgr h P).val (slotLengthEquiv dgr h z)=slotLengthEquiv dgr h (P.val z):=by cases h;rfl

 theorem length_comp (n total head : ℕ) (h : head ≤ total) :
    (n+head)+(total-head)=n+total:=by omega

noncomputable def leadingRawGraft (dgr : F → ℕ) (n : ℕ) (p : Fin (n+1)) :
    (t : ℕ) → GramRootedLeadingWord t → RawPairing dgr n → RawPairing dgr (n+t)
  | 0,_,P=>rawLengthCast dgr (Nat.add_zero n).symm P
  | _t+1,Q,P=>rawInsert dgr p (gramMinimalConfigurationRaw Q.val) P

noncomputable def leadingRawOldSlots (dgr : F → ℕ) (n : ℕ) (p : Fin (n+1)) :
    (t : ℕ) → GramRootedLeadingWord t → GlobalSlots (degree dgr n) ↪ GlobalSlots (degree dgr (n+t))
  | 0,_=>(slotLengthEquiv dgr (Nat.add_zero n).symm).toEmbedding
  | t+1,_=>Function.Embedding.inl.trans (StationaryGramSource.slotEquiv (t:=t+1) dgr p).toEmbedding

 theorem leadingRawGraft_old_mate (dgr : F → ℕ) (n : ℕ) (p : Fin (n+1))
    (t : ℕ) (Q : GramRootedLeadingWord t) (P : RawPairing dgr n) (z : GlobalSlots (degree dgr n)) :
    (leadingRawGraft dgr n p t Q P).val (leadingRawOldSlots dgr n p t Q z)=
      leadingRawOldSlots dgr n p t Q (P.val z):=by
  cases t with
  | zero=>exact rawLengthCast_mate dgr (Nat.add_zero n).symm P z
  | succ t=>exact rawInsert_old dgr p (gramMinimalConfigurationRaw Q.val) P z

 theorem leadingRawGraft_gramProper_iff (dgr : F → ℕ) (fc : F → C) (U : Setoid C)
    (n : ℕ) (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t) (P : RawPairing dgr n) :
    GramProper dgr fc U (leadingRawGraft dgr n p t Q P) ↔ GramProper dgr fc U P:=by
  cases t with
  | zero=>exact gramProper_rawLengthCast_iff dgr fc U (Nat.add_zero n).symm P
  | succ t=>exact leading_rawInsert_gramProper_iff dgr fc U p Q P

noncomputable def leadingRawGapArrayInsert (dgr : F → ℕ) :
    (g total n : ℕ) → g ≤ n+1 → IndependentLeadingGapArray g total → RawPairing dgr n → RawPairing dgr (n+total)
  | 0,0,n,_,_,P=>rawLengthCast dgr (Nat.add_zero n).symm P
  | 0,total+1,_,_,Q,_=>nomatch Q
  | g+1,total,n,hg,Q,P=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let R:=leadingRawGraft dgr n p Q.1.val Q.2.1 P
    rawLengthCast dgr (length_comp n total Q.1.val (by have h:=Q.1.isLt;omega))
      (leadingRawGapArrayInsert dgr g (total-Q.1.val) (n+Q.1.val) (by omega) Q.2.2 R)

noncomputable def leadingArrayOldSlots (dgr : F → ℕ) :
    (g total n : ℕ) → g ≤ n+1 → IndependentLeadingGapArray g total → GlobalSlots (degree dgr n) ↪ GlobalSlots (degree dgr (n+total))
  | 0,0,n,_,_=>(slotLengthEquiv dgr (Nat.add_zero n).symm).toEmbedding
  | 0,total+1,_,_,Q=>nomatch Q
  | g+1,total,n,hg,Q=>
    let p : Fin (n+1):=⟨g,by omega⟩
    (leadingRawOldSlots dgr n p Q.1.val Q.2.1).trans
      ((leadingArrayOldSlots dgr g (total-Q.1.val) (n+Q.1.val) (by omega) Q.2.2).trans
        (slotLengthEquiv dgr (length_comp n total Q.1.val (by have h:=Q.1.isLt;omega))).toEmbedding)

 theorem leadingRawGapArrayInsert_old_mate (dgr : F → ℕ) (g total n : ℕ) (hg : g ≤ n+1)
    (Q : IndependentLeadingGapArray g total) (P : RawPairing dgr n) (z : GlobalSlots (degree dgr n)) :
    (leadingRawGapArrayInsert dgr g total n hg Q P).val (leadingArrayOldSlots dgr g total n hg Q z)=
      leadingArrayOldSlots dgr g total n hg Q (P.val z):=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>exact rawLengthCast_mate dgr (Nat.add_zero n).symm P z
    | succ total=>exact Empty.elim Q
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let h:=length_comp n total Q.1.val (by have h:=Q.1.isLt;omega)
    let R:=leadingRawGraft dgr n p Q.1.val Q.2.1 P
    let E:=leadingRawOldSlots dgr n p Q.1.val Q.2.1
    let hg' : g ≤ n+Q.1.val+1:=by omega
    let A:=leadingRawGapArrayInsert dgr g (total-Q.1.val) (n+Q.1.val) hg' Q.2.2 R
    let H:=leadingArrayOldSlots dgr g (total-Q.1.val) (n+Q.1.val) hg' Q.2.2
    change (rawLengthCast dgr h A).val (slotLengthEquiv dgr h (H (E z)))=
      slotLengthEquiv dgr h (H (E (P.val z)))
    exact (rawLengthCast_mate dgr h A (H (E z))).trans
      ((congrArg (slotLengthEquiv dgr h) (ih (total-Q.1.val) (n+Q.1.val) hg' Q.2.2 R (E z))).trans
        (congrArg (fun w=>slotLengthEquiv dgr h (H w)) (leadingRawGraft_old_mate dgr n p Q.1.val Q.2.1 P z)))

 theorem leadingRawGapArrayInsert_gramProper_iff (dgr : F → ℕ) (fc : F → C) (U : Setoid C)
    (g total n : ℕ) (hg : g ≤ n+1) (Q : IndependentLeadingGapArray g total) (P : RawPairing dgr n) :
    GramProper dgr fc U (leadingRawGapArrayInsert dgr g total n hg Q P) ↔ GramProper dgr fc U P:=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>exact gramProper_rawLengthCast_iff dgr fc U (Nat.add_zero n).symm P
    | succ total=>exact Empty.elim Q
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let h:=length_comp n total Q.1.val (by have h:=Q.1.isLt;omega)
    change GramProper dgr fc U (rawLengthCast dgr h _ ) ↔ _
    rw [gramProper_rawLengthCast_iff]
    exact (ih (total-Q.1.val) (n+Q.1.val) (by omega) Q.2.2
      (leadingRawGraft dgr n p Q.1.val Q.2.1 P)).trans
        (leadingRawGraft_gramProper_iff dgr fc U n p Q.1.val Q.2.1 P)

 theorem leadingRawGapArrayInsert_old_injective (dgr : F → ℕ) (g total n : ℕ) (hg : g ≤ n+1)
    (Q : IndependentLeadingGapArray g total) : Function.Injective (leadingRawGapArrayInsert dgr g total n hg Q):=by
  intro P R h
  apply Wick.Pairing.ext
  intro z
  apply (leadingArrayOldSlots dgr g total n hg Q).injective
  have hp:=leadingRawGapArrayInsert_old_mate dgr g total n hg Q P z
  have hr:=leadingRawGapArrayInsert_old_mate dgr g total n hg Q R z
  rw [h] at hp
  exact hp.symm.trans hr

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_maximal_forest_gap_arrays` -/

section

/-! Every nonempty computed gap is exactly one actual maximal leading
interval. Thus the full native gap array is computed from the original
matching, including empty M0 gaps, without addresses or selector data. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
open VerticalRootPairGramWick.ProtectedFreeEar
variable {F C : Type} {n : ℕ}
section Actual
variable (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (P : RawPairing dgr n) (hp : GramProper dgr fc V P)

 theorem maximal_stop_not_removed (I : MaximalSite dgr fc V P hp) (hs : I.val.stop < n) :
    ¬Removed dgr fc V P hp (gramSlot dgr ⟨I.val.stop,hs⟩ 0):=by
  intro h
  obtain ⟨J,hJs,hJt⟩:=(removed_gramSlot_iff dgr fc V P hp ⟨I.val.stop,hs⟩ 0).mp h
  change J.val.start ≤ I.val.stop at hJs
  change I.val.stop < J.val.stop at hJt
  have hne : I.val≠J.val:=by intro he;rw [←he] at hJt;exact Nat.lt_irrefl _ hJt
  have hsep:=maximal_leading_separated dgr fc V P hp I.val J.val I.property J.property
    (Subsingleton.elim _ _) hne
  have hpos:=I.val.2.property
  change I.val.start < I.val.stop at hpos
  rcases hsep with hsep|hsep <;> omega

 theorem maximal_edges_same_gap (I : MaximalSite dgr fc V P hp) (e f : Fin n)
    (he : I.val.start ≤ e.val) (he' : e.val < I.val.stop)
    (hf : I.val.start ≤ f.val) (hf' : f.val < I.val.stop) :
    chronologicalGap (forestRetainedEmbedding dgr fc V P hp).toEmbedding e=
      chronologicalGap (forestRetainedEmbedding dgr fc V P hp).toEmbedding f:=by
  apply (chronologicalGap_eq_iff _ e f).mpr
  intro a
  have hn:=(forestRetainedEmbedding_range_iff dgr fc V P hp
    (forestRetainedEmbedding dgr fc V P hp a)).mp ⟨a,rfl⟩
  have hout : ¬(I.val.start ≤ (forestRetainedEmbedding dgr fc V P hp a).val ∧
      (forestRetainedEmbedding dgr fc V P hp a).val < I.val.stop):=by
    intro h
    exact hn ((removed_gramSlot_iff dgr fc V P hp _ 0).mpr ⟨I,h⟩)
  change (forestRetainedEmbedding dgr fc V P hp a).val < e.val ↔ 
    (forestRetainedEmbedding dgr fc V P hp a).val < f.val
  omega

noncomputable def maximalGapAt (I : MaximalSite dgr fc V P hp) :
    Fin (forestResidualLength dgr fc V P hp+1):=
  chronologicalGap (forestRetainedEmbedding dgr fc V P hp).toEmbedding
    ⟨I.val.start,by
      have hs:=I.val.2.property
      have ht:=I.val.2.val.2.isLt
      change I.val.start < I.val.stop at hs
      change I.val.stop < n+1 at ht
      omega⟩

 theorem maximalGapAt_eq_of_mem (I : MaximalSite dgr fc V P hp) (e : Fin n)
    (he : I.val.start ≤ e.val) (he' : e.val < I.val.stop) :
    chronologicalGap (forestRetainedEmbedding dgr fc V P hp).toEmbedding e=
      maximalGapAt dgr fc V P hp I:=by
  apply maximal_edges_same_gap dgr fc V P hp I e _ he he' (le_refl _)
  exact I.val.2.property

private theorem maximalGapAt_ne_of_stop_lt (I J : MaximalSite dgr fc V P hp)
    (hs : I.val.stop < J.val.start) : maximalGapAt dgr fc V P hp I≠maximalGapAt dgr fc V P hp J:=by
  intro hgap
  have hpJ:=J.val.2.property
  have ht:=J.val.2.val.2.isLt
  change J.val.start < J.val.stop at hpJ
  change J.val.stop < n+1 at ht
  have his : I.val.stop < n:=by omega
  obtain ⟨a,ha⟩:=(forestRetainedEmbedding_range_iff dgr fc V P hp ⟨I.val.stop,his⟩).mpr
    (maximal_stop_not_removed dgr fc V P hp I his)
  have hv : (forestRetainedEmbedding dgr fc V P hp a).val=I.val.stop:=congrArg Fin.val ha
  have hiff:=(chronologicalGap_eq_iff (forestRetainedEmbedding dgr fc V P hp).toEmbedding _ _).mp hgap a
  change (forestRetainedEmbedding dgr fc V P hp a).val < I.val.start ↔ 
    (forestRetainedEmbedding dgr fc V P hp a).val < J.val.start at hiff
  have hi:=I.val.2.property
  change I.val.start < I.val.stop at hi
  omega

 theorem maximalGapAt_injective : Function.Injective (maximalGapAt dgr fc V P hp):=by
  intro I J hgap
  apply Subtype.ext
  by_contra hne
  rcases maximal_leading_separated dgr fc V P hp I.val J.val I.property J.property
    (Subsingleton.elim _ _) hne with hs|hs
  · exact maximalGapAt_ne_of_stop_lt dgr fc V P hp I J hs hgap
  · exact maximalGapAt_ne_of_stop_lt dgr fc V P hp J I hs hgap.symm

 theorem mem_maximalGap_iff (I : MaximalSite dgr fc V P hp) (e : Fin n) :
    e∈chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding
      (maximalGapAt dgr fc V P hp I) ↔ I.val.start ≤ e.val ∧ e.val < I.val.stop:=by
  rw [mem_chronologicalGapEdges]
  constructor
  · rintro ⟨hn,hgap⟩
    have hr : Removed dgr fc V P hp (gramSlot dgr e 0):=by
      by_contra hr
      exact hn ((forestRetainedEmbedding_range_iff dgr fc V P hp e).mpr hr)
    obtain ⟨J,hJs,hJt⟩:=(removed_gramSlot_iff dgr fc V P hp e 0).mp hr
    have hjgap:=maximalGapAt_eq_of_mem dgr fc V P hp J e hJs hJt
    have hij:=maximalGapAt_injective dgr fc V P hp (hgap.symm.trans hjgap)
    subst J
    exact ⟨hJs,hJt⟩
  · rintro ⟨hs,ht⟩
    refine ⟨?_,maximalGapAt_eq_of_mem dgr fc V P hp I e hs ht⟩
    intro he
    exact ((forestRetainedEmbedding_range_iff dgr fc V P hp e).mp he)
      ((removed_gramSlot_iff dgr fc V P hp e 0).mpr ⟨I,hs,ht⟩)

 theorem exists_unique_maximal_at_nonempty_gap (j : Fin (forestResidualLength dgr fc V P hp+1))
    (hj : (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).Nonempty) :
    ∃!I : MaximalSite dgr fc V P hp,maximalGapAt dgr fc V P hp I=j:=by
  obtain ⟨e,he⟩:=hj
  obtain ⟨hn,hgap⟩:=(mem_chronologicalGapEdges _ j e).mp he
  have hr : Removed dgr fc V P hp (gramSlot dgr e 0):=by
    by_contra hr
    exact hn ((forestRetainedEmbedding_range_iff dgr fc V P hp e).mpr hr)
  obtain ⟨I,hs,ht⟩:=(removed_gramSlot_iff dgr fc V P hp e 0).mp hr
  have hi : maximalGapAt dgr fc V P hp I=j:=
    (maximalGapAt_eq_of_mem dgr fc V P hp I e hs ht).symm.trans hgap
  refine ⟨I,hi,?_⟩
  intro J hj
  exact maximalGapAt_injective dgr fc V P hp (hj.trans hi.symm)

noncomputable def maximalGapEdgeEquiv (I : MaximalSite dgr fc V P hp) :
    Fin I.val.length≃{e : Fin n // e∈chronologicalGapEdges
      (forestRetainedEmbedding dgr fc V P hp).toEmbedding (maximalGapAt dgr fc V P hp I)}:=
  Equiv.ofBijective (fun a=>⟨edge I.val a,(mem_maximalGap_iff dgr fc V P hp I _).mpr ⟨by
    change I.val.start ≤ I.val.start+a.val;omega,by
    have h:=start_add_length I.val;have ha:=a.isLt
    change I.val.start+a.val < I.val.stop;omega⟩⟩) (by
    constructor
    · intro a b h
      apply Fin.ext
      have he:=congrArg (fun z : {e : Fin n // e∈chronologicalGapEdges
        (forestRetainedEmbedding dgr fc V P hp).toEmbedding (maximalGapAt dgr fc V P hp I)}=>z.val.val) h
      change I.val.start+a.val=I.val.start+b.val at he
      omega
    · rintro ⟨e,he⟩
      obtain ⟨hs,ht⟩:=(mem_maximalGap_iff dgr fc V P hp I e).mp he
      have hlen:=start_add_length I.val
      refine ⟨⟨e.val-I.val.start,by omega⟩,?_⟩
      apply Subtype.ext
      apply Fin.ext
      change I.val.start+(e.val-I.val.start)=e.val
      omega)

 theorem maximalGapAt_length (I : MaximalSite dgr fc V P hp) : I.val.length=
    (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding
      (maximalGapAt dgr fc V P hp I)).card:=by
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr (maximalGapEdgeEquiv dgr fc V P hp I)

 theorem maximalGapAt_boundaries (I : MaximalSite dgr fc V P hp) :
    (retainedPositionMap (forestRetainedEmbedding dgr fc V P hp).toEmbedding
      (maximalGapAt dgr fc V P hp I)).val=I.val.start ∧
    (chronologicalGapRight (forestRetainedEmbedding dgr fc V P hp)
      (maximalGapAt dgr fc V P hp I)).val=I.val.stop:=by
  let E:=forestRetainedEmbedding dgr fc V P hp
  let j:=maximalGapAt dgr fc V P hp I
  have hcard : (chronologicalGapEdges E.toEmbedding j).card=I.val.length:=
    (maximalGapAt_length dgr fc V P hp I).symm
  have hlen:=start_add_length I.val
  have hpos:=I.val.length_pos
  have hstop:=I.val.2.val.2.isLt
  change I.val.stop < n+1 at hstop
  have hstart : I.val.start < n:=by omega
  let e : Fin n:=⟨I.val.start,hstart⟩
  have he : e∈chronologicalGapEdges E.toEmbedding j:=
    (mem_maximalGap_iff dgr fc V P hp I e).mpr ⟨le_refl _,I.val.2.property⟩
  have hb:=(mem_chronologicalGapEdges_iff_boundaries E j e).mp he
  have hc:=chronologicalGapEdges_card_eq_boundaries E j
  have hright : (retainedPositionMap E.toEmbedding j).val < (chronologicalGapRight E j).val:=by omega
  have hr:= (chronologicalGapRight E j).isLt
  let a : Fin n:=⟨(retainedPositionMap E.toEmbedding j).val,by omega⟩
  have ha : a∈chronologicalGapEdges E.toEmbedding j:=
    (mem_chronologicalGapEdges_iff_boundaries E j a).mpr ⟨le_refl _,hright⟩
  have hleft:=(mem_maximalGap_iff dgr fc V P hp I a).mp ha
  change I.val.start ≤ (retainedPositionMap E.toEmbedding j).val ∧ _ at hleft
  change (retainedPositionMap E.toEmbedding j).val ≤ I.val.start ∧ _ at hb
  change (retainedPositionMap E.toEmbedding j).val=I.val.start ∧
    (chronologicalGapRight E j).val=I.val.stop
  have hleftEq : (retainedPositionMap E.toEmbedding j).val=I.val.start:=
    Nat.le_antisymm hb.1 hleft.1
  refine ⟨hleftEq,?_⟩
  rw [hleftEq] at hc hright
  omega

noncomputable def maximalAtGap (j : Fin (forestResidualLength dgr fc V P hp+1))
    (hj : (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).Nonempty) :
    MaximalSite dgr fc V P hp:=Classical.choose (exists_unique_maximal_at_nonempty_gap dgr fc V P hp j hj)

 theorem maximalAtGap_spec (j : Fin (forestResidualLength dgr fc V P hp+1))
    (hj : (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).Nonempty) :
    maximalGapAt dgr fc V P hp (maximalAtGap dgr fc V P hp j hj)=j:=
  (Classical.choose_spec (exists_unique_maximal_at_nonempty_gap dgr fc V P hp j hj)).1

noncomputable def leadingWordOfPositive : {t : ℕ} → 0 < t → GramZeroDefectSlice t → GramRootedLeadingWord t
  | 0,h,_=>False.elim (Nat.lt_irrefl 0 h)
  | _+1,_,Q=>Q

noncomputable def forestGapWord (j : Fin (forestResidualLength dgr fc V P hp+1)) :
    Σt : ℕ,GramRootedLeadingWord t:=
  if hj : (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).Nonempty then
    let I:=maximalAtGap dgr fc V P hp j hj
    ⟨I.val.length,leadingWordOfPositive I.val.length_pos (maximalLocalLeading dgr fc V P hp I)⟩
  else ⟨0,()⟩

 theorem forestGapWord_at_maximal (I : MaximalSite dgr fc V P hp) :
    forestGapWord dgr fc V P hp (maximalGapAt dgr fc V P hp I)=
      ⟨I.val.length,leadingWordOfPositive I.val.length_pos (maximalLocalLeading dgr fc V P hp I)⟩:=by
  have hn : (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding
      (maximalGapAt dgr fc V P hp I)).Nonempty:=by
    apply Finset.card_pos.mp
    rw [←maximalGapAt_length]
    exact I.val.length_pos
  have hI : maximalAtGap dgr fc V P hp (maximalGapAt dgr fc V P hp I) hn=I:=
    maximalGapAt_injective dgr fc V P hp (maximalAtGap_spec dgr fc V P hp _ hn)
  simp only [forestGapWord,dite_eq_left hn]
  exact congrArg (fun J : MaximalSite dgr fc V P hp =>
    (⟨J.val.length,leadingWordOfPositive J.val.length_pos (maximalLocalLeading dgr fc V P hp J)⟩ :
      Σt : ℕ,GramRootedLeadingWord t)) hI

 theorem forestGapWord_length (j : Fin (forestResidualLength dgr fc V P hp+1)) :
    (forestGapWord dgr fc V P hp j).1=
      (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).card:=by
  by_cases hj : (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).Nonempty
  · have he:=maximalGapAt_length dgr fc V P hp (maximalAtGap dgr fc V P hp j hj)
    rw [maximalAtGap_spec] at he
    simpa only [forestGapWord,dite_eq_left hj] using he
  · have he : (chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).card=0:=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hj)
    simp only [forestGapWord,dite_eq_right hj]
    exact he.symm

 theorem forestGapWord_sum : (∑j,(forestGapWord dgr fc V P hp j).1)=n-forestResidualLength dgr fc V P hp:=by
  calc
    (∑j,(forestGapWord dgr fc V P hp j).1)=
      ∑j,(chronologicalGapEdges (forestRetainedEmbedding dgr fc V P hp).toEmbedding j).card:=by
        apply Finset.sum_congr rfl
        intro j _
        exact forestGapWord_length dgr fc V P hp j
    _=n-forestResidualLength dgr fc V P hp:=chronologicalGap_total_eq_sub (forestRetainedEmbedding dgr fc V P hp)

noncomputable def forestNativeGapArray : IndependentLeadingGapArray (forestResidualLength dgr fc V P hp+1)
    (n-forestResidualLength dgr fc V P hp):=
  independentLeadingGapBuild _ _ (forestGapWord dgr fc V P hp) (forestGapWord_sum dgr fc V P hp)

 theorem forestNativeGapArray_lookup (j : Fin (forestResidualLength dgr fc V P hp+1)) :
    independentLeadingGapLookup (forestNativeGapArray dgr fc V P hp) j=forestGapWord dgr fc V P hp j:=
  independentLeadingGapLookup_build _ _ _ _ j

end Actual
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end
