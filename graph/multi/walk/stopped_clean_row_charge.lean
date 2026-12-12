import graph.multi.walk.clean.open_writer_boundary
import graph.multi.walk.clean.stopped_last
import graph.finite.quotient.singleton_sector_counts

/-!
# Stopped clean row charge

This module collects the following parts, each in its own section:

- `adjacent_clean_good_end`: Actual neighboring clean cells supply all four slots at their common interior row. The existing genuine nonsingleton domain excludes both input and receiver returns, so a true R2 row gives an actual s
- `stopped_clean_row_charge`: Each actual forward stopped clean-clean adjacency has a distinct physical row, and that row is genuinely nonregular. Nonsingleton rows therefore pay the whole stopped-adjacency carrier by three contin
-/

/-! ## `adjacent_clean_good_end` -/

section

/-! Actual neighboring clean cells supply all four slots at their common
interior row. The existing genuine nonsingleton domain excludes both
input and receiver returns, so a true R2 row gives an actual strand step. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec)
variable {F R I : Type} [Fintype R] [Fintype I]

 omit [Fintype R] [Fintype I] in
 theorem chronologicalNeighbor_slot_covers (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (a b : Edge l) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a t=some b)
    (z : GlobalSlots (degree r l)) (hz : factorRow α l z.1=endpointRow l a t) :
    (∃u : Fin 2,z=gramSlot r l a u t) ∨
      (∃u : Fin 2,z=gramSlot r l b u t.rev) := by
  have hs:=gramChronologicalNeighbor_spec l a b t hn
  rcases a with ⟨i,e⟩
  rcases b with ⟨j,f⟩
  have hc : j=i:=hs.1
  subst j
  fin_cases t
  · have hef : f.val+1=e.val:=by
      have hh:=hs.2
      change (if (0 : Fin 2)=0 then f.val+1=e.val else f.val=e.val+1) at hh
      simpa only [ite_true] using hh
    have hrow : (endpointRow l (⟨i,e⟩ : Edge l) 0 : Row R I l)=.inr ⟨i,f.succ⟩:=by
      apply congrArg (fun q : Fin (l i+1)=>(Sum.inr (⟨i,q⟩ : WalkRow l) : Row R I l))
      exact Fin.ext hef.symm
    have hz':=hz.trans hrow
    rcases adjacent_gram_slot_covers r α l i f e hef z hz' with ⟨u,hu⟩|⟨u,hu⟩
    · exact Or.inr ⟨u,hu⟩
    · exact Or.inl ⟨u,hu⟩
  · have hef : e.val+1=f.val:=by
      have hh : f.val=e.val+1:=by
        have hh:=hs.2
        change (if (1 : Fin 2)=0 then f.val+1=e.val else f.val=e.val+1) at hh
        simpa only [show (1 : Fin 2)≠0 by decide,ite_false] using hh
      exact hh.symm
    change factorRow α l z.1=.inr ⟨i,e.succ⟩ at hz
    exact adjacent_gram_slot_covers r α l i e f hef z hz

 omit [Fintype R] [Fintype I] in
 theorem cleanAdjacentEnd_noReturn (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P)
    (a b : CleanEdge r l P) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val) :
    CleanCellEndNoReturn r α l P (a,t) := by
  intro z hz
  have hrow : (endpointRow l b.val t.rev : Row R I l)=endpointRow l a.val t:=
    (chronologicalNeighbor_endpointRow l a.val b.val t hn).symm
  rcases chronologicalNeighbor_slot_covers r α l a.val b.val t hn z hz with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [cleanCellData_mates,gramSlot_row]
    exact cleanCellEndRow_mate_ne_of_noSingleton r α l P hrows (a,t)
  · rw [cleanCellData_mates,gramSlot_row]
    intro he
    have hh : cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P (b,t.rev))=
        cleanCellEndRow (R:=R) r l P (b,t.rev):=he.trans hrow.symm
    exact cleanCellEndRow_mate_ne_of_noSingleton r α l P hrows (b,t.rev) hh

 theorem cleanGoodEnd_of_adjacent_clean_row_two (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P)
    (a b : CleanEdge r l P) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val)
    (hcard : (quotientPhysicalSupport (rowSetoid r α l P)
      (Quotient.mk _ (cleanCellEndRow (R:=R) r l P (a,t)))).card=2) :
    CleanGoodEnd r α l P (a,t) := by
  have hregular : CleanCellEndRegular r α l P (a,t):=
    ⟨hcard,cleanCellEndRow_mate_ne_of_noSingleton r α l P hrows (a,t)⟩
  have hinput:=cleanAdjacentEnd_noReturn r α l P hrows a b t hn
  have hp:=clean_cell_neighbor_partners r α l P a b t hn hregular hinput
  have hreceiver:=cleanAdjacentEnd_noReturn r α l P hrows
    (cleanMate r l P a) (cleanMate r l P b) ((cleanCellData r l P a).2 t) hp.1
  exact ⟨hregular,hinput,hreceiver⟩

 theorem stopped_clean_adjacency_nonregular (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P)
    (a b : CleanEdge r l P) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val)
    (hs : ¬CleanStrandStep r α l P a b) :
    (quotientPhysicalSupport (rowSetoid r α l P)
      (Quotient.mk _ (cleanCellEndRow (R:=R) r l P (a,t)))).card≠2 := by
  intro hcard
  exact hs (Or.inl ⟨t,cleanGoodEnd_of_adjacent_clean_row_two r α l P hrows a b t hn hcard,hn⟩)

#check @cleanAdjacentEnd_noReturn
#check @cleanGoodEnd_of_adjacent_clean_row_two
#check @stopped_clean_adjacency_nonregular
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `stopped_clean_row_charge` -/

section

/-! Each actual forward stopped clean-clean adjacency has a distinct
physical row, and that row is genuinely nonregular. Nonsingleton rows
therefore pay the whole stopped-adjacency carrier by three continuation
units per excess cell. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype R] [Fintype I] in
abbrev ForwardStoppedClean (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) :=
  {a : CleanEdge r l P // ∃b : CleanEdge r l P,
    gramChronologicalNeighbor l a.val 1=some b.val ∧¬CleanStrandStep r α l P a b}

 theorem rowSupport_card_ge_two_of_noSingleton (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P)
    (v : Row R I l) :
    2≤(quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v)).card := by
  obtain ⟨w,hw,hrel⟩:=hrows v
  have hv : v∈quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hwm : w∈quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hrel⟩
  exact Finset.one_lt_card.mpr ⟨v,hv,w,hwm,hw.symm⟩

 omit [Fintype R] [Fintype I] in
 theorem endpointRow_one_injective (l : I→ℕ) :
    Function.Injective (fun a : Edge l=>(endpointRow l a 1 : Row R I l)) := by
  intro a b hab
  have hc : a.1=b.1:=Option.some.inj (congrArg (fun v : Row R I l=>
    match v with | .inl _=>none | .inr q=>some q.1) hab)
  rcases a with ⟨i,e⟩
  rcases b with ⟨j,f⟩
  change i=j at hc
  subst j
  have hp:=congrArg (fun v : Row R I l=>match v with | .inl _=>0 | .inr q=>q.2.val) hab
  apply congrArg (Sigma.mk i)
  apply Fin.ext
  change e.val+1=f.val+1 at hp
  omega

noncomputable def forwardStoppedRowEmbedding (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P) :
    ForwardStoppedClean r α l P↪
      {v : Row R I l // (quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v)).card≠2} where
  toFun a:=⟨endpointRow l a.val.val 1,by
    obtain ⟨b,hn,hs⟩:=a.property
    exact stopped_clean_adjacency_nonregular r α l P hrows a.val b 1 hn hs⟩
  inj':=by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact endpointRow_one_injective l (congrArg Subtype.val hab)

 theorem forwardStoppedClean_card_le (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P) :
    Nat.card (ForwardStoppedClean r α l P)≤3*quotientContinuationCost (rowSetoid r α l P) := by
  let E:=forwardStoppedRowEmbedding r α l P hrows
  let : Fintype (ForwardStoppedClean r α l P):=Fintype.ofFinite _
  let S : Finset (Row R I l):=Finset.univ.filter (fun v=>
    (quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v)).card≠2)
  have hc : Nat.card {v : Row R I l //
      (quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v)).card≠2}=S.card:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hb:=QuotientNormalCut.nonregularRows_card_le_of_no_singletons (rowSetoid r α l P)
    (rowSupport_card_ge_two_of_noSingleton r α l P hrows)
  exact (Nat.card_le_card_of_injective E E.injective).trans (hc.trans_le hb)

#check @forwardStoppedRowEmbedding
#check @forwardStoppedClean_card_le
end EllipsoidFitting.Graph.MultiWalkSource

end
