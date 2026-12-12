import graph.multi.walk.stopped_clean_row_charge
import graph.multi.walk.clean.length_profile
import graph.multi.walk.clean.full_signed_family
import graph.vertical.root.pair.residual.state_original_domain

/-!
# Terminal size bound

This module collects the following parts, each in its own section:

- `strand_start_code`: The least ORIGINAL edge of each actual clean strand is recovered from one genuine walk start, dirty predecessor, or stopped clean-clean adjacency. The code is constructed from the raw diagram, with no
- `terminal_size_bound`: Genuine maximal-strand counting from the original least-edge code. The complete actual terminal is bounded by dirty cells, original walk boundaries and physical row continuation. No terminal-size prem
-/

/-! ## `strand_start_code` -/

section

/-! The least ORIGINAL edge of each actual clean strand is recovered from
one genuine walk start, dirty predecessor, or stopped clean-clean adjacency.
The code is constructed from the raw diagram, with no component-count premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]
section Code
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
noncomputable local instance unique_multi_walk_clean_strand_start_code_1  : Fintype (CleanEdge r l P):=Fintype.ofFinite _

noncomputable def cleanStrandFirstEdge (q : CleanStrandClass r α l P) : CleanEdge r l P:=
  (AdjacentComponent.lowerVertex (CleanStrandStep r α l P) (cleanStrandPosition r l P) q.out).val

 theorem cleanStrandFirstEdge_class (q : CleanStrandClass r α l P) :
    Quotient.mk (cleanStrandSetoid r α l P) (cleanStrandFirstEdge r α l P q)=q := by
  have hp:=(AdjacentComponent.lowerVertex (CleanStrandStep r α l P)
    (cleanStrandPosition r l P) q.out).property
  exact (Quotient.sound hp).symm.trans (Quotient.out_eq q)

 theorem cleanStrandFirstEdge_min (q : CleanStrandClass r α l P)
    (a : CleanEdge r l P) (ha : Quotient.mk (cleanStrandSetoid r α l P) a=q) :
    (cleanStrandFirstEdge r α l P q).val.2.val≤ a.val.2.val := by
  have hr : (cleanStrandSetoid r α l P).r q.out a:=
    Quotient.exact ((Quotient.out_eq q).trans ha.symm)
  exact AdjacentComponent.lowerPosition_le (CleanStrandStep r α l P)
    (cleanStrandPosition r l P) q.out ⟨a,hr⟩

 theorem cleanStrandFirstEdge_injective : Function.Injective (cleanStrandFirstEdge r α l P) := by
  intro q s h
  exact (cleanStrandFirstEdge_class r α l P q).symm.trans
    ((congrArg (Quotient.mk (cleanStrandSetoid r α l P)) h).trans
      (cleanStrandFirstEdge_class r α l P s))

omit [Fintype I] in
private theorem edge_ext_copy_index {a b : Edge l} (hc : a.1=b.1)
    (hp : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨i,e⟩
  rcases b with ⟨j,f⟩
  change i=j at hc
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hp)

noncomputable def originalPredecessor (a : Edge l) (_ha : a.2.val≠0) : Edge l:=
  ⟨a.1,⟨a.2.val-1,by have hi:=a.2.isLt;omega⟩⟩

 omit [Fintype I] in
 theorem originalPredecessor_neighbor (a : Edge l) (ha : a.2.val≠0) :
    gramChronologicalNeighbor l (originalPredecessor l a ha) 1=some a := by
  let b:=originalPredecessor l a ha
  have hp : b.2.val+1=a.2.val:=by change a.2.val-1+1=a.2.val;omega
  have hlt : b.2.val+1< l b.1:=by rw [hp];exact a.2.isLt
  simp only [gramChronologicalNeighbor,show (1 : Fin 2)≠0 by decide,ite_false]
  split_ifs with h
  · apply congrArg some
    apply edge_ext_copy_index l
    · rfl
    · exact hp
  · exact (h hlt).elim

 theorem cleanStrandFirstEdge_predecessor_stopped (q : CleanStrandClass r α l P)
    (h0 : (cleanStrandFirstEdge r α l P q).val.2.val≠0)
    (hp : ∃b,CleanPartner r l P (originalPredecessor l (cleanStrandFirstEdge r α l P q).val h0) b) :
    ¬CleanStrandStep r α l P
      ⟨originalPredecessor l (cleanStrandFirstEdge r α l P q).val h0,hp⟩
      (cleanStrandFirstEdge r α l P q) := by
  intro hs
  let a : CleanEdge r l P:=⟨originalPredecessor l (cleanStrandFirstEdge r α l P q).val h0,hp⟩
  have hq : Quotient.mk (cleanStrandSetoid r α l P) a=q:=
    (Quotient.sound (Relation.EqvGen.rel _ _ hs)).trans (cleanStrandFirstEdge_class r α l P q)
  have hm:=cleanStrandFirstEdge_min r α l P q a hq
  change (cleanStrandFirstEdge r α l P q).val.2.val≤
    (cleanStrandFirstEdge r α l P q).val.2.val-1 at hm
  omega

abbrev CleanStrandStartCode:=I⊕(DirtyEdge r l P⊕ForwardStoppedClean r α l P)

noncomputable def cleanStrandStartCode (q : CleanStrandClass r α l P) : CleanStrandStartCode r α l P:=
  let a:=cleanStrandFirstEdge r α l P q
  if h0 : a.val.2.val=0 then Sum.inl a.val.1 else
    let b:=originalPredecessor l a.val h0
    if hp : ∃c,CleanPartner r l P b c then
      Sum.inr (Sum.inr ⟨⟨b,hp⟩,⟨a,originalPredecessor_neighbor l a.val h0,
        cleanStrandFirstEdge_predecessor_stopped r α l P q h0 hp⟩⟩)
    else Sum.inr (Sum.inl ⟨b,hp⟩)

def cleanStartCodeCoordinates : CleanStrandStartCode r α l P→ I×ℕ
  | .inl b=>(b,0)
  | .inr (.inl b)=>(b.val.1,b.val.2.val+1)
  | .inr (.inr b)=>(b.val.val.1,b.val.val.2.val+1)

 theorem cleanStrandStartCode_coordinates (q : CleanStrandClass r α l P) :
    ((cleanStrandFirstEdge r α l P q).val.1,(cleanStrandFirstEdge r α l P q).val.2.val)=
      cleanStartCodeCoordinates r α l P (cleanStrandStartCode r α l P q) := by
  unfold cleanStrandStartCode
  dsimp only
  split_ifs with h0 hp
  · exact Prod.ext rfl h0
  · apply Prod.ext
    · rfl
    · change (cleanStrandFirstEdge r α l P q).val.2.val=
        (cleanStrandFirstEdge r α l P q).val.2.val-1+1
      omega
  · apply Prod.ext
    · rfl
    · change (cleanStrandFirstEdge r α l P q).val.2.val=
        (cleanStrandFirstEdge r α l P q).val.2.val-1+1
      omega

 theorem cleanStrandStartCode_injective : Function.Injective (cleanStrandStartCode r α l P) := by
  intro q s hs
  have hq:=cleanStrandStartCode_coordinates r α l P q
  have ht:=cleanStrandStartCode_coordinates r α l P s
  have he : ((cleanStrandFirstEdge r α l P q).val.1,(cleanStrandFirstEdge r α l P q).val.2.val)=
      ((cleanStrandFirstEdge r α l P s).val.1,(cleanStrandFirstEdge r α l P s).val.2.val):=
    hq.trans ((congrArg (cleanStartCodeCoordinates r α l P) hs).trans ht.symm)
  apply cleanStrandFirstEdge_injective r α l P
  apply Subtype.ext
  exact edge_ext_copy_index l (congrArg Prod.fst he) (congrArg Prod.snd he)

end Code
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `terminal_size_bound` -/

section

/-! Genuine maximal-strand counting from the original least-edge code.
The complete actual terminal is bounded by dirty cells, original walk
boundaries and physical row continuation. No terminal-size premise or
independent source-label family is introduced. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

 theorem cleanStrandClass_card_le_dirty_row_charge (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P) :
    Nat.card (CleanStrandClass r α l P)≤ Fintype.card I+Nat.card (DirtyEdge r l P)+
      3*quotientContinuationCost (rowSetoid r α l P) := by
  have hb:=Nat.card_le_card_of_injective (cleanStrandStartCode r α l P)
    (cleanStrandStartCode_injective r α l P)
  simp only [CleanStrandStartCode,Nat.card_sum] at hb
  have hi : Nat.card I=Fintype.card I:=Nat.card_eq_fintype_card
  have hs:=forwardStoppedClean_card_le r α l P hrows
  omega

 theorem two_mul_cleanRunCount_le_dirty_row_charge (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P) :
    2*cleanRunCount r α l P≤ Fintype.card I+Nat.card (DirtyEdge r l P)+
      3*quotientContinuationCost (rowSetoid r α l P) := by
  have h:=cleanStrandClass_card_le_dirty_row_charge r α l P hrows
  rw [cleanStrandClass_card] at h
  exact h

 theorem two_mul_cleanRunLabels_le_dirty_row_charge (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (hrows : NoSingletonRows r α l P)
    {N : ℕ} (E : CleanRunLabels r α l P N) :
    2*N≤ Fintype.card I+Nat.card (DirtyEdge r l P)+
      3*quotientContinuationCost (rowSetoid r α l P) := by
  have h:=cleanStrandClass_card_le_dirty_row_charge r α l P hrows
  have hc : Nat.card (CleanStrandClass r α l P)=2*N:=
    (Nat.card_congr E.val).trans (by simp only [Nat.card_prod,Nat.card_fin];omega)
  rw [hc] at h
  exact h

namespace RawCleanUnitState
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

 theorem no_units_total_le_dirty_row_charge (X : RawCleanUnitState r α N)
    (hz : ∀i,X.units i=0) :
    (∑b,X.length b)≤2*Nat.card (DirtyEdge r X.length X.raw)+Fintype.card I+
      3*quotientContinuationCost (rowSetoid r α X.length X.raw) := by
  have ht:=original_total_length_eq_dirty_base_units r α X.length X.raw X.labels
  have hu (i : Fin N) : cleanRunUnits r α X.length X.raw X.labels i=0:=hz i
  simp only [hu,Finset.sum_const_zero,Nat.mul_zero,Nat.add_zero] at ht
  have hn:=two_mul_cleanRunLabels_le_dirty_row_charge r α X.length X.raw X.rows X.labels
  omega

 theorem cleanStreamEquiv_terminal_size_le (X : RawCleanUnitState r α N) :
    (∑b,(cleanStreamEquiv X).1.val.length b)≤
      2*Nat.card (DirtyEdge r (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw)+
        Fintype.card I+3*quotientContinuationCost
          (rowSetoid r α (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw) :=
  no_units_total_le_dirty_row_charge (cleanStreamEquiv X).1.val (cleanStreamEquiv X).1.property

 theorem cleanStreamEquiv_terminal_size_le_original_charge (X : RawCleanUnitState r α N) :
    (∑b,(cleanStreamEquiv X).1.val.length b)≤
      2*Nat.card (DirtyEdge r X.length X.raw)+Fintype.card I+
        3*quotientContinuationCost (rowSetoid r α X.length X.raw) := by
  have ht:=cleanStreamEquiv_terminal_total X
  have hn:=two_mul_cleanRunLabels_le_dirty_row_charge r α X.length X.raw X.rows X.labels
  omega
end RawCleanUnitState
end EllipsoidFitting.Graph.MultiWalkSource

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]

 theorem residualCleanStream_terminal_size_le (σ : B→ FramedShape) (κ : B→ Fin 3)
    (next : B→ B) {N : ℕ}
    (X : {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //
      ResidualAdmissibleState σ κ next X}) :
    (∑j,(residualCleanStreamEquiv σ κ next X).1.val.length j)≤
      2*Nat.card (DirtyEdge (retainedDegree σ κ)
        (residualCleanStreamEquiv σ κ next X).1.val.length (residualCleanStreamEquiv σ κ next X).1.val.raw)+
      2*Fintype.card B+3*quotientContinuationCost
        (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
          (residualCleanStreamEquiv σ κ next X).1.val.length
          (residualCleanStreamEquiv σ κ next X).1.val.raw) := by
  have h:=RawCleanUnitState.no_units_total_le_dirty_row_charge
    (residualCleanStreamEquiv σ κ next X).1.val
    (residualCleanStreamEquiv σ κ next X).1.property.1
  simpa only [Fintype.card_sum,Nat.two_mul] using h

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
