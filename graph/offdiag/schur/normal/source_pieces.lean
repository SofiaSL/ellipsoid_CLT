import graph.offdiag.schur.stem_receivers

/-! # Actual generated-normal source pieces have one computed receiver copy

The receiver is read from one fixed original Gaussian slot of each source
row. A true two-row generated fiber makes all its original source slots
use that receiver. A shared interior source circle with true support two
then propagates the receiver copy. The resulting piece relation deletes
only actual abnormal row/circle fibers; no numerical normality, target
address, matching word or source Euler estimate is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurNormalPieceQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

 def GeneratedNormalSourceRow (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (b : I) (q : Fin (τ b).squares) : Prop:=
  Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) P) r=
    Quotient.mk (rowSetoid τ l (fun _=>0) P) (.inl ⟨b,q⟩)}=2

 def GeneratedNormalSourceCircle (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (b : I) (c : Fin ((τ b).interior+2)) : Prop:=
  Nat.card {r : Circle τ l //Quotient.mk (circleSetoid τ l (fun _=>0) P) r=
    Quotient.mk (circleSetoid τ l (fun _=>0) P) (.inl ⟨b,c⟩)}=2

omit [Fintype I] in
noncomputable def sourceRowReceiverCopy (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (b : I) (q : Fin (τ b).squares) : I:=
  factorCopy τ l (P.val (rowEndpointSlot τ l hshape (.inl ⟨b,q⟩) 0 0)).1

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
  (hshape : ∀b,ProperHorizontalShape (τ b))
include S C A D X W

 omit [Fintype I] in
 theorem sourceRowSlot_mate_row_ne (b : I) (q : Fin (τ b).squares)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorRow τ l z.1=.inl ⟨b,q⟩) :
    factorRow τ l (W.val.val z).1≠.inl ⟨b,q⟩:=by
  obtain ⟨u,hu⟩:=sourceRawSlot_covers τ l (fun _=>0) b q ⟨z,hz⟩
  change sourceRawSlot τ l (fun _=>0) b q u=z at hu
  have hn:=source_slot_mate_row_ne τ l S C A D (fun b=>(0,X b)) W b q u
  change factorRow τ l (W.val.val (sourceRawSlot τ l (fun _=>0) b q u)).1≠.inl ⟨b,q⟩ at hn
  simpa only [hu] using hn

include hshape
 omit [Fintype I] in
 theorem generatedNormalSourceRow_mate_copy (b : I) (q : Fin (τ b).squares)
    (hn : GeneratedNormalSourceRow τ l W.val b q)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorRow τ l z.1=.inl ⟨b,q⟩) :
    factorCopy τ l (W.val.val z).1=sourceRowReceiverCopy τ l hshape W.val b q:=by
  let r:=(Sum.inl (⟨b,q⟩ : VerticalRootPairGramWick.SourceRows τ) : Row τ l)
  let V:={a : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) W.val) a=
    Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r}
  let a0 : V:=⟨r,rfl⟩
  let z0:=rowEndpointSlot τ l hshape r 0 0
  have hz0 : factorRow τ l z0.1=r:=rowEndpointSlot_row τ l hshape r 0 0
  let a1 : V:=⟨factorRow τ l (W.val.val z).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _=>0) W.val z)).trans
      (congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) W.val)) hz)⟩
  let a2 : V:=⟨factorRow τ l (W.val.val z0).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _=>0) W.val z0)).trans
      (congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) W.val)) hz0)⟩
  have h1 : a1≠a0:=by
    intro h
    exact sourceRowSlot_mate_row_ne τ l S C A D X W b q z hz (congrArg Subtype.val h)
  have h2 : a2≠a0:=by
    intro h
    exact sourceRowSlot_mate_row_ne τ l S C A D X W b q z0 hz0 (congrArg Subtype.val h)
  obtain ⟨v,_,hv⟩:=(Nat.card_eq_two_iff' a0).mp hn
  have he : factorRow τ l (W.val.val z).1=factorRow τ l (W.val.val z0).1:=
    congrArg Subtype.val ((hv a1 h1).trans (hv a2 h2).symm)
  calc
    factorCopy τ l (W.val.val z).1=rowCopy τ l (factorRow τ l (W.val.val z).1):=
      (rowCopy_factorRow τ l _).symm
    _=rowCopy τ l (factorRow τ l (W.val.val z0).1):=congrArg (rowCopy τ l) he
    _=sourceRowReceiverCopy τ l hshape W.val b q:=by
      rw [rowCopy_factorRow]
      rfl

 theorem generatedNormalSourceCircle_mate_circle_eq (b : I)
    (q q' : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (hc : 2≤ c.val) (hq : 0<(τ b).edge q c) (hq' : 0<(τ b).edge q' c)
    (hn : GeneratedNormalSourceCircle τ l W.val b c) :
    factorCircle τ l (W.val.val (sourceRawSlot τ l (fun _=>0) b q ⟨c,⟨0,hq⟩⟩)).1=
      factorCircle τ l (W.val.val (sourceRawSlot τ l (fun _=>0) b q' ⟨c,⟨0,hq'⟩⟩)).1:=by
  let z:=sourceRawSlot τ l (fun _=>0) b q ⟨c,⟨0,hq⟩⟩
  let w:=sourceRawSlot τ l (fun _=>0) b q' ⟨c,⟨0,hq'⟩⟩
  let r:=(Sum.inl (⟨b,c⟩ : SourceCircles τ) : Circle τ l)
  let V:={a : Circle τ l //Quotient.mk (circleSetoid τ l (fun _=>0) W.val) a=
    Quotient.mk (circleSetoid τ l (fun _=>0) W.val) r}
  let a0 : V:=⟨r,rfl⟩
  let a1 : V:=⟨factorCircle τ l (W.val.val z).1,
    Quotient.sound (circleSetoid_mate τ l (fun _=>0) W.val z)⟩
  let a2 : V:=⟨factorCircle τ l (W.val.val w).1,
    Quotient.sound (circleSetoid_mate τ l (fun _=>0) W.val w)⟩
  have h1 : a1≠a0:=by
    intro h
    exact source_slot_mate_interior_circle_ne τ l S C A D (fun b=>(0,X b)) W b q
      ⟨c,⟨0,hq⟩⟩ hc (congrArg Subtype.val h)
  have h2 : a2≠a0:=by
    intro h
    exact source_slot_mate_interior_circle_ne τ l S C A D (fun b=>(0,X b)) W b q'
      ⟨c,⟨0,hq'⟩⟩ hc (congrArg Subtype.val h)
  obtain ⟨v,_,hv⟩:=(Nat.card_eq_two_iff' a0).mp hn
  exact congrArg Subtype.val ((hv a1 h1).trans (hv a2 h2).symm)

 theorem generatedNormalSource_shared_circle_receiver_copy (b : I)
    (q q' : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (hc : 2≤ c.val) (hq : 0<(τ b).edge q c) (hq' : 0<(τ b).edge q' c)
    (hr : GeneratedNormalSourceRow τ l W.val b q)
    (hr' : GeneratedNormalSourceRow τ l W.val b q')
    (hn : GeneratedNormalSourceCircle τ l W.val b c) :
    sourceRowReceiverCopy τ l hshape W.val b q=sourceRowReceiverCopy τ l hshape W.val b q':=by
  let z:=sourceRawSlot τ l (fun _=>0) b q ⟨c,⟨0,hq⟩⟩
  let w:=sourceRawSlot τ l (fun _=>0) b q' ⟨c,⟨0,hq'⟩⟩
  have he:=generatedNormalSourceCircle_mate_circle_eq τ l S C A D X W hshape b q q' c hc hq hq' hn
  calc
    _=factorCopy τ l (W.val.val z).1:=
      (generatedNormalSourceRow_mate_copy τ l S C A D X W hshape b q hr z rfl).symm
    _=circleCopy τ l (factorCircle τ l (W.val.val z).1):=(circleCopy_factorCircle τ l _).symm
    _=circleCopy τ l (factorCircle τ l (W.val.val w).1):=congrArg (circleCopy τ l) he
    _=factorCopy τ l (W.val.val w).1:=circleCopy_factorCircle τ l _
    _=sourceRowReceiverCopy τ l hshape W.val b q':=
      generatedNormalSourceRow_mate_copy τ l S C A D X W hshape b q' hr' w rfl

end Actual

abbrev NormalSourceVertices (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (b : I):=
  {q : Fin (τ b).squares //GeneratedNormalSourceRow τ l P b q}

 def normalSourcePieceSetoid (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (b : I) : Setoid (NormalSourceVertices τ l P b):=
  Relation.EqvGen.setoid (fun q q'=>∃c : Fin ((τ b).interior+2),2≤ c.val ∧
    0<(τ b).edge q.val c ∧0<(τ b).edge q'.val c ∧GeneratedNormalSourceCircle τ l P b c)

 theorem normalSourcePiece_receiver_copy_constant {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) :
    normalSourcePieceSetoid τ l W.val b≤ Setoid.ker
      (fun q : NormalSourceVertices τ l W.val b=>sourceRowReceiverCopy τ l hshape W.val b q.val):=by
  apply Setoid.eqvGen_le
  intro q q' h
  obtain ⟨c,hc,hq,hq',hC⟩:=h
  exact generatedNormalSource_shared_circle_receiver_copy τ l S C A D X W hshape b
    q.val q'.val c hc hq hq' q.property q'.property hC

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
