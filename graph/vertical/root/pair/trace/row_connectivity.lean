import graph.vertical.root.pair.trace.circle
import graph.vertical.root.pair.geometry.gram_slot_transport
import graph.matching.fiber_uncut_row_label
import graph.vertical.root.pair.row.circle_connectivity

/-!
# Row connectivity

This module collects the following parts, each in its own section:

- `angular_faces`: Actual angular owners after the cyclic outer trace is joined
- `row_connectivity`: The actual cyclic row/circle join has at most one class
-/

/-! ## `angular_faces` -/

section

/-! # Actual angular owners after the cyclic outer trace is joined

The per-copy source owners, every true Gram-edge owner, and all active
marked-factor owners remain distinct.  All literal outer walk slots have
one common owner.  These actual slot labels descend through Qtrace andT,
and every owner has a Gaussian-slot witness when the trace is nonempty.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular
variable {K : ℕ}

abbrev FaceOwner (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ):=
  (Σb : Fin K,Option (Fin (τ b).squares)⊕(Fin (l b)⊕ActiveMark (k b)))⊕Unit

noncomputable def ownerOnTraceCircle (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) : TraceCircle τ l→ FaceOwner τ k l
  | Sum.inl ⟨b,c⟩=>
    if hc : c.val<2 then
      if ha : VerticalRootPairWick.extraDegree (k b) ⟨c.val+2,by omega⟩=2 then
        Sum.inl ⟨b,Sum.inr (Sum.inr ⟨⟨c.val,hc⟩,ha⟩)⟩
      else Sum.inl ⟨b,Sum.inl none⟩
    else Sum.inl ⟨b,Sum.inl ((G b).cycleOwnership.owner
      ⟨c.val-2,by change c.val-2<(τ b).interior+2;have h:=c.isLt;omega⟩)⟩
  | Sum.inr (Sum.inl _)=>Sum.inr ()
  | Sum.inr (Sum.inr ⟨b,e,_⟩)=>Sum.inl ⟨b,Sum.inr (Sum.inl e)⟩

noncomputable def slotOwner (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) : FaceOwner τ k l:=
  ownerOnTraceCircle τ k l G (tracedSlotCircle τ k l z)

 theorem slotOwner_outer (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (u : Fin 2) :
    slotOwner τ k l G (outerSlot τ k l b u)=Sum.inr ():=by
  unfold slotOwner tracedSlotCircle
  rw [outerSlot_circle]
  rfl

 theorem slotOwner_mark (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (v : ActiveMark (k b)) (u : Fin 2) :
    slotOwner τ k l G (NormalMarkedGram.markSlot τ k l b v.val v.property u)=
      Sum.inl ⟨b,Sum.inr (Sum.inr v)⟩:=by
  rcases v with ⟨v,hv⟩
  fin_cases v
  · change VerticalRootPairWick.extraDegree (k b) 2=2 at hv
    simp [slotOwner,tracedSlotCircle,tracedPhysicalCircle,NormalMarkedGram.markSlot,
      NormalMarkedGram.markFactor,factorCircle,ownerOnTraceCircle,hv]
  · change VerticalRootPairWick.extraDegree (k b) 3=2 at hv
    simp [slotOwner,tracedSlotCircle,tracedPhysicalCircle,NormalMarkedGram.markSlot,
      NormalMarkedGram.markFactor,factorCircle,ownerOnTraceCircle,hv]

 theorem slotOwner_boundary (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (v : Fin 2) :
    slotOwner τ k l G (NormalMarkedGram.boundaryRootSlot τ k l b v)=Sum.inl ⟨b,Sum.inl none⟩:=by
  fin_cases v
  · change (Sum.inl ⟨b,Sum.inl ((G b).cycleOwnership.owner (τ b).toShape.left)⟩ : FaceOwner τ k l)=_
    exact congrArg (fun a : Option (Fin (τ b).squares)=>(Sum.inl ⟨b,Sum.inl a⟩ : FaceOwner τ k l))
      (G b).cycleOwnership.left_none
  · change (Sum.inl ⟨b,Sum.inl ((G b).cycleOwnership.owner (τ b).toShape.right)⟩ : FaceOwner τ k l)=_
    exact congrArg (fun a : Option (Fin (τ b).squares)=>(Sum.inl ⟨b,Sum.inl a⟩ : FaceOwner τ k l))
      (G b).cycleOwnership.right_none

 theorem slotOwner_incoming_constant (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : Fin K) (u v : Fin 2) :
    slotOwner τ k l G (lastIncomingSlot τ k l b u)=slotOwner τ k l G (lastIncomingSlot τ k l b v):=by
  by_cases hl : l b=0
  · fin_cases u <;> fin_cases v <;>
      simp [slotOwner,tracedSlotCircle,tracedPhysicalCircle,lastIncomingSlot,lastIncomingFactor,
        hl,factorCircle,ownerOnTraceCircle]
  · fin_cases u <;> fin_cases v <;>
      simp [slotOwner,tracedSlotCircle,tracedPhysicalCircle,lastIncomingSlot,lastIncomingFactor,
        hl,factorCircle,ownerOnTraceCircle]

universe angularU angularV angularW

private theorem angularMpr_heq {A D : Sort angularU} (h : A=D) (x : D) : HEq (Eq.mpr h x) x:=by
  cases h
  rfl

private theorem angularConstancy_transport {A C : Type angularU} {D : Type angularV} {Y : Type angularW} (hA : A=C)
    (E : A×Fin 2≃D) (F : C×Fin 2≃D) (hE : HEq E F) (f : D→ Y)
    (h : ∀a u v,f (F (a,u))=f (F (a,v))) : ∀a u v,f (E (a,u))=f (E (a,v)):=by
  cases hA
  have he : E=F:=eq_of_heq hE
  subst F
  exact h


 theorem rowSlots_owner_constant (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : PhysicalRow τ l) (e : AngleAt τ k l r) (u v : Fin 2) :
    slotOwner τ k l G (rowSlotsEquiv τ k l G r (e,u)).val=
      slotOwner τ k l G (rowSlotsEquiv τ k l G r (e,v)).val:=by
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    fin_cases e
    · obtain ⟨p,_,hp⟩:=(G b).owner_parent q
      change (Sum.inl ⟨b,Sum.inl ((G b).cycleOwnership.owner
        ((G b).parentSlotsEquiv q u).val.1)⟩ : FaceOwner τ k l)=
          Sum.inl ⟨b,Sum.inl ((G b).cycleOwnership.owner ((G b).parentSlotsEquiv q v).val.1)⟩
      exact congrArg (fun a : Option (Fin (τ b).squares)=>(Sum.inl ⟨b,Sum.inl a⟩ : FaceOwner τ k l))
        ((hp ((G b).parentSlotsEquiv q u)).trans (hp ((G b).parentSlotsEquiv q v)).symm)
    · change (Sum.inl ⟨b,Sum.inl ((G b).cycleOwnership.owner
        ((G b).descendantSlotsEquiv q u).val.1)⟩ : FaceOwner τ k l)=
          Sum.inl ⟨b,Sum.inl ((G b).cycleOwnership.owner ((G b).descendantSlotsEquiv q v).val.1)⟩
      exact congrArg (fun a : Option (Fin (τ b).squares)=>(Sum.inl ⟨b,Sum.inl a⟩ : FaceOwner τ k l))
        (((G b).owner_descendant q ((G b).descendantSlotsEquiv q u)).trans
          ((G b).owner_descendant q ((G b).descendantSlotsEquiv q v)).symm)
  | inr r=>
    rcases r with ⟨b,q⟩
    revert e
    induction q using Fin.lastCases with
    | last=>
      have hA : AngleAt τ k l (Sum.inr ⟨b,Fin.last (l b)⟩)=RootAngle (k b):=by
        simp only [AngleAt,Fin.val_last,lt_self_iff_false,ite_false]
      have hE : HEq (rowSlotsEquiv τ k l G (Sum.inr ⟨b,Fin.last (l b)⟩)) (rootSlotsEquiv τ k l b):=by
        simp only [rowSlotsEquiv,Fin.lastCases_last]
        exact angularMpr_heq _ _
      exact fun e=>angularConstancy_transport hA _ _ hE (fun z=>slotOwner τ k l G z.val)
        (fun a u v=>by
          cases a with
          | inl a=>
            fin_cases a
            · exact (congrArg (slotOwner τ k l G) (rootSlotsEquiv_incoming τ k l b u)).trans
                ((slotOwner_incoming_constant τ k l G b u v).trans
                  (congrArg (slotOwner τ k l G) (rootSlotsEquiv_incoming τ k l b v)).symm)
            · have hu:=(congrArg (slotOwner τ k l G) (rootSlotsEquiv_boundary τ k l b u)).trans
                (slotOwner_boundary τ k l G b u)
              have hv:=(congrArg (slotOwner τ k l G) (rootSlotsEquiv_boundary τ k l b v)).trans
                (slotOwner_boundary τ k l G b v)
              exact hu.trans hv.symm
          | inr a=>rw [rootSlotsEquiv_mark τ k l b a u,rootSlotsEquiv_mark τ k l b a v,slotOwner_mark,slotOwner_mark]) e u v
    | cast q=>
      have htyped (a u v : Fin 2) :
          slotOwner τ k l G (freeRowSlot τ k l b q (finProdFinEquiv (a,u)))=
            slotOwner τ k l G (freeRowSlot τ k l b q (finProdFinEquiv (a,v))):=by
        by_cases hq : q.val=0
        · fin_cases a <;> fin_cases u <;> fin_cases v <;>
            simp [slotOwner,tracedSlotCircle,tracedPhysicalCircle,freeRowSlot,freeRowFactor,finProdFinEquiv,hq,factorCircle,ownerOnTraceCircle]
        · fin_cases a <;> fin_cases u <;> fin_cases v <;>
            simp [slotOwner,tracedSlotCircle,tracedPhysicalCircle,freeRowSlot,freeRowFactor,finProdFinEquiv,hq,factorCircle,ownerOnTraceCircle]
      have hA : AngleAt τ k l (Sum.inr ⟨b,q.castSucc⟩)=Fin 2:=by
        simp only [AngleAt,Fin.val_castSucc,ite_eq_left q.isLt]
      have hE : HEq (rowSlotsEquiv τ k l G (Sum.inr ⟨b,q.castSucc⟩))
          ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).trans (freeRowSlotsEquiv τ k l b q)):=by
        simp only [rowSlotsEquiv,Fin.lastCases_castSucc]
        exact angularMpr_heq _ _
      exact fun e=>angularConstancy_transport hA _ _ hE (fun z=>slotOwner τ k l G z.val) htyped e u v


 theorem matching_owner (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    slotOwner τ k l G ((matching τ k l G).val z)=slotOwner τ k l G z:=by
  obtain ⟨⟨r,e,u⟩,rfl⟩:=(globalSlotsEquiv τ k l G).surjective z
  rw [matching_chart]
  exact rowSlots_owner_constant τ k l G r e (Equiv.swap 0 1 u) u

 theorem circle_matching_owner (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    slotOwner τ k l G ((circleMatching τ k l G).val z)=slotOwner τ k l G z:=
  congrArg (ownerOnTraceCircle τ k l G) (circleMate_spec τ k l G z).1

 theorem slotOwner_surjective (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hK : 0< K) : Function.Surjective (slotOwner τ k l G):=by
  intro a
  cases a with
  | inr a=>
    cases a
    exact ⟨outerSlot τ k l ⟨0,hK⟩ 0,slotOwner_outer τ k l G ⟨0,hK⟩ 0⟩
  | inl a=>
    rcases a with ⟨b,(q|(e|v))⟩
    · cases q with
      | none=>exact ⟨NormalMarkedGram.boundaryRootSlot τ k l b 0,slotOwner_boundary τ k l G b 0⟩
      | some q=>
        let a:=(G b).descendantSlotsEquiv q 0
        refine ⟨sourceSlot τ k l b q a.val,?_⟩
        change (Sum.inl ⟨b,Sum.inl ((G b).cycleOwnership.owner a.val.1)⟩ : FaceOwner τ k l)=_
        exact congrArg (fun x : Option (Fin (τ b).squares)=>(Sum.inl ⟨b,Sum.inl x⟩ : FaceOwner τ k l))
          ((G b).owner_descendant q a)
    · exact ⟨freeOutgoingSlot τ k l b e 0,rfl⟩
    · exact ⟨NormalMarkedGram.markSlot τ k l b v.val v.property 0,slotOwner_mark τ k l G b v 0⟩

private theorem natCard_optionFin (n : ℕ) : Nat.card (Option (Fin n))=n+1:=by
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]

private theorem activeMark_card_add_ghost (k : Fin 3) :
    Nat.card (ActiveMark k)+VerticalRootPairWick.coefficientPower k=2:=by
  fin_cases k <;> rw [Nat.card_eq_fintype_card] <;> decide

 theorem faceOwner_card_add_ghost (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ) :
    Nat.card (FaceOwner τ k l)+Nat.card (SourceGhost τ k)=generatedClassEdgeCount τ l+K+1:=by
  have hlocal (b : Fin K) : Nat.card (Option (Fin (τ b).squares)⊕(Fin (l b)⊕ActiveMark (k b)))+
      VerticalRootPairWick.coefficientPower (k b)=(τ b).squares+l b+3:=by
    simp only [Nat.card_sum,natCard_optionFin,Nat.card_fin]
    have h:=activeMark_card_add_ghost (k b)
    omega
  have hsum:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun b _=>hlocal b)
  have hface : Nat.card (FaceOwner τ k l)=
      (∑b : Fin K,Nat.card (Option (Fin (τ b).squares)⊕(Fin (l b)⊕ActiveMark (k b))))+1:=by
    simp only [FaceOwner,Nat.card_sum,Nat.card_sigma,Nat.card_unique]
  rw [hface,sourceGhost_card_sum]
  rw [Finset.sum_add_distrib] at hsum
  unfold generatedClassEdgeCount
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum ⊢
  omega

noncomputable def faceOwnerMap (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) :
    Quotient (pairSetoid (circleMatching τ k l G) (matching τ k l G))→ FaceOwner τ k l:=
  Quotient.lift (slotOwner τ k l G) (by
    change pairSetoid (circleMatching τ k l G) (matching τ k l G)≤ Setoid.ker (slotOwner τ k l G)
    apply sup_le
    · rintro a b (h|h)
      · exact congrArg (slotOwner τ k l G) h
      · exact (congrArg (slotOwner τ k l G) h).trans (circle_matching_owner τ k l G b)
    · rintro a b (h|h)
      · exact congrArg (slotOwner τ k l G) h
      · exact (congrArg (slotOwner τ k l G) h).trans (matching_owner τ k l G b))

 theorem angularFace_count_add_ghost_ge (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hK : 0< K) :
    generatedClassEdgeCount τ l+K+1≤
      Nat.card (Quotient (pairSetoid (circleMatching τ k l G) (matching τ k l G)))+
        Nat.card (SourceGhost τ k):=by
  have hsurj : Function.Surjective (faceOwnerMap τ k l G):=by
    intro u
    obtain ⟨z,hz⟩:=slotOwner_surjective τ k l G hK u
    exact ⟨Quotient.mk _ z,hz⟩
  have h:=Nat.card_le_card_of_surjective (faceOwnerMap τ k l G) hsurj
  have he:=faceOwner_card_add_ghost τ k l
  omega
end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `row_connectivity` -/

section

/-! # The actual cyclic row/circle join has at most one class

Each source reaches its genuine boundary, every free Gram position reaches
the copy's outer row, and literal trace successors connect the copies.
Thus the whole row join in the three-matching Euler inequality is truly
connected; no component or genus estimate is supplied as a premise.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges FiniteIncidence
variable {N : ℕ}
 theorem physicalRow_has_original_slot (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : PhysicalRow τ l) :
    ∃z : GlobalSlots (productDegree τ k l),factorRow τ l z.1=r:=by
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    have hn : Nonempty (SourceRowSlots (τ b) q):=by
      apply Fintype.card_pos_iff.mp
      simp only [SourceRowSlots,Fintype.card_sigma,Fintype.card_fin]
      change 0<∑c : Fin ((τ b).interior+2),(τ b).edge q c
      have hh:=(G b).degreeFourRows q q.isLt
      change (∑c : Fin ((τ b).interior+2),(τ b).edge q c)=4 at hh
      omega
    obtain ⟨u⟩:=hn
    exact ⟨sourceSlot τ k l b q u,rfl⟩
  | inr r=>
    rcases r with ⟨b,q⟩
    by_cases hq : q.val< l b
    · let e : Fin (l b):=⟨q.val,hq⟩
      refine ⟨freeOutgoingSlot τ k l b e 0,?_⟩
      rw [freeOutgoingSlot_row τ k l b e 0]
      exact congrArg (fun t : Fin (l b+1)=>(Sum.inr (⟨b,t⟩ : WalkRows l) : PhysicalRow τ l)) (Fin.ext rfl)
    · have he : q=Fin.last (l b):=Fin.ext (by change q.val=l b;have hh:=q.isLt;omega)
      exact ⟨NormalMarkedGram.boundaryRootSlot τ k l b 0,by rw [he];exact NormalMarkedGram.boundaryRootSlot_row τ k l b 0⟩

 theorem factorRow_surjective (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) :
    Function.Surjective (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1):=
  physicalRow_has_original_slot τ k l G

 theorem row_join_card (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (T : ThreeMatching.Matching (GlobalSlots (productDegree τ k l)))
    (hT : ∀z,factorRow τ l (T.val z).1=factorRow τ l z.1) :
    Nat.card (Quotient ((pairSetoid (rawSlotMatching τ k l P) T)⊔
      Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)))=generatedRowCount τ k l P:=by
  have h:=rowFiberQuotient_card (rawSlotMatching τ k l P) T
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
    (factorRow_surjective τ k l G) hT
  rw [rawSlotMatching_row_imageSetoid] at h
  exact h

namespace Connectivity
section Local
variable (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
  (G : ∀b,SourceGeometry (τ b))
  (K : Setoid (GlobalSlots (productDegree τ k l)))
  (hR : Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)≤ K)
  (hC : Setoid.ker (tracedSlotCircle τ k l)≤ K)

noncomputable def rowClass (r : PhysicalRow τ l) : Quotient K:=
  Quotient.mk _ (rowFiberSection (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
    (factorRow_surjective τ k l G) r)

include hR in
 theorem rowClass_slot (z : GlobalSlots (productDegree τ k l)) :
    rowClass τ k l G K (factorRow τ l z.1)=Quotient.mk K z:=by
  apply Quotient.sound
  exact hR (rowFiberSection_spec _ (factorRow_surjective τ k l G) _)

noncomputable def sourceCircleRow (b : Fin N) (c : Fin ((τ b).interior+2)) : Fin (τ b).squares:=
  Classical.choose (SourceGeometry.source_circle_has_positive_incidence (G b) c)

 theorem sourceCircleRow_positive (b : Fin N) (c : Fin ((τ b).interior+2)) :
    0<(τ b).edge (sourceCircleRow τ G b c) c:=
  Classical.choose_spec (SourceGeometry.source_circle_has_positive_incidence (G b) c)

noncomputable def sourceCircleSlot (b : Fin N) (c : Fin ((τ b).interior+2)) :
    GlobalSlots (productDegree τ k l):=
  sourceSlot τ k l b (sourceCircleRow τ G b c)
    ⟨c,⟨0,sourceCircleRow_positive τ G b c⟩⟩

noncomputable def sourceVertexClass (b : Fin N) : (τ b).toShape.Vertex→ Quotient K
  | .inl q=>rowClass τ k l G K (.inl ⟨b,q⟩)
  | .inr c=>Quotient.mk K (sourceCircleSlot τ k l G b c)

include hR hC in
 theorem sourceVertexClass_incident (b : Fin N) (q : Fin (τ b).squares)
    (c : Fin ((τ b).interior+2)) (hc : 0<(τ b).edge q c) :
    sourceVertexClass τ k l G K b (.inl q)=sourceVertexClass τ k l G K b (.inr c):=by
  let z:=sourceSlot τ k l b q ⟨c,⟨0,hc⟩⟩
  change rowClass τ k l G K (.inl ⟨b,q⟩)=Quotient.mk K (sourceCircleSlot τ k l G b c)
  exact (rowClass_slot τ k l G K hR z).trans (Quotient.sound (hC rfl))

include hR hC in
 theorem sourceVertexClass_adjacent (b : Fin N) (x y : (τ b).toShape.Vertex)
    (hxy : (τ b).toShape.Adjacent x y) :
    sourceVertexClass τ k l G K b x=sourceVertexClass τ k l G K b y:=by
  cases x with
  | inl q=>cases y with
    | inl r=>exact hxy.elim
    | inr c=>exact sourceVertexClass_incident τ k l G K hR hC b q c (Nat.pos_of_ne_zero hxy)
  | inr c=>cases y with
    | inr d=>exact hxy.elim
    | inl q=>exact (sourceVertexClass_incident τ k l G K hR hC b q c (Nat.pos_of_ne_zero hxy)).symm

include hR hC in
 theorem sourceVertexClass_constant (b : Fin N) (x y : (τ b).toShape.Vertex) :
    sourceVertexClass τ k l G K b x=sourceVertexClass τ k l G K b y:=by
  have hr (z : (τ b).toShape.Vertex)
      (hz : Relation.ReflTransGen (τ b).toShape.Adjacent (.inr (τ b).toShape.left) z) :
      sourceVertexClass τ k l G K b (.inr (τ b).toShape.left)=
        sourceVertexClass τ k l G K b z:=by
    induction hz with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (sourceVertexClass_adjacent τ k l G K hR hC b _ _ h)
  exact (hr x ((G b).connected x)).symm.trans
    (hr y ((G b).connected y))

include hR hC in
 theorem old_rowClass_eq_last (b : Fin N) (q : Fin (τ b).squares) :
    rowClass τ k l G K (.inl ⟨b,q⟩)=
      rowClass τ k l G K (.inr ⟨b,Fin.last (l b)⟩):=by
  let c:=NormalMarkedGram.boundaryColumn (τ b) 0
  have hs:=sourceVertexClass_constant τ k l G K hR hC b (.inl q) (.inr c)
  change rowClass τ k l G K (.inl ⟨b,q⟩)=Quotient.mk K (sourceCircleSlot τ k l G b c) at hs
  have hc : tracedSlotCircle τ k l (sourceCircleSlot τ k l G b c)=
      tracedSlotCircle τ k l (NormalMarkedGram.boundaryRootSlot τ k l b 0):=rfl
  exact hs.trans ((Quotient.sound (hC hc)).trans (by
    simpa only [NormalMarkedGram.boundaryRootSlot_row] using
      (rowClass_slot τ k l G K hR (NormalMarkedGram.boundaryRootSlot τ k l b 0)).symm))

include hR hC in
 theorem walk_rowClass_step (b : Fin N) (e : Fin (l b)) :
    rowClass τ k l G K (.inr ⟨b,e.castSucc⟩)=
      rowClass τ k l G K (.inr ⟨b,e.succ⟩):=by
  have hc : tracedSlotCircle τ k l (freeOutgoingSlot τ k l b e 0)=
      tracedSlotCircle τ k l (gramEdgeRightSlot τ k l b e 0):=by
    unfold tracedSlotCircle
    rw [freeOutgoingSlot_circle,gramEdgeRightSlot_circle]
  have hleft : rowClass τ k l G K (.inr ⟨b,e.castSucc⟩)=
      Quotient.mk K (freeOutgoingSlot τ k l b e 0):=by
    simpa only [freeOutgoingSlot_row] using
      rowClass_slot τ k l G K hR (freeOutgoingSlot τ k l b e 0)
  have hright : Quotient.mk K (gramEdgeRightSlot τ k l b e 0)=
      rowClass τ k l G K (.inr ⟨b,e.succ⟩):=by
    simpa only [gramEdgeRightSlot_row] using
      (rowClass_slot τ k l G K hR (gramEdgeRightSlot τ k l b e 0)).symm
  exact hleft.trans ((Quotient.sound (hC hc)).trans hright)

include hR hC in
 theorem walk_rowClass_eq_zero (b : Fin N) (q : Fin (l b+1)) :
    rowClass τ k l G K (.inr ⟨b,q⟩)=rowClass τ k l G K (.inr ⟨b,0⟩):=by
  induction q using Fin.induction with
  | zero=>rfl
  | succ q ih=>exact (walk_rowClass_step τ k l G K hR hC b q).symm.trans ih

include hR hC in
 theorem rowClass_eq_copy_zero (r : PhysicalRow τ l) :
    rowClass τ k l G K r=
      rowClass τ k l G K (.inr ⟨physicalRowCopy τ l r,0⟩):=by
  cases r with
  | inl r=>
    exact (old_rowClass_eq_last τ k l G K hR hC r.1 r.2).trans
      (walk_rowClass_eq_zero τ k l G K hR hC r.1 (Fin.last (l r.1)))
  | inr r=>exact walk_rowClass_eq_zero τ k l G K hR hC r.1 r.2

include G hR hC in
 theorem original_slot_class_eq_outer (z : GlobalSlots (productDegree τ k l)) :
    Quotient.mk K z=Quotient.mk K (outerSlot τ k l z.1.1 0):=by
  have hr:=rowClass_eq_copy_zero τ k l G K hR hC (factorRow τ l z.1)
  rw [physicalRowCopy_factorRow] at hr
  exact (rowClass_slot τ k l G K hR z).symm.trans (hr.trans (by
    simpa only [outerSlot_row] using rowClass_slot τ k l G K hR (outerSlot τ k l z.1.1 0)))

include G hR hC
 theorem outer_class_successor (b : Fin N) :
    Quotient.mk K (outerSlot τ k l b 0)=Quotient.mk K (outerSlot τ k l (nextIndex b) 0):=by
  have hr : Quotient.mk K (outerSlot τ k l b 0)=Quotient.mk K (outerSlot τ k l b 1):=by
    apply Quotient.sound
    apply hR
    change factorRow τ l (outerSlot τ k l b 0).1=factorRow τ l (outerSlot τ k l b 1).1
    rw [outerSlot_row,outerSlot_row]
  have hc : Quotient.mk K (outerSlot τ k l b 1)=Quotient.mk K (outerSlot τ k l (nextIndex b) 0):=by
    apply Quotient.sound
    apply hC
    change tracedSlotCircle τ k l (outerSlot τ k l b 1)=tracedSlotCircle τ k l (outerSlot τ k l (nextIndex b) 0)
    rw [outerSlot_one_circle,outerSlot_zero_circle]
  exact hr.trans hc

 theorem outer_class_eq_zero (hN : 0< N) (b : Fin N) :
    Quotient.mk K (outerSlot τ k l b 0)=Quotient.mk K (outerSlot τ k l ⟨0,hN⟩ 0):=by
  cases N with
  | zero=>omega
  | succ n=>
    induction b using Fin.induction with
    | zero=>rfl
    | succ b ih=>
      have hs:=outer_class_successor τ k l G K hR hC b.castSucc
      rw [nextIndex_castSucc] at hs
      exact hs.symm.trans ih

 theorem original_slot_class_eq_zero (hN : 0< N) (z : GlobalSlots (productDegree τ k l)) :
    Quotient.mk K z=Quotient.mk K (outerSlot τ k l ⟨0,hN⟩ 0):=
  (original_slot_class_eq_outer τ k l G K hR hC z).trans
    (outer_class_eq_zero τ k l G K hR hC hN z.1.1)

 theorem quotient_card_le_one (hN : 0< N) : Nat.card (Quotient K)≤1:=by
  let : Subsingleton (Quotient K):=⟨by
    intro a b
    induction a using Quotient.inductionOn with
    | h x=>
      induction b using Quotient.inductionOn with
      | h y=>
        exact (original_slot_class_eq_zero τ k l G K hR hC hN x).trans (original_slot_class_eq_zero τ k l G K hR hC hN y).symm⟩
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

end Local
end Connectivity

 theorem full_join_card_le_one (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (T : ThreeMatching.Matching (GlobalSlots (productDegree τ k l))) (hN : 0< N) :
    Nat.card (Quotient (((pairSetoid (rawSlotMatching τ k l P) T)⊔matchingSetoid (circleMatching τ k l G))⊔
      Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)))≤1:=by
  let J:=((pairSetoid (rawSlotMatching τ k l P) T)⊔matchingSetoid (circleMatching τ k l G))⊔
    Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
  have hR : Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)≤ J:=le_sup_right
  have hC : Setoid.ker (tracedSlotCircle τ k l)≤ J:=by
    intro x y h
    have hm:=(tracedSlotCircle_eq_iff_matching τ k l G x y).mp h
    exact (le_sup_left : (pairSetoid (rawSlotMatching τ k l P) T)⊔matchingSetoid (circleMatching τ k l G)≤ J)
      ((le_sup_right : matchingSetoid (circleMatching τ k l G)≤
        (pairSetoid (rawSlotMatching τ k l P) T)⊔matchingSetoid (circleMatching τ k l G)) hm)
  exact Connectivity.quotient_card_le_one τ k l G J hR hC hN

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end
