import graph.offdiag.schur.source.boundary_angular_pair
import graph.vertical.root.pair.root_internal_mate_exclusion
import graph.vertical.root.pair.gram.normal_row_equiv
import graph.vertical.root.pair.normal.boundary_partners
import graph.three
import graph.vertical.root.pair.exact_cut_mark_ledger

/-!
# Faces

This module collects the following parts, each in its own section:

- `matching`: Literal cactus angular transitions for the original root-pair slots
- `faces`: Actual root-pair angular faces retain all literal cactus owners
-/

/-! ## `matching` -/

section

/-! # Literal cactus angular transitions for the original root-pair slots

Old rows pair their two parent slots and two descendant slots. Each free
position keeps its original incoming and outgoing pair. The anchored root
keeps the incoming pair, the C2/C3 source boundary pair, and each genuinely
active H₂ factor as separate pairs. Inactive marks have no slots.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport BipartiteShape
variable {B : Type} [Fintype B]
namespace RootPairAngular

abbrev ActiveMark (k : Fin 3) :=
  {v : Fin 2 //VerticalRootPairWick.extraDegree k ⟨v.val+2,by have h:=v.isLt;omega⟩=2}
abbrev RootAngle (k : Fin 3) := Fin 2⊕ActiveMark k

def fixedPortCode (k : Fin 3) : Fin 2⊕(ActiveMark k×Fin 2)→ AnchoredRootFixedSlots k
  | Sum.inl u=>⟨⟨u.val+2,by have h:=u.isLt;omega⟩,
      ⟨0,by fin_cases u <;> change 0<1 <;> omega⟩⟩
  | Sum.inr ⟨v,u⟩=>⟨⟨v.val.val,by have h:=v.val.isLt;omega⟩,Fin.cast v.property.symm u⟩

 theorem fixedPortCode_bijective (k : Fin 3) : Function.Bijective (fixedPortCode k) := by
  fin_cases k <;> decide

def rootPortCode (k : Fin 3) : RootAngle k×Fin 2→ Fin 2⊕AnchoredRootFixedSlots k
  | ⟨Sum.inl e,u⟩=>if e=0 then Sum.inl u else Sum.inr (fixedPortCode k (Sum.inl u))
  | ⟨Sum.inr v,u⟩=>Sum.inr (fixedPortCode k (Sum.inr (v,u)))

 theorem rootPortCode_bijective (k : Fin 3) : Function.Bijective (rootPortCode k) := by
  fin_cases k <;> decide

noncomputable def rootSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) :
    RootAngle (k b)×Fin 2≃AnchoredRootSlots τ k l b :=
  (Equiv.ofBijective (rootPortCode (k b)) (rootPortCode_bijective (k b))).trans
    (Equiv.ofBijective (anchoredRootSlot τ k l b) (anchoredRootSlot_bijective τ k l b))

 omit [Fintype B] in
 theorem rootSlotsEquiv_incoming (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (u : Fin 2) :
    (rootSlotsEquiv τ k l b (Sum.inl 0,u)).val=lastIncomingSlot τ k l b u := rfl

 omit [Fintype B] in
 theorem rootSlotsEquiv_boundary (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (u : Fin 2) :
    (rootSlotsEquiv τ k l b (Sum.inl 1,u)).val=NormalMarkedGram.boundaryRootSlot τ k l b u := by
  fin_cases u <;> rfl

 omit [Fintype B] in
 theorem rootSlotsEquiv_mark (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (v : ActiveMark (k b)) (u : Fin 2) :
    (rootSlotsEquiv τ k l b (Sum.inr v,u)).val=NormalMarkedGram.markSlot τ k l b v.val v.property u := by
  rcases v with ⟨v,hv⟩
  fin_cases v <;> rfl

private def twoEndpointSplit : Fin 2×Fin 2≃Fin 2⊕Fin 2 where
  toFun u:=if u.1=0 then Sum.inl u.2 else Sum.inr u.2
  invFun u:=match u with | Sum.inl v=>(0,v) | Sum.inr v=>(1,v)
  left_inv u:=by rcases u with ⟨e,v⟩;fin_cases e <;> rfl
  right_inv u:=by cases u <;> rfl

omit [Fintype B] in
noncomputable def oldSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (q : Fin (τ b).squares) :
    Fin 2×Fin 2≃PhysicalRowSlots τ k l (Sum.inl ⟨b,q⟩) :=
  ((twoEndpointSplit.trans (Equiv.sumCongr
    (CompressedLiftGram.SchurSourcePhysical.sourceParentSlotsEquiv (hshape b) q)
    (CompressedLiftGram.SchurSourcePhysical.sourceDescendantSlotsEquiv (hshape b) q))).trans
    (Equiv.sumCompl (fun u : (τ b).toShape.RowSlot q=>(τ b).toShape.ExteriorVertex q (Sum.inr u.1)))).trans
      (sourceRowSlotsEquiv τ k l b q)

 omit [Fintype B] in
 theorem oldSlotsEquiv_parent (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (q : Fin (τ b).squares) (u : Fin 2) :
    (oldSlotsEquiv τ k l hshape b q (0,u)).val=sourceSlot τ k l b q
      (CompressedLiftGram.SchurSourcePhysical.sourceParentSlotsEquiv (hshape b) q u).val := rfl

 omit [Fintype B] in
 theorem oldSlotsEquiv_descendant (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (q : Fin (τ b).squares) (u : Fin 2) :
    (oldSlotsEquiv τ k l hshape b q (1,u)).val=sourceSlot τ k l b q
      (CompressedLiftGram.SchurSourcePhysical.sourceDescendantSlotsEquiv (hshape b) q u).val := rfl

abbrev AngleAt (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) : PhysicalRow τ l→ Type
  | Sum.inl _=>Fin 2
  | Sum.inr ⟨b,q⟩=>if q.val< l b then Fin 2 else RootAngle (k b)

noncomputable def rowSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : PhysicalRow τ l) :
    AngleAt τ k l r×Fin 2≃PhysicalRowSlots τ k l r := by
  cases r with
  | inl r=>exact oldSlotsEquiv τ k l hshape r.1 r.2
  | inr r=>
    rcases r with ⟨b,q⟩
    induction q using Fin.lastCases with
    | last=>simpa only [AngleAt,Fin.val_last,lt_self_iff_false,ite_false] using rootSlotsEquiv τ k l b
    | cast q=>
      simpa only [AngleAt,Fin.val_castSucc,ite_eq_left q.isLt] using
        (finProdFinEquiv.trans (freeRowSlotsEquiv τ k l b q))

abbrev Port (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :=
  Σr : PhysicalRow τ l,AngleAt τ k l r×Fin 2

noncomputable def globalSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Port τ k l≃GlobalSlots (productDegree τ k l) :=
  (Equiv.sigmaCongrRight (rowSlotsEquiv τ k l hshape)).trans
    (Equiv.sigmaFiberEquiv (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))

 omit [Fintype B] in
 theorem globalSlotsEquiv_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : PhysicalRow τ l) (e : AngleAt τ k l r) (u : Fin 2) :
    factorRow τ l (globalSlotsEquiv τ k l hshape ⟨r,e,u⟩).1=r :=
  (rowSlotsEquiv τ k l hshape r (e,u)).property

private def flip (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) : Port τ k l→ Port τ k l :=
  fun u=>⟨u.1,u.2.1,Equiv.swap (0 : Fin 2) 1 u.2.2⟩

omit [Fintype B] in
private theorem flip_involutive (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) : Function.Involutive (flip τ k l) := by
  rintro ⟨r,e,u⟩
  fin_cases u <;> rfl

private theorem flip_ne (u : Fin 2) : Equiv.swap (0 : Fin 2) 1 u≠u := by fin_cases u <;> decide

noncomputable def mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    GlobalSlots (productDegree τ k l) :=
  globalSlotsEquiv τ k l hshape (flip τ k l ((globalSlotsEquiv τ k l hshape).symm z))

 omit [Fintype B] in
 theorem mate_involutive (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Involutive (mate τ k l hshape) := by
  intro z
  simp only [mate,Equiv.symm_apply_apply]
  rw [flip_involutive τ k l]
  exact (globalSlotsEquiv τ k l hshape).apply_symm_apply z

 omit [Fintype B] in
 theorem mate_ne (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l)) : mate τ k l hshape z≠z := by
  intro h
  have hh:=congrArg (globalSlotsEquiv τ k l hshape).symm h
  simp only [mate,Equiv.symm_apply_apply] at hh
  have hv:=congrArg (fun u : Port τ k l=>u.2.2) hh
  exact flip_ne _ hv

noncomputable def matching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : ThreeMatching.Matching (GlobalSlots (productDegree τ k l)) :=
  ⟨(mate_involutive τ k l hshape).toPerm (mate τ k l hshape),mate_involutive τ k l hshape,mate_ne τ k l hshape⟩

 omit [Fintype B] in
 theorem matching_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : PhysicalRow τ l) (e : AngleAt τ k l r) (u : Fin 2) :
    (matching τ k l hshape).val (globalSlotsEquiv τ k l hshape ⟨r,e,u⟩)=
      globalSlotsEquiv τ k l hshape ⟨r,e,Equiv.swap (0 : Fin 2) 1 u⟩ := by
  change mate τ k l hshape (globalSlotsEquiv τ k l hshape ⟨r,e,u⟩)=_
  exact congrArg (globalSlotsEquiv τ k l hshape)
    (congrArg (flip τ k l) ((globalSlotsEquiv τ k l hshape).symm_apply_apply ⟨r,e,u⟩))

 omit [Fintype B] in
 theorem matching_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    factorRow τ l ((matching τ k l hshape).val z).1=factorRow τ l z.1 := by
  obtain ⟨⟨r,e,u⟩,rfl⟩:=(globalSlotsEquiv τ k l hshape).surjective z
  rw [matching_chart,globalSlotsEquiv_row,globalSlotsEquiv_row]
end RootPairAngular
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `faces` -/

section

/-! # Actual root-pair angular faces retain all literal cactus owners

Each copy retains its S+1 source cycle owners, l+1 free/outer rectangle
owners, and every active marked-factor owner. The original physical-circle
matching and the actual angular transition preserve these owners, and
every owner has an original Gaussian-slot witness. Thus the QT quotient
has at least N+3B−ghost classes, without an assumed contour classification.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairAngular
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges
variable {B : Type} [Fintype B]

abbrev FaceOwner (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :=
  Σb : B,Option (Fin (τ b).squares)⊕(Fin (l b+1)⊕ActiveMark (k b))

noncomputable def physicalOwner (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : PhysicalCircle τ l→ FaceOwner τ k l
  | Sum.inl ⟨b,c⟩=>
    if hc : c.val<2 then
      if ha : VerticalRootPairWick.extraDegree (k b) ⟨c.val+2,by omega⟩=2 then
        ⟨b,Sum.inr (Sum.inr ⟨⟨c.val,hc⟩,ha⟩)⟩
      else ⟨b,Sum.inl none⟩
    else ⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner
      ⟨c.val-2,by change c.val-2<(τ b).interior+2;have h:=c.isLt;omega⟩)⟩
  | Sum.inr (Sum.inl ⟨b,_⟩)=>⟨b,Sum.inr (Sum.inl (Fin.last (l b)))⟩
  | Sum.inr (Sum.inr ⟨b,e,_⟩)=>⟨b,Sum.inr (Sum.inl e.castSucc)⟩

omit [Fintype B] in
noncomputable def slotOwner (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l)) : FaceOwner τ k l :=
  physicalOwner τ k l hshape (factorCircle τ l z.1)

 omit [Fintype B] in
 theorem physicalOwner_old (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (c : Fin ((τ b).interior+2)) :
    physicalOwner τ k l hshape (sourcePhysicalCircle τ l ⟨b,c⟩)=
      ⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner c)⟩ := by
  simp [physicalOwner,sourcePhysicalCircle,show ¬c.val+1+1<2 by omega]

 omit [Fintype B] in
 theorem slotOwner_mark (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (v : ActiveMark (k b)) (u : Fin 2) :
    slotOwner τ k l hshape (NormalMarkedGram.markSlot τ k l b v.val v.property u)=
      ⟨b,Sum.inr (Sum.inr v)⟩ := by
  rcases v with ⟨v,hv⟩
  fin_cases v
  · change VerticalRootPairWick.extraDegree (k b) 2=2 at hv
    simp [slotOwner,NormalMarkedGram.markSlot,NormalMarkedGram.markFactor,factorCircle,physicalOwner,hv]
  · change VerticalRootPairWick.extraDegree (k b) 3=2 at hv
    simp [slotOwner,NormalMarkedGram.markSlot,NormalMarkedGram.markFactor,factorCircle,physicalOwner,hv]

 omit [Fintype B] in
 theorem slotOwner_boundary (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (v : Fin 2) :
    slotOwner τ k l hshape (NormalMarkedGram.boundaryRootSlot τ k l b v)=⟨b,Sum.inl none⟩ := by
  fin_cases v
  · change (⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner
      (τ b).toShape.left)⟩ : FaceOwner τ k l)=⟨b,Sum.inl none⟩
    exact congrArg (fun a : Option (Fin (τ b).squares)=>(⟨b,Sum.inl a⟩ : FaceOwner τ k l))
      (CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).left_none
  · change (⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner
      (τ b).toShape.right)⟩ : FaceOwner τ k l)=⟨b,Sum.inl none⟩
    exact congrArg (fun a : Option (Fin (τ b).squares)=>(⟨b,Sum.inl a⟩ : FaceOwner τ k l))
      (CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).right_none

 omit [Fintype B] in
 theorem slotOwner_incoming_constant (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (u v : Fin 2) :
    slotOwner τ k l hshape (lastIncomingSlot τ k l b u)=slotOwner τ k l hshape (lastIncomingSlot τ k l b v) := by
  by_cases hl : l b=0
  · fin_cases u <;> fin_cases v <;>
      simp [slotOwner,lastIncomingSlot,lastIncomingFactor,hl,factorCircle,physicalOwner]
  · fin_cases u <;> fin_cases v <;>
      simp [slotOwner,lastIncomingSlot,lastIncomingFactor,hl,factorCircle,physicalOwner]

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

 omit [Fintype B] in
 theorem rowSlots_owner_constant (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : PhysicalRow τ l)
    (e : AngleAt τ k l r) (u v : Fin 2) :
    slotOwner τ k l hshape (rowSlotsEquiv τ k l hshape r (e,u)).val=
      slotOwner τ k l hshape (rowSlotsEquiv τ k l hshape r (e,v)).val := by
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    fin_cases e
    · obtain ⟨p,_,hp⟩:=CompressedLiftGram.SchurSourcePhysical.sourceAngularOwner_parent (hshape b) q
      change (⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner
        (CompressedLiftGram.SchurSourcePhysical.sourceParentSlotsEquiv (hshape b) q u).val.1)⟩ : FaceOwner τ k l)=
        ⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner
          (CompressedLiftGram.SchurSourcePhysical.sourceParentSlotsEquiv (hshape b) q v).val.1)⟩
      exact congrArg (fun a : Option (Fin (τ b).squares)=>(⟨b,Sum.inl a⟩ : FaceOwner τ k l))
        ((hp (CompressedLiftGram.SchurSourcePhysical.sourceParentSlotsEquiv (hshape b) q u)).trans
          (hp (CompressedLiftGram.SchurSourcePhysical.sourceParentSlotsEquiv (hshape b) q v)).symm)
    · change (⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner
        (CompressedLiftGram.SchurSourcePhysical.sourceDescendantSlotsEquiv (hshape b) q u).val.1)⟩ : FaceOwner τ k l)=
        ⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner
          (CompressedLiftGram.SchurSourcePhysical.sourceDescendantSlotsEquiv (hshape b) q v).val.1)⟩
      exact congrArg (fun a : Option (Fin (τ b).squares)=>(⟨b,Sum.inl a⟩ : FaceOwner τ k l))
        ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwner_descendant (hshape b) q
          (CompressedLiftGram.SchurSourcePhysical.sourceDescendantSlotsEquiv (hshape b) q u)).trans
          (CompressedLiftGram.SchurSourcePhysical.sourceAngularOwner_descendant (hshape b) q
            (CompressedLiftGram.SchurSourcePhysical.sourceDescendantSlotsEquiv (hshape b) q v)).symm)
  | inr r=>
    rcases r with ⟨b,q⟩
    revert e
    induction q using Fin.lastCases with
    | last=>
      have hA : AngleAt τ k l (Sum.inr ⟨b,Fin.last (l b)⟩)=RootAngle (k b):=by
        simp only [AngleAt,Fin.val_last,lt_self_iff_false,ite_false]
      have hE : HEq (rowSlotsEquiv τ k l hshape (Sum.inr ⟨b,Fin.last (l b)⟩)) (rootSlotsEquiv τ k l b):=by
        simp only [rowSlotsEquiv,Fin.lastCases_last]
        exact angularMpr_heq _ _
      exact fun e=>angularConstancy_transport hA _ _ hE (fun z=>slotOwner τ k l hshape z.val)
        (fun a u v=>by
          cases a with
          | inl a=>
            fin_cases a
            · exact (congrArg (slotOwner τ k l hshape) (rootSlotsEquiv_incoming τ k l b u)).trans
                ((slotOwner_incoming_constant τ k l hshape b u v).trans
                  (congrArg (slotOwner τ k l hshape) (rootSlotsEquiv_incoming τ k l b v)).symm)
            · have hu:=(congrArg (slotOwner τ k l hshape) (rootSlotsEquiv_boundary τ k l b u)).trans
                (slotOwner_boundary τ k l hshape b u)
              have hv:=(congrArg (slotOwner τ k l hshape) (rootSlotsEquiv_boundary τ k l b v)).trans
                (slotOwner_boundary τ k l hshape b v)
              exact hu.trans hv.symm
          | inr a=>rw [rootSlotsEquiv_mark τ k l b a u,rootSlotsEquiv_mark τ k l b a v,slotOwner_mark,slotOwner_mark]) e u v
    | cast q=>
      have htyped (a u v : Fin 2) :
          slotOwner τ k l hshape (freeRowSlot τ k l b q (finProdFinEquiv (a,u)))=
            slotOwner τ k l hshape (freeRowSlot τ k l b q (finProdFinEquiv (a,v))):=by
        by_cases hq : q.val=0
        · fin_cases a <;> fin_cases u <;> fin_cases v <;>
            simp [slotOwner,freeRowSlot,freeRowFactor,finProdFinEquiv,hq,factorCircle,physicalOwner]
        · fin_cases a <;> fin_cases u <;> fin_cases v <;>
            simp [slotOwner,freeRowSlot,freeRowFactor,finProdFinEquiv,hq,factorCircle,physicalOwner]
      have hA : AngleAt τ k l (Sum.inr ⟨b,q.castSucc⟩)=Fin 2:=by
        simp only [AngleAt,Fin.val_castSucc,ite_eq_left q.isLt]
      have hE : HEq (rowSlotsEquiv τ k l hshape (Sum.inr ⟨b,q.castSucc⟩))
          ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).trans (freeRowSlotsEquiv τ k l b q)):=by
        simp only [rowSlotsEquiv,Fin.lastCases_castSucc]
        exact angularMpr_heq _ _
      exact fun e=>angularConstancy_transport hA _ _ hE (fun z=>slotOwner τ k l hshape z.val) htyped e u v

 omit [Fintype B] in
 theorem matching_owner (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    slotOwner τ k l hshape ((matching τ k l hshape).val z)=slotOwner τ k l hshape z := by
  obtain ⟨⟨r,e,u⟩,rfl⟩:=(globalSlotsEquiv τ k l hshape).surjective z
  rw [matching_chart]
  exact rowSlots_owner_constant τ k l hshape r e (Equiv.swap 0 1 u) u

 theorem circle_matching_owner (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    slotOwner τ k l hshape ((physicalCircleMatching τ k l hshape).val z)=slotOwner τ k l hshape z := by
  cases hc : factorCircle τ l z.1 with
  | inl c=>
    exact congrArg (physicalOwner τ k l hshape) ((physicalCircleMatching_source τ k l hshape z c hc).trans hc.symm)
  | inr c=>
    cases c with
    | inr c=>exact congrArg (physicalOwner τ k l hshape) ((physicalCircleMatching_gram τ k l hshape z c hc).trans hc.symm)
    | inl c=>
      have hz:=outerPhysicalCircle_slot_unique τ k l c.1 c.2 z hc
      rw [hz,physicalCircleMatching_outer]
      unfold slotOwner
      rw [outerSlot_circle τ k l c.1 c.2.rev,outerSlot_circle τ k l c.1 c.2]
      rfl

 omit [Fintype B] in
 theorem slotOwner_surjective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Surjective (slotOwner τ k l hshape) := by
  rintro ⟨b,(q|(e|v))⟩
  · cases q with
    | none=>exact ⟨NormalMarkedGram.boundaryRootSlot τ k l b 0,slotOwner_boundary τ k l hshape b 0⟩
    | some q=>
      let a:=CompressedLiftGram.SchurSourcePhysical.sourceDescendantSlotsEquiv (hshape b) q 0
      refine ⟨sourceSlot τ k l b q a.val,?_⟩
      change (⟨b,Sum.inl ((CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership (hshape b)).owner
        a.val.1)⟩ : FaceOwner τ k l)=⟨b,Sum.inl (some q)⟩
      exact congrArg (fun x : Option (Fin (τ b).squares)=>(⟨b,Sum.inl x⟩ : FaceOwner τ k l))
        (CompressedLiftGram.SchurSourcePhysical.sourceAngularOwner_descendant (hshape b) q a)
  · induction e using Fin.lastCases with
    | last=>exact ⟨outerSlot τ k l b 0,rfl⟩
    | cast e=>exact ⟨freeOutgoingSlot τ k l b e 0,rfl⟩
  · exact ⟨NormalMarkedGram.markSlot τ k l b v.val v.property 0,slotOwner_mark τ k l hshape b v 0⟩

 theorem activeMark_card_add_ghost (k : Fin 3) :
    Nat.card (ActiveMark k)+VerticalRootPairWick.coefficientPower k=2 := by
  fin_cases k <;> rw [Nat.card_eq_fintype_card] <;> decide

private theorem natCard_optionFin (n : ℕ) : Nat.card (Option (Fin n))=n+1:=by
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]

 theorem faceOwner_card_add_ghost (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :
    Nat.card (FaceOwner τ k l)+Nat.card (SourceGhost τ k)=Nat.card (PhysicalRow τ l)+3*Fintype.card B := by
  have hlocal (b : B) : Nat.card (Option (Fin (τ b).squares)⊕(Fin (l b+1)⊕ActiveMark (k b)))+
      VerticalRootPairWick.coefficientPower (k b)=(τ b).squares+l b+4:=by
    simp only [Nat.card_sum,natCard_optionFin,Nat.card_fin]
    have h:=activeMark_card_add_ghost (k b)
    omega
  have hs:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun b _=>hlocal b)
  rw [Nat.card_sigma,sourceGhost_card_sum,←Finset.sum_add_distrib]
  rw [hs]
  simp only [PhysicalRow,SourceRows,WalkRows,Nat.card_sum,Nat.card_sigma,Nat.card_fin,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  omega

noncomputable def faceOwnerMap (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Quotient (pairSetoid (physicalCircleMatching τ k l hshape) (matching τ k l hshape))→ FaceOwner τ k l :=
  Quotient.lift (slotOwner τ k l hshape) (by
    change pairSetoid (physicalCircleMatching τ k l hshape) (matching τ k l hshape)≤
      Setoid.ker (slotOwner τ k l hshape)
    apply sup_le
    · rintro a b (h|h)
      · exact congrArg (slotOwner τ k l hshape) h
      · rw [h];exact circle_matching_owner τ k l hshape b
    · rintro a b (h|h)
      · exact congrArg (slotOwner τ k l hshape) h
      · rw [h];exact matching_owner τ k l hshape b)

 theorem angularFace_count_add_ghost_ge (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (PhysicalRow τ l)+3*Fintype.card B≤
      Nat.card (Quotient (pairSetoid (physicalCircleMatching τ k l hshape) (matching τ k l hshape)))+
        Nat.card (SourceGhost τ k) := by
  have hsurj : Function.Surjective (faceOwnerMap τ k l hshape):=by
    intro u
    obtain ⟨z,hz⟩:=slotOwner_surjective τ k l hshape u
    exact ⟨Quotient.mk _ z,hz⟩
  have h:=Nat.card_le_card_of_surjective (faceOwnerMap τ k l hshape) hsurj
  have he:=faceOwner_card_add_ghost τ k l
  omega
end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairAngular

end
