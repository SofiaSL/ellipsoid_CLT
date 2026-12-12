import graph.vertical.root.pair.angular.faces
import graph.vertical.root.pair.normal.source_outer_propagation

/-! # Angular transitions on both literal Gram endpoint pairs

The final right endpoint is transported through the anchored incoming
chart, while every earlier right endpoint uses the next free row's true
incoming chart. The source-side endpoint is the actual outgoing chart.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairAngular
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B]

universe actionU actionV

private theorem angularAction_mpr_heq {A D : Sort actionU} (h : A=D) (x : D) : HEq (Eq.mpr h x) x:=by
  cases h
  rfl

private theorem angularAction_transport {A C : Type actionU} {D : Type actionV} (hA : A=C)
    (E : A×Fin 2≃D) (F : C×Fin 2≃D) (hE : HEq E F)
    (p : D→ D→ Prop) (g : Fin 2→ Fin 2)
    (h : ∀a u,p (F (a,u)) (F (a,g u))) : ∀a u,p (E (a,u)) (E (a,g u)):=by
  cases hA
  have he : E=F:=eq_of_heq hE
  subst F
  exact h

 omit [Fintype B] in
 theorem matching_row_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : PhysicalRow τ l) (a : AngleAt τ k l r) (u : Fin 2) :
    (matching τ k l hshape).val (rowSlotsEquiv τ k l hshape r (a,u)).val=
      (rowSlotsEquiv τ k l hshape r (a,Equiv.swap 0 1 u)).val:=
  matching_chart τ k l hshape r a u

 omit [Fintype B] in
 theorem matching_free_row_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (e : Fin (l b)) (a u : Fin 2) :
    (matching τ k l hshape).val (freeRowSlot τ k l b e (finProdFinEquiv (a,u)))=
      freeRowSlot τ k l b e (finProdFinEquiv (a,Equiv.swap 0 1 u)):=by
  have hA : AngleAt τ k l (Sum.inr ⟨b,e.castSucc⟩)=Fin 2:=by
    simp only [AngleAt,Fin.val_castSucc,ite_eq_left e.isLt]
  have hE : HEq (rowSlotsEquiv τ k l hshape (Sum.inr ⟨b,e.castSucc⟩))
      ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).trans (freeRowSlotsEquiv τ k l b e)):=by
    simp only [rowSlotsEquiv,Fin.lastCases_castSucc]
    exact angularAction_mpr_heq _ _
  exact angularAction_transport hA.symm _ _ hE.symm
    (fun z w=>(matching τ k l hshape).val z.val=w.val) (Equiv.swap 0 1)
    (matching_row_chart τ k l hshape _) a u

 omit [Fintype B] in
 theorem matching_freeIncomingSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (e : Fin (l b)) (u : Fin 2) :
    (matching τ k l hshape).val (freeIncomingSlot τ k l b e u)=
      freeIncomingSlot τ k l b e (Equiv.swap 0 1 u):=by
  have h:=matching_free_row_chart τ k l hshape b e 0 u
  fin_cases u <;> exact h

 omit [Fintype B] in
 theorem matching_freeOutgoingSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (e : Fin (l b)) (u : Fin 2) :
    (matching τ k l hshape).val (freeOutgoingSlot τ k l b e u)=
      freeOutgoingSlot τ k l b e (Equiv.swap 0 1 u):=by
  have h:=matching_free_row_chart τ k l hshape b e 1 u
  rw [freeOutgoingSlot_chart,freeOutgoingSlot_chart]
  fin_cases u <;> exact h

 omit [Fintype B] in
 theorem matching_lastIncomingSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (u : Fin 2) :
    (matching τ k l hshape).val (lastIncomingSlot τ k l b u)=
      lastIncomingSlot τ k l b (Equiv.swap 0 1 u):=by
  have hA : AngleAt τ k l (Sum.inr ⟨b,Fin.last (l b)⟩)=RootAngle (k b):=by
    simp only [AngleAt,Fin.val_last,lt_self_iff_false,ite_false]
  have hE : HEq (rowSlotsEquiv τ k l hshape (Sum.inr ⟨b,Fin.last (l b)⟩)) (rootSlotsEquiv τ k l b):=by
    simp only [rowSlotsEquiv,Fin.lastCases_last]
    exact angularAction_mpr_heq _ _
  have hh:=angularAction_transport hA.symm _ _ hE.symm
    (fun z w=>(matching τ k l hshape).val z.val=w.val) (Equiv.swap 0 1)
    (matching_row_chart τ k l hshape _) (Sum.inl 0) u
  rw [rootSlotsEquiv_incoming τ k l b u,rootSlotsEquiv_incoming τ k l b (Equiv.swap 0 1 u)] at hh
  exact hh

 omit [Fintype B] in
 theorem matching_gramEdgeRightSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (e : Fin (l b)) (u : Fin 2) :
    (matching τ k l hshape).val (gramEdgeRightSlot τ k l b e u)=
      gramEdgeRightSlot τ k l b e (Equiv.swap 0 1 u):=by
  by_cases he : e.val+1=l b
  · have hl : l b≠0:=by have h:=e.isLt;omega
    have hi : (⟨l b-1,by omega⟩ : Fin (l b))=e:=Fin.ext (by change l b-1=e.val;omega)
    have h:=matching_lastIncomingSlot τ k l hshape b u
    rw [lastIncomingSlot_eq_last_gram τ k l b hl,lastIncomingSlot_eq_last_gram τ k l b hl,hi] at h
    exact h
  · have hlt : e.val+1< l b:=by have h:=e.isLt;omega
    let q : Fin (l b):=⟨e.val+1,hlt⟩
    have hq : 0< q.val:=by dsimp [q];omega
    have h:=matching_freeIncomingSlot τ k l hshape b q u
    rw [freeIncomingSlot_eq_preceding τ k l b q hq,freeIncomingSlot_eq_preceding τ k l b q hq] at h
    simp only [freePrecedingEdge] at h
    have hi : (⟨q.val-1,by omega⟩ : Fin (l b))=e:=Fin.ext (by change q.val-1=e.val;rfl)
    rw [hi] at h
    exact h

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairAngular
