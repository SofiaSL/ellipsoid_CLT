import graph.offdiag.schur.row.network
import graph.offdiag.schur.surviving
import graph.offdiag.schur.component.dimension_mass

/-!
# Network

This module collects the following parts, each in its own section:

- `network_root_reach`: Every actual row/constraint-network component reaches an output root
- `network_count`: Actual Schur row/color incidence count with true root components
-/

/-! ## `network_root_reach` -/

section

/-! # Every actual row/constraint-network component reaches an output root

The bipartite network retains exactly one edge for each occupied pair of a
true generated row class and a genuine coordinate-constraint class. The
original free walk connects every source, Gram, and row vertex to one of
its literal output roots. No component or contour estimate is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport FiniteIncidence
variable {I : Type*} [Fintype I]

noncomputable local instance schurWholeNetworkQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

abbrev WholeNetworkVertex (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)):=
  Quotient (rowSetoid τ l (fun _=>0) P) ⊕ ConstraintColor τ l P

abbrev WholeNetworkEdge (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)):=
  ΣR : Quotient (rowSetoid τ l (fun _=>0) P),rowClassConstraintColors τ l hshape P R

noncomputable def wholeNetworkLeft (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (a : WholeNetworkEdge τ l hshape P) : WholeNetworkVertex τ l P:=.inl a.1

noncomputable def wholeNetworkRight (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (a : WholeNetworkEdge τ l hshape P) : WholeNetworkVertex τ l P:=.inr a.2.val

abbrev WholeNetworkComponents (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)):=
  Quotient (componentSetoid (wholeNetworkLeft τ l hshape P) (wholeNetworkRight τ l hshape P))

noncomputable def wholeNetworkRowClass (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (r : Row τ l) : WholeNetworkComponents τ l hshape P:=
  Quotient.mk _ (.inl (Quotient.mk (rowSetoid τ l (fun _=>0) P) r))

noncomputable def wholeNetworkColorClass (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (c : ConstraintColor τ l P) : WholeNetworkComponents τ l hshape P:=Quotient.mk _ (.inr c)

section Reach
variable (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
  (P : RawPairing τ l (fun _=>0))

 theorem wholeNetworkRow_eq_endpoint (r : Row τ l) (e : Fin 2) :
    wholeNetworkRowClass τ l hshape P r=
      wholeNetworkColorClass τ l hshape P (rowEndpointColor τ l hshape P r e):=by
  let R:=Quotient.mk (rowSetoid τ l (fun _=>0) P) r
  let a : WholeNetworkEdge τ l hshape P:=⟨R,rowClassNetworkEndpoint τ l hshape P R e ⟨r,rfl⟩⟩
  exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge a))

 theorem wholeNetworkRow_eq_slot (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    wholeNetworkRowClass τ l hshape P (factorRow τ l z.1)=
      wholeNetworkColorClass τ l hshape P (slotConstraintColor τ l P z):=by
  obtain ⟨u,hu⟩:=rowEndpointSlot_covers τ l hshape z
  have hc : rowEndpointColor τ l hshape P (factorRow τ l z.1) u.1=slotConstraintColor τ l P z:=by
    exact (rowEndpointSlot_color τ l hshape P _ u.1 u.2).symm.trans
      (congrArg (slotConstraintColor τ l P) hu)
  exact (wholeNetworkRow_eq_endpoint τ l hshape P _ u.1).trans
    (congrArg (wholeNetworkColorClass τ l hshape P) hc)

 theorem wholeNetworkRows_eq_of_circle_eq (z w : GlobalSlots (sectorDegree τ l (fun _=>0)))
    (hc : factorCircle τ l z.1=factorCircle τ l w.1) :
    wholeNetworkRowClass τ l hshape P (factorRow τ l z.1)=
      wholeNetworkRowClass τ l hshape P (factorRow τ l w.1):=by
  have hs : slotConstraintColor τ l P z=slotConstraintColor τ l P w:=by
    exact congrArg (fun c : Circle τ l=>coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ c)) hc
  exact (wholeNetworkRow_eq_slot τ l hshape P z).trans
    ((congrArg (wholeNetworkColorClass τ l hshape P) hs).trans
      (wholeNetworkRow_eq_slot τ l hshape P w).symm)

 theorem wholeNetworkWalkRow_eq_root (b : I) (q : Fin (l b+1)) :
    wholeNetworkRowClass τ l hshape P (.inr ⟨b,q⟩)=
      wholeNetworkColorClass τ l hshape P (rootConstraintClass τ l (fun _=>0) P b):=by
  refine Fin.induction ?_ (fun e he=>?_) q
  · exact wholeNetworkRow_eq_slot τ l hshape P (rootCircleSlot τ l (fun _=>0) b ⟨0,by change 0<2;omega⟩)
  · have hh:=wholeNetworkRows_eq_of_circle_eq τ l hshape P
      (gramCircleSlot τ l (fun _=>0) b e 0 1)
      (gramCircleSlot τ l (fun _=>0) b e 0 0) (by simp only [gramCircleSlot_circle])
    simpa only [gramCircleSlot_row,one_ne_zero,ite_false,ite_true] using hh.trans he

 theorem wholeNetworkSourceColor_eq_root (b : I) (c : Fin ((τ b).interior+2)) :
    wholeNetworkColorClass τ l hshape P
        (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inl ⟨b,c⟩)))=
      wholeNetworkColorClass τ l hshape P (rootConstraintClass τ l (fun _=>0) P b):=by
  let z : GlobalSlots (sectorDegree τ l (fun _=>0)):=
    ⟨.inl ⟨b,.inl (.inr 0)⟩,⟨0,by change 0<1;omega⟩⟩
  have hz:=wholeNetworkRow_eq_slot τ l hshape P z
  change wholeNetworkRowClass τ l hshape P (.inr ⟨b,Fin.last (l b)⟩)=
    wholeNetworkColorClass τ l hshape P
      (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inl ⟨b,0⟩))) at hz
  exact (congrArg (wholeNetworkColorClass τ l hshape P)
    (coordinateConstraintClass_source τ l (fun _=>0) P b c 0)).trans
      (hz.symm.trans (wholeNetworkWalkRow_eq_root τ l hshape P b _))

 theorem wholeNetworkPhysicalCircle_eq_root (c : Circle τ l) :
    wholeNetworkColorClass τ l hshape P
        (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ c))=
      wholeNetworkColorClass τ l hshape P (rootConstraintClass τ l (fun _=>0) P (circleCopy τ l c)):=by
  cases c with
  | inl c=>exact wholeNetworkSourceColor_eq_root τ l hshape P c.1 c.2
  | inr c=>cases c with
    | inr b=>rfl
    | inl c=>
      rcases c with ⟨b,e,u⟩
      have hz:=wholeNetworkRow_eq_slot τ l hshape P (gramCircleSlot τ l (fun _=>0) b e u 0)
      have hh:=wholeNetworkWalkRow_eq_root τ l hshape P b e.castSucc
      have hs : wholeNetworkRowClass τ l hshape P (.inr ⟨b,e.castSucc⟩)=
          wholeNetworkColorClass τ l hshape P
            (coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ (.inr (.inl ⟨b,(e,u)⟩)))):=by
        simpa only [gramCircleSlot_row,ite_true,slotConstraintColor,gramCircleSlot_circle] using hz
      exact hs.symm.trans hh

 theorem wholeNetworkPhysicalRow_reaches_root (r : Row τ l) :
    ∃b,wholeNetworkRowClass τ l hshape P r=
      wholeNetworkColorClass τ l hshape P (rootConstraintClass τ l (fun _=>0) P b):=by
  cases r with
  | inr r=>exact ⟨r.1,wholeNetworkWalkRow_eq_root τ l hshape P r.1 r.2⟩
  | inl r=>
    rcases r with ⟨b,q⟩
    refine ⟨b,?_⟩
    exact (wholeNetworkRow_eq_endpoint τ l hshape P (.inl ⟨b,q⟩) 0).trans
      ((congrArg (wholeNetworkColorClass τ l hshape P)
        (rowEndpointColor_source τ l hshape P b q 0)).trans
          (wholeNetworkSourceColor_eq_root τ l hshape P b 0))

 theorem wholeNetworkVertex_reaches_root (v : WholeNetworkVertex τ l P) :
    ∃b,Quotient.mk (componentSetoid (wholeNetworkLeft τ l hshape P)
      (wholeNetworkRight τ l hshape P)) v=
      wholeNetworkColorClass τ l hshape P (rootConstraintClass τ l (fun _=>0) P b):=by
  cases v with
  | inl R=>
    induction R using Quotient.inductionOn with
    | _ r=>exact wholeNetworkPhysicalRow_reaches_root τ l hshape P r
  | inr K=>
    induction K using Quotient.inductionOn with
    | _ C=>
      induction C using Quotient.inductionOn with
      | _ c=>exact ⟨circleCopy τ l c,wholeNetworkPhysicalCircle_eq_root τ l hshape P c⟩

end Reach
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `network_count` -/

section

/-! # Actual Schur row/color incidence count with true root components

The root-reaching original walk makes the map from actual root constraint
classes onto the full bipartite network component quotient surjective.
The exact multigraph vertex bound therefore charges only true root
components, with no independently supplied connectedness hypothesis.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport FiniteIncidence
variable {I : Type*} [Fintype I]

noncomputable local instance schurWholeCountQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

section NetworkCount
variable (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
  (P : RawPairing τ l (fun _=>0))

noncomputable def wholeNetworkRootComponent
    (c : rootConstraintComponents τ l (fun _=>0) P) : WholeNetworkComponents τ l hshape P:=
  wholeNetworkColorClass τ l hshape P c.val

 theorem wholeNetworkRootComponent_surjective :
    Function.Surjective (wholeNetworkRootComponent τ l hshape P):=by
  intro K
  induction K using Quotient.inductionOn with
  | _ v=>
    obtain ⟨b,hb⟩:=wholeNetworkVertex_reaches_root τ l hshape P v
    refine ⟨⟨rootConstraintClass τ l (fun _=>0) P b,?_⟩,hb.symm⟩
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

 theorem wholeNetwork_components_le_rootComponents :
    Nat.card (WholeNetworkComponents τ l hshape P)≤
      (rootConstraintComponents τ l (fun _=>0) P).card:=by
  have h:=Nat.card_le_card_of_surjective _ (wholeNetworkRootComponent_surjective τ l hshape P)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

 theorem wholeNetwork_vertex_edge_bound :
    Nat.card (Quotient (rowSetoid τ l (fun _=>0) P))+Nat.card (ConstraintColor τ l P)≤
      Nat.card (WholeNetworkEdge τ l hshape P)+(rootConstraintComponents τ l (fun _=>0) P).card:=by
  have hv:=vertices_le_edges_add_components
    (wholeNetworkLeft τ l hshape P) (wholeNetworkRight τ l hshape P)
  have hc:=wholeNetwork_components_le_rootComponents τ l hshape P
  have hs : Nat.card (WholeNetworkVertex τ l P)=
      Nat.card (Quotient (rowSetoid τ l (fun _=>0) P))+Nat.card (ConstraintColor τ l P):=Nat.card_sum
  calc
    _=Nat.card (WholeNetworkVertex τ l P):=hs.symm
    _≤ Nat.card (WholeNetworkEdge τ l hshape P)+Nat.card (WholeNetworkComponents τ l hshape P):=hv
    _≤ _:=Nat.add_le_add_left hc _

 theorem wholeNetwork_edge_card :
    Nat.card (WholeNetworkEdge τ l hshape P)=
      ∑R : Quotient (rowSetoid τ l (fun _=>0) P),(rowClassConstraintColors τ l hshape P R).card:=by
  change Nat.card (ΣR : Quotient (rowSetoid τ l (fun _=>0) P),
    rowClassConstraintColors τ l hshape P R)=_
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]

 theorem wholeNetwork_row_color_count :
    Nat.card (Quotient (rowSetoid τ l (fun _=>0) P))+Nat.card (ConstraintColor τ l P)≤
      (∑R : Quotient (rowSetoid τ l (fun _=>0) P),(rowClassConstraintColors τ l hshape P R).card)+
        (rootConstraintComponents τ l (fun _=>0) P).card:=by
  simpa only [wholeNetwork_edge_card] using wholeNetwork_vertex_edge_bound τ l hshape P

/-- The dimension exponent after the genuine row/color graph elimination.
The remaining source-topology term is explicit; no sign is asserted for it. -/
 theorem wholeNetwork_dimension_lower_bound :
    2*(Nat.card (Row τ l) : ℤ)+1-
        2*(Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)) : ℤ)-
        (Nat.card (Quotient (circleSetoid τ l (fun _=>0) P)) : ℤ)+
        ((rootConstraintComponents τ l (fun _=>0) P).card : ℤ)≥
      2*((Nat.card (Row τ l) : ℤ)-(Nat.card (WholeNetworkEdge τ l hshape P) : ℤ))+
        2*(Nat.card (ConstraintColor τ l P) : ℤ)-
        (Nat.card (Quotient (circleSetoid τ l (fun _=>0) P)) : ℤ)-
        ((rootConstraintComponents τ l (fun _=>0) P).card : ℤ)+1:=by
  have h:=wholeNetwork_vertex_edge_bound τ l hshape P
  omega

end NetworkCount
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
