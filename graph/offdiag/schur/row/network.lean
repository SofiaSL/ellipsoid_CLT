import graph.offdiag.schur.endpoint.pt_count
import graph.matching.fiber_uncut_row_label

/-!
# Network

This module collects the following parts, each in its own section:

- `network_capacity`: Actual row-class constraint networks have the sharp branching capacity
- `network_connected`: The genuine constraint network of a generated row class is connected
-/

/-! ## `network_capacity` -/

section

/-! # Actual row-class constraint networks have the sharp branching capacity

Vertices are exactly the occupied genuine endpoint colors in one generated
row class; edges are its original physical rows. The same original matching
provides a second endpoint address at every occupied color. Thus this real
network has minimum degree two. If it has at least two colors, its branching
excess is at most twice the actual row continuation excess.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport FiniteIncidence
variable {I : Type*} [Fintype I]

noncomputable local instance schurEndpointCapacityQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

abbrev RowClassPhysicalRows (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (R : Quotient (rowSetoid τ l (fun _=>0) P)):=
  {r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) P) r=R}

noncomputable def rowClassEndpointColor (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P))
    (a : RowClassPhysicalRows τ l P R×Fin 2) : ConstraintColor τ l P:=
  rowEndpointColor τ l hshape P a.1.val a.2

 omit [Fintype I] in
 theorem rowClassEndpointColor_has_other {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
    (R : Quotient (rowSetoid τ l (fun _=>0) W.val))
    (a : RowClassPhysicalRows τ l W.val R×Fin 2) :
    ∃b : RowClassPhysicalRows τ l W.val R×Fin 2,b≠a ∧
      rowClassEndpointColor τ l hshape W.val R b=rowClassEndpointColor τ l hshape W.val R a:=by
  classical
  let z:=rowEndpointSlot τ l hshape a.1.val a.2 0
  let w:=W.val.val z
  let u:=(rowEndpointSlotsEquiv τ l hshape (factorRow τ l w.1)).symm ⟨w,rfl⟩
  have hr : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (factorRow τ l w.1)=R:=by
    exact (Quotient.sound (rowSetoid_mate τ l (fun _=>0) W.val z)).trans
      ((congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) W.val))
        (rowEndpointSlot_row τ l hshape a.1.val a.2 0)).trans a.1.property)
  let b : RowClassPhysicalRows τ l W.val R×Fin 2:=(⟨factorRow τ l w.1,hr⟩,u.1)
  have hbslot : rowEndpointSlot τ l hshape b.1.val b.2 u.2=w:=by
    exact congrArg Subtype.val ((rowEndpointSlotsEquiv τ l hshape (factorRow τ l w.1)).apply_symm_apply ⟨w,rfl⟩)
  have hne : b≠a:=by
    intro he
    have hs : W.val.val z=rowEndpointSlot τ l hshape a.1.val a.2 u.2:=by
      exact hbslot.symm.trans (congrArg (fun v : RowClassPhysicalRows τ l W.val R×Fin 2=>
        rowEndpointSlot τ l hshape v.1.val v.2 u.2) he)
    exact rowEndpointSlot_mate_ne_same_endpoint τ l S C A D X W hshape hD a.1.val a.2 0 u.2 hs
  refine ⟨b,hne,?_⟩
  calc
    _=slotConstraintColor τ l W.val (rowEndpointSlot τ l hshape b.1.val b.2 u.2):=
      (rowEndpointSlot_color τ l hshape W.val b.1.val b.2 u.2).symm
    _=slotConstraintColor τ l W.val w:=congrArg (slotConstraintColor τ l W.val) hbslot
    _=slotConstraintColor τ l W.val z:=slotConstraintColor_mate τ l W.val z
    _=rowClassEndpointColor τ l hshape W.val R a:=rowEndpointSlot_color τ l hshape W.val a.1.val a.2 0

 theorem rowClassEndpointColor_fiber_card_ge_two {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
    (R : Quotient (rowSetoid τ l (fun _=>0) W.val))
    (a : RowClassPhysicalRows τ l W.val R×Fin 2) :
    2 ≤ Nat.card {b : RowClassPhysicalRows τ l W.val R×Fin 2 //
      rowClassEndpointColor τ l hshape W.val R b=rowClassEndpointColor τ l hshape W.val R a}:=by
  obtain ⟨b,hne,hc⟩:=rowClassEndpointColor_has_other τ l S C A D X W hshape hD R a
  let x : {b : RowClassPhysicalRows τ l W.val R×Fin 2 //
      rowClassEndpointColor τ l hshape W.val R b=rowClassEndpointColor τ l hshape W.val R a}:=⟨a,rfl⟩
  let y : {b : RowClassPhysicalRows τ l W.val R×Fin 2 //
      rowClassEndpointColor τ l hshape W.val R b=rowClassEndpointColor τ l hshape W.val R a}:=⟨b,hc⟩
  have hxy : x≠y:=by intro h;exact hne (congrArg Subtype.val h).symm
  have h:=Fintype.one_lt_card_iff.mpr ⟨x,y,hxy⟩
  rw [←Nat.card_eq_fintype_card] at h
  omega

noncomputable def rowClassConstraintColors (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P)) : Finset (ConstraintColor τ l P):=
  Finset.univ.image (rowClassEndpointColor τ l hshape P R)

noncomputable def rowClassNetworkEndpoint (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P))
    (e : Fin 2) (r : RowClassPhysicalRows τ l P R) : rowClassConstraintColors τ l hshape P R:=
  ⟨rowClassEndpointColor τ l hshape P R (r,e),Finset.mem_image.mpr ⟨(r,e),Finset.mem_univ _,rfl⟩⟩

 theorem rowClassNetwork_degree_eq_endpoint_fiber
    (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P)) (v : rowClassConstraintColors τ l hshape P R) :
    incidenceDegree (rowClassNetworkEndpoint τ l hshape P R 0)
      (rowClassNetworkEndpoint τ l hshape P R 1) v=
      Nat.card {a : RowClassPhysicalRows τ l P R×Fin 2 //rowClassEndpointColor τ l hshape P R a=v.val}:=by
  classical
  simp only [incidenceDegree,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib]
  apply congrArg₂ (fun a b : ℕ=>a+b)
  · apply Finset.sum_congr rfl
    intro r _
    have he : rowClassNetworkEndpoint τ l hshape P R 0 r=v ↔
        rowClassEndpointColor τ l hshape P R (r,0)=v.val:=Subtype.ext_iff
    simp only [he]
  · apply Finset.sum_congr rfl
    intro r _
    have he : rowClassNetworkEndpoint τ l hshape P R 1 r=v ↔
        rowClassEndpointColor τ l hshape P R (r,1)=v.val:=Subtype.ext_iff
    simp only [he]

 theorem rowClassNetwork_branch_capacity {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
    (R : Quotient (rowSetoid τ l (fun _=>0) W.val))
    (hcolors : 2≤(rowClassConstraintColors τ l hshape W.val R).card) :
    incidenceBranchCost (rowClassNetworkEndpoint τ l hshape W.val R 0)
      (rowClassNetworkEndpoint τ l hshape W.val R 1)≤
      2*(Nat.card (RowClassPhysicalRows τ l W.val R)-2):=by
  apply branch_capacity_of_min_degree_two
  · intro v
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp v.property
    have hn:=rowClassEndpointColor_fiber_card_ge_two τ l S C A D X W hshape hD R a
    have he:=congrArg (fun c : ConstraintColor τ l W.val=>
      Nat.card {b : RowClassPhysicalRows τ l W.val R×Fin 2 //
        rowClassEndpointColor τ l hshape W.val R b=c}) ha
    exact (hn.trans_eq he).trans_eq
      (rowClassNetwork_degree_eq_endpoint_fiber τ l hshape W.val R v).symm
  · simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hcolors

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `network_connected` -/

section

/-! # The genuine constraint network of a generated row class is connected

Original row generators are actual mate edges. A mate has one constraint
color on both ends; each physical row joins its two computed endpoint
colors. Transporting along the actual generated row relation therefore
connects all occupied colors, without a selected transition graph.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport FiniteIncidence
variable {I : Type*} [Fintype I]

noncomputable local instance schurNetworkConnectedQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

section Network
variable (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
  (P : RawPairing τ l (fun _=>0)) (R : Quotient (rowSetoid τ l (fun _=>0) P))

abbrev RowNetworkComponents:=Quotient (componentSetoid
  (rowClassNetworkEndpoint τ l hshape P R 0) (rowClassNetworkEndpoint τ l hshape P R 1))

noncomputable def rowNetworkRowComponent (r : RowClassPhysicalRows τ l P R) :
    RowNetworkComponents τ l hshape P R:=
  Quotient.mk _ (rowClassNetworkEndpoint τ l hshape P R 0 r)

 theorem rowNetworkRowComponent_eq_endpoint (r : RowClassPhysicalRows τ l P R) (e : Fin 2) :
    rowNetworkRowComponent τ l hshape P R r=
      Quotient.mk _ (rowClassNetworkEndpoint τ l hshape P R e r):=by
  fin_cases e
  · rfl
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge r))

 theorem rowNetworkRowComponent_eq_of_color (r t : RowClassPhysicalRows τ l P R) (e f : Fin 2)
    (hc : rowClassEndpointColor τ l hshape P R (r,e)=rowClassEndpointColor τ l hshape P R (t,f)) :
    rowNetworkRowComponent τ l hshape P R r=rowNetworkRowComponent τ l hshape P R t:=by
  have hv : rowClassNetworkEndpoint τ l hshape P R e r=rowClassNetworkEndpoint τ l hshape P R f t:=
    Subtype.ext hc
  exact (rowNetworkRowComponent_eq_endpoint τ l hshape P R r e).trans
    ((congrArg (Quotient.mk _) hv).trans (rowNetworkRowComponent_eq_endpoint τ l hshape P R t f).symm)

 theorem rowNetworkRowComponent_mate (z : GlobalSlots (sectorDegree τ l (fun _=>0)))
    (hz : Quotient.mk (rowSetoid τ l (fun _=>0) P) (factorRow τ l z.1)=R) :
    rowNetworkRowComponent τ l hshape P R
      ⟨factorRow τ l (P.val z).1,(Quotient.sound (rowSetoid_mate τ l (fun _=>0) P z)).trans hz⟩=
      rowNetworkRowComponent τ l hshape P R ⟨factorRow τ l z.1,hz⟩:=by
  let r : RowClassPhysicalRows τ l P R:=
    ⟨factorRow τ l (P.val z).1,(Quotient.sound (rowSetoid_mate τ l (fun _=>0) P z)).trans hz⟩
  let t : RowClassPhysicalRows τ l P R:=⟨factorRow τ l z.1,hz⟩
  obtain ⟨u,hu⟩:=rowEndpointSlot_covers τ l hshape (P.val z)
  obtain ⟨v,hv⟩:=rowEndpointSlot_covers τ l hshape z
  apply rowNetworkRowComponent_eq_of_color τ l hshape P R r t u.1 v.1
  calc
    _=slotConstraintColor τ l P (rowEndpointSlot τ l hshape r.val u.1 u.2):=
      (rowEndpointSlot_color τ l hshape P r.val u.1 u.2).symm
    _=slotConstraintColor τ l P (P.val z):=congrArg (slotConstraintColor τ l P) hu
    _=slotConstraintColor τ l P z:=slotConstraintColor_mate τ l P z
    _=slotConstraintColor τ l P (rowEndpointSlot τ l hshape t.val v.1 v.2):=
      (congrArg (slotConstraintColor τ l P) hv).symm
    _=rowClassEndpointColor τ l hshape P R (t,v.1):=rowEndpointSlot_color τ l hshape P t.val v.1 v.2

 theorem rowNetworkRowComponent_constant (r t : RowClassPhysicalRows τ l P R) :
    rowNetworkRowComponent τ l hshape P R r=rowNetworkRowComponent τ l hshape P R t:=by
  classical
  let f : Row τ l→ Option (RowNetworkComponents τ l hshape P R):=fun r=>
    if h : Quotient.mk (rowSetoid τ l (fun _=>0) P) r=R then
      some (rowNetworkRowComponent τ l hshape P R ⟨r,h⟩) else none
  have hf : rowSetoid τ l (fun _=>0) P≤ Setoid.ker f:=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate z=>
      have hm:=Quotient.sound (rowSetoid_mate τ l (fun _=>0) P z)
      by_cases hz : Quotient.mk (rowSetoid τ l (fun _=>0) P) (factorRow τ l z.1)=R
      · have hw:=hm.trans hz
        change f (factorRow τ l (P.val z).1)=f (factorRow τ l z.1)
        simp only [f,dite_eq_left hw,dite_eq_left hz]
        exact congrArg some (rowNetworkRowComponent_mate τ l hshape P R z hz)
      · have hw : Quotient.mk (rowSetoid τ l (fun _=>0) P) (factorRow τ l (P.val z).1)≠R:=
          fun h=>hz (hm.symm.trans h)
        change f (factorRow τ l (P.val z).1)=f (factorRow τ l z.1)
        simp only [f,dite_eq_right hw,dite_eq_right hz]
  have hrt:=hf (Quotient.exact (r.property.trans t.property.symm))
  change f r.val=f t.val at hrt
  simp only [f,dite_eq_left r.property,dite_eq_left t.property] at hrt
  exact Option.some.inj hrt

 theorem rowClassNetwork_connected
    (v w : rowClassConstraintColors τ l hshape P R) :
    (componentSetoid (rowClassNetworkEndpoint τ l hshape P R 0)
      (rowClassNetworkEndpoint τ l hshape P R 1)).r v w:=by
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp v.property
  obtain ⟨b,_,hb⟩:=Finset.mem_image.mp w.property
  have hva : v=rowClassNetworkEndpoint τ l hshape P R a.2 a.1:=Subtype.ext ha.symm
  have hwb : w=rowClassNetworkEndpoint τ l hshape P R b.2 b.1:=Subtype.ext hb.symm
  apply Quotient.exact
  calc
    Quotient.mk _ v=rowNetworkRowComponent τ l hshape P R a.1:=by
      rw [hva]
      exact (rowNetworkRowComponent_eq_endpoint τ l hshape P R a.1 a.2).symm
    _=rowNetworkRowComponent τ l hshape P R b.1:=rowNetworkRowComponent_constant τ l hshape P R a.1 b.1
    _=Quotient.mk _ w:=by
      rw [hwb]
      exact rowNetworkRowComponent_eq_endpoint τ l hshape P R b.1 b.2

end Network
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
