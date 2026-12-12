import graph.offdiag.schur.normal.incidence_equiv
import graph.offdiag.schur.gram.neighbor_transport
import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.local.source

/-!
# H2 receiver

This module collects the following parts, each in its own section:

- `source_partner_copy`: One actual mate pins the partner copy of a fully normal proper source
- `h2_receiver`: A normal original H₂ source incidence has an H₂ receiver color
-/

/-! ## `source_partner_copy` -/

section

/-! # One actual mate pins the partner copy of a fully normal proper source

This is a consequence of the literal source graph and original Wick
incidences. Every source row has a genuine two-row numerical fiber;
interior source circles have genuine two-circle fibers. Shared interior
circles propagate the receiver's literal copy. Boundary columns have one
source slot, so they cannot introduce an independent choice. The actual
proper-source connectivity then gives one partner copy for the whole
source, without a target-copy or global-decoder premise.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport
variable {I : Type*} {d m : ℕ}

private theorem boundary_source_rows_eq {σ : FramedShape} (hσ : ProperHorizontalShape σ)
    (q q' : Fin σ.squares) (c : Fin (σ.interior+2)) (hc : c.val<2)
    (hq : 0<σ.edge q c) (hq' : 0<σ.edge q' c) : q=q':=by
  have hcard : Fintype.card (SourceCircleSlots σ c)=1:=by
    rw [sourceCircleSlots_card_column,horizontal_source_regularColumns hσ c,
      ite_eq_left c.isLt,ite_eq_left hc]
  let : Subsingleton (SourceCircleSlots σ c):=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have he : (⟨q,⟨0,hq⟩⟩ : SourceCircleSlots σ c)=⟨q',⟨0,hq'⟩⟩:=Subsingleton.elim _ _
  exact congrArg Sigma.fst he

/-- An incidence-constant row coloring is constant on the actual connected
proper source; the proof uses its genuine grammar-derived connectivity. -/
theorem proper_source_row_color_constant {σ : FramedShape} (hσ : ProperHorizontalShape σ)
    {J : Type*} (f : Fin σ.squares→ J)
    (hshared : ∀(q q' : Fin σ.squares)(c : Fin (σ.interior+2)),
      0<σ.edge q c→0<σ.edge q' c→ f q=f q') (q q' : Fin σ.squares) : f q=f q':=by
  let neighbor (c : Fin (σ.interior+2)) : Fin σ.squares:=
    Classical.choose (source_circle_has_positive_incidence hσ c)
  have hn (c : Fin (σ.interior+2)) : 0<σ.edge (neighbor c) c:=
    Classical.choose_spec (source_circle_has_positive_incidence hσ c)
  let color : σ.toShape.Vertex→ J:=Sum.elim f (fun c=>f (neighbor c))
  have hi (a : Fin σ.squares) (c : Fin (σ.interior+2)) (h : 0<σ.edge a c) :
      color (.inl a)=color (.inr c):=hshared a (neighbor c) c h (hn c)
  have ha {x y : σ.toShape.Vertex} (h : σ.toShape.Adjacent x y) : color x=color y:=by
    cases x with
    | inl a=>cases y with
      | inl a'=>cases h
      | inr c=>exact hi a c (Nat.pos_of_ne_zero h)
    | inr c=>cases y with
      | inr c'=>cases h
      | inl a=>exact (hi a c (Nat.pos_of_ne_zero h)).symm
  have hr (x : σ.toShape.Vertex) : color (.inr σ.toShape.left)=color x:=by
    induction horizontal_source_connected hσ x with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (ha h)
  exact (hr (.inl q)).symm.trans (hr (.inl q'))

section Actual
variable (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d)
  (W : SchurSourceProductPairing τ l S C A D x) (b : I)
  (hshape : ProperHorizontalShape (τ b))
  (R : Fin (τ b).squares→ Row τ l)
  (hR : ∀q,TwoRowFiber τ l S A (.inl ⟨b,q⟩) (R q))
  (hC : ∀c : Fin ((τ b).interior+2),2≤ c.val→
    ∃t : Circle τ l,TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) t)

include S C A D x W hshape hR hC

private theorem normal_source_shared_circle_partner_copy
    (q q' : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (hq : 0<(τ b).edge q c) (hq' : 0<(τ b).edge q' c) :
    rowCopy τ l (R q)=rowCopy τ l (R q'):=by
  by_cases hc : c.val<2
  · exact congrArg (fun a=>rowCopy τ l (R a)) (boundary_source_rows_eq hshape q q' c hc hq hq')
  · have hc' : 2≤ c.val:=by omega
    obtain ⟨t,ht⟩:=hC c hc'
    have hp (a : Fin (τ b).squares) (ha : 0<(τ b).edge a c) :
        rowCopy τ l (R a)=circleCopy τ l t:=by
      let u : VerticalRootPairGramWick.SourceRowSlots (τ b) a:=⟨c,⟨0,ha⟩⟩
      have hr:=source_row_mate_of_twoFiber τ l S C A D x W b a (R a) (hR a) u
      have hz:=source_interior_circle_mate_of_twoFiber τ l S C A D x W b a u hc' t ht
      calc
        _=factorCopy τ l (W.val.val (sourceSlot τ l x b a u)).1:=by
          rw [←hr,rowCopy_factorRow]
        _=circleCopy τ l (factorCircle τ l (W.val.val (sourceSlot τ l x b a u)).1):=
          (circleCopy_factorCircle τ l _).symm
        _=circleCopy τ l t:=congrArg (circleCopy τ l) hz
    exact (hp q hq).trans (hp q' hq').symm

/-- No source row can choose an independent target copy inside a fully
normal actual proper source. -/
theorem normal_source_partner_copy_eq (q q' : Fin (τ b).squares) :
    rowCopy τ l (R q)=rowCopy τ l (R q'):=by
  apply proper_source_row_color_constant hshape (fun a=>rowCopy τ l (R a))
  intro a a' c ha ha'
  exact normal_source_shared_circle_partner_copy τ l S C A D x W b hshape R hR hC a a' c ha ha'

/-- A single real original source slot, rather than an auxiliary target
address, fixes the literal target copy of every source-row mate. -/
theorem normal_source_one_mate_pins_partner_copy
    (q0 : Fin (τ b).squares) (u0 : VerticalRootPairGramWick.SourceRowSlots (τ b) q0)
    (q : Fin (τ b).squares) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    factorCopy τ l (W.val.val (sourceSlot τ l x b q u)).1=
      factorCopy τ l (W.val.val (sourceSlot τ l x b q0 u0)).1:=by
  have hr:=source_row_mate_of_twoFiber τ l S C A D x W b q (R q) (hR q) u
  have hr0:=source_row_mate_of_twoFiber τ l S C A D x W b q0 (R q0) (hR q0) u0
  calc
    _=rowCopy τ l (R q):=by rw [←rowCopy_factorRow,hr]
    _=rowCopy τ l (R q0):=normal_source_partner_copy_eq τ l S C A D x W b hshape R hR hC q q0
    _=_:=by rw [←rowCopy_factorRow,hr0]

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `h2_receiver` -/

section

/-! # A normal original H₂ source incidence has an H₂ receiver color

The physical row-circle chart determines its original factor. Thus the
two distinct source slots, whose actual mates have one normal row and
one normal circle, land in one original factor of degree at least two.
Free Gram and boundary colors have degree one and are excluded literally.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport
variable {I : Type*}

/-- Original factor colors are uniquely specified by physical incidence,
including the two distinct physical endpoints of a free Gram circle. -/
theorem factorRowCircle_injective (τ : I→ FramedShape) (l : I→ℕ) :
    Function.Injective (fun f : Factor τ l=>(factorRow τ l f,factorCircle τ l f)):=by
  intro f g h
  have hr:=congrArg Prod.fst h
  have hc:=congrArg Prod.snd h
  have hb:=congrArg (rowCopy τ l) hr
  rw [rowCopy_factorRow,rowCopy_factorRow] at hb
  cases f with
  | inr b=>cases g with
    | inr b'=>exact congrArg Sum.inr hb
    | inl g=>rcases g with ⟨b',g⟩;cases g with
      | inr g=>cases hc
      | inl g=>cases g <;> cases hc
  | inl f=>
    rcases f with ⟨b,f⟩
    cases g with
    | inr b'=>cases f with
      | inr f=>cases hc
      | inl f=>cases f <;> cases hc
    | inl g=>
      rcases g with ⟨b',g⟩
      change b=b' at hb
      subst b'
      apply congrArg (fun a=>(Sum.inl ⟨b,a⟩ : Factor τ l))
      cases f with
      | inl f=>cases f with
        | inl f=>
          rcases f with ⟨q,c⟩
          cases g with
          | inr g=>cases hr
          | inl g=>cases g with
            | inr u=>cases hr
            | inl g=>
              rcases g with ⟨q',c'⟩
              have hq : q=q':=Fin.ext (congrArg (fun r : Row τ l=>match r with
                | .inl a=>a.2.val | .inr _=>0) hr)
              have hcc : c=c':=Fin.ext (congrArg (fun r : Circle τ l=>match r with
                | .inl a=>a.2.val | .inr _=>0) hc)
              cases hq;cases hcc;rfl
        | inr u=>cases g with
          | inr g=>cases hc
          | inl g=>cases g with
            | inl g=>cases hr
            | inr v=>
              have hu : u=v:=Fin.ext (congrArg (fun r : Circle τ l=>match r with
                | .inl a=>a.2.val | .inr _=>0) hc)
              cases hu;rfl
      | inr f=>cases g with
        | inl g=>cases g with
          | inl g=>cases hr
          | inr u=>cases hc
        | inr g=>
          rcases f with ⟨e,u⟩
          rcases g with ⟨e',v⟩
          have he : e=e':=Fin.ext (congrArg (fun r : Circle τ l=>match r with
            | .inr (.inl a)=>a.2.1.val | _=>0) hc)
          subst e'
          have hp:=congrArg (fun r : Circle τ l=>match r with
            | .inr (.inl a)=>a.2.2.val | _=>0) hc
          have hq:=congrArg (fun r : Row τ l=>match r with
            | .inr a=>a.2.val | _=>0) hr
          have huv : u=v:=by
            apply Fin.ext
            change u.val%2=v.val%2 at hp
            simp only [factorRow] at hq
            have hu:=u.isLt
            have hv:=v.isLt
            split_ifs at hq <;> simp only [Fin.val_castSucc,Fin.val_succ] at hq <;> omega
          cases huv;rfl

theorem two_distinct_slots_same_factor_degree_ge_two
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (z w : GlobalSlots (sectorDegree τ l s)) (hne : z≠w) (hf : z.1=w.1) :
    2 ≤ sectorDegree τ l s z.1:=by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  by_contra hd
  change ¬2 ≤ sectorDegree τ l s f at hd
  have hu:=u.isLt
  have hv:=v.isLt
  have he : u=v:=Fin.ext (by omega)
  cases he
  exact hne rfl

theorem source_index_ge_two_is_interior
    (σ : FramedShape) (hσ : ProperHorizontalShape σ)
    (q : Fin σ.squares) (c : Fin (σ.interior+2)) (h2 : 2≤σ.edge q c) : 2≤ c.val:=by
  have hi : Function.Injective (fun u : Fin (σ.edge q c)=>(⟨q,u⟩ : SourceCircleSlots σ c)):=by
    intro u v h
    exact Fin.ext (congrArg (fun z : SourceCircleSlots σ c=>z.2.val) h)
  have hb:=Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin,sourceCircleSlots_card_column,horizontal_source_regularColumns hσ c,
    ite_eq_left c.isLt] at hb
  by_contra hc
  have hc' : c.val<2:=by omega
  rw [ite_eq_left hc'] at hb
  omega

/-- The target color is a real source-H₂ color or the real output H₂ color.
No receiver-kind word, source-kernel, or free-label injectivity is supplied. -/
theorem normal_source_h2_mate_source_or_root {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x) (b : I)
    (hshape : ProperHorizontalShape (τ b))
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (h2 : 2≤(τ b).edge q c)
    (r : Row τ l) (hR : TwoRowFiber τ l S A (.inl ⟨b,q⟩) r)
    (t : Circle τ l) (hC : TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) t) :
    let z : GlobalSlots (sectorDegree τ l (fun i=>(x i).1)):=
      sourceSlot τ l x b q ⟨c,⟨0,by omega⟩⟩
    (∃(b' : I)(q' : Fin (τ b').squares)(c' : Fin ((τ b').interior+2)),
      (W.val.val z).1=.inl ⟨b',.inl (.inl (q',c'))⟩ ∧2≤(τ b').edge q' c') ∨
      ∃b' : I,(W.val.val z).1=.inr b':=by
  let u0 : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,⟨0,by omega⟩⟩
  let u1 : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,⟨1,by omega⟩⟩
  let z0:=sourceSlot τ l x b q u0
  let z1:=sourceSlot τ l x b q u1
  have hc2:=source_index_ge_two_is_interior (τ b) hshape q c h2
  have hr0:=source_row_mate_of_twoFiber τ l S C A D x W b q r hR u0
  have hr1:=source_row_mate_of_twoFiber τ l S C A D x W b q r hR u1
  have hc0:=source_interior_circle_mate_of_twoFiber τ l S C A D x W b q u0 hc2 t hC
  have hc1:=source_interior_circle_mate_of_twoFiber τ l S C A D x W b q u1 hc2 t hC
  have hf : (W.val.val z0).1=(W.val.val z1).1:=
    factorRowCircle_injective τ l (Prod.ext (hr0.trans hr1.symm) (hc0.trans hc1.symm))
  have hn : W.val.val z0≠W.val.val z1:=by
    intro h
    have he:=(W.val.val).injective h
    have hv:=congrArg (fun z : GlobalSlots (sectorDegree τ l (fun i=>(x i).1))=>z.2.val) he
    change (0 : ℕ)=1 at hv
    omega
  have hd:=two_distinct_slots_same_factor_degree_ge_two τ l (fun i=>(x i).1)
    (W.val.val z0) (W.val.val z1) hn hf
  change (∃(b' : I)(q' : Fin (τ b').squares)(c' : Fin ((τ b').interior+2)),
      (W.val.val z0).1=.inl ⟨b',.inl (.inl (q',c'))⟩ ∧2≤(τ b').edge q' c') ∨
      ∃b' : I,(W.val.val z0).1=.inr b'
  cases he : (W.val.val z0).1 with
  | inr b'=>exact Or.inr ⟨b',rfl⟩
  | inl f=>
    rcases f with ⟨b',f⟩
    rw [he] at hd
    cases f with
    | inl f=>cases f with
      | inl f=>exact Or.inl ⟨b',f.1,f.2,rfl,hd⟩
      | inr u=>change 2≤1 at hd;omega
    | inr f=>change 2≤1 at hd;omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
