import graph.offdiag.schur.free.row_slots
import graph.offdiag.schur.normal.incidence_equiv

/-!
# Neighbor transport

This module collects the following parts, each in its own section:

- `circle_slots`: Exact two-slot charts of the original Schur-walk Gram circles
- `neighbor_transport`: Genuine receiver endpoints across one normal shared source circle
-/

/-! ## `circle_slots` -/

section

/-! # Exact two-slot charts of the original Schur-walk Gram circles

The endpoints are the literal two adjacent walk positions. Distinct
numerical samples or coordinates are not required for these physical
identities or the full coverage and cardinality theorem.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*}

def circleCopy (τ : I→ FramedShape) (l : I→ℕ) : Circle τ l→ I:=
  Sum.elim Sigma.fst (Sum.elim Sigma.fst id)

theorem circleCopy_factorCircle (τ : I→ FramedShape) (l : I→ℕ) (f : Factor τ l) :
    circleCopy τ l (factorCircle τ l f)=factorCopy τ l f:=by
  cases f with
  | inr b=>rfl
  | inl f=>rcases f with ⟨b,f⟩;cases f with
    | inr g=>rfl
    | inl f=>cases f <;> rfl

def gramCircleSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin (l b)) (u r : Fin 2) : GlobalSlots (sectorDegree τ l s):=
  ⟨.inl ⟨b,.inr (e,⟨u.val+2*r.val,by have hu:=u.isLt;have hr:=r.isLt;omega⟩)⟩,
    ⟨0,by change 0<1;omega⟩⟩

@[simp] theorem gramCircleSlot_circle (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin (l b)) (u r : Fin 2) :
    factorCircle τ l (gramCircleSlot τ l s b e u r).1=.inr (.inl ⟨b,(e,u)⟩):=by
  fin_cases u <;> fin_cases r <;> norm_num [gramCircleSlot,factorCircle]

theorem gramCircleSlot_row (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin (l b)) (u r : Fin 2) :
    factorRow τ l (gramCircleSlot τ l s b e u r).1=
      .inr ⟨b,if r=0 then e.castSucc else e.succ⟩:=by
  fin_cases u <;> fin_cases r <;> norm_num [gramCircleSlot,factorRow]

private def gramFactorPortCode (τ : I→ FramedShape) (l : I→ℕ) : Factor τ l→ℕ
  | .inl ⟨_,.inr f⟩=>f.2.val
  | _=>0

theorem gramCircleSlot_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin (l b)) (u : Fin 2) : Function.Injective (gramCircleSlot τ l s b e u):=by
  intro r t h
  have hh:=congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>gramFactorPortCode τ l z.1) h
  change u.val+2*r.val=u.val+2*t.val at hh
  exact Fin.ext (by omega)

/-- Both original endpoint slots are covered, including a genuine sample
loop; numerical equality never identifies their original factor colors. -/
theorem gramCircleSlot_covers (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin (l b)) (u : Fin 2) (z : GlobalSlots (sectorDegree τ l s))
    (hz : factorCircle τ l z.1=.inr (.inl ⟨b,(e,u)⟩)) :
    ∃r : Fin 2,gramCircleSlot τ l s b e u r=z:=by
  have hb:=congrArg (circleCopy τ l) hz
  rw [circleCopy_factorCircle] at hb
  rcases z with ⟨f,t⟩
  cases f with
  | inr b'=>cases hz
  | inl f=>
    rcases f with ⟨b',f⟩
    change b'=b at hb
    subst b'
    cases f with
    | inl f=>cases f <;> cases hz
    | inr f=>
      rcases f with ⟨e',v⟩
      change (Sum.inr (Sum.inl (⟨b,(e',⟨v.val%2,Nat.mod_lt _ (by omega)⟩)⟩ : VerticalRootPairGramWick.GramCircles l)) : Circle τ l)=
        .inr (.inl ⟨b,(e,u)⟩) at hz
      have hh:=Sum.inl.inj (Sum.inr.inj hz)
      have he:=congrArg (fun g : VerticalRootPairGramWick.GramCircles l=>g.2.1.val) hh
      have hu:=congrArg (fun g : VerticalRootPairGramWick.GramCircles l=>g.2.2.val) hh
      change e'.val=e.val at he
      have he' : e'=e:=Fin.ext he
      subst e'
      change v.val%2=u.val at hu
      let r : Fin 2:=⟨v.val/2,by have hv:=v.isLt;omega⟩
      refine ⟨r,freeSlot_ext _ _ ?_ ?_⟩
      · apply congrArg (fun g : Fin (l b)×Fin 4=>(Sum.inl ⟨b,Sum.inr g⟩ : Factor τ l))
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change u.val+2*r.val=v.val
          dsimp [r]
          omega
      · change 0=t.val
        have ht:=t.isLt
        change t.val<1 at ht
        omega

noncomputable def gramCircleSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin (l b)) (u : Fin 2) :
    Fin 2≃{z : GlobalSlots (sectorDegree τ l s) // factorCircle τ l z.1=.inr (.inl ⟨b,(e,u)⟩)}:=
  Equiv.ofBijective (fun r=>⟨gramCircleSlot τ l s b e u r,gramCircleSlot_circle τ l s b e u r⟩) (by
    constructor
    · intro r t h
      exact gramCircleSlot_injective τ l s b e u (congrArg Subtype.val h)
    · intro z
      obtain ⟨r,hr⟩:=gramCircleSlot_covers τ l s b e u z.val z.property
      exact ⟨r,Subtype.ext hr⟩)

theorem gramCircleSlots_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin (l b)) (u : Fin 2) :
    Nat.card {z : GlobalSlots (sectorDegree τ l s) // factorCircle τ l z.1=.inr (.inl ⟨b,(e,u)⟩)}=2:=by
  rw [←Nat.card_congr (gramCircleSlotsEquiv τ l s b e u),Nat.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `neighbor_transport` -/

section

/-! # Genuine receiver endpoints across one normal shared source circle

The shared original source circle has two actual entering slots. If its
normal partner is a literal Gram circle, the two receiver rows are exactly
that edge's two chronological endpoints. Copy and depth are derived.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} {d m : ℕ}

/-- No target path, kind, copy or depth is included as a decoding premise. -/
theorem normal_source_neighbors_gram_endpoints
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q q' : Fin (τ b).squares) (hqq : q≠q')
    (c : Fin ((τ b).interior+2)) (hc : 2≤ c.val)
    (hqc : 0<(τ b).edge q c) (hq'c : 0<(τ b).edge q' c)
    (a a' : Row τ l) (hr : TwoRowFiber τ l S A (.inl ⟨b,q⟩) a)
    (hr' : TwoRowFiber τ l S A (.inl ⟨b,q'⟩) a')
    (b' : I) (e : Fin (l b')) (u : Fin 2)
    (hcircle : TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) (.inr (.inl ⟨b',(e,u)⟩))) :
    (a=.inr ⟨b',e.castSucc⟩ ∧ a'=.inr ⟨b',e.succ⟩) ∨
      (a=.inr ⟨b',e.succ⟩ ∧ a'=.inr ⟨b',e.castSucc⟩):=by
  let v : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,⟨0,hqc⟩⟩
  let v' : VerticalRootPairGramWick.SourceRowSlots (τ b) q':=⟨c,⟨0,hq'c⟩⟩
  have hrow:=source_row_mate_of_twoFiber τ l S C A D x W b q a hr v
  have hrow':=source_row_mate_of_twoFiber τ l S C A D x W b q' a' hr' v'
  have hcol:=source_interior_circle_mate_of_twoFiber τ l S C A D x W b q v hc _ hcircle
  have hcol':=source_interior_circle_mate_of_twoFiber τ l S C A D x W b q' v' hc _ hcircle
  obtain ⟨r,hrslot⟩:=gramCircleSlot_covers τ l (fun b=>(x b).1) b' e u
    (W.val.val (sourceSlot τ l x b q v)) hcol
  obtain ⟨r',hr'slot⟩:=gramCircleSlot_covers τ l (fun b=>(x b).1) b' e u
    (W.val.val (sourceSlot τ l x b q' v')) hcol'
  have hne : r≠r':=by
    intro he
    subst r'
    have hw:= (W.val.val).injective (hrslot.symm.trans hr'slot)
    have hh:=congrArg (fun z : GlobalSlots (sectorDegree τ l (fun b=>(x b).1))=>factorRow τ l z.1) hw
    have hq:=congrArg (fun y : VerticalRootPairGramWick.SourceRows τ=>y.2.val) (Sum.inl.inj hh)
    exact hqq (Fin.ext hq)
  have ha : a=.inr ⟨b',if r=0 then e.castSucc else e.succ⟩:=by
    calc
      a=factorRow τ l (W.val.val (sourceSlot τ l x b q v)).1:=hrow.symm
      _=factorRow τ l (gramCircleSlot τ l (fun b=>(x b).1) b' e u r).1:=by rw [hrslot]
      _=_:=gramCircleSlot_row τ l (fun b=>(x b).1) b' e u r
  have ha' : a'=.inr ⟨b',if r'=0 then e.castSucc else e.succ⟩:=by
    calc
      a'=factorRow τ l (W.val.val (sourceSlot τ l x b q' v')).1:=hrow'.symm
      _=factorRow τ l (gramCircleSlot τ l (fun b=>(x b).1) b' e u r').1:=by rw [hr'slot]
      _=_:=gramCircleSlot_row τ l (fun b=>(x b).1) b' e u r'
  fin_cases r <;> fin_cases r'
  · exact False.elim (hne rfl)
  · exact Or.inl ⟨by simpa using ha,by simpa using ha'⟩
  · exact Or.inr ⟨by simpa using ha,by simpa using ha'⟩
  · exact False.elim (hne rfl)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
