import graph.vertical.root.pair.fixed.source
import graph.vertical.root.pair.generated.continuation_ledger
import graph.finite.quotient.boundary_merge
import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.root.pair.gram.normal_row_equiv
import graph.finite.row_slot_substitution_no_return
import graph.multi.walk.selected.one_walk
import graph.stationary.source_singleton_containing_slots
import graph.offdiag.schur.leading

/-!
# Source walk no leading

This module collects the following parts, each in its own section:

- `source_circles`: All physical circles of the compact two-walk source chart. The fixed circles retain both marked/ghost coordinates, both first hooks, and every original source coordinate. The remaining introduced coor
- `source_circle_transport`: Literal factor-circle, mate/trace quotient, and continuation-resource transport on the compact chart. Isolated ghost circles are present on both sides; no occupied-slot quotient is substituted for the
- `source_walk_no_return`: The extra compact source walks retain the genuine injected backbone rows of the original source. Their generated row classes are distinct, and every original slot at such a row has its mate outside th
- `source_walk_no_leading`: A positive leading interval joins its actual opened endpoints. The compact source-walk endpoints are distinct injected source rows, hence no such interval occurs. Only genuine raw/row reindexing is us
-/

/-! ## `source_circles` -/

section

/-! All physical circles of the compact two-walk source chart.
The fixed circles retain both marked/ghost coordinates, both first hooks,
and every original source coordinate. The remaining introduced coordinates
are the literal new source-walk Gram circles, with no quotient or deletion. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
variable {B : Type}

theorem sourceCircle_count (σ : FramedShape) (r : ℕ) :
    (FramedShape.stem r σ.wrap).interior+4=2*r+σ.interior+6 := by
  have h:=stem_circle_count r σ.wrap
  change (FramedShape.stem r σ.wrap).interior+2=2*r+(σ.interior+2)+2 at h
  omega

def sourceCircleMap (σ : FramedShape) (r : ℕ) :
    Fin (σ.interior+6)⊕(Fin r×Fin 2)→ Fin ((FramedShape.stem r σ.wrap).interior+4)
  | .inl c=>⟨if c.val<4 then c.val else 2*r+c.val,by
      have hc:=c.isLt
      have hs:=sourceCircle_count σ r
      split_ifs <;> omega⟩
  | .inr p=>⟨2*p.1.val+4+p.2.val,by
      have he:=p.1.isLt
      have hu:=p.2.isLt
      have hs:=sourceCircle_count σ r
      omega⟩

theorem sourceCircleMap_injective (σ : FramedShape) (r : ℕ) :
    Function.Injective (sourceCircleMap σ r) := by
  intro x y h
  have hv:=congrArg Fin.val h
  cases x with
  | inl c=>
    cases y with
    | inl d=>
      have he : c=d:=by
        apply Fin.ext
        change (if c.val<4 then c.val else 2*r+c.val)=
          (if d.val<4 then d.val else 2*r+d.val) at hv
        split_ifs at hv <;> omega
      exact congrArg Sum.inl he
    | inr p=>
      change (if c.val<4 then c.val else 2*r+c.val)=2*p.1.val+4+p.2.val at hv
      have he:=p.1.isLt
      have hu:=p.2.isLt
      split_ifs at hv <;> omega
  | inr p=>
    cases y with
    | inl c=>
      change 2*p.1.val+4+p.2.val=(if c.val<4 then c.val else 2*r+c.val) at hv
      have he:=p.1.isLt
      have hu:=p.2.isLt
      split_ifs at hv <;> omega
    | inr q=>
      change 2*p.1.val+4+p.2.val=2*q.1.val+4+q.2.val at hv
      have hu:=p.2.isLt
      have hv':=q.2.isLt
      have he : p.1=q.1:=Fin.ext (by omega)
      have hf : p.2=q.2:=Fin.ext (by omega)
      exact congrArg Sum.inr (Prod.ext he hf)

theorem sourceCircleMap_surjective (σ : FramedShape) (r : ℕ) :
    Function.Surjective (sourceCircleMap σ r) := by
  intro c
  have hs:=sourceCircle_count σ r
  have hc:=c.isLt
  by_cases h4 : c.val<4
  · let d : Fin (σ.interior+6):=⟨c.val,by omega⟩
    refine ⟨.inl d,?_⟩
    apply Fin.ext
    change (if c.val<4 then c.val else 2*r+c.val)=c.val
    rw [ite_eq_left h4]
  · by_cases hm : c.val<2*r+4
    · let e : Fin r:=⟨(c.val-4)/2,by omega⟩
      let u : Fin 2:=⟨(c.val-4)%2,Nat.mod_lt _ (by omega)⟩
      refine ⟨.inr (e,u),?_⟩
      apply Fin.ext
      change 2*((c.val-4)/2)+4+(c.val-4)%2=c.val
      omega
    · let d : Fin (σ.interior+6):=⟨c.val-2*r,by omega⟩
      refine ⟨.inl d,?_⟩
      apply Fin.ext
      change (if c.val-2*r<4 then c.val-2*r else 2*r+(c.val-2*r))=c.val
      rw [ite_eq_right (by omega)]
      omega

noncomputable def sourceCircleSplitEquiv (σ : FramedShape) (r : ℕ) :
    Fin (σ.interior+6)⊕(Fin r×Fin 2)≃Fin ((FramedShape.stem r σ.wrap).interior+4):=
  Equiv.ofBijective (sourceCircleMap σ r)
    ⟨sourceCircleMap_injective σ r,sourceCircleMap_surjective σ r⟩

@[simp] theorem sourceCircleSplitEquiv_fixed_val (σ : FramedShape) (r : ℕ)
    (c : Fin (σ.interior+6)) :
    (sourceCircleSplitEquiv σ r (.inl c)).val=if c.val<4 then c.val else 2*r+c.val:=rfl
@[simp] theorem sourceCircleSplitEquiv_internal_val (σ : FramedShape) (r : ℕ)
    (e : Fin r) (u : Fin 2) :
    (sourceCircleSplitEquiv σ r (.inr (e,u))).val=2*e.val+4+u.val:=rfl

/-- Inactive marked circles remain literal fixed metadata coordinates. -/
theorem sourceCircleSplitEquiv_ghost_iff (σ : FramedShape) (r : ℕ) (κ : Fin 3)
    (x : Fin (σ.interior+6)⊕(Fin r×Fin 2)) :
    sourceCircleGhost (FramedShape.stem r σ.wrap) κ (sourceCircleSplitEquiv σ r x)↔
      match x with
      | .inl c=>(κ=1 ∧ c.val=1)∨(κ=2 ∧ c.val=0)
      | .inr _=>False := by
  cases x with
  | inl c=>
    change ((κ=1 ∧ (if c.val<4 then c.val else 2*r+c.val)=1)∨
      (κ=2 ∧ (if c.val<4 then c.val else 2*r+c.val)=0))↔_
    by_cases hc : c.val<4
    · simp only [hc,ite_true]
    · simp only [hc,ite_false]
      constructor <;> rintro (⟨_,h⟩|⟨_,h⟩) <;> omega
  | inr p=>
    change ((κ=1 ∧ 2*p.1.val+4+p.2.val=1)∨
      (κ=2 ∧ 2*p.1.val+4+p.2.val=0))↔False
    constructor
    · rintro (⟨_,h⟩|⟨_,h⟩) <;> omega
    · intro h;cases h

abbrev FixedCircles (σ : B→ FramedShape):=Σb : B,Fin ((σ b).interior+6)
abbrev Circle (σ : B→ FramedShape) (r l : B→ℕ):=
  FixedCircles σ⊕(OuterCircles B⊕GramCircles (walkLength r l))

/-- Every original circle, including isolated ghosts and outer ports,
is represented once. No trace join is silently made by this chart. -/
noncomputable def circleEquiv (σ : B→ FramedShape) (r l : B→ℕ) :
    Circle σ r l≃PhysicalCircle (stemFamily σ r) l where
  toFun
    | .inl ⟨b,c⟩=>.inl ⟨b,sourceCircleSplitEquiv (σ b) (r b) (.inl c)⟩
    | .inr (.inl x)=>.inr (.inl x)
    | .inr (.inr ⟨.inl b,e,u⟩)=>.inr (.inr ⟨b,e,u⟩)
    | .inr (.inr ⟨.inr b,e,u⟩)=>.inl ⟨b,sourceCircleSplitEquiv (σ b) (r b) (.inr (e,u))⟩
  invFun
    | .inl ⟨b,c⟩=>
      match (sourceCircleSplitEquiv (σ b) (r b)).symm c with
      | .inl c=>.inl ⟨b,c⟩
      | .inr (e,u)=>.inr (.inr ⟨.inr b,e,u⟩)
    | .inr (.inl x)=>.inr (.inl x)
    | .inr (.inr ⟨b,e,u⟩)=>.inr (.inr ⟨.inl b,e,u⟩)
  left_inv x:=by
    cases x with
    | inl x=>
      rcases x with ⟨b,c⟩
      change ((match (sourceCircleSplitEquiv (σ b) (r b)).symm
        (sourceCircleSplitEquiv (σ b) (r b) (.inl c)) with
        | .inl c=>.inl ⟨b,c⟩
        | .inr (e,u)=>.inr (.inr ⟨.inr b,e,u⟩)) : Circle σ r l)=.inl ⟨b,c⟩
      rw [Equiv.symm_apply_apply]
    | inr x=>
      cases x with
      | inl x=>rfl
      | inr x=>
        rcases x with ⟨tag,e,u⟩
        cases tag with
        | inl b=>rfl
        | inr b=>
          change ((match (sourceCircleSplitEquiv (σ b) (r b)).symm
            (sourceCircleSplitEquiv (σ b) (r b) (.inr (e,u))) with
            | .inl c=>.inl ⟨b,c⟩
            | .inr (e,u)=>.inr (.inr ⟨.inr b,e,u⟩)) : Circle σ r l)=.inr (.inr ⟨.inr b,e,u⟩)
          rw [Equiv.symm_apply_apply]
  right_inv x:=by
    cases x with
    | inl x=>
      rcases x with ⟨b,c⟩
      cases he : (sourceCircleSplitEquiv (σ b) (r b)).symm c with
      | inl d=>
        have h:=(sourceCircleSplitEquiv (σ b) (r b)).apply_symm_apply c
        rw [he] at h
        simp only [he]
        change (Sum.inl ⟨b,sourceCircleSplitEquiv (σ b) (r b) (.inl d)⟩ :
          PhysicalCircle (stemFamily σ r) l)=.inl ⟨b,c⟩
        exact congrArg (fun a=>(Sum.inl ⟨b,a⟩ : PhysicalCircle (stemFamily σ r) l)) h
      | inr p=>
        rcases p with ⟨e,u⟩
        have h:=(sourceCircleSplitEquiv (σ b) (r b)).apply_symm_apply c
        rw [he] at h
        simp only [he]
        change (Sum.inl ⟨b,sourceCircleSplitEquiv (σ b) (r b) (.inr (e,u))⟩ :
          PhysicalCircle (stemFamily σ r) l)=.inl ⟨b,c⟩
        exact congrArg (fun a=>(Sum.inl ⟨b,a⟩ : PhysicalCircle (stemFamily σ r) l)) h
    | inr x=>
      cases x with
      | inl x=>rfl
      | inr x=>rcases x with ⟨b,e,u⟩;rfl

@[simp] theorem circleEquiv_fixed (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (c : Fin ((σ b).interior+6)) :
    circleEquiv σ r l (.inl ⟨b,c⟩)=.inl ⟨b,sourceCircleSplitEquiv (σ b) (r b) (.inl c)⟩:=rfl
@[simp] theorem circleEquiv_outer (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (u : Fin 2) :
    circleEquiv σ r l (.inr (.inl (b,u)))=.inr (.inl (b,u)):=rfl
@[simp] theorem circleEquiv_gram (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    circleEquiv σ r l (.inr (.inr ⟨.inl b,e,u⟩))=.inr (.inr ⟨b,e,u⟩):=rfl
@[simp] theorem circleEquiv_source (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (e : Fin (r b)) (u : Fin 2) :
    circleEquiv σ r l (.inr (.inr ⟨.inr b,e,u⟩))=
      .inl ⟨b,sourceCircleSplitEquiv (σ b) (r b) (.inr (e,u))⟩:=rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_circle_transport` -/

section

/-! Literal factor-circle, mate/trace quotient, and continuation-resource
transport on the compact chart. Isolated ghost circles are present on both
sides; no occupied-slot quotient is substituted for the physical diagram. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit HorizontalSpaceSupport
variable {B : Type}

def compactFactorCircle (σ : B→ FramedShape) (r l : B→ℕ) : Factor σ r l→ Circle σ r l
  | .inl ⟨b,.inl (_,c)⟩=>.inl ⟨b,⟨c.val+4,by have h:=c.isLt;omega⟩⟩
  | .inl ⟨b,.inr (.inl u)⟩=>
      if hu : u.val<2 then .inr (.inl (b,⟨u.val,hu⟩))
      else .inl ⟨b,⟨u.val-2,by have h:=u.isLt;omega⟩⟩
  | .inl ⟨b,.inr (.inr u)⟩=>.inl ⟨b,⟨u.val+2,by have h:=u.isLt;omega⟩⟩
  | .inr ⟨tag,e,u⟩=>.inr (.inr ⟨tag,e,⟨u.val%2,Nat.mod_lt _ (by omega)⟩⟩)

theorem factorMap_circle (σ : B→ FramedShape) (r l : B→ℕ) (f : Factor σ r l) :
    factorCircle (stemFamily σ r) l (factorMap σ r l f)=
      circleEquiv σ r l (compactFactorCircle σ r l f) := by
  cases f with
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inl f=>
      rcases f with ⟨q,c⟩
      have hc : (stemOriginalSourceColumn (σ b) (r b) c).succ.succ=
          sourceCircleSplitEquiv (σ b) (r b)
            (.inl ⟨c.val+4,by have h:=c.isLt;omega⟩):=by
        apply Fin.ext
        simp only [Fin.val_succ,stemOriginalSourceColumn_val,sourceCircleSplitEquiv_fixed_val]
        rw [ite_eq_right (by omega)]
        omega
      exact congrArg (fun a=>(Sum.inl ⟨b,a⟩ : PhysicalCircle (stemFamily σ r) l)) hc
    | inr f=>
      cases f with
      | inl u=>fin_cases u <;> rfl
      | inr u=>
        have hc : (backboneColumn (σ b) (r b) (hookDepth (r b) u) u).succ.succ=
            sourceCircleSplitEquiv (σ b) (r b)
              (.inl ⟨u.val+2,by have h:=u.isLt;omega⟩):=by
          apply Fin.ext
          change 2*(hookDepth (r b) u).val+u.val+2=
            (if u.val+2<4 then u.val+2 else 2*r b+(u.val+2))
          fin_cases u <;> simp only [hookDepth] <;> norm_num
        exact congrArg (fun a=>(Sum.inl ⟨b,a⟩ : PhysicalCircle (stemFamily σ r) l)) hc
  | inr f=>
    rcases f with ⟨tag,e,u⟩
    cases tag with
    | inl b=>rfl
    | inr b=>
      have hc : (backboneColumn (σ b) (r b) (internalDepth (r b) e u) (internalPort u)).succ.succ=
          sourceCircleSplitEquiv (σ b) (r b)
            (.inr (e,⟨u.val%2,Nat.mod_lt _ (by omega)⟩)):=by
        apply Fin.ext
        change 2*(e.val+u.val/2)+(u.val+2)%4+1+1=2*e.val+4+u.val%2
        fin_cases u <;> omega
      exact congrArg (fun a=>(Sum.inl ⟨b,a⟩ : PhysicalCircle (stemFamily σ r) l)) hc

inductive CircleStep (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    Circle σ r l→ Circle σ r l→ Prop
  | mate (z : Slots σ r κ l) : CircleStep σ r κ l next P
      (compactFactorCircle σ r l (P.val z).1) (compactFactorCircle σ r l z.1)
  | trace (b : B) : CircleStep σ r κ l next P
      (.inr (.inl (b,1))) (.inr (.inl (next b,0)))

def circleSetoid (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    Setoid (Circle σ r l):=Relation.EqvGen.setoid (CircleStep σ r κ l next P)

variable [Fintype B]

theorem circleSetoid_eq_comap (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    circleSetoid σ r κ l next P=Setoid.comap (circleEquiv σ r l)
      (generatedCircleSetoid (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P)) := by
  let s:=circleSetoid σ r κ l next P
  let t:=generatedCircleSetoid (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P)
  have hf : s≤ Setoid.comap (circleEquiv σ r l) t:=by
    apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z=>
      have hh:=generatedCircleSetoid_mate (stemFamily σ r) κ l next
        (rawPairingEquiv σ r κ l hσ P) (slotEquiv σ r κ l hσ z)
      rw [rawPairingEquiv_mate] at hh
      change t.r (factorCircle (stemFamily σ r) l (factorMap σ r l (P.val z).1))
        (factorCircle (stemFamily σ r) l (factorMap σ r l z.1)) at hh
      rw [factorMap_circle,factorMap_circle] at hh
      exact hh
    | trace b=>
      exact generatedCircleSetoid_trace (stemFamily σ r) κ l next
        (rawPairingEquiv σ r κ l hσ P) b
  have hb : t≤ Setoid.comap (circleEquiv σ r l).symm s:=by
    apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z=>
      obtain ⟨w,rfl⟩:=(slotEquiv σ r κ l hσ).surjective z
      rw [rawPairingEquiv_mate]
      change s.r
        ((circleEquiv σ r l).symm (factorCircle (stemFamily σ r) l (factorMap σ r l (P.val w).1)))
        ((circleEquiv σ r l).symm (factorCircle (stemFamily σ r) l (factorMap σ r l w.1)))
      rw [factorMap_circle,factorMap_circle,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact Relation.EqvGen.rel _ _ (CircleStep.mate w)
    | trace b=>exact Relation.EqvGen.rel _ _ (CircleStep.trace b)
  apply le_antisymm hf
  intro x y hxy
  have hh:=hb hxy
  change s.r ((circleEquiv σ r l).symm (circleEquiv σ r l x))
    ((circleEquiv σ r l).symm (circleEquiv σ r l y)) at hh
  simpa only [Equiv.symm_apply_apply] using hh

theorem circleSetoid_chart_iff (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (x y : Circle σ r l) :
    (circleSetoid σ r κ l next P).r x y↔
      (generatedCircleSetoid (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P)).r
        (circleEquiv σ r l x) (circleEquiv σ r l y) := by
  rw [circleSetoid_eq_comap σ r κ l hσ next P]
  rfl

noncomputable def circleQuotientEquiv (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    Quotient (circleSetoid σ r κ l next P)≃
      Quotient (generatedCircleSetoid (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P)):=
  Quotient.congr (circleEquiv σ r l) (circleSetoid_chart_iff σ r κ l hσ next P)

@[simp] theorem circleQuotientEquiv_mk (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) (x : Circle σ r l) :
    circleQuotientEquiv σ r κ l hσ next P (Quotient.mk _ x)=
      Quotient.mk _ (circleEquiv σ r l x):=rfl

theorem continuationCost_congr {A C : Type} [Fintype A] [Fintype C]
    (s : Setoid A) (t : Setoid C) (E : A≃C) (h : ∀a b,s.r a b↔t.r (E a) (E b)) :
    quotientContinuationCost s=quotientContinuationCost t := by
  apply le_antisymm
  · exact quotientContinuationCost_le_embedding s t E.toEmbedding h
  · apply quotientContinuationCost_le_embedding t s E.symm.toEmbedding
    intro x y
    change t.r x y↔s.r (E.symm x) (E.symm y)
    have hh:=h (E.symm x) (E.symm y)
    simpa only [Equiv.apply_symm_apply] using hh.symm

/-- The actual FULL physical-circle resource is unchanged, including
isolated source ghosts and both pretrace outer representatives. -/
theorem circleContinuationCost_eq_actual (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    quotientContinuationCost (circleSetoid σ r κ l next P)=
      generatedCircleContinuationCost (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P):=
  continuationCost_congr _ _ (circleEquiv σ r l) (circleSetoid_chart_iff σ r κ l hσ next P)

theorem rowContinuationCost_eq_actual (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    quotientContinuationCost (MultiWalkSource.rowSetoid (retainedDegree σ κ)
      (retainedAttachment σ) (walkLength r l) P)=
      generatedRowContinuationCost (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P) := by
  apply continuationCost_congr _ _ (rowEquiv σ r l)
  intro x y
  rw [rowSetoid_eq_comap σ r κ l hσ P]
  rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_walk_no_return` -/

section

/-! The extra compact source walks retain the genuine injected backbone
rows of the original source. Their generated row classes are distinct,
and every original slot at such a row has its mate outside that row.
These are properties of the fixed raw pairing, derived from one actual
admissible labeling; no independent source-walk labels are introduced. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit HorizontalSpaceSupport
variable {B : Type} [Fintype B] {d m : ℕ} {next : B→ B}
variable (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b))
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
  (X : SameRawNumericLabels (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) d m)
include X

 theorem sourceWalk_rowClass_injective (b : B) :
    Function.Injective (fun a : Fin (r b+1)=>Quotient.mk
      (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P)
      (.inr ⟨.inr b,a⟩)) := by
  intro a c he
  have hg:=Quotient.exact he
  rw [rowSetoid_eq_comap σ r κ l hσ P] at hg
  change (generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P)).r
    (.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩)
    (.inl ⟨b,stemBackboneRow (σ b) (r b) c⟩) at hg
  have hn:=generatedRowSetoid_le_numeric (stemFamily σ r) κ l X.sourceRows X.sourceCircles
    X.walkRows X.gramCircles X.outerLeft X.outerRight X.pairing X.anchor hg
  change X.sourceRows b (stemBackboneRow (σ b) (r b) a).succ=
    X.sourceRows b (stemBackboneRow (σ b) (r b) c).succ at hn
  exact (stemBackboneRow (σ b) (r b)).injective
    (Fin.succ_injective _ ((X.sourceRows b).injective hn))

 theorem sourceWalk_noReturn (b : B) (a : Fin (r b+1)) :
    RowSlotSubstitution.NoReturnAt
      (fun z : Slots σ r κ l=>MultiWalkSource.factorRow (retainedAttachment σ) (walkLength r l) z.1)
      P.val (.inr ⟨.inr b,a⟩) := by
  intro z hz hret
  change MultiWalkSource.factorRow (retainedAttachment σ) (walkLength r l) z.1=.inr ⟨.inr b,a⟩ at hz
  change MultiWalkSource.factorRow (retainedAttachment σ) (walkLength r l) (P.val z).1=.inr ⟨.inr b,a⟩ at hret
  let w:=slotEquiv σ r κ l hσ z
  have hw : factorRow (stemFamily σ r) l w.1=.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩ := by
    change factorRow (stemFamily σ r) l (factorMap σ r l z.1)=_
    rw [factorMap_row,hz]
    rfl
  obtain ⟨u,hu⟩:=sourceSlot_covers (stemFamily σ r) κ l b (stemBackboneRow (σ b) (r b) a) ⟨w,hw⟩
  have hn:=source_slot_mate_row_ne (stemFamily σ r) κ l X.sourceRows X.sourceCircles
    X.walkRows X.gramCircles X.outerLeft X.outerRight X.pairing b
      (stemBackboneRow (σ b) (r b) a) u
  rw [hu] at hn
  apply hn
  change factorRow (stemFamily σ r) l
    ((rawPairingEquiv σ r κ l hσ P).val (slotEquiv σ r κ l hσ z)).1=_
  rw [rawPairingEquiv_mate]
  change factorRow (stemFamily σ r) l (factorMap σ r l (P.val z).1)=_
  rw [factorMap_row,hret]
  rfl
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_walk_no_leading` -/

section

/-! A positive leading interval joins its actual opened endpoints. The
compact source-walk endpoints are distinct injected source rows, hence no
such interval occurs. Only genuine raw/row reindexing is used below. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {F R I C : Type}

noncomputable def rowLengthCast {l l' : I→ℕ} (h : l=l') : Row R I l≃Row R I l':=
  Equiv.cast (congrArg (Row R I) h)

 theorem rowLengthCast_walk {l l' : I→ℕ} (h : l=l') (b : I) (a : Fin (l b+1)) :
    rowLengthCast (R:=R) h (.inr ⟨b,a⟩)=
      .inr ⟨b,Fin.cast (congrArg (fun t : I→ℕ=>t b+1) h) a⟩ := by
  cases h
  rfl

 theorem rowSetoid_length_cast (r : F→ℕ) (α : F→ Attachment R I)
    {l l' : I→ℕ} (h : l=l') (P : MultiWalkSource.RawPairing r l')
    (x y : Row R I l) :
    (MultiWalkSource.rowSetoid r α l (Equiv.cast
      (congrArg (MultiWalkSource.RawPairing r) h.symm) P)).r x y ↔
      (MultiWalkSource.rowSetoid r α l' P).r (rowLengthCast h x) (rowLengthCast h y) := by
  cases h
  rfl

noncomputable def selfRaw (r : F→ℕ) (l : I→ℕ) (b : I) (P : MultiWalkSource.RawPairing r l) :
    StationaryGramSource.RawPairing (retainedDegree r l b) (l b):=
  (rawPairingEquiv r l b (l b)).symm (Equiv.cast
    (congrArg (MultiWalkSource.RawPairing r) (EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore l b).symm) P)

 theorem selfRaw_rebuild (r : F→ℕ) (l : I→ℕ) (b : I) (P : MultiWalkSource.RawPairing r l) :
    rawPairingEquiv r l b (l b) (selfRaw r l b P)=Equiv.cast
      (congrArg (MultiWalkSource.RawPairing r) (EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore l b).symm) P:=
  (rawPairingEquiv r l b (l b)).apply_symm_apply _

 theorem selfRow_walk (l : I→ℕ) (b : I) (a : Fin (l b+1)) :
    rowLengthCast (R:=R) (EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore l b)
      (rowEquiv (R:=R) l b (l b) (.inr a))=.inr ⟨b,a⟩ := by
  change rowLengthCast (R:=R) (EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore l b)
    (.inr ⟨b,⟨a.val,by simpa only [setLength_same] using a.isLt⟩⟩)=.inr ⟨b,a⟩
  rw [rowLengthCast_walk]
  apply congrArg (fun q : Fin (l b+1)=>(Sum.inr ⟨b,q⟩ : Row R I l))
  apply Fin.ext
  rfl

 theorem self_rowClass_injective (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (b : I) (P : MultiWalkSource.RawPairing r l)
    (hinj : Function.Injective (fun a : Fin (l b+1)=>
      Quotient.mk (MultiWalkSource.rowSetoid r α l P) (.inr ⟨b,a⟩))) :
    Function.Injective (fun a : Fin (l b+1)=>Quotient.mk
      (StationaryGramSource.rowSetoid (retainedDegree r l b) (retainedAttachment α l b)
        (l b) (selfRaw r l b P)) (.inr a)) := by
  intro a c he
  have hg:=rowSetoid_forward_le r α l b (l b) (selfRaw r l b P) (Quotient.exact he)
  rw [selfRaw_rebuild] at hg
  have hh:=(rowSetoid_length_cast r α (EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore l b) P _ _).mp hg
  rw [selfRow_walk,selfRow_walk] at hh
  exact hinj (Quotient.sound hh)

 theorem self_noLeading_of_rowClass_injective (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (b : I) (P : MultiWalkSource.RawPairing r l)
    (hinj : Function.Injective (fun a : Fin (l b+1)=>
      Quotient.mk (MultiWalkSource.rowSetoid r α l P) (.inr ⟨b,a⟩)))
    (fc : RetainedFactor (F:=F) l b→ C) (U : Setoid C)
    (hp : StationaryGramSource.LeadingInterval.GramProper (retainedDegree r l b) fc U (selfRaw r l b P)) :
    StationaryGramSource.LeadingInterval.NoLeading (retainedDegree r l b) fc U (selfRaw r l b P) hp := by
  intro J hJ
  obtain ⟨hc,hδ⟩:=hJ
  have hg:=StationaryGramSource.LeadingInterval.leading_boundary
    (retainedDegree r l b) (retainedAttachment α l b) fc U J (selfRaw r l b P) hp hc hδ
  have hi:=self_rowClass_injective r α l b P hinj (Quotient.sound hg)
  have hv:=congrArg Fin.val hi
  change J.start+0=J.start+J.length at hv
  have hp:=J.length_pos
  omega
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite HorizontalSpaceSupport
variable {B C : Type} [Fintype B] {d m : ℕ} {next : B→ B}

 theorem sourceWalk_noLeading (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (X : SameRawNumericLabels (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) d m)
    (b : B)
    (fc : MultiWalkSource.OpenClean.RetainedFactor (F:=RetainedFactor σ) (walkLength r l) (.inr b)→ C)
    (U : Setoid C)
    (hp : StationaryGramSource.LeadingInterval.GramProper
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) (walkLength r l) (.inr b)) fc U
      (MultiWalkSource.OpenClean.selfRaw (retainedDegree σ κ) (walkLength r l) (.inr b) P)) :
    StationaryGramSource.LeadingInterval.NoLeading
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) (walkLength r l) (.inr b)) fc U
      (MultiWalkSource.OpenClean.selfRaw (retainedDegree σ κ) (walkLength r l) (.inr b) P) hp :=
  MultiWalkSource.OpenClean.self_noLeading_of_rowClass_injective
    (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) (.inr b) P
    (sourceWalk_rowClass_injective σ r κ l hσ P X b) fc U hp
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
