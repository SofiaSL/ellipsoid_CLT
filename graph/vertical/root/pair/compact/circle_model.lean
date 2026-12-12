import graph.vertical.root.pair.backbone.angular
import graph.vertical.root.pair.fixed.source
import graph.vertical.root.pair.protected.source_carriers

/-!
# Circle model

This module collects the following parts, each in its own section:

- `angular_flip`: The actual unchanged angular involution swaps the two coordinate ports at each endpoint of either compact walk tag. The source tag is proved through its literal original backbone slots, not through an
- `circle_model`: The SAME full compact source circle diagram, curried at an arbitrary combined walk length. Fixed circles include every source ghost. The only retained generators are the literal original outer trace j
-/

/-! ## `angular_flip` -/

section

/-! The actual unchanged angular involution swaps the two coordinate
ports at each endpoint of either compact walk tag. The source tag is
proved through its literal original backbone slots, not through an
independent Gram model. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport RootPairTrace
variable {B : Type} [Fintype B]

private theorem ordinary_gramSlot_left (σ : B→ FramedShape) (r : B→ℕ)
    (κ : B→ Fin 3) (l : B→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b))
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    slotEquiv σ r κ l hσ (gramSlot (retainedDegree σ κ) (walkLength r l) ⟨.inl b,e⟩ u 0)=
      freeOutgoingSlot (stemFamily σ r) κ l b e u := rfl

private theorem ordinary_gramSlot_right (σ : B→ FramedShape) (r : B→ℕ)
    (κ : B→ Fin 3) (l : B→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b))
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    slotEquiv σ r κ l hσ (gramSlot (retainedDegree σ κ) (walkLength r l) ⟨.inl b,e⟩ u 1)=
      gramEdgeRightSlot (stemFamily σ r) κ l b e u := rfl

private theorem source_gramSlot_angular (σ : B→ FramedShape) (r : B→ℕ)
    (κ : B→ Fin 3) (l : B→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b))
    (G : ∀b,SourceGeometry (stemFamily σ r b)) (b : B) (e : Fin (r b)) (u t : Fin 2) :
    (matching (stemFamily σ r) κ l G).val
      (slotEquiv σ r κ l hσ (gramSlot (retainedDegree σ κ) (walkLength r l) ⟨.inr b,e⟩ u t))=
    slotEquiv σ r κ l hσ (gramSlot (retainedDegree σ κ) (walkLength r l) ⟨.inr b,e⟩ u.rev t) := by
  let code : Fin 4:=⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩
  have h:=matching_backboneSourceSlot σ r κ l G b
    (internalDepth (r b) e code) (internalPort code)
  dsimp only [code] at h
  fin_cases u <;> fin_cases t <;> exact h

/-- Both compact source and response tags use the same TRUE original
angular transition, with literal coordinate flip and unchanged endpoint. -/
theorem matching_compact_gramSlot (σ : B→ FramedShape) (r : B→ℕ)
    (κ : B→ Fin 3) (l : B→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b))
    (G : ∀b,SourceGeometry (stemFamily σ r b)) (a : MultiWalkSource.Edge (walkLength r l))
    (u t : Fin 2) :
    (matching (stemFamily σ r) κ l G).val
      (slotEquiv σ r κ l hσ (gramSlot (retainedDegree σ κ) (walkLength r l) a u t))=
    slotEquiv σ r κ l hσ (gramSlot (retainedDegree σ κ) (walkLength r l) a u.rev t) := by
  rcases a with ⟨tag,e⟩
  cases tag with
  | inr b=>exact source_gramSlot_angular σ r κ l hσ G b e u t
  | inl b=>
    have hs : Equiv.swap (0 : Fin 2) 1 u=u.rev := by fin_cases u <;> rfl
    have ht : t=0 ∨ t=1 := by
      by_cases hz : t.val=0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by have h:=t.isLt;omega))
    rcases ht with rfl|rfl
    · change (matching (stemFamily σ r) κ l G).val
        (freeOutgoingSlot (stemFamily σ r) κ l b e u)=
          freeOutgoingSlot (stemFamily σ r) κ l b e u.rev
      exact (matching_freeOutgoingSlot (stemFamily σ r) κ l G b e u).trans
        (congrArg (freeOutgoingSlot (stemFamily σ r) κ l b e) hs)
    · change (matching (stemFamily σ r) κ l G).val
        (gramEdgeRightSlot (stemFamily σ r) κ l b e u)=
          gramEdgeRightSlot (stemFamily σ r) κ l b e u.rev
      exact (matching_gramEdgeRightSlot (stemFamily σ r) κ l G b e u).trans
        (congrArg (gramEdgeRightSlot (stemFamily σ r) κ l b e) hs)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `circle_model` -/

section

/-! The SAME full compact source circle diagram, curried at an arbitrary
combined walk length. Fixed circles include every source ghost. The only
retained generators are the literal original outer trace joins. At the
actual pair (r,l), reassociation identifies the whole generated relation
with the frozen physical circle model; no kernel is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite
variable {B : Type}

abbrev CircleMetadata (σ : B→ FramedShape):=FixedCircles σ⊕OuterCircles B
abbrev CircleAt (σ : B→ FramedShape) (L : B⊕B→ℕ):=CircleMetadata σ⊕GramCircles L

def fixedFactorCircle (σ : B→ FramedShape) : RetainedFactor σ→ CircleMetadata σ
  | ⟨b,.inl (_,c)⟩=>.inl ⟨b,⟨c.val+4,by have h:=c.isLt;omega⟩⟩
  | ⟨b,.inr (.inl u)⟩=>if hu : u.val<2 then .inr (b,⟨u.val,hu⟩)
      else .inl ⟨b,⟨u.val-2,by have h:=u.isLt;omega⟩⟩
  | ⟨b,.inr (.inr u)⟩=>.inl ⟨b,⟨u.val+2,by have h:=u.isLt;omega⟩⟩

def factorCircleAt (σ : B→ FramedShape) (L : B⊕B→ℕ) :
    MultiWalkSource.Factor (RetainedFactor σ) (B⊕B) L→ CircleAt σ L
  | .inl f=>.inl (fixedFactorCircle σ f)
  | .inr ⟨j,e,u⟩=>.inr ⟨j,e,⟨u.val%2,Nat.mod_lt _ (by omega)⟩⟩

inductive CircleStepAt (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) :
    CircleAt σ L→ CircleAt σ L→ Prop
  | mate (z : GlobalSlots (MultiWalkSource.degree (retainedDegree σ κ) L)) : CircleStepAt σ κ L next P
      (factorCircleAt σ L (P.val z).1) (factorCircleAt σ L z.1)
  | trace (b : B) : CircleStepAt σ κ L next P
      (.inl (.inr (b,1))) (.inl (.inr (next b,0)))

def circleSetoidAt (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) : Setoid (CircleAt σ L):=
  Relation.EqvGen.setoid (CircleStepAt σ κ L next P)

def circleAtAssoc (σ : B→ FramedShape) (r l : B→ℕ) :
    CircleAt σ (walkLength r l)≃Circle σ r l:=Equiv.sumAssoc _ _ _

 theorem factorCircleAt_assoc (σ : B→ FramedShape) (r l : B→ℕ) (f : Factor σ r l) :
    circleAtAssoc σ r l (factorCircleAt σ (walkLength r l) f)=compactFactorCircle σ r l f := by
  cases f with
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inl f=>rfl
    | inr f=>cases f with
      | inl u=>fin_cases u <;> rfl
      | inr u=>rfl
  | inr f=>rfl

 theorem circleAt_forward_le (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    circleSetoidAt σ κ (walkLength r l) next P ≤
      Setoid.comap (circleAtAssoc σ r l) (circleSetoid σ r κ l next P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hh:=Relation.EqvGen.rel _ _ (CircleStep.mate (σ:=σ) (r:=r) (κ:=κ) (l:=l) (next:=next) (P:=P) z)
    rw [←factorCircleAt_assoc,←factorCircleAt_assoc] at hh
    exact hh
  | trace b=>exact Relation.EqvGen.rel _ _ (CircleStep.trace b)

 theorem circleAt_backward_le (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    circleSetoid σ r κ l next P ≤
      Setoid.comap (circleAtAssoc σ r l).symm (circleSetoidAt σ κ (walkLength r l) next P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    change (circleSetoidAt σ κ (walkLength r l) next P).r
      ((circleAtAssoc σ r l).symm (compactFactorCircle σ r l (P.val z).1))
      ((circleAtAssoc σ r l).symm (compactFactorCircle σ r l z.1))
    rw [←factorCircleAt_assoc,←factorCircleAt_assoc,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact Relation.EqvGen.rel _ _ (CircleStepAt.mate z)
  | trace b=>exact Relation.EqvGen.rel _ _ (CircleStepAt.trace b)

 theorem circleAt_assoc_iff (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (x y : CircleAt σ (walkLength r l)) :
    (circleSetoidAt σ κ (walkLength r l) next P).r x y ↔
      (circleSetoid σ r κ l next P).r (circleAtAssoc σ r l x) (circleAtAssoc σ r l y) := by
  constructor
  · intro h
    exact circleAt_forward_le σ r κ l next P h
  · intro h
    have hh:=circleAt_backward_le σ r κ l next P h
    change (circleSetoidAt σ κ (walkLength r l) next P).r
      ((circleAtAssoc σ r l).symm (circleAtAssoc σ r l x))
      ((circleAtAssoc σ r l).symm (circleAtAssoc σ r l y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleAtQuotientEquiv (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :
    Quotient (circleSetoidAt σ κ (walkLength r l) next P)≃Quotient (circleSetoid σ r κ l next P):=
  Quotient.congr (circleAtAssoc σ r l) (circleAt_assoc_iff σ r κ l next P)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
