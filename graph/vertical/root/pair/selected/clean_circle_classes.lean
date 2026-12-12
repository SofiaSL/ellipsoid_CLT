import graph.vertical.root.pair.compact.circle_model
import graph.multi.walk.selected.two_walk
import graph.stationary.two_walk_clean

/-!
# Clean circle classes

This module collects the following parts, each in its own section:

- `circle_chart`: Literal selected-two-walk circle split in the actual compact source model. Every fixed/ghost circle and unselected walk circle is retained. The retained relation is the genuine original outer trace, n
- `circle_kernel`: Generated full-circle quotient transport for the genuine selected compact source chart. All actual mate generators and the retained outer trace relation are proved in both directions. No circle kernel
- `clean_circle_classes`: The actual compact selected clean insertion has exactly two fresh circle classes, with literal old/fresh evaluations. Retained outer trace and all fixed/ghost circles are carried through the computed 
-/

/-! ## `circle_chart` -/

section

/-! Literal selected-two-walk circle split in the actual compact source
model. Every fixed/ghost circle and unselected walk circle is retained.
The retained relation is the genuine original outer trace, never bottom. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other)
variable {B : Type}
abbrev OtherCircles (L : B⊕B→ℕ) (b c : B⊕B):=
  Σj : {j : B⊕B //j≠b ∧ j≠c},Fin (L j.val)×Fin 2
abbrev RetainedCircle (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B):=
  CircleMetadata σ⊕OtherCircles L b c

noncomputable def circleForward (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle (RetainedCircle σ L b c) n m→ CircleAt σ (setLengths L b c n m)
  | .inl (.inl x)=>.inl x
  | .inl (.inr ⟨j,e,u⟩)=>.inr ⟨j.val,⟨e.val,by
      simpa only [setLengths_other L b c j.val n m j.property.1 j.property.2] using e.isLt⟩,u⟩
  | .inr (.inl e,u)=>.inr ⟨b,⟨e.val,by simpa only [setLengths_left L b c hbc n m] using e.isLt⟩,u⟩
  | .inr (.inr e,u)=>.inr ⟨c,⟨e.val,by simpa only [setLengths_right] using e.isLt⟩,u⟩

noncomputable def circleBackward (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (n m : ℕ) :
    CircleAt σ (setLengths L b c n m)→ StationaryTwoWalkSource.PhysicalCircle (RetainedCircle σ L b c) n m
  | .inl x=>.inl (.inl x)
  | .inr ⟨j,e,u⟩=>if hjb : j=b then .inr (.inl ⟨e.val,by
      simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hbc] using e.isLt⟩,u)
      else if hjc : j=c then .inr (.inr ⟨e.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] using e.isLt⟩,u)
      else .inl (.inr ⟨⟨j,hjb,hjc⟩,⟨e.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hjc] using e.isLt⟩,u⟩)

 theorem circleBackward_forward (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (n m : ℕ)
    (x : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle σ L b c) n m) :
    circleBackward σ L b c hbc n m (circleForward σ L b c hbc n m x)=x := by
  cases x with
  | inl x=>cases x with
    | inl x=>rfl
    | inr x=>
      rcases x with ⟨j,e,u⟩
      simp only [circleForward,circleBackward,dite_eq_right j.property.1,dite_eq_right j.property.2]
  | inr x=>rcases x with ⟨e,u⟩;cases e <;> simp [circleForward,circleBackward,Ne.symm hbc]

 theorem circleForward_backward (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (n m : ℕ) (x : CircleAt σ (setLengths L b c n m)) :
    circleForward σ L b c hbc n m (circleBackward σ L b c hbc n m x)=x := by
  cases x with
  | inl x=>rfl
  | inr x=>
    rcases x with ⟨j,e,u⟩
    by_cases hjb : j=b
    · subst j;simp [circleForward,circleBackward]
    · by_cases hjc : j=c
      · subst j;simp [circleForward,circleBackward,Ne.symm hbc]
      · simp only [circleForward,circleBackward,dite_eq_right hjb,dite_eq_right hjc]

noncomputable def circleEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalCircle (RetainedCircle σ L b c) n m≃CircleAt σ (setLengths L b c n m) where
  toFun:=circleForward σ L b c hbc n m
  invFun:=circleBackward σ L b c hbc n m
  left_inv:=circleBackward_forward σ L b c hbc n m
  right_inv:=circleForward_backward σ L b c hbc n m

noncomputable def retainedFactorCircle (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B) :
    MultiWalkSource.TwoWalk.RetainedFactor (F:=RetainedFactor σ) L b c→ RetainedCircle σ L b c
  | .inl f=>.inl (fixedFactorCircle σ f)
  | .inr ⟨j,e,u⟩=>if hjb : j=b then False.elim (by
      simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb] using e.isLt)
      else if hjc : j=c then False.elim (by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] using e.isLt)
      else .inr ⟨⟨j,hjb,hjc⟩,⟨e.val,by
        simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hjc] using e.isLt⟩,
          ⟨u.val%2,Nat.mod_lt _ (by omega)⟩⟩

 theorem factorCircle_chart (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (n m : ℕ)
    (z : StationaryTwoWalkSource.Factor (MultiWalkSource.TwoWalk.RetainedFactor (F:=RetainedFactor σ) L b c) n m) :
    circleEquiv σ L b c hbc n m (StationaryTwoWalkSource.factorCircle (retainedFactorCircle σ L b c) n m z)=
      factorCircleAt σ (setLengths L b c n m) (MultiWalkSource.TwoWalk.factorEquiv L b c hbc n m z) := by
  cases z with
  | inr z=>
    rcases z with ⟨e,u⟩
    cases e <;> rfl
  | inl z=>cases z with
    | inl f=>rfl
    | inr z=>
      rcases z with ⟨j,e,u⟩
      by_cases hjb : j=b
      · have he : False:=by
          simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjb,hbc] using e.isLt
        exact he.elim
      · by_cases hjc : j=c
        · have he : False:=by
            simpa [setLengths,CompressedLiftGram.SchurSourcePhysical.Stationary.setLength,hjc] using e.isLt
          exact he.elim
        · change circleForward σ L b c hbc n m (.inl (retainedFactorCircle σ L b c (.inr ⟨j,e,u⟩)))=
            factorCircleAt σ _ (MultiWalkSource.TwoWalk.factorForward L b c hbc n m (.inl (.inr ⟨j,e,u⟩)))
          rw [retainedFactorCircle,dite_eq_right hjb,dite_eq_right hjc,MultiWalkSource.TwoWalk.factorForward,dite_eq_right hjb,dite_eq_right hjc]
          rfl

 theorem slotCircle_chart (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (n m : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree
      (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n m)) :
    circleEquiv σ L b c hbc n m (StationaryTwoWalkSource.factorCircle (retainedFactorCircle σ L b c) n m z.1)=
      factorCircleAt σ (setLengths L b c n m) (MultiWalkSource.TwoWalk.slotEquiv (retainedDegree σ κ) L b c hbc n m z).1 := by
  rw [MultiWalkSource.TwoWalk.slotEquiv_factor,factorCircle_chart]

inductive TraceStep (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B) (next : B→ B) :
    RetainedCircle σ L b c→ RetainedCircle σ L b c→ Prop
  | trace (a : B) : TraceStep σ L b c next (.inl (.inr (a,1))) (.inl (.inr (next a,0)))

def retainedTrace (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B) (next : B→ B) :
    Setoid (RetainedCircle σ L b c):=Relation.EqvGen.setoid (TraceStep σ L b c next)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles

end

/-! ## `circle_kernel` -/

section

/-! Generated full-circle quotient transport for the genuine selected
compact source chart. All actual mate generators and the retained outer
trace relation are proved in both directions. No circle kernel or source
label independence is a premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {B : Type}
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (n m : ℕ) (next : B→ B)
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n m)
local notation "Q" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n m P
local notation "D" => MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c
local notation "fc" => retainedFactorCircle σ L b c
local notation "U" => retainedTrace σ L b c next
local notation "E" => circleEquiv σ L b c hbc n m

 theorem retainedTrace_le_circleAt :
    U ≤ Setoid.comap (fun z=>E (.inl z)) (circleSetoidAt σ κ (setLengths L b c n m) next Q) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | trace a=>exact Relation.EqvGen.rel _ _ (CircleStepAt.trace a)

 theorem circleSetoid_forward_le :
    StationaryTwoWalkSource.circleSetoid D fc n m U P ≤
      Setoid.comap E (circleSetoidAt σ κ (setLengths L b c n m) next Q) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hh:=Relation.EqvGen.rel _ _ (CircleStepAt.mate
      (σ:=σ) (κ:=κ) (L:=setLengths L b c n m) (next:=next) (P:=Q)
      (MultiWalkSource.TwoWalk.slotEquiv (retainedDegree σ κ) L b c hbc n m z))
    rw [MultiWalkSource.TwoWalk.rawPairingEquiv_mate,←slotCircle_chart,←slotCircle_chart] at hh
    exact hh
  | retained x y h=>exact retainedTrace_le_circleAt σ κ L b c hbc n m next P h

 theorem circleSetoid_backward_le :
    circleSetoidAt σ κ (setLengths L b c n m) next Q ≤
      Setoid.comap (E).symm (StationaryTwoWalkSource.circleSetoid D fc n m U P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(MultiWalkSource.TwoWalk.slotEquiv (retainedDegree σ κ) L b c hbc n m).surjective z
    change (StationaryTwoWalkSource.circleSetoid D fc n m U P).r
      ((E).symm (factorCircleAt σ _ ((Q).val (MultiWalkSource.TwoWalk.slotEquiv (retainedDegree σ κ) L b c hbc n m z)).1))
      ((E).symm (factorCircleAt σ _ (MultiWalkSource.TwoWalk.slotEquiv (retainedDegree σ κ) L b c hbc n m z).1))
    rw [MultiWalkSource.TwoWalk.rawPairingEquiv_mate,←slotCircle_chart,←slotCircle_chart,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryTwoWalkSource.circleSetoid_mate D fc n m U P z
  | trace a=>
    exact StationaryTwoWalkSource.circleSetoid_retained D fc n m U P
      (.inl (.inr (a,1))) (.inl (.inr (next a,0)))
        (Relation.EqvGen.rel _ _ (TraceStep.trace a))

 theorem circleSetoid_chart_iff
    (x y : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle σ L b c) n m) :
    (StationaryTwoWalkSource.circleSetoid D fc n m U P).r x y ↔
      (circleSetoidAt σ κ (setLengths L b c n m) next Q).r (E x) (E y) := by
  constructor
  · intro h
    exact circleSetoid_forward_le σ κ L b c hbc n m next P h
  · intro h
    have hh:=circleSetoid_backward_le σ κ L b c hbc n m next P h
    change (StationaryTwoWalkSource.circleSetoid D fc n m U P).r ((E).symm (E x)) ((E).symm (E y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleQuotientChartEquiv :
    Quotient (StationaryTwoWalkSource.circleSetoid D fc n m U P)≃
      Quotient (circleSetoidAt σ κ (setLengths L b c n m) next Q):=
  Quotient.congr E (circleSetoid_chart_iff σ κ L b c hbc n m next P)

@[simp] theorem circleQuotientChartEquiv_mk
    (x : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle σ L b c) n m) :
    circleQuotientChartEquiv σ κ L b c hbc n m next P (Quotient.mk _ x)=Quotient.mk _ (E x):=rfl

 theorem circleQuotientChartEquiv_symm_mk (x : CircleAt σ (setLengths L b c n m)) :
    (circleQuotientChartEquiv σ κ L b c hbc n m next P).symm (Quotient.mk _ x)=
      Quotient.mk _ ((E).symm x) := by
  apply (circleQuotientChartEquiv σ κ L b c hbc n m next P).injective
  rw [Equiv.apply_symm_apply,circleQuotientChartEquiv_mk,Equiv.apply_symm_apply]
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles

end

/-! ## `clean_circle_classes` -/

section

/-! The actual compact selected clean insertion has exactly two fresh
circle classes, with literal old/fresh evaluations. Retained outer trace
and all fixed/ghost circles are carried through the computed charts. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {B : Type} {n m : ℕ}

noncomputable def cleanOldCircle (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (p : Fin (n+1)) (q : Fin (m+1)) :
    CircleAt σ (setLengths L b c n m)→ CircleAt σ (setLengths L b c (n+1) (m+1)):=fun x=>
  circleEquiv σ L b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.circleEquiv p q (.inl ((circleEquiv σ L b c hbc n m).symm x)))

noncomputable def cleanFreshCircle (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (p : Fin (n+1)) (q : Fin (m+1)) (j u : Fin 2) :
    CircleAt σ (setLengths L b c (n+1) (m+1)):=
  circleEquiv σ L b c hbc (n+1) (m+1) (StationaryTwoWalkSource.circleEquiv p q (.inr (j,u)))

 theorem cleanOldCircle_metadata (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (p : Fin (n+1)) (q : Fin (m+1)) (x : CircleMetadata σ) :
    cleanOldCircle σ L b c hbc p q (.inl x)=.inl x:=rfl

section Kernel
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (next : B→ B)
  (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n m)
local notation "D" => MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c
local notation "fc" => retainedFactorCircle σ L b c
local notation "U" => retainedTrace σ L b c next
local notation "P₀" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n m P
local notation "Q₀" => StationaryTwoWalkSource.rawInsert D p q side π P
local notation "Q" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (m+1) Q₀

noncomputable def insertedCircleQuotientEquiv :
    Quotient (circleSetoidAt σ κ (setLengths L b c (n+1) (m+1)) next Q)≃
      Quotient (circleSetoidAt σ κ (setLengths L b c n m) next P₀)⊕Fin 2:=
  (circleQuotientChartEquiv σ κ L b c hbc (n+1) (m+1) next Q₀).symm.trans
    ((StationaryTwoWalkSource.circleQuotientEquiv D fc U p q side π P).trans
      (Equiv.sumCongr (circleQuotientChartEquiv σ κ L b c hbc n m next P) (Equiv.refl _)))

 theorem insertedCircleQuotientEquiv_old (x : CircleAt σ (setLengths L b c n m)) :
    insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P
      (Quotient.mk _ (cleanOldCircle σ L b c hbc p q x))=.inl (Quotient.mk _ x) := by
  change (Equiv.sumCongr (circleQuotientChartEquiv σ κ L b c hbc n m next P) (Equiv.refl _))
    (StationaryTwoWalkSource.circleQuotientEquiv D fc U p q side π P
      ((circleQuotientChartEquiv σ κ L b c hbc (n+1) (m+1) next Q₀).symm
        (Quotient.mk _ (cleanOldCircle σ L b c hbc p q x))))=_
  rw [circleQuotientChartEquiv_symm_mk]
  unfold cleanOldCircle
  rw [Equiv.symm_apply_apply,StationaryTwoWalkSource.circleQuotientEquiv_old]
  change Sum.inl (circleQuotientChartEquiv σ κ L b c hbc n m next P
    (Quotient.mk _ ((circleEquiv σ L b c hbc n m).symm x)))=_
  rw [circleQuotientChartEquiv_mk,Equiv.apply_symm_apply]

 theorem insertedCircleQuotientEquiv_fresh (j u : Fin 2) :
    insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P
      (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q j u))=
        .inr (gramCorePathNewCoordinateLabel π (j,u)) := by
  change (Equiv.sumCongr (circleQuotientChartEquiv σ κ L b c hbc n m next P) (Equiv.refl _))
    (StationaryTwoWalkSource.circleQuotientEquiv D fc U p q side π P
      ((circleQuotientChartEquiv σ κ L b c hbc (n+1) (m+1) next Q₀).symm
        (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q j u))))=_
  rw [circleQuotientChartEquiv_symm_mk]
  unfold cleanFreshCircle
  rw [Equiv.symm_apply_apply,StationaryTwoWalkSource.circleQuotientEquiv_new]
  rfl
end Kernel
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles

end
