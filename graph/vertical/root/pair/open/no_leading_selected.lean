import graph.vertical.root.pair.compact.circle_model
import graph.multi.walk.selected.one_walk
import graph.stationary.source
import graph.vertical.root.pair.structural.source_at_length
import graph.stationary.source_leading
import graph.multi.walk.gap_no_leading
import graph.multi.walk.open.clean_extrema
import graph.stationary.open_clean_no_leading_iff

/-!
# No leading selected

This module collects the following parts, each in its own section:

- `circle_chart`: The actual OPEN circle chart retains every fixed source circle, including isolated ghosts, every unselected walk circle, and the literal outer trace relation. No circle kernel or properness premise is
- `circle_kernel`: Both generated-circle directions for the actual OPEN chart, with all ghosts and the true retained trace. Selected Gram properness is then derived from the original structural source domain.
- `no_leading_primitive`: Actual same-walk clean insertion preserves the complete selected no-leading domain. Properness is derived from the genuine full structural source diagram on both sides. The forbidden equal-gap cap is 
- `no_leading_selected`: The exact selected no-leading condition is preserved on the complete actual MultiWalk state, including canonical reference normalization. Structural source/circle admissibility stays an external genui
-/

/-! ## `circle_chart` -/

section

/-! The actual OPEN circle chart retains every fixed source circle,
including isolated ghosts, every unselected walk circle, and the literal
outer trace relation. No circle kernel or properness premise is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type}

abbrev OtherCircles (L : B⊕B→ℕ) (b : B⊕B):=
  Σj : {j : B⊕B //j≠b},Fin (L j.val)×Fin 2
abbrev RetainedCircle (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B):=
  CircleMetadata σ⊕OtherCircles L b

noncomputable def circleForward (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B⊕B) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle σ L b) n→ CircleAt σ (setLength L b n)
  | .inl (.inl x)=>.inl x
  | .inl (.inr ⟨j,e,u⟩)=>.inr ⟨j.val,⟨e.val,by
      simpa only [setLength_other L b j.val n j.property] using e.isLt⟩,u⟩
  | .inr (e,u)=>.inr ⟨b,⟨e.val,by simpa only [setLength_same] using e.isLt⟩,u⟩

noncomputable def circleBackward (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B⊕B) (n : ℕ) :
    CircleAt σ (setLength L b n)→ StationaryGramSource.PhysicalCircle (RetainedCircle σ L b) n
  | .inl x=>.inl (.inl x)
  | .inr ⟨j,e,u⟩=>if hj : j=b then .inr (⟨e.val,by
      simpa [setLength,hj] using e.isLt⟩,u)
      else .inl (.inr ⟨⟨j,hj⟩,⟨e.val,by simpa [setLength,hj] using e.isLt⟩,u⟩)

 theorem circleBackward_forward (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B⊕B) (n : ℕ) (x : StationaryGramSource.PhysicalCircle (RetainedCircle σ L b) n) :
    circleBackward σ L b n (circleForward σ L b n x)=x := by
  cases x with
  | inl x=>cases x with
    | inl x=>rfl
    | inr x=>rcases x with ⟨j,e,u⟩;simp only [circleForward,circleBackward,dite_eq_right j.property]
  | inr x=>rcases x with ⟨e,u⟩;simp [circleForward,circleBackward]

 theorem circleForward_backward (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B⊕B) (n : ℕ) (x : CircleAt σ (setLength L b n)) :
    circleForward σ L b n (circleBackward σ L b n x)=x := by
  cases x with
  | inl x=>rfl
  | inr x=>
    rcases x with ⟨j,e,u⟩
    by_cases hj : j=b
    · subst j;simp [circleForward,circleBackward]
    · simp only [circleForward,circleBackward,dite_eq_right hj]

noncomputable def circleEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B⊕B) (n : ℕ) :
    StationaryGramSource.PhysicalCircle (RetainedCircle σ L b) n≃CircleAt σ (setLength L b n) where
  toFun:=circleForward σ L b n
  invFun:=circleBackward σ L b n
  left_inv:=circleBackward_forward σ L b n
  right_inv:=circleForward_backward σ L b n

noncomputable def retainedFactorCircle (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B) :
    MultiWalkSource.OpenClean.RetainedFactor (F:=RetainedFactor σ) L b→ RetainedCircle σ L b
  | .inl f=>.inl (fixedFactorCircle σ f)
  | .inr ⟨j,e,u⟩=>if hj : j=b then False.elim (by simpa [setLength,hj] using e.isLt)
      else .inr ⟨⟨j,hj⟩,⟨e.val,by simpa [setLength,hj] using e.isLt⟩,
        ⟨u.val%2,Nat.mod_lt _ (by omega)⟩⟩

 theorem factorCircle_chart (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B) (n : ℕ)
    (z : StationaryGramSource.Factor
      (MultiWalkSource.OpenClean.RetainedFactor (F:=RetainedFactor σ) L b) n) :
    circleEquiv σ L b n (StationaryGramSource.factorCircle (retainedFactorCircle σ L b) n z)=
      factorCircleAt σ (setLength L b n) (MultiWalkSource.OpenClean.factorEquiv L b n z) := by
  cases z with
  | inr z=>rcases z with ⟨e,u⟩;rfl
  | inl z=>cases z with
    | inl f=>rfl
    | inr z=>
      rcases z with ⟨j,e,u⟩
      by_cases hj : j=b
      · have he : False:=by simpa [setLength,hj] using e.isLt
        exact he.elim
      · change circleForward σ L b n (.inl (retainedFactorCircle σ L b (.inr ⟨j,e,u⟩)))=
          factorCircleAt σ _ (MultiWalkSource.OpenClean.factorForward L b n (.inl (.inr ⟨j,e,u⟩)))
        rw [retainedFactorCircle,dite_eq_right hj,MultiWalkSource.OpenClean.factorForward,dite_eq_right hj]
        rfl

 theorem slotCircle_chart (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (b : B⊕B) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)) :
    circleEquiv σ L b n (StationaryGramSource.factorCircle (retainedFactorCircle σ L b) n z.1)=
      factorCircleAt σ (setLength L b n)
        (MultiWalkSource.OpenClean.slotEquiv (retainedDegree σ κ) L b n z).1 := by
  rw [MultiWalkSource.OpenClean.slotEquiv_factor,factorCircle_chart]

inductive TraceStep (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B) (next : B→ B) :
    RetainedCircle σ L b→ RetainedCircle σ L b→ Prop
  | trace (a : B) : TraceStep σ L b next (.inl (.inr (a,1))) (.inl (.inr (next a,0)))

def retainedTrace (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B) (next : B→ B) :
    Setoid (RetainedCircle σ L b):=Relation.EqvGen.setoid (TraceStep σ L b next)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end

/-! ## `circle_kernel` -/

section

/-! Both generated-circle directions for the actual OPEN chart, with
all ghosts and the true retained trace. Selected Gram properness is
then derived from the original structural source domain. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {B : Type}
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b : B⊕B) (n : ℕ) (next : B→ B)
  (P : StationaryGramSource.RawPairing
    (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
local notation "Q" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P
local notation "D" => MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b
local notation "fc" => retainedFactorCircle σ L b
local notation "U" => retainedTrace σ L b next
local notation "E" => circleEquiv σ L b n

 theorem retainedTrace_le_circleAt :
    U ≤ Setoid.comap (fun z=>E (.inl z)) (circleSetoidAt σ κ (setLength L b n) next Q) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | trace a=>exact Relation.EqvGen.rel _ _ (CircleStepAt.trace a)

 theorem circleSetoid_forward_le :
    StationaryGramSource.circleSetoid D fc n U P ≤
      Setoid.comap E (circleSetoidAt σ κ (setLength L b n) next Q) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hh:=Relation.EqvGen.rel _ _ (CircleStepAt.mate
      (σ:=σ) (κ:=κ) (L:=setLength L b n) (next:=next) (P:=Q)
      (MultiWalkSource.OpenClean.slotEquiv (retainedDegree σ κ) L b n z))
    rw [MultiWalkSource.OpenClean.rawPairingEquiv_mate,←slotCircle_chart,←slotCircle_chart] at hh
    exact hh
  | retained x y h=>exact retainedTrace_le_circleAt σ κ L b n next P h

 theorem circleSetoid_backward_le :
    circleSetoidAt σ κ (setLength L b n) next Q ≤
      Setoid.comap (E).symm (StationaryGramSource.circleSetoid D fc n U P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(MultiWalkSource.OpenClean.slotEquiv (retainedDegree σ κ) L b n).surjective z
    change (StationaryGramSource.circleSetoid D fc n U P).r
      ((E).symm (factorCircleAt σ _ ((Q).val
        (MultiWalkSource.OpenClean.slotEquiv (retainedDegree σ κ) L b n z)).1))
      ((E).symm (factorCircleAt σ _
        (MultiWalkSource.OpenClean.slotEquiv (retainedDegree σ κ) L b n z).1))
    rw [MultiWalkSource.OpenClean.rawPairingEquiv_mate,←slotCircle_chart,←slotCircle_chart,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryGramSource.circleSetoid_mate D fc n U P z
  | trace a=>
    exact StationaryGramSource.circleSetoid_retained D fc n U P
      (.inl (.inr (a,1))) (.inl (.inr (next a,0)))
        (Relation.EqvGen.rel _ _ (TraceStep.trace a))

 theorem circleSetoid_chart_iff
    (x y : StationaryGramSource.PhysicalCircle (RetainedCircle σ L b) n) :
    (StationaryGramSource.circleSetoid D fc n U P).r x y ↔
      (circleSetoidAt σ κ (setLength L b n) next Q).r (E x) (E y) := by
  constructor
  · intro h
    exact circleSetoid_forward_le σ κ L b n next P h
  · intro h
    have hh:=circleSetoid_backward_le σ κ L b n next P h
    change (StationaryGramSource.circleSetoid D fc n U P).r ((E).symm (E x)) ((E).symm (E y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

noncomputable def circleQuotientChartEquiv :
    Quotient (StationaryGramSource.circleSetoid D fc n U P)≃
      Quotient (circleSetoidAt σ κ (setLength L b n) next Q):=
  Quotient.congr E (circleSetoid_chart_iff σ κ L b n next P)

@[simp] theorem circleQuotientChartEquiv_mk
    (x : StationaryGramSource.PhysicalCircle (RetainedCircle σ L b) n) :
    circleQuotientChartEquiv σ κ L b n next P (Quotient.mk _ x)=Quotient.mk _ (E x):=rfl

 theorem gramProper_of_structurallyAdmissible
    (h : StructurallyAdmissibleAt σ κ (setLength L b n) next Q) :
    StationaryGramSource.LeadingInterval.GramProper D fc U P := by
  intro e he
  have hh:=circleSetoid_forward_le σ κ L b n next P he
  let e' : Fin (setLength L b n b):=⟨e.val,by
    simpa only [CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_same] using e.isLt⟩
  change (circleSetoidAt σ κ (setLength L b n) next Q).r
    (.inr ⟨b,e',0⟩) (.inr ⟨b,e',1⟩) at hh
  have hall : ∀j : B⊕B,∀e : Fin (setLength L b n j),
      (Quotient.mk (circleSetoidAt σ κ (setLength L b n) next Q) (.inr ⟨j,e,0⟩))≠
        Quotient.mk _ (.inr ⟨j,e,1⟩) := by
    intro j e
    cases j with
    | inl a=>exact h.2.2.2 a e
    | inr a=>exact structurallyAdmissibleAt_sourceGram_proper σ κ (setLength L b n) next Q h a e
  exact hall b e' (Quotient.sound hh)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end

/-! ## `no_leading_primitive` -/

section

/-! Actual same-walk clean insertion preserves the complete selected
no-leading domain. Properness is derived from the genuine full structural
source diagram on both sides. The forbidden equal-gap cap is excluded by
the actual nonsingleton row domain and selected original mate crossing. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {B : Type} [Fintype B] {n : ℕ}

 omit [Fintype B] in
 theorem clean_intrinsic_noLeading_iff
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B⊕B)
    (next : B→ B) (A : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) A P)
    (hrows : MultiWalkSource.NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ)
      (setLength L b n) (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (a : MultiWalkSource.CleanEdge (retainedDegree σ κ) (setLength L b n)
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (ha : a.val=CompressedLiftGram.SchurSourcePhysical.Stationary.openCleanSelectedOriginalEdge L b A 0)
    (hlo : StructurallyAdmissibleAt σ κ (setLength L b n) next
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (hup : StructurallyAdmissibleAt σ κ (setLength L b (n+2)) next
      (MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) L b A.layout A.side π
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))) :
    StationaryGramSource.IntrinsicLeading.NoLeading
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b)
      (StationaryGramSource.OpenClean.cleanRawInsert
        (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) A.layout A.side π P) ↔
      StationaryGramSource.IntrinsicLeading.NoLeading
        (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) P := by
  let D:=MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b
  let fc:=retainedFactorCircle σ L b
  let U:=retainedTrace σ L b next
  let Q:=StationaryGramSource.OpenClean.cleanRawInsert D A.layout A.side π P
  have hQ : StructurallyAdmissibleAt σ κ (setLength L b (n+2)) next
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b (n+2) Q) := by
    simpa only [MultiWalkSource.OpenClean.rawInsert,Equiv.symm_apply_apply] using hup
  have hp:=gramProper_of_structurallyAdmissible σ κ L b n next P hlo
  have hp':=gramProper_of_structurallyAdmissible σ κ L b (n+2) next Q hQ
  have hg:=MultiWalkSource.OpenClean.clean_distinct_gaps_of_noSingleton
    (retainedDegree σ κ) (retainedAttachment σ) L b A P hP hrows a ha
  exact (StationaryGramSource.IntrinsicLeading.noLeading_iff D fc U Q hp').trans
    ((StationaryGramSource.OpenClean.Interval.noLeading_cleanRawInsert_iff
      D fc U A π P hP hp hp' hg).trans
        (StationaryGramSource.IntrinsicLeading.noLeading_iff D fc U P hp).symm)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end

/-! ## `no_leading_selected` -/

section

/-! The exact selected no-leading condition is preserved on the complete
actual MultiWalk state, including canonical reference normalization.
Structural source/circle admissibility stays an external genuine domain;
it is not added to the unrestricted raw codec. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)
variable {B : Type} [Fintype B] {n : ℕ}

 omit [Fintype B] in
 theorem clean_noLeadingWalk_iff
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B⊕B)
    (next : B→ B) (A : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) A P)
    (hrows : MultiWalkSource.NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ)
      (setLength L b n) (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (a : MultiWalkSource.CleanEdge (retainedDegree σ κ) (setLength L b n)
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (ha : a.val=openCleanSelectedOriginalEdge L b A 0)
    (hlo : StructurallyAdmissibleAt σ κ (setLength L b n) next
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (hup : StructurallyAdmissibleAt σ κ (setLength L b (n+2)) next
      (MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) L b A.layout A.side π
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))) :
    MultiWalkSource.NoLeadingWalk (retainedDegree σ κ) (setLength L b (n+2))
      (MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) L b A.layout A.side π
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P)) b ↔
      MultiWalkSource.NoLeadingWalk (retainedDegree σ κ) (setLength L b n)
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P) b := by
  let D:=MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b
  let Q:=StationaryGramSource.OpenClean.cleanRawInsert D A.layout A.side π P
  have hu : MultiWalkSource.NoLeadingWalk (retainedDegree σ κ) (setLength L b (n+2))
      (MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) L b A.layout A.side π
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P)) b ↔
      StationaryGramSource.IntrinsicLeading.NoLeading D Q := by
    simpa only [MultiWalkSource.OpenClean.rawInsert,Equiv.symm_apply_apply] using
      (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff (retainedDegree σ κ) L b (n+2) Q)
  exact hu.trans ((clean_intrinsic_noLeading_iff σ κ L b next A π P hP hrows a ha hlo hup).trans
    (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff (retainedDegree σ κ) L b n P).symm)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end
