import graph.vertical.root.pair.retained.unit_compact_proper
import graph.finite.collision.inherited_joint_fresh_mass
import graph.vertical.root.pair.compact.source

/-! Complete coupled untouched source-collision sums on the actual full
row/circle charts. The retained pair lists are precisely the computed
inherited-order lists. No source injections are imposed after contraction,
and no existence of a global clean witness is asserted here. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N d m : ℕ}
noncomputable local instance actualUntouchedQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _

abbrev RetainedUnitRowCarrier (σ : B→ FramedShape) (κ : B→ Fin 3)
    (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) := WriterRowClass σ κ t⊕{z : IntrinsicUnit X //z∈H}
abbrev RetainedUnitCircleCarrier (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) := WriterCircleClass σ κ next t⊕({z : IntrinsicUnit X //z∈H}×Fin 2)

variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
  (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (W : GlobalCleanWitness σ κ next t X) (H : Finset (IntrinsicUnit X))

noncomputable def untouchedSourceRowChart : WriterRowClass σ κ X≃
    Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ t X H))⊕{z : IntrinsicUnit X //z∉H}:=
  retainedUnitQuotientChart W.rowClass H
noncomputable def untouchedSourceCircleChart : WriterCircleClass σ κ next X≃
    RetainedUnitCircleClass σ κ next t X H⊕({z : IntrinsicUnit X //z∉H}×Fin 2):=
  retainedCoordinateQuotientChart (Fin 2) W.circleClass H

abbrev UntouchedSourceRowCodes :=
  UntouchedFreshCode (untouchedSourceRowChart σ κ next t X W H) (sourceRowForbiddenAt σ X.length)
abbrev UntouchedSourceCircleCodes :=
  UntouchedFreshCode (untouchedSourceCircleChart σ κ next t X W H) (sourceCircleForbiddenAt σ X.length)
abbrev RetainedSourceRowCodes :=
  Code (RetainedUnitRowCarrier σ κ t X H) ⊥
    (retainedLowerPairs (untouchedSourceRowChart σ κ next t X W H) (sourceRowForbiddenAt σ X.length))
abbrev RetainedSourceCircleCodes :=
  Code (RetainedUnitCircleCarrier σ κ next t X H) ⊥
    (retainedLowerPairs (untouchedSourceCircleChart σ κ next t X W H) (sourceCircleForbiddenAt σ X.length))

theorem sourceRowForbiddenAt_initial_separated
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) :
    ∀e∈sourceRowForbiddenAt σ X.length,
      ¬(rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw).r e.1 e.2 := by
  have ha:= (sourceRowForbiddenAt_avoids_iff σ κ X.length X.raw
    (id : WriterRowClass σ κ X→ WriterRowClass σ κ X)).mpr hs.1
  intro e he hr
  exact ha e he (Quotient.sound hr)

theorem sourceCircleForbiddenAt_initial_separated
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) :
    ∀e∈sourceCircleForbiddenAt σ X.length,
      ¬(circleSetoidAt σ κ X.length next X.raw).r e.1 e.2 := by
  have ha:= (sourceCircleForbiddenAt_avoids_iff σ κ X.length next X.raw
    (id : WriterCircleClass σ κ next X→ WriterCircleClass σ κ next X)).mpr hs.2.1
  intro e he hr
  exact ha e he (Quotient.sound hr)

theorem untouchedSourceRowChart_separation
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) :
    ∀e∈sourceRowForbiddenAt σ X.length,
      ¬KeepRetainedPair (untouchedSourceRowChart σ κ next t X W H) e→
        ¬(rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw).r e.1 e.2 :=
  fun e he _=>sourceRowForbiddenAt_initial_separated σ κ next X hs e he

theorem untouchedSourceCircleChart_separation
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) :
    ∀e∈sourceCircleForbiddenAt σ X.length,
      ¬KeepRetainedPair (untouchedSourceCircleChart σ κ next t X W H) e→
        ¬(circleSetoidAt σ κ X.length next X.raw).r e.1 e.2 :=
  fun e he _=>sourceCircleForbiddenAt_initial_separated σ κ next X hs e he

noncomputable def inheritedUntouchedSourceRowCode
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (c : UntouchedSourceRowCodes σ κ next t X W H) : RetainedSourceRowCodes σ κ next t X W H:=
  inheritedUntouchedCodeEquiv (untouchedSourceRowChart σ κ next t X W H)
    (sourceRowForbiddenAt σ X.length) (untouchedSourceRowChart_separation σ κ next t X W H hs) c
noncomputable def inheritedUntouchedSourceCircleCode
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (e : UntouchedSourceCircleCodes σ κ next t X W H) : RetainedSourceCircleCodes σ κ next t X W H:=
  inheritedUntouchedCodeEquiv (untouchedSourceCircleChart σ κ next t X W H)
    (sourceCircleForbiddenAt σ X.length) (untouchedSourceCircleChart_separation σ κ next t X W H hs) e

/-- Pointwise ACTUAL properness is exactly the generic joint old/fresh
kernel. The row label remains coupled and is simply unused by this
constant numerical kernel. -/
theorem compact_constant_jointOldFreshKernel (a : ℝ)
    (f : WriterRowClass σ κ X→ Fin m) (g : WriterCircleClass σ κ next X→ Fin d) :
    (if CompactPortProperAt σ κ X.length next X.raw g then a else 0)=
      jointOldFreshKernel (untouchedSourceRowChart σ κ next t X W H)
        (untouchedSourceCircleChart σ κ next t X W H)
        (fun (_ : Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ t X H))→ Fin m)
          (g : RetainedUnitCircleClass σ κ next t X H→ Fin d)=>
            if retainedProper σ κ next t X H g then a else 0)
        (fun _=>1) (fun g=>if FreshUnitProper g then 1 else 0) f g := by
  have hp:=compactPortProper_retainedUnit_iff σ κ next t X W H g
  unfold jointOldFreshKernel
  change (if CompactPortProperAt σ κ X.length next X.raw g then a else 0)=
    (if retainedProper σ κ next t X H (retainedUnitOldCoordinates σ κ next t X W H g) then a else 0)*1*
      (if FreshUnitProper (retainedUnitFreshCoordinates σ κ next t X W H g) then 1 else 0)
  by_cases ho : retainedProper σ κ next t X H (retainedUnitOldCoordinates σ κ next t X W H g) <;>
    by_cases hf : FreshUnitProper (retainedUnitFreshCoordinates σ κ next t X W H g) <;>
      simp only [hp,ho,hf,and_self,and_false,false_and,ite_true,ite_false,mul_one,mul_zero]

/-- The complete inherited-order row and circle collision sums retain an
arbitrary joint REAL weight on BOTH lower Codes. Only untouched numerical
row/coordinate labels are summed out; all signs remain inside the identity. -/
theorem sum_untouched_compact_collision_mass
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) (d m : ℕ)
    (a : RetainedSourceRowCodes σ κ next t X W H→ RetainedSourceCircleCodes σ κ next t X W H→ℝ) :
    (∑c : UntouchedSourceRowCodes σ κ next t X W H,
      ∑e : UntouchedSourceCircleCodes σ κ next t X W H,
        jointSignedTerm (fun (_ : WriterRowClass σ κ X→ Fin m) (g : WriterCircleClass σ κ next X→ Fin d)=>
          if CompactPortProperAt σ κ X.length next X.raw g then
            a (inheritedUntouchedSourceRowCode σ κ next t X W H hs c)
              (inheritedUntouchedSourceCircleCode σ κ next t X W H hs e) else 0) c.val e.val)=
      (∑c : RetainedSourceRowCodes σ κ next t X W H,
        ∑e : RetainedSourceCircleCodes σ κ next t X W H,
          jointSignedTerm (fun (_ : Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ t X H))→ Fin m)
            (g : RetainedUnitCircleClass σ κ next t X H→ Fin d)=>
            if retainedProper σ κ next t X H g then a c e else 0) c e)*
        ((m : ℝ)*(d.descFactorial 2 : ℝ))^Fintype.card {z : IntrinsicUnit X //z∉H} := by
  let K : RetainedSourceRowCodes σ κ next t X W H→ RetainedSourceCircleCodes σ κ next t X W H→
      (Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ t X H))→ Fin m)→
      (RetainedUnitCircleClass σ κ next t X H→ Fin d)→ℝ:=
    fun c e _ g=>if retainedProper σ κ next t X H g then a c e else 0
  have hm:=sum_jointSignedTerm_inheritedUntouched_freshUnitMass
    (untouchedSourceRowChart σ κ next t X W H) (untouchedSourceCircleChart σ κ next t X W H)
    (sourceRowForbiddenAt σ X.length) (sourceCircleForbiddenAt σ X.length)
    (untouchedSourceRowChart_separation σ κ next t X W H hs)
    (untouchedSourceCircleChart_separation σ κ next t X W H hs) d m K
  calc
    _=∑c : UntouchedSourceRowCodes σ κ next t X W H,
      ∑e : UntouchedSourceCircleCodes σ κ next t X W H,
        jointSignedTerm (jointOldFreshKernel (untouchedSourceRowChart σ κ next t X W H)
          (untouchedSourceCircleChart σ κ next t X W H)
          (K (inheritedUntouchedSourceRowCode σ κ next t X W H hs c)
            (inheritedUntouchedSourceCircleCode σ κ next t X W H hs e))
          (fun _=>1) (fun g=>if FreshUnitProper g then 1 else 0)) c.val e.val := by
            apply Finset.sum_congr rfl
            intro c hc
            apply Finset.sum_congr rfl
            intro e he
            apply congrArg (fun F=>jointSignedTerm F c.val e.val)
            funext f g
            exact compact_constant_jointOldFreshKernel σ κ next t X W H _ f g
    _=_:=hm
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
