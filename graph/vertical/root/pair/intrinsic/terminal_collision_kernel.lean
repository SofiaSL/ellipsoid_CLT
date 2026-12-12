import graph.vertical.root.pair.intrinsic.terminal_global_witness
import graph.vertical.root.pair.global
import graph.vertical.root.pair.untouched_compact_collision_mass

/-! Actual canonical terminal collision charts, source-marker fibers and
complete untouched numerical mass. The coherent witness is constructed
from the original state; it is never an input assumption here. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N d m : ℕ}
noncomputable local instance terminalCollisionKernelQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
variable (σ : B → FramedShape) (κ : B → Fin 3) (next : B → B)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (H : Finset (IntrinsicUnit X))

noncomputable def terminalSourceRowMarkerEquiv (a : B) :=
  globalSourceRowMarkerEquiv σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) a
noncomputable def terminalSourceCircleMarkerEquiv (a : B) :=
  globalSourceCircleMarkerEquiv σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) a

noncomputable def terminalUntouchedSourceRowChart :=
  untouchedSourceRowChart σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H
noncomputable def terminalUntouchedSourceCircleChart :=
  untouchedSourceCircleChart σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H

abbrev TerminalUntouchedSourceRowCodes :=
  UntouchedSourceRowCodes σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H
abbrev TerminalUntouchedSourceCircleCodes :=
  UntouchedSourceCircleCodes σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H
abbrev TerminalRetainedSourceRowCodes :=
  RetainedSourceRowCodes σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H
abbrev TerminalRetainedSourceCircleCodes :=
  RetainedSourceCircleCodes σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H

noncomputable def terminalInheritedUntouchedSourceRowCode
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (c : TerminalUntouchedSourceRowCodes σ κ next X H) :=
  inheritedUntouchedSourceRowCode σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H hs c
noncomputable def terminalInheritedUntouchedSourceCircleCode
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (e : TerminalUntouchedSourceCircleCodes σ κ next X H) :=
  inheritedUntouchedSourceCircleCode σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H hs e

 theorem terminal_compactPortProper_retainedUnit_iff (g : WriterCircleClass σ κ next X → Fin d) :
    CompactPortProperAt σ κ X.length next X.raw g ↔
      retainedProper σ κ next (cleanStreamEquiv X).1.val X H
        (fun q => g ((terminalUntouchedSourceCircleChart σ κ next X H).symm (.inl q))) ∧
      FreshUnitProper
        (fun q => g ((terminalUntouchedSourceCircleChart σ κ next X H).symm (.inr q))) :=
  compactPortProper_retainedUnit_iff σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H g

/-- Complete original row/circle untouched Code families, genuine full
properness and arbitrary coupled lower-Code weights. All signs and the
true inherited pair multiplicities remain inside the finite identity. -/
 theorem sum_terminal_untouched_compact_collision_mass
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw) (d m : ℕ)
    (a : TerminalRetainedSourceRowCodes σ κ next X H →
      TerminalRetainedSourceCircleCodes σ κ next X H → ℝ) :
    (∑ c : TerminalUntouchedSourceRowCodes σ κ next X H,
      ∑ e : TerminalUntouchedSourceCircleCodes σ κ next X H,
        jointSignedTerm
          (fun (_ : WriterRowClass σ κ X → Fin m) (g : WriterCircleClass σ κ next X → Fin d) =>
            if CompactPortProperAt σ κ X.length next X.raw g then
              a (terminalInheritedUntouchedSourceRowCode σ κ next X H hs c)
                (terminalInheritedUntouchedSourceCircleCode σ κ next X H hs e) else 0) c.val e.val) =
      (∑ c : TerminalRetainedSourceRowCodes σ κ next X H,
        ∑ e : TerminalRetainedSourceCircleCodes σ κ next X H,
          jointSignedTerm
            (fun (_ : Quotient (⊥ : Setoid (RetainedUnitRowCarrier σ κ
                  (cleanStreamEquiv X).1.val X H)) → Fin m)
              (g : RetainedUnitCircleClass σ κ next (cleanStreamEquiv X).1.val X H → Fin d) =>
              if retainedProper σ κ next (cleanStreamEquiv X).1.val X H g then a c e else 0) c e) *
        ((m : ℝ) * (d.descFactorial 2 : ℝ)) ^ Fintype.card {z : IntrinsicUnit X // z ∉ H} :=
  sum_untouched_compact_collision_mass σ κ next (cleanStreamEquiv X).1.val X
    (terminalGlobalWitness σ κ next X) H hs d m a
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
