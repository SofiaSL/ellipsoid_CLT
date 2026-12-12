import graph.vertical.initial.actual.row_compression_fields
import graph.vertical.initial.root.target_prefix

/-! # One actual metadata value and one joined tape reconstruct the raw pairing

The code type is indexed only by the fixed original source family. Neither
unknown rooted pattern is a code-domain index. The metadata recover their
common literal supports and true row fields; the self-delimiting root prefix
then recovers root seeds and the complete cycle suffix. No per-root or
per-cycle tape lengths, option-target array, or decoder oracle are stored.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk
open OriginalEstimatesProof.JointRowPartition

structure ActualCompressionCode {K : ℕ} (τ : Fin K → FramedShape) where
  rows : ActualRowCompressionData τ
  tape : List (TraceCircleIndex τ×Bool)

noncomputable def actualCompressionCode {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (input : ActualRowCompressionInput τ) : ActualCompressionCode τ :=
  ⟨actualRowCompressionData τ hK hshape input,
    normalRootCycleTape τ hK hshape input.pattern input.pairing input.repeated
      (normalRows input.pattern) (Finset.Subset.refl _)⟩

private theorem actualCompressionCode_tape_eq {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (input : ActualRowCompressionInput τ) (R : Finset (RowOccurrence τ))
    (hR : normalRows input.pattern=R) :
    (actualCompressionCode τ hK hshape input).tape=
      normalRootCycleTape τ hK hshape input.pattern input.pairing input.repeated R
        (fun a ha => by rw [←hR] at ha;exact ha) := by
  subst R
  rfl

/-- Equality of the one actual metadata value and one complete joined tape
recovers the original raw matching, even for different rooted patterns. -/
theorem actualRowCompressionData_joinedTape_determine_raw {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 1< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (left right : ActualRowCompressionInput τ)
    (hdata : actualRowCompressionData τ (by omega : 0< K) hshape left=
      actualRowCompressionData τ (by omega : 0< K) hshape right)
    (htape : normalRootCycleTape τ (by omega : 0< K) hshape
        left.pattern left.pairing left.repeated (normalRows left.pattern) (Finset.Subset.refl _)=
      normalRootCycleTape τ (by omega : 0< K) hshape
        right.pattern right.pairing right.repeated (normalRows right.pattern) (Finset.Subset.refl _)) :
    left.pairing.val=right.pairing.val := by
  obtain ⟨X,R,hXL,hXR,hRL,hRR,hpacket,hcells⟩ :=
    actualRowCompressionData_eq_shared_fields τ (by omega) hshape left right hdata
  let hRp : R⊆normalRows left.pattern := fun a ha => by rw [←hRL] at ha;exact ha
  let hRq : R⊆normalRows right.pattern := fun a ha => by rw [←hRR] at ha;exact ha
  have hRcover : normalRows left.pattern⊆R := by rw [hRL]
  have hcode : normalComponentCode left.pattern left.pairing hshape left.repeated R hRp=
      normalComponentCode right.pattern right.pairing hshape right.repeated R hRq := by
    funext a
    exact congrArg (fun c : ExplorationRowCell => c.1) (congrFun hcells a)
  have htags : restrictedRowFlagTags τ hshape R
        (scheduledCycleSupportedRowFlags τ (by omega : 0< K) hshape left.pairing.val R
          (Fintype.card (TraceCircleIndex τ)) ∅).val=
      restrictedRowFlagTags τ hshape R
        (scheduledCycleSupportedRowFlags τ (by omega : 0< K) hshape right.pairing.val R
          (Fintype.card (TraceCircleIndex τ)) ∅).val := by
    funext a
    exact congrArg (fun c : ExplorationRowCell => c.2.1) (congrFun hcells a)
  have hfree : (fun a : R => actualRootFreeBit left.pairing a.val)=
      (fun a : R => actualRootFreeBit right.pairing a.val) := by
    funext a
    exact congrArg (fun c : ExplorationRowCell => c.2.2) (congrFun hcells a)
  have hleft := actualCompressionCode_tape_eq τ (by omega) hshape left R hRL
  have hright := actualCompressionCode_tape_eq τ (by omega) hshape right R hRR
  have hjoined : normalRootCycleTape τ (by omega : 0< K) hshape
        left.pattern left.pairing left.repeated R hRp=
      normalRootCycleTape τ (by omega : 0< K) hshape
        right.pattern right.pairing right.repeated R hRq :=
    hleft.symm.trans (htape.trans hright)
  have hsplit := normalRootPrefix_joined_injective τ hshape left.pattern right.pattern
    left.pairing right.pairing left.repeated right.repeated R hRp hRq hcode hfree
    (scheduledCycleTargets τ (by omega : 0< K) hshape left.pairing.val (cycleInitiallyKnownRows τ R)
      (Fintype.card (TraceCircleIndex τ)) ∅)
    (scheduledCycleTargets τ (by omega : 0< K) hshape right.pairing.val (cycleInitiallyKnownRows τ R)
      (Fintype.card (TraceCircleIndex τ)) ∅) hjoined
  exact actual_packets_rootSeeds_rowTags_targets_determine_raw_pairing hK
    left.pattern right.pattern left.pairing right.pairing hshape left.repeated right.repeated
    (canonicalRoleEnumeration τ X) hXL hXR (canonicalRowAddress τ) (canonicalRowRead τ)
    (canonicalRowRead_address τ) hpacket R hRp hRq hRcover hcode hsplit.1 htags hsplit.2

/-- The actual compressed record is faithful for the full original raw
pairing. Recovering an accompanying generated minimal pattern then uses
its stored literal marks and the separately proved generator bridge. -/
theorem actualCompressionCode_eq_determine_raw {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 1< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (left right : ActualRowCompressionInput τ)
    (hcode : actualCompressionCode τ (by omega : 0< K) hshape left=
      actualCompressionCode τ (by omega : 0< K) hshape right) :
    left.pairing.val=right.pairing.val := by
  apply actualRowCompressionData_joinedTape_determine_raw τ hK hshape left right
  · exact congrArg ActualCompressionCode.rows hcode
  · exact congrArg ActualCompressionCode.tape hcode

/-- The length bound is for the actual one joined address stream and the
same original rooted pattern. No finite enumeration estimate is assumed. -/
theorem actualCompressionCode_tape_length_le {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 1< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (input : ActualRowCompressionInput τ) :
    (actualCompressionCode τ (by omega : 0< K) hshape input).tape.length≤
      (∑ b : Fin K,(middleCircleClasses input.pattern b).card)+
        (∑ b : Fin K,circleLoss input.pattern b) :=
  normalRootCycleTape_length_le τ (by omega) hK hshape input.pattern input.pairing input.repeated
    (normalRows input.pattern) (Finset.Subset.refl _)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
