import graph.vertical.initial.forced_trace_seed
import graph.vertical.initial.actual.row_compression_fields
import Mathlib.Logic.Equiv.Option

/-! # The actual optional root targets are one self-delimiting prefix

Canonical copy order and the already stored free bit plus 105 row cell
determine every presence decision. Targets use the SAME fixed flat alphabet
as the cycle stream. Prefix replay preserves any cycle suffix; genuine paid
root counting and the actual cycle ledger bound the joined tape by J+L.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof RootSkeleton
open AlternatingCycle CycleWalk OptionalTargetPrefix

variable {K : ℕ} (τ : Fin K → FramedShape)

noncomputable def normalRootPresenceMask (R : Finset (RowOccurrence τ))
    (cells : R→ FullRowMateCode) (free : R→ Bool) (b : Fin K) : Bool :=
  if hb : (Sum.inr b : RowOccurrence τ)∈R then
    !(free ⟨Sum.inr b,hb⟩) && decide (HasCrossRowCell (cells ⟨Sum.inr b,hb⟩)) else false

noncomputable def normalRootTargets (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (b : Fin K) :
    Option (TraceCircleIndex τ×Bool) :=
  if hb : (Sum.inr b : RowOccurrence τ)∈R then
    (rootSeedRecord W hshape b (normalComponentCode p W hshape hrepeat R hR ⟨Sum.inr b,hb⟩)).2.map
      (fullFlatPortEquiv τ hshape) else none

noncomputable def normalRootPrefix (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) : List (TraceCircleIndex τ×Bool) :=
  writeOptionalPrefix (List.ofFn (normalRootTargets τ hshape p W hrepeat R hR))

theorem normalRootTargets_isSome (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (b : Fin K) :
    (normalRootTargets τ hshape p W hrepeat R hR b).isSome=
      normalRootPresenceMask τ R (normalComponentCode p W hshape hrepeat R hR)
        (fun a => actualRootFreeBit W a.val) b := by
  by_cases hb : (Sum.inr b : RowOccurrence τ)∈R
  · by_cases hf : RootTraceFree W b
    · simp [normalRootTargets,normalRootPresenceMask,hb,rootSeedRecord,actualRootFreeBit,hf]
    · by_cases hc : HasCrossRowCell (normalComponentCode p W hshape hrepeat R hR ⟨Sum.inr b,hb⟩) <;>
        simp [normalRootTargets,normalRootPresenceMask,hb,rootSeedRecord,actualRootFreeBit,hf,hc]
  · simp [normalRootTargets,normalRootPresenceMask,hb]

theorem normalRootTargets_present_iff_paid (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (b : Fin K) :
    (normalRootTargets τ hshape p W hrepeat R hR b).isSome=true ↔
      b∈paidRootSeedCopies p W hshape hrepeat R hR := by
  constructor
  · intro ht
    by_cases hb : (Sum.inr b : RowOccurrence τ)∈R
    · by_cases hf : RootTraceFree W b
      · simp [normalRootTargets,hb,rootSeedRecord,hf] at ht
      · by_cases hc : HasCrossRowCell (normalComponentCode p W hshape hrepeat R hR ⟨Sum.inr b,hb⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,⟨hb,hf,hc⟩⟩
        · simp [normalRootTargets,hb,rootSeedRecord,hf,hc] at ht
    · simp [normalRootTargets,hb] at ht
  · intro hb
    obtain ⟨hr,hf,hc⟩ := (Finset.mem_filter.mp hb).2
    simp [normalRootTargets,hr,rootSeedRecord,hf,hc]

theorem normalRootPrefix_length (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    (normalRootPrefix τ hshape p W hrepeat R hR).length=
      (paidRootSeedCopies p W hshape hrepeat R hR).card := by
  rw [normalRootPrefix,writeOptionalPrefix_ofFn_length]
  congr 1
  ext b
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact normalRootTargets_present_iff_paid τ hshape p W hrepeat R hR b

theorem normalRootPrefix_length_le (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    (normalRootPrefix τ hshape p W hrepeat R hR).length≤ K-(traceSingletonCopies p).card := by
  rw [normalRootPrefix_length]
  exact paidRootSeedCopies_card_le p W hshape hrepeat R hR

/-- The reader's mask comes only from common finite row cells and free bits.
It leaves an arbitrary complete cycle stream untouched. -/
theorem normalRootPrefix_read_suffix (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (suffix : List (TraceCircleIndex τ×Bool)) :
    readOptionalPrefix
      (List.ofFn (normalRootPresenceMask τ R (normalComponentCode p W hshape hrepeat R hR)
        (fun a => actualRootFreeBit W a.val)))
      (normalRootPrefix τ hshape p W hrepeat R hR++suffix)=
        some (List.ofFn (normalRootTargets τ hshape p W hrepeat R hR),suffix) := by
  have hm : (List.ofFn (normalRootTargets τ hshape p W hrepeat R hR)).map Option.isSome=
      List.ofFn (normalRootPresenceMask τ R (normalComponentCode p W hshape hrepeat R hR)
        (fun a => actualRootFreeBit W a.val)) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext b
    exact normalRootTargets_isSome τ hshape p W hrepeat R hR b
  have h := readOptionalPrefix_write (List.ofFn (normalRootTargets τ hshape p W hrepeat R hR)) suffix
  rw [hm] at h
  exact h

/-- Shared enriched row cells and ONE joined tape recover all actual root
seed records and the remaining cycle tape, without any per-root length. -/
theorem normalRootPrefix_joined_injective (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hpRepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (hqRepeat : ∀ C : Quotient q.square,rowFirst q C< rowLast q C)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (hfree : (fun a : R => actualRootFreeBit W a.val)=(fun a : R => actualRootFreeBit V a.val))
    (suffix tail : List (TraceCircleIndex τ×Bool))
    (htape : normalRootPrefix τ hshape p W hpRepeat R hRp++suffix=
      normalRootPrefix τ hshape q V hqRepeat R hRq++tail) :
    (∀ (b : Fin K) (hb : (Sum.inr b : RowOccurrence τ)∈R),
      rootSeedRecord W hshape b (normalComponentCode p W hshape hpRepeat R hRp ⟨Sum.inr b,hb⟩)=
        rootSeedRecord V hshape b (normalComponentCode q V hshape hqRepeat R hRq ⟨Sum.inr b,hb⟩)) ∧
      suffix=tail := by
  have hm (b : Fin K) :
      (normalRootTargets τ hshape p W hpRepeat R hRp b).isSome=
        (normalRootTargets τ hshape q V hqRepeat R hRq b).isSome := by
    rw [normalRootTargets_isSome,normalRootTargets_isSome,hcode,hfree]
  have h := joined_vector_injective (normalRootTargets τ hshape p W hpRepeat R hRp)
    (normalRootTargets τ hshape q V hqRepeat R hRq) suffix tail hm htape
  refine ⟨?_,h.2⟩
  intro b hb
  apply Prod.ext
  · exact congrFun hfree ⟨Sum.inr b,hb⟩
  · have ho := congrFun h.1 b
    have he : (rootSeedRecord W hshape b
          (normalComponentCode p W hshape hpRepeat R hRp ⟨Sum.inr b,hb⟩)).2.map
            (fullFlatPortEquiv τ hshape)=
        (rootSeedRecord V hshape b
          (normalComponentCode q V hshape hqRepeat R hRq ⟨Sum.inr b,hb⟩)).2.map
            (fullFlatPortEquiv τ hshape) := by
      simpa only [normalRootTargets,dite_eq_left hb] using ho
    exact (Equiv.optionCongr (fullFlatPortEquiv τ hshape)).injective he

/-- The one stored address tape contains root targets followed immediately
by the complete actual cycle stream. Neither length is an extra input. -/
noncomputable def normalRootCycleTape (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) : List (TraceCircleIndex τ×Bool) :=
  normalRootPrefix τ hshape p W hrepeat R hR++
    scheduledCycleTargets τ hK hshape W.val (cycleInitiallyKnownRows τ R)
      (Fintype.card (TraceCircleIndex τ)) ∅

/-- The ACTUAL joined tape is paid by J+L on the same original pattern.
No all0 marking is needed: repetition may come from the original sectors. -/
theorem normalRootCycleTape_length_le (hK : 0< K) (hK1 : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    (normalRootCycleTape τ hK hshape p W hrepeat R hR).length≤
      (∑ b : Fin K,(middleCircleClasses p b).card)+(∑ b : Fin K,circleLoss p b) := by
  have hr : (normalRootPrefix τ hshape p W hrepeat R hR).length≤(rootCrossSeedCopies p).card := by
    rw [rootCrossSeedCopies_card]
    exact normalRootPrefix_length_le τ hshape p W hrepeat R hR
  have hc : (scheduledCycleTargets τ hK hshape W.val (cycleInitiallyKnownRows τ R)
      (Fintype.card (TraceCircleIndex τ)) ∅).length ≤ circleContinuationCost p :=
    (scheduledCycleTargets_length_le τ hK hshape W.val (cycleInitiallyKnownRows τ R)
      (Fintype.card (TraceCircleIndex τ)) ∅).trans (mateCircleContinuationCost_le_actual p (fun _ => 0) W)
  unfold normalRootCycleTape
  rw [List.length_append]
  calc
    _ ≤ (rootCrossSeedCopies p).card+circleContinuationCost p := Nat.add_le_add hr hc
    _ = circleContinuationCost p+(rootCrossSeedCopies p).card := Nat.add_comm _ _
    _ = _ := circle_continuation_and_root_seed_flags p hK1

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
