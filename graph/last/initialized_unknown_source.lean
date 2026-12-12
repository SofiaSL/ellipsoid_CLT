import graph.critical.last
import graph.chronological.compact_atomic_run
import graph.critical.last_tagged_directions
import graph.critical.last_source_candidates

/-!
# Initialized unknown source

This module collects the following parts, each in its own section:

- `general_atomic_run`: A general actual LAST run with an ordinary rooted symbol
- `general_read_budget`: Exact read allocation for an arbitrary actual LAST rooted alphabet
- `initialized_unknown_source`: Unknown LAST sources after every S tree is initialized
-/

/-! ## `general_atomic_run` -/

section

/-! # A general actual LAST run with an ordinary rooted symbol

The actual clean branch, source selection and atomic transitions are fixed.
Only the ordinary row symbol is parameterized. Exhaustion and mate closure
therefore hold for the general recovered-reference code without C0.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def generalLastAtomicEventCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b)
    (e : FourierSlotOccurrence (Shapes ts))
    (he : W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b)) = e) :
    OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3)) :=
  if hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1 then
    .inl (actualCleanEventPayload ts d p h W e.1.1 b.1
      (last_online_clean_source_receiver ts d p h W E S hS b (C0canonicalEnter ts E b)
        hn e he hm).1
      (last_online_clean_source_receiver ts d p h W E S hS b (C0canonicalEnter ts E b)
        hn e he hm).2)
  else .inr (rowCode b (C0canonicalEnter ts E b))

noncomputable def generalLastAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) :
    ℕ → (S : Finset (SquareOccurrence (Shapes ts))) →
      CleanBlockAtomicState ts d p h W S → CompactAtomicRunResult ts d p h W
  | 0,S,hS => ⟨S,hS,[],[],[]⟩
  | n+1,S,hS =>
    match hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => ⟨S,hS,[],[],[]⟩
    | some b =>
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      let c := generalLastAtomicEventCode ts d p h W rowCode E S hS b hn e rfl
      prependCompactAtomicEvent ts d p h W b e c (generalLastAtomicRun ts d p h W rowCode E n T hT)

theorem generalLastAtomicRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = none) :
    generalLastAtomicRun ts d p h W rowCode E (n+1) S hS = ⟨S,hS,[],[],[]⟩ := by
  simp only [generalLastAtomicRun]
  split
  · rfl
  · rename_i b hb
    rw [hn] at hb
    contradiction

theorem generalLastAtomicRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    generalLastAtomicRun ts d p h W rowCode E (n+1) S hS =
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      prependCompactAtomicEvent ts d p h W b e
        (generalLastAtomicEventCode ts d p h W rowCode E S hS b hn e rfl)
        (generalLastAtomicRun ts d p h W rowCode E n
          (chronologicalOnlineAtomicStep ts d p h W S b s)
          (lastAtomicStep_atomic ts d p h W E S hS b hn)) := by
  simp only [generalLastAtomicRun]
  split
  · rename_i he
    rw [hn] at he
    contradiction
  · rename_i c hc
    have hcb : c = b := Option.some.inj (hc.symm.trans hn)
    subst c
    rfl

theorem generalLastAtomicRun_monotone {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    S ⊆ (generalLastAtomicRun ts d p h W rowCode E n S hS).known := by
  induction n generalizing S with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [generalLastAtomicRun_succ_none ts d p h W rowCode E n S hS hn]
    | some b =>
      rw [generalLastAtomicRun_succ_some ts d p h W rowCode E n S hS b hn]
      simp only [prependCompactAtomicEvent_known]
      exact (last_online_atomic_step_spec ts d p h W E S hS b (C0canonicalEnter ts E b) hn).1.trans
        (ih _ _)

theorem generalLastAtomicRun_exhausts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (hfuel : (regularLastRows ts p \ S).card ≤ n) :
    regularLastRows ts p ⊆ (generalLastAtomicRun ts d p h W rowCode E n S hS).known := by
  classical
  induction n generalizing S with
  | zero =>
    have he : regularLastRows ts p \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Finset.sdiff_eq_empty_iff_subset.mp he
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [generalLastAtomicRun_succ_none ts d p h W rowCode E n S hS hn]
      exact (nextUndecodedRow_none_iff ts (regularLastRows ts p) S (C0chronologicalRank ts E)).mp hn
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1
      let T := chronologicalOnlineAtomicStep ts d p h W S b (C0canonicalEnter ts E b)
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      have hs := last_online_atomic_step_spec ts d p h W E S hS b (C0canonicalEnter ts E b) hn
      have hrem : regularLastRows ts p \ T ⊆ (regularLastRows ts p \ S).erase b := by
        intro a ha
        obtain ⟨haA,haT⟩ := Finset.mem_sdiff.mp ha
        apply Finset.mem_erase.mpr
        refine ⟨?_,Finset.mem_sdiff.mpr ⟨haA,fun haS => haT (hs.1 haS)⟩⟩
        intro hab
        subst a
        exact haT hs.2.1
      have hc := Finset.card_le_card hrem
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbA,hbS⟩)] at hc
      have hf : (regularLastRows ts p \ T).card ≤ n := by omega
      rw [generalLastAtomicRun_succ_some ts d p h W rowCode E n S hS b hn]
      simp only [prependCompactAtomicEvent_known]
      exact ih T hT hf

noncomputable def actualGeneralLastAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) : CompactAtomicRunResult ts d p h W :=
  generalLastAtomicRun ts d p h W rowCode E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)

theorem actualGeneralLastAtomicRun_covers_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) :
    ∀ b : SquareOccurrence (Shapes ts), RegularSquare ts p b →
      b ∈ (actualGeneralLastAtomicRun ts d p h W rowCode E).known := by
  have hcover := generalLastAtomicRun_exhausts ts d p h W rowCode E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) (by simp)
  intro b hb
  by_cases hl : squareLast p b = b.1
  · exact hcover ((mem_regularLastRows ts p b).mpr ⟨hb,hl⟩)
  · have hseed : RegularSquare ts p (slotSquare ts (squareSeed ts b)) := by
      rw [slotSquare_squareSeed]
      exact hb
    have hs : (squareSeed ts b).1.1 = b.1 := congrArg Sigma.fst (slotSquare_squareSeed ts b)
    have hseedNot : squareLast p (slotSquare ts (squareSeed ts b)) ≠ (squareSeed ts b).1.1 := by
      simpa only [slotSquare_squareSeed,hs] using hl
    have hml : squareLast p (squareMate ts W b) = (squareMate ts W b).1 :=
      regular_mate_last_of_not_last ts W (squareSeed ts b) hseed hseedNot
    have hm := hcover ((mem_regularLastRows ts p (squareMate ts W b)).mpr
      ⟨(squareMate_regular_iff ts W b).mpr hb,hml⟩)
    have hback := (actualGeneralLastAtomicRun ts d p h W rowCode E).atomic.1 (squareMate ts W b) hm
    simpa only [squareMate_involutive_of_regular ts W b hb] using hback

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `general_read_budget` -/

section

/-! # Exact read allocation for an arbitrary actual LAST rooted alphabet

Binary reads consume two fresh unmatched rows. A ternary read consumes its
actual source-row support once. No support-position list or placement bits
are part of the stored streams.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem generalLastAtomicRun_primary_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (S ∩ cleanUnpairedRows ts d p h).card +
        2 * (generalLastAtomicRun ts d p h W rowCode E n S hS).primary.length ≤
      ((generalLastAtomicRun ts d p h W rowCode E n S hS).known ∩ cleanUnpairedRows ts d p h).card := by
  induction n generalizing S with
  | zero => simp [generalLastAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [generalLastAtomicRun_succ_none ts d p h W rowCode E n S hS hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1
      let s := C0canonicalEnter ts E b
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      have ht := ih T hT
      have hST := (last_online_atomic_step_spec ts d p h W E S hS b s hn).1
      have hinc : (S ∩ cleanUnpairedRows ts d p h).card ≤
          (T ∩ cleanUnpairedRows ts d p h).card :=
        Finset.card_le_card (Finset.inter_subset_inter hST Finset.Subset.rfl)
      rw [generalLastAtomicRun_succ_some ts d p h W rowCode E n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
        (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1
      · simp only [generalLastAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent]
        change (S ∩ cleanUnpairedRows ts d p h).card +
          2 * (generalLastAtomicRun ts d p h W rowCode E n T hT).primary.length ≤
          ((generalLastAtomicRun ts d p h W rowCode E n T hT).known ∩ _).card
        omega
      · have hb := ((mem_regularLastRows ts p b).mp hbA).1
        have hu := last_ordinary_source_unpaired ts d p h W E S hS b hn hm
        have hstep : T = advancePair ts W S b := by
          change (if ChronologicalCleanBlockMode ts p S (W.mate (rowFiberSlot ts b s)).1.1 b.1
            then _ else _) = _
          exact ite_eq_right hm
        have hcard : (T ∩ cleanUnpairedRows ts d p h).card =
            (S ∩ cleanUnpairedRows ts d p h).card + 2 := by
          rw [hstep]
          exact compact_unpaired_pair_inter_card ts d p h W S hS.1 b hb hbS hu
        simp only [generalLastAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent,List.length_cons]
        change (S ∩ cleanUnpairedRows ts d p h).card +
          2 * ((generalLastAtomicRun ts d p h W rowCode E n T hT).primary.length + 1) ≤
          ((generalLastAtomicRun ts d p h W rowCode E n T hT).known ∩ _).card
        omega

/-- Ordinary primary symbols are paid only by the actual unmatched tree
cost; arbitrarily many rows of complete clean pairs read no primary bit. -/
theorem actualGeneralLastAtomicRun_primary_cost_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) :
    2 * (actualGeneralLastAtomicRun ts d p h W rowCode E).primary.length ≤
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  have hh := generalLastAtomicRun_primary_budget ts d p h W rowCode E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)
  have hc : ((actualGeneralLastAtomicRun ts d p h W rowCode E).known ∩ cleanUnpairedRows ts d p h).card ≤
      (cleanUnpairedRows ts d p h).card := Finset.card_le_card Finset.inter_subset_right
  rw [cleanUnpairedRows_card] at hc
  simp only [Finset.empty_inter,Finset.card_empty,zero_add] at hh
  exact hh.trans hc

noncomputable def generalLastSecondarySupport {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) : Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b => (rowCode b (C0canonicalEnter ts E b)).2 ≠ none)

theorem generalLastAtomicRun_secondary_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (generalLastAtomicRun ts d p h W rowCode E n S hS).secondary.length ≤
      (generalLastSecondarySupport ts rowCode E \ S).card := by
  let B := generalLastSecondarySupport ts rowCode E
  change _ ≤ (B \ S).card
  induction n generalizing S with
  | zero => simp [generalLastAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [generalLastAtomicRun_succ_none ts d p h W rowCode E n S hS hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1
      let s := C0canonicalEnter ts E b
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      have ht := ih T hT
      have hs := last_online_atomic_step_spec ts d p h W E S hS b s hn
      have hremaining : B \ T ⊆ B \ S := by
        intro a ha
        obtain ⟨hab,haT⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hab,fun haS => haT (hs.1 haS)⟩
      rw [generalLastAtomicRun_succ_some ts d p h W rowCode E n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
        (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1
      · simp only [generalLastAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent]
        exact ht.trans (Finset.card_le_card hremaining)
      · simp only [generalLastAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent]
        by_cases hnone : (rowCode b (C0canonicalEnter ts E b)).2 = none
        · simp only [hnone,Option.toList_none,List.nil_append]
          exact ht.trans (Finset.card_le_card hremaining)
        · have hbad : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnone⟩
          have hsub : B \ T ⊆ (B \ S).erase b := by
            intro a ha
            apply Finset.mem_erase.mpr
            refine ⟨?_,hremaining ha⟩
            intro he
            subst a
            exact (Finset.mem_sdiff.mp ha).2 hs.2.1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbad,hbS⟩)] at hc
          cases hopt : (rowCode b (C0canonicalEnter ts E b)).2 with
          | none => exact False.elim (hnone hopt)
          | some c =>
            simp only [Option.toList_some,List.singleton_append,List.length_cons]
            change (generalLastAtomicRun ts d p h W rowCode E n T hT).secondary.length + 1 ≤
              (B \ S).card
            have hpos := Finset.card_pos.mpr ⟨b,Finset.mem_sdiff.mpr ⟨hbad,hbS⟩⟩
            omega

theorem actualGeneralLastAtomicRun_secondary_support_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) :
    (actualGeneralLastAtomicRun ts d p h W rowCode E).secondary.length ≤
      (generalLastSecondarySupport ts rowCode E).card := by
  have hh := generalLastAtomicRun_secondary_budget ts d p h W rowCode E
    (regularLastRows ts p).card ∅ (cleanBlockAtomicState_empty ts d p h W)
  simpa only [actualGeneralLastAtomicRun,Finset.sdiff_empty] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `initialized_unknown_source` -/

section

/-! # Unknown LAST sources after every S tree is initialized

The boundary source reconstruction needs middle-block dictionary coverage,
not zero middle circles. The general saved-reference initializer supplies
this coverage, while a still unknown R tree has its literal root entry.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem PrefixRevealValid.unknown_last_source_is_R_of_middle_known {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (_hX : PrefixRevealValid ts d p h W X)
    (hMiddleKnown : ∀ i, MiddleBlockStep p i → i ∈ X.knownBlocks)
    (b : SquareOccurrence (Shapes ts)) (hb : b ∈ regularLastRows ts p)
    (hk : b.1 ∉ X.knownBlocks) : LastBlockStep p b.1 := by
  have hNF := last_row_source_not_first ts d h b ((mem_regularLastRows ts p b).mp hb).2
  rcases (blockStep_trichotomy p b.1).resolve_left hNF with hR | hS
  · exact hR
  · exact False.elim (hk (hMiddleKnown b.1 hS))

/-- The actual unknown source is row0; no tree-dependent address byte is read. -/
theorem next_last_unknown_source_row_zero_of_middle_known {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p h W X)
    (hMiddleKnown : ∀ i, MiddleBlockStep p i → i ∈ X.knownBlocks)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) = some b)
    (hk : b.1 ∉ X.knownBlocks) : b.2.val = 0 := by
  have hb := (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts (regularLastRows ts p)
    (C0chronologicalRank ts E) (prefixDecodedRows ts X.decodedRows) b hn).1).1
  have hR := hX.unknown_last_source_is_R_of_middle_known hMiddleKnown b hb hk
  have hregular := hX.unknown_block_regular b.1 hk
  let z : SquareOccurrence (Shapes ts) := ⟨b.1,encodedRootRow ts b.1⟩
  have hzA : z ∈ regularLastRows ts p :=
    (mem_regularLastRows ts p z).mpr ⟨hregular z.2,hR.1 z.2⟩
  have hzS : z ∉ prefixDecodedRows ts X.decodedRows := by
    intro hz
    exact hk (hX.sourceKnown z hz)
  have hmin := (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
    (prefixDecodedRows ts X.decodedRows) b hn).2 z (Finset.mem_sdiff.mpr ⟨hzA,hzS⟩)
  have hnoE : ∀ a : Fin (Shapes ts b.1).squares,
      (⟨b.1,a⟩ : SquareOccurrence (Shapes ts)) ∉ E := fun a => (hE _).mpr (hregular a)
  have hz0 := C0canonicalLocalRank_root_zero_of_no_exceptional ts E b.1 hnoE
  change b.1.val * C0rankScale ts E + C0canonicalLocalRank ts E b ≤
    b.1.val * C0rankScale ts E + C0canonicalLocalRank ts E z at hmin
  have hl : C0canonicalLocalRank ts E b = 0 := by change C0canonicalLocalRank ts E z = 0 at hz0; omega
  unfold C0canonicalLocalRank at hl
  rw [dite_eq_right (hnoE b.2)] at hl
  omega

/-- Its actual entering circle is left and its Hermite ordinal is zero. -/
theorem next_last_unknown_source_enter_left_of_middle_known {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p h W X)
    (hMiddleKnown : ∀ i, MiddleBlockStep p i → i ∈ X.knownBlocks)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) = some b)
    (hk : b.1 ∉ X.knownBlocks) :
    (C0canonicalEnter ts E b).1 = (Shapes ts b.1).left ∧
      (C0canonicalEnter ts E b).2.val = 0 := by
  have hz := next_last_unknown_source_row_zero_of_middle_known ts d p h W X hX hMiddleKnown E hE b hn hk
  have hregular := hX.unknown_block_regular b.1 hk
  have hnoE : ∀ a : Fin (Shapes ts b.1).squares,
      a ∉ directionExceptionalRows ts E b.1 := by
    intro a ha
    exact ((hE _).mpr (hregular a)) ((mem_directionExceptionalRows ts E b.1 a).mp ha)
  let a : CriticalRowForest.Row (ts b.1) (directionExceptionalRows ts E b.1) := ⟨b.2,hnoE b.2⟩
  have hactive : (Shapes ts b.1).index a.val (Shapes ts b.1).left ≠ 0 := by
    have hh := (Cactus.encode_rootedBoundary (ts b.1) a.val.val).1
    change (Shapes ts b.1).index a.val (Shapes ts b.1).left =
      if a.val.val = 0 then 1 else 0 at hh
    rw [hh]
    simpa only [a,hz,ite_true] using (one_ne_zero : (1 : ℕ) ≠ 0)
  have hseed : CriticalRowForest.Seed (ts b.1) (directionExceptionalRows ts E b.1) a :=
    ⟨⟨(Shapes ts b.1).left,hactive,Or.inl rfl⟩⟩
  have horigin := CriticalRowForest.seed_enter_origin _ _ a hseed
  have hleft : (CriticalRowForest.enter _ _ a).1 = (Shapes ts b.1).left := by
    rcases horigin with hl | ⟨e,he,_⟩
    · exact hl
    · exact False.elim (hnoE e he)
  have hord : (CriticalRowForest.enter _ _ a).2.val = 0 := by
    unfold CriticalRowForest.enter
    by_cases ha : CriticalRowForest.Seed (ts b.1) (directionExceptionalRows ts E b.1) a
    · rw [dite_eq_left ha]
    · rw [dite_eq_right ha]
  have hret := C0canonicalEnter_of_retained ts E b.1 a
  change C0canonicalEnter ts E b = CriticalRowForest.enter _ _ a at hret
  rw [hret]
  exact ⟨hleft,hord⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
