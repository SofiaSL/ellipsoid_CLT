import graph.core.prefix_raw_state
import graph.chronological.compact_atomic_budget

/-!
# Exact read budgets for the prefix-local actual atomic stream

Each ordinary read charges two distinct clean-unpaired rows. Each sparse
ternary read charges a distinct actual bad owner. The traversal uses only
prefix-local rank and entering data; atomic clean saturation justifies the
actual unmatched membership rather than a supplied clean/unpaired bit.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem prefix_budget_step_info {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b) :
    S ⊆ chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b) ∧
      b ∈ chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b) := by
  have hs := chronological_online_atomic_step_spec ts d p h W D hD (prefixRank ts D)
    (prefix_atomic_priority ts D p) S hS b (prefixCanonicalEnter ts D b) hn
  exact ⟨hs.1,hs.2.1⟩

theorem prefix_ordinary_source_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b)
    (hm : ¬ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1 b.1) :
    b.1 ∈ cleanUnpairedPositions ts d p h := by
  have hs := chronological_online_atomic_step_spec ts d p h W D hD (prefixRank ts D)
    (prefix_atomic_priority ts D p) S hS b (prefixCanonicalEnter ts D b) hn
  obtain ⟨i,r,t,he,hcases⟩ := hs.2.2.2
  rcases hcases with hc | hu
  · have hblock : (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1 = i :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
    exact False.elim (hm (by rw [hblock]; exact hc.1))
  · exact hu.2.1

/-- Primary symbols are charged twice to distinct actual unmatched rows,
even when intervening clean events decode entire blocks. -/
theorem prefixAtomicRun_primary_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (S ∩ cleanUnpairedRows ts d p h).card +
        2 * (prefixAtomicRun ts d p h hNo W D hD n S hS).primary.length ≤
      ((prefixAtomicRun ts d p h hNo W D hD n S hS).known ∩ cleanUnpairedRows ts d p h).card := by
  induction n generalizing S with
  | zero => simp [prefixAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none => rw [prefixAtomicRun_succ_none ts d p h hNo W D hD n S hS hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (prefixRank ts D) S b hn).1
      let T := chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b)
      let hT := prefixAtomicStep_atomic ts d p h W D hD S hS b hn
      have htail := ih T hT
      have hST := (prefix_budget_step_info ts d p h W D hD S hS b hn).1
      have hinc : (S ∩ cleanUnpairedRows ts d p h).card ≤
          (T ∩ cleanUnpairedRows ts d p h).card :=
        Finset.card_le_card (Finset.inter_subset_inter hST Finset.Subset.rfl)
      rw [prefixAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
          (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1 b.1
      · simp only [actualPrefixAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent]
        change (S ∩ cleanUnpairedRows ts d p h).card +
            2 * (prefixAtomicRun ts d p h hNo W D hD n T hT).primary.length ≤
          ((prefixAtomicRun ts d p h hNo W D hD n T hT).known ∩ _).card
        omega
      · have hb := regularNonfirstRows_regular_of_cut ts D p W hD b hbA
        have hu := prefix_ordinary_source_unpaired ts d p h W D hD S hS b hn hm
        have hstep : T = advancePair ts W S b := by
          simp only [T,chronologicalOnlineAtomicStep,ite_eq_right hm]
        have hcard : (T ∩ cleanUnpairedRows ts d p h).card =
            (S ∩ cleanUnpairedRows ts d p h).card + 2 := by
          rw [hstep]
          exact compact_unpaired_pair_inter_card ts d p h W S hS.1 b hb hbS hu
        simp only [actualPrefixAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent,
          List.length_cons]
        change (S ∩ cleanUnpairedRows ts d p h).card +
            2 * ((prefixAtomicRun ts d p h hNo W D hD n T hT).primary.length + 1) ≤
          ((prefixAtomicRun ts d p h hNo W D hD n T hT).known ∩ _).card
        omega

theorem prefixAtomicRun_secondary_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (prefixAtomicRun ts d p h hNo W D hD n S hS).secondary.length ≤
      (sourceBadOwnerRows ts D \ S).card := by
  induction n generalizing S with
  | zero => simp [prefixAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none => rw [prefixAtomicRun_succ_none ts d p h hNo W D hD n S hS hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (prefixRank ts D) S b hn).1
      let T := chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b)
      let hT := prefixAtomicStep_atomic ts d p h W D hD S hS b hn
      have htail := ih T hT
      have hstep := prefix_budget_step_info ts d p h W D hD S hS b hn
      have hremaining : sourceBadOwnerRows ts D \ T ⊆ sourceBadOwnerRows ts D \ S := by
        intro a ha
        obtain ⟨hab,haT⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hab,fun haS => haT (hstep.1 haS)⟩
      rw [prefixAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
          (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1 b.1
      · simp only [actualPrefixAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent]
        exact htail.trans (Finset.card_le_card hremaining)
      · have hb := regularNonfirstRows_regular_of_cut ts D p W hD b hbA
        simp only [actualPrefixAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent]
        by_cases hg : sourceRowOwnerUncut ts D b
        · have hnone := (compact_raw_secondary_none_iff ts D hNo W hD b hb
            (prefixCanonicalEnter ts D b)).mpr hg
          simp only [hnone,Option.toList_none,List.nil_append]
          exact htail.trans (Finset.card_le_card hremaining)
        · have hbad : b ∈ sourceBadOwnerRows ts D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
          have hsub : sourceBadOwnerRows ts D \ T ⊆ (sourceBadOwnerRows ts D \ S).erase b := by
            intro a ha
            apply Finset.mem_erase.mpr
            refine ⟨?_,hremaining ha⟩
            intro he
            subst a
            exact (Finset.mem_sdiff.mp ha).2 hstep.2
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbad,hbS⟩)] at hc
          cases hs : (mixedRawRowCode ts D hNo W hD b (prefixCanonicalEnter ts D b)).2 with
          | none => exact False.elim (hg ((compact_raw_secondary_none_iff ts D hNo W hD b hb
              (prefixCanonicalEnter ts D b)).mp hs))
          | some c =>
            simp only [Option.toList_some,List.singleton_append,List.length_cons]
            change (prefixAtomicRun ts d p h hNo W D hD n T hT).secondary.length + 1 ≤
              (sourceBadOwnerRows ts D \ S).card
            have hpos := Finset.card_pos.mpr ⟨b,Finset.mem_sdiff.mpr ⟨hbad,hbS⟩⟩
            omega

/-- The initialized stream pays one primary bit for each pair of ACTUAL
clean-unpaired rows, rather than all rows of the original word. -/
theorem actualPrefixAtomicRun_primary_cost_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    2 * (actualPrefixAtomicRun ts d p h hNo W).primary.length ≤
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  have hb := prefixAtomicRun_primary_budget ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)
  have hc : ((actualPrefixAtomicRun ts d p h hNo W).known ∩
      cleanUnpairedRows ts d p h).card ≤ (cleanUnpairedRows ts d p h).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [cleanUnpairedRows_card] at hc
  simp only [Finset.empty_inter,Finset.card_empty,zero_add] at hb
  exact hb.trans hc

theorem actualPrefixAtomicRun_secondary_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    (actualPrefixAtomicRun ts d p h hNo W).secondary.length ≤
      (sourceBadOwnerRows ts (mateVertexCuts ts W)).card := by
  have hb := prefixAtomicRun_secondary_budget ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)
  simpa only [actualPrefixAtomicRun,Finset.sdiff_empty] using hb

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
