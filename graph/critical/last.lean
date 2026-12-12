import graph.chronological.clean_mode_complete
import graph.chronological.compact_atomic_budget
import graph.critical.R_incoming
import graph.critical.C0_rooted
import graph.chronological.online_atomic_run
import graph.chronological.compact_atomic_run
import graph.critical.exceptional_forest_actual

/-!
# Last

This module collects the following parts, each in its own section:

- `last_clean_mode`: Whole clean-pair recognition from a LAST-only chronological history
- `last_atomic_schedule`: The actual least canonical LAST-row atomic step
- `last_atomic_run`: The initialized canonical LAST-only whole-block/row-pair run
- `last_clean_boundary`: Actual first clean-receiver entries are incoming-boundary entries
-/

/-! ## `last_clean_mode` -/

section

/-! # Whole clean-pair recognition from a LAST-only chronological history

The C0 decoder visits regular LAST rows and recovers their FIRST partners by
inversion. Earlier regular FIRST rows in S blocks are not yet known. The
minimum-receiver argument needs only LAST history: every partner of a regular
row in an F block is LAST at its actual other occurrence. This gives the
actual clean/unpaired mode test for the new source schedule, with no new
mode bit, guessed matching, or whole-block counting hypothesis.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem first_regular_squareMate_is_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hF : FirstBlockStep p i)
    (a : Fin (Shapes ts i).squares) (ha : RegularSquare ts p ⟨i,a⟩) :
    squareLast p (squareMate ts W ⟨i,a⟩) = (squareMate ts W ⟨i,a⟩).1 := by
  have hstrict := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
    (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i,a⟩
  rw [hF.1 a] at hstrict
  have hn : squareLast p ⟨i,a⟩ ≠ i := ne_of_gt hstrict
  have hs : (squareSeed ts ⟨i,a⟩).1.1 = i :=
    congrArg Sigma.fst (slotSquare_squareSeed ts ⟨i,a⟩)
  have hr : RegularSquare ts p (slotSquare ts (squareSeed ts ⟨i,a⟩)) := by
    rw [slotSquare_squareSeed]
    exact ha
  have hn' : squareLast p (slotSquare ts (squareSeed ts ⟨i,a⟩)) ≠
      (squareSeed ts ⟨i,a⟩).1.1 := by
    simpa only [slotSquare_squareSeed,hs] using hn
  exact regular_mate_last_of_not_last ts W (squareSeed ts ⟨i,a⟩) hr hn'

/-- The actual minimum receiver is forced using only earlier regular LAST
rows in the initialized pair-closed state. -/
theorem firstReuseReceiver_eq_of_chronological_last_first_touch {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,b⟩)
    (S : Finset (SquareOccurrence (Shapes ts))) (hclosed : PairClosed ts W S)
    (hprior : ∀ b : SquareOccurrence (Shapes ts), b.1 < j →
      RegularSquare ts p b → squareLast p b = b.1 → b ∈ S)
    (huntouched : ∀ b : Fin (Shapes ts i).squares,
      (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∉ S)
    (htouch : ∃ b : Fin (Shapes ts i).squares, (squareMate ts W ⟨i,b⟩).1 = j) :
    firstReuseReceiver ts d p h i = j := by
  obtain ⟨b0,hb0⟩ := htouch
  have hqle := firstReuseReceiver_le_squareMate_block ts d p h W i hF b0
  rw [hb0] at hqle
  apply le_antisymm hqle
  by_contra hn
  obtain ⟨b,hb⟩ := exists_squareMate_block_eq_firstReuseReceiver ts d p h W i hF hregular
  have htime : (squareMate ts W ⟨i,b⟩).1 < j := by
    rw [hb]
    exact lt_of_not_ge hn
  have hreg := (squareMate_regular_iff ts W ⟨i,b⟩).mpr (hregular b)
  have hlast := first_regular_squareMate_is_last ts d h W i hF b (hregular b)
  have hmem := hprior (squareMate ts W ⟨i,b⟩) htime hreg hlast
  have hback := hclosed (squareMate ts W ⟨i,b⟩) hmem
  rw [squareMate_involutive_of_regular ts W ⟨i,b⟩ (hregular b)] at hback
  exact huntouched b hback

theorem firstReuseReceiver_eq_of_chronological_last_entering_mate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,b⟩)
    (S : Finset (SquareOccurrence (Shapes ts))) (hclosed : PairClosed ts W S)
    (hprior : ∀ b : SquareOccurrence (Shapes ts), b.1 < j →
      RegularSquare ts p b → squareLast p b = b.1 → b ∈ S)
    (huntouched : ∀ b : Fin (Shapes ts i).squares,
      (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∉ S)
    (b : Fin (Shapes ts i).squares) (s : RowFiber ts ⟨i,b⟩)
    (henter : (W.mate (rowFiberSlot ts ⟨i,b⟩ s)).1.1 = j) :
    firstReuseReceiver ts d p h i = j := by
  have hreg : RegularSquare ts p (slotSquare ts (rowFiberSlot ts ⟨i,b⟩ s)) := by
    rw [slotSquare_rowFiberSlot]
    exact hregular b
  have he := mate_slotSquare ts W (rowFiberSlot ts ⟨i,b⟩ s) hreg
  rw [slotSquare_rowFiberSlot] at he
  have heblock := congrArg Sigma.fst he
  change (W.mate (rowFiberSlot ts ⟨i,b⟩ s)).1.1 = (squareMate ts W ⟨i,b⟩).1 at heblock
  exact firstReuseReceiver_eq_of_chronological_last_first_touch ts d p h W i j hF hregular
    S hclosed hprior huntouched ⟨b,heblock.symm.trans henter⟩

theorem cleanGoodFirstPositions_iff_chronological_last_first_touch {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,b⟩)
    (S : Finset (SquareOccurrence (Shapes ts))) (hclosed : PairClosed ts W S)
    (hprior : ∀ b : SquareOccurrence (Shapes ts), b.1 < j →
      RegularSquare ts p b → squareLast p b = b.1 → b ∈ S)
    (huntouched : ∀ b : Fin (Shapes ts i).squares,
      (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∉ S)
    (b : Fin (Shapes ts i).squares) (s : RowFiber ts ⟨i,b⟩)
    (henter : (W.mate (rowFiberSlot ts ⟨i,b⟩ s)).1.1 = j) :
    i ∈ cleanGoodFirstPositions ts p ↔ LastBlockStep p j ∧ (ts i).cost = (ts j).cost := by
  have hfirst := firstReuseReceiver_eq_of_chronological_last_entering_mate ts d p h W i j hF
    hregular S hclosed hprior huntouched b s henter
  simpa only [hfirst] using
    cleanGoodFirstPositions_iff_firstReceiver_R_equal_cost_of_regular ts d p h i hF hregular

/-- The actual old finite mode predicate remains complete for the LAST-only
schedule. Whole clean pairs are read exactly at their untouched receiver. -/
theorem chronological_last_clean_mode_iff_cleanLast {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) (hb : b ∉ S)
    (hprior : ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      RegularSquare ts p a → squareLast p a = a.1 → a ∈ S)
    (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩)
    (hm : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t) :
    ChronologicalCleanBlockMode ts p S i b.1 ↔ b.1 ∈ cleanLastPositions ts d p h := by
  have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = i :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hm
  have hback : W.mate (rowFiberSlot ts ⟨i,r⟩ t) = rowFiberSlot ts b s := by
    have hh := congrArg W.mate hm
    rw [W.mate_involutive] at hh
    exact hh.symm
  have henter : (W.mate (rowFiberSlot ts ⟨i,r⟩ t)).1.1 = b.1 :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hback
  have hendpoint := cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
    (rowFiberSlot ts b s) i htarget
  constructor
  · rintro ⟨hF,hregular,huntouched,hR,hcost⟩
    apply hendpoint.mpr
    exact (cleanGoodFirstPositions_iff_chronological_last_first_touch ts d p h W i b.1 hF
      hregular S hS.1 hprior huntouched r t henter).mpr ⟨hR,hcost⟩
  · intro hlast
    have hclean := hendpoint.mp hlast
    obtain ⟨hF,hgood⟩ := (mem_goodFirstPositions ts p i).mp
      (cleanGoodFirstPositions_subset ts p hclean)
    obtain ⟨hR,hcost,_⟩ := nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood
    have hj : b.1 = firstReuseReceiver ts d p h i := henter.symm.trans
      ((cleanGoodPair_mate_opposite_block ts d p h W i hclean).1
        (rowFiberSlot ts ⟨i,r⟩ t) rfl)
    have hbPair : b ∈ cleanPairRowSupport ts i (firstReuseReceiver ts d p h i) :=
      (mem_cleanPairRowSupport ts _ _ b).mpr (Or.inr hj)
    have hd : Disjoint S (cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)) := by
      rcases hS.2 i hclean with hd | hf
      · exact hd
      · exact False.elim (hb (hf hbPair))
    refine ⟨hF,cleanGoodFirstPositions_square_not_exceptional ts p i hclean,?_,?_,?_⟩
    · intro a ha
      exact (Finset.disjoint_left.mp hd) ha
        ((mem_cleanPairRowSupport ts _ _ ⟨i,a⟩).mpr (Or.inl rfl))
    · simpa only [hj] using hR
    · simpa only [hj] using hcost

theorem chronological_last_unpaired_iff_mode_failure {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) (hb : b ∉ S)
    (hn : ¬FirstBlockStep p b.1)
    (hprior : ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      RegularSquare ts p a → squareLast p a = a.1 → a ∈ S)
    (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩)
    (hm : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t) :
    b.1 ∈ cleanUnpairedPositions ts d p h ↔ ¬ChronologicalCleanBlockMode ts p S i b.1 := by
  have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = i :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hm
  have hu := cleanUnpairedPositions_iff_entering_target_not_clean ts d p h W
    (rowFiberSlot ts b s) hn i htarget
  have he := chronological_last_clean_mode_iff_cleanLast ts d p h W S hS b s hb hprior i r t hm
  have hl := cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
    (rowFiberSlot ts b s) i htarget
  exact hu.trans (not_congr (he.trans hl)).symm

/-- An ordinary LAST-schedule read pays only actual unmatched coefficient
positions, on both sides of its observed mate. -/
theorem ordinary_last_touch_both_blocks_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) (hb : b ∉ S)
    (hn : ¬FirstBlockStep p b.1)
    (hprior : ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      RegularSquare ts p a → squareLast p a = a.1 → a ∈ S)
    (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩)
    (hm : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t)
    (hmode : ¬ChronologicalCleanBlockMode ts p S i b.1) :
    b.1 ∈ cleanUnpairedPositions ts d p h ∧ i ∈ cleanUnpairedPositions ts d p h := by
  have hu := (chronological_last_unpaired_iff_mode_failure ts d p h W S hS b s hb
    hn hprior i r t hm).mpr hmode
  refine ⟨hu,?_⟩
  have ht := (mate_cleanUnpairedPositions_iff ts d p h W (rowFiberSlot ts b s)).mpr hu
  have hblock : (W.mate (rowFiberSlot ts b s)).1.1 = i :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hm
  exact hblock ▸ ht

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_atomic_schedule` -/

section

/-! # The actual least canonical LAST-row atomic step

The eligibility set is the actual regular-LAST support. Original trees and
the literal exceptional support determine a chronological rank and source
entering slot. The least undecoded row therefore supplies the LAST-only
history internally. Its actual mode test either saturates a complete clean
pair or reads an unmatched row pair, with no supplied branch certificate.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def regularLastRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b => RegularSquare ts p b ∧ squareLast p b = b.1)

@[simp] theorem mem_regularLastRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : SquareOccurrence (Shapes ts)) :
    b ∈ regularLastRows ts p ↔ RegularSquare ts p b ∧ squareLast p b = b.1 := by
  simp only [regularLastRows,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def C0canonicalLocalRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts)) : ℕ :=
  if hb : b ∈ E then 0 else
    CriticalRowForest.rank (ts b.1) (directionExceptionalRows ts E b.1)
      ⟨b.2,fun he => hb ((mem_directionExceptionalRows ts E b.1 b.2).mp he)⟩ *
      ((Shapes ts b.1).squares + 1) + b.2.val

noncomputable def C0rankScale {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) : ℕ :=
  (∑ b : SquareOccurrence (Shapes ts), C0canonicalLocalRank ts E b) + 1

noncomputable def C0chronologicalRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts)) : ℕ :=
  b.1.val * C0rankScale ts E + C0canonicalLocalRank ts E b

theorem C0canonicalLocalRank_lt_scale {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts)) :
    C0canonicalLocalRank ts E b < C0rankScale ts E := by
  have hh : C0canonicalLocalRank ts E b ≤
      ∑ a : SquareOccurrence (Shapes ts), C0canonicalLocalRank ts E a :=
    Finset.single_le_sum (fun a _ => Nat.zero_le _) (Finset.mem_univ b)
  unfold C0rankScale
  omega

theorem C0chronologicalRank_lt_of_block_lt {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (a b : SquareOccurrence (Shapes ts)) (hab : a.1 < b.1) :
    C0chronologicalRank ts E a < C0chronologicalRank ts E b := by
  have ha := C0canonicalLocalRank_lt_scale ts E a
  have hm : (a.1.val + 1) * C0rankScale ts E ≤ b.1.val * C0rankScale ts E :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
  simp only [Nat.add_mul,Nat.one_mul] at hm
  unfold C0chronologicalRank
  omega

/-- The selected actual row certifies every earlier regular-LAST row is
already known. Earlier FIRST rows in S blocks are not required. -/
theorem next_regular_last_row_prior_decoded {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      RegularSquare ts p a → squareLast p a = a.1 → a ∈ S := by
  intro a hab ha hal
  exact lower_rank_mem_decoded_of_next ts (regularLastRows ts p)
    (C0chronologicalRank ts E) S b a hn ((mem_regularLastRows ts p a).mpr ⟨ha,hal⟩)
    (C0chronologicalRank_lt_of_block_lt ts E a b hab)

theorem last_online_clean_source_receiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b)
    (e : FourierSlotOccurrence (Shapes ts)) (he : W.mate (rowFiberSlot ts b s) = e)
    (hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1) :
    e.1.1 ∈ cleanGoodFirstPositions ts p ∧ firstReuseReceiver ts d p h e.1.1 = b.1 := by
  have hbS := (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1).2
  have hprior := next_regular_last_row_prior_decoded ts p E S b hn
  have hlast := (chronological_last_clean_mode_iff_cleanLast ts d p h W S hS b s hbS
    hprior e.1.1 e.1.2.1 ⟨e.1.2.2,e.2⟩ he).mp hm
  have htarget := congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
  have hclean := (cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
    (rowFiberSlot ts b s) e.1.1 htarget).mp hlast
  have hback : W.mate e = rowFiberSlot ts b s := by
    have hh := congrArg W.mate he
    rw [W.mate_involutive] at hh
    exact hh.symm
  have hreceiver := (cleanGoodPair_mate_opposite_block ts d p h W e.1.1 hclean).1 e rfl
  rw [hback] at hreceiver
  exact ⟨hclean,hreceiver.symm⟩

/-- One actual canonical LAST step preserves atomic clean-pair saturation,
extends the known state and removes its selected source from the unknowns. -/
theorem last_online_atomic_step_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    S ⊆ chronologicalOnlineAtomicStep ts d p h W S b s ∧
      b ∈ chronologicalOnlineAtomicStep ts d p h W S b s ∧
      CleanBlockAtomicState ts d p h W (chronologicalOnlineAtomicStep ts d p h W S b s) := by
  classical
  obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1
  obtain ⟨hbreg,hblast⟩ := (mem_regularLastRows ts p b).mp hbA
  have hbNF := last_row_source_not_first ts d h b hblast
  let e := W.mate (rowFiberSlot ts b s)
  by_cases hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1
  · have hc := last_online_clean_source_receiver ts d p h W E S hS b s hn e rfl hm
    have ht : chronologicalOnlineAtomicStep ts d p h W S b s = advanceCleanBlock ts d p h S e.1.1 := by
      change (if ChronologicalCleanBlockMode ts p S e.1.1 b.1 then _ else _) = _
      exact ite_eq_left hm
    rw [ht]
    exact ⟨Finset.subset_union_left,
      Finset.mem_union_right _ ((mem_cleanPairRowSupport ts _ _ b).mpr (Or.inr hc.2.symm)),
      advanceCleanBlock_atomic ts d p h W S hS e.1.1 hc.1⟩
  · have hu := (ordinary_last_touch_both_blocks_unpaired ts d p h W S hS b s hbS hbNF
      (next_regular_last_row_prior_decoded ts p E S b hn) e.1.1 e.1.2.1
      ⟨e.1.2.2,e.2⟩ rfl hm).1
    have ht : chronologicalOnlineAtomicStep ts d p h W S b s = advancePair ts W S b := by
      change (if ChronologicalCleanBlockMode ts p S e.1.1 b.1 then _ else _) = _
      exact ite_eq_right hm
    rw [ht]
    refine ⟨?_,Finset.mem_insert_self _ _,advanceUnpairedRow_atomic ts d p h W S hS b hbreg hu⟩
    intro a ha
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_atomic_run` -/

section

/-! # The initialized canonical LAST-only whole-block/row-pair run

Clean events store one actual two-tree whole-block payload. Ordinary events
store the actual E-only binary/optional-ternary rooted row symbol. Source
and receiver time indices are not stored in either stream. The actual
least-source recursion constructs atomic saturation and terminates after
at most the number of regular-LAST rows, covering every regular row by
mate closure. No varying-word parser or weighted counting bound is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def actualLastAtomicEventCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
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
  else .inr (actualC0LastRootedCode ts d h W hC0 b (C0canonicalEnter ts E b))

theorem lastAtomicStep_atomic {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    CleanBlockAtomicState ts d p h W
      (chronologicalOnlineAtomicStep ts d p h W S b (C0canonicalEnter ts E b)) :=
  (last_online_atomic_step_spec ts d p h W E S hS b (C0canonicalEnter ts E b) hn).2.2

noncomputable def lastAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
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
      let c := actualLastAtomicEventCode ts d p h W hC0 E S hS b hn e rfl
      prependCompactAtomicEvent ts d p h W b e c (lastAtomicRun ts d p h W hC0 E n T hT)

theorem lastAtomicRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = none) :
    lastAtomicRun ts d p h W hC0 E (n+1) S hS = ⟨S,hS,[],[],[]⟩ := by
  simp only [lastAtomicRun]
  split
  · rfl
  · rename_i b hb
    rw [hn] at hb
    contradiction

theorem lastAtomicRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    lastAtomicRun ts d p h W hC0 E (n+1) S hS =
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      prependCompactAtomicEvent ts d p h W b e
        (actualLastAtomicEventCode ts d p h W hC0 E S hS b hn e rfl)
        (lastAtomicRun ts d p h W hC0 E n
          (chronologicalOnlineAtomicStep ts d p h W S b s)
          (lastAtomicStep_atomic ts d p h W E S hS b hn)) := by
  simp only [lastAtomicRun]
  split
  · rename_i he
    rw [hn] at he
    contradiction
  · rename_i c hc
    have hcb : c = b := Option.some.inj (hc.symm.trans hn)
    subst c
    rfl

theorem lastAtomicRun_monotone {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    S ⊆ (lastAtomicRun ts d p h W hC0 E n S hS).known := by
  induction n generalizing S with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [lastAtomicRun_succ_none ts d p h W hC0 E n S hS hn]
    | some b =>
      rw [lastAtomicRun_succ_some ts d p h W hC0 E n S hS b hn]
      simp only [prependCompactAtomicEvent_known]
      exact (last_online_atomic_step_spec ts d p h W E S hS b (C0canonicalEnter ts E b) hn).1.trans
        (ih _ _)

theorem lastAtomicRun_exhausts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (hfuel : (regularLastRows ts p \ S).card ≤ n) :
    regularLastRows ts p ⊆ (lastAtomicRun ts d p h W hC0 E n S hS).known := by
  classical
  induction n generalizing S with
  | zero =>
    have he : regularLastRows ts p \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Finset.sdiff_eq_empty_iff_subset.mp he
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [lastAtomicRun_succ_none ts d p h W hC0 E n S hS hn]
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
      rw [lastAtomicRun_succ_some ts d p h W hC0 E n S hS b hn]
      simp only [prependCompactAtomicEvent_known]
      exact ih T hT hf

noncomputable def actualLastAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) : CompactAtomicRunResult ts d p h W :=
  lastAtomicRun ts d p h W hC0 E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)

theorem actualLastAtomicRun_covers_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    ∀ b : SquareOccurrence (Shapes ts), RegularSquare ts p b →
      b ∈ (actualLastAtomicRun ts d p h W hC0 E).known := by
  have hcover := lastAtomicRun_exhausts ts d p h W hC0 E (regularLastRows ts p).card ∅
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
    have hback := (actualLastAtomicRun ts d p h W hC0 E).atomic.1 (squareMate ts W b) hm
    simpa only [squareMate_involutive_of_regular ts W b hb] using hback

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_clean_boundary` -/

section

/-! # Actual first clean-receiver entries are incoming-boundary entries

A clean receiver is entirely regular, so its source-only exceptional-row
forest has no removed rows. Before its first atomic visit the whole pair is
untouched. A retained forest seed has rank zero and is an eligible unknown
LAST row; least-rank selection therefore selects a seed. Its only possible
anchor is the incoming left boundary. No boundary mode bit is supplied.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem clean_receiver_rows_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (j : Fin k) (hj : j ∈ cleanLastPositions ts d p h) :
    ∀ a : Fin (Shapes ts j).squares, RegularSquare ts p ⟨j,a⟩ := by
  obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hj
  intro a
  let b : SquareOccurrence (Shapes ts) := ⟨j,a⟩
  have hseed : (squareSeed ts b).1.1 = j := congrArg Sigma.fst (slotSquare_squareSeed ts b)
  have hblock : (squareMate ts W b).1 = i :=
    (cleanGoodPair_mate_opposite_block ts d p h W i hi).2 (squareSeed ts b)
      (hseed.trans hij.symm)
  have htarget : RegularSquare ts p (squareMate ts W b) := by
    rcases hmate : squareMate ts W b with ⟨l,r⟩
    rw [hmate] at hblock
    change l = i at hblock
    subst l
    exact cleanGoodFirstPositions_square_not_exceptional ts p i hi r
  exact (squareMate_regular_iff ts W b).mp htarget

private theorem last_clean_local_rank_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k)
    (a : CriticalRowForest.Row (ts i) (directionExceptionalRows ts E i)) :
    C0canonicalLocalRank ts E ⟨i,a.val⟩ =
      CriticalRowForest.rank (ts i) (directionExceptionalRows ts E i) a *
        ((Shapes ts i).squares + 1) + a.val.val := by
  have ha : (⟨i,a.val⟩ : SquareOccurrence (Shapes ts)) ∉ E :=
    fun he => a.property ((mem_directionExceptionalRows ts E i a.val).mpr he)
  simp only [C0canonicalLocalRank,dite_eq_right ha]

/-- At an actual clean receiver, canonical LAST selection derives the
boundary entering slot from original source geometry and atomic freshness.
This is the orientation/cost-free mode prerequisite for whole-packet reads. -/
theorem next_clean_receiver_canonical_enter_left {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b)
    (hj : b.1 ∈ cleanLastPositions ts d p h) :
    (C0canonicalEnter ts E b).1 = (Shapes ts b.1).left := by
  classical
  rcases b with ⟨j,a⟩
  obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S ⟨j,a⟩ hn).1
  obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hj
  obtain ⟨hFi,hgi⟩ := (mem_goodFirstPositions ts p i).mp (cleanGoodFirstPositions_subset ts p hi)
  have hRj : LastBlockStep p j := by
    have hh := (nonexceptional_firstReuseReceiver_spec ts d p h i hFi hgi).1
    simpa only [hij] using hh
  have hpair : (⟨j,a⟩ : SquareOccurrence (Shapes ts)) ∈
      cleanPairRowSupport ts i (firstReuseReceiver ts d p h i) :=
    (mem_cleanPairRowSupport ts _ _ _).mpr (Or.inr hij.symm)
  have hdis : Disjoint S (cleanPairRowSupport ts i (firstReuseReceiver ts d p h i)) :=
    (advanceCleanBlock_new_pair ts d p h W S hS i hi ⟨j,a⟩ hpair hbS).1
  let Ei := directionExceptionalRows ts E j
  have hEiEmpty : ∀ e : Fin (Shapes ts j).squares, e ∉ Ei := by
    intro e he
    exact ((hE ⟨j,e⟩).mpr (clean_receiver_rows_regular ts d p h W j hj e))
      ((mem_directionExceptionalRows ts E j e).mp he)
  let ar : CriticalRowForest.Row (ts j) Ei := ⟨a,hEiEmpty a⟩
  obtain ⟨r,hrseed,_⟩ := CriticalRowForest.exists_seed_reach (ts j) Ei ar
  have hrA : (⟨j,r.val⟩ : SquareOccurrence (Shapes ts)) ∈ regularLastRows ts p :=
    (mem_regularLastRows ts p _).mpr
      ⟨clean_receiver_rows_regular ts d p h W j hj r.val,hRj.1 r.val⟩
  have hrS : (⟨j,r.val⟩ : SquareOccurrence (Shapes ts)) ∉ S := by
    intro hrS
    exact (Finset.disjoint_left.mp hdis) hrS
      ((mem_cleanPairRowSupport ts _ _ _).mpr (Or.inr hij.symm))
  have hmin := (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
    S ⟨j,a⟩ hn).2 ⟨j,r.val⟩ (Finset.mem_sdiff.mpr ⟨hrA,hrS⟩)
  have hrankr : C0canonicalLocalRank ts E ⟨j,r.val⟩ = r.val.val := by
    rw [last_clean_local_rank_eq]
    change CriticalRowForest.rank (ts j) Ei r * ((Shapes ts j).squares + 1) + r.val.val = r.val.val
    rw [CriticalRowForest.rank_seed (ts j) Ei r hrseed]
    simp only [Nat.zero_mul,Nat.zero_add]
  have harank : CriticalRowForest.rank (ts j) Ei ar = 0 := by
    change j.val * C0rankScale ts E + C0canonicalLocalRank ts E ⟨j,a⟩ ≤
      j.val * C0rankScale ts E + C0canonicalLocalRank ts E ⟨j,r.val⟩ at hmin
    have hloc := last_clean_local_rank_eq ts E j ar
    change C0canonicalLocalRank ts E ⟨j,a⟩ =
      CriticalRowForest.rank (ts j) Ei ar * ((Shapes ts j).squares + 1) + a.val at hloc
    have hrbound : r.val.val < (Shapes ts j).squares := r.val.isLt
    have hrlt : r.val.val < (Shapes ts j).squares + 1 := by omega
    have hmul : CriticalRowForest.rank (ts j) Ei ar * ((Shapes ts j).squares + 1) <
        (Shapes ts j).squares + 1 := by omega
    by_contra hnzero
    have hpos : 1 ≤ CriticalRowForest.rank (ts j) Ei ar := by omega
    have hge := Nat.mul_le_mul_right ((Shapes ts j).squares + 1) hpos
    simp only [Nat.one_mul] at hge
    omega
  have hseed : CriticalRowForest.Seed (ts j) Ei ar := by
    by_contra hnseed
    obtain ⟨c,hc,_,_⟩ := CriticalRowForest.nonseed_predecessor (ts j) Ei ar hnseed
    rw [harank] at hc
    omega
  have horigin := CriticalRowForest.seed_enter_origin (ts j) Ei ar hseed
  have hleft : (CriticalRowForest.enter (ts j) Ei ar).1 = (Shapes ts j).left := by
    rcases horigin with hl | ⟨e,he,_⟩
    · exact hl
    · exact False.elim (hEiEmpty e he)
  rw [C0canonicalEnter_of_retained ts E j ar]
  exact hleft

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
