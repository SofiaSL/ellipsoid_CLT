import graph.regular.first_reuse_mate_minimum
import graph.first.source_mate_direction
import graph.core.adaptive_pair_stream
import graph.first.reuse
import graph.clean.block

/-!
# Clean mode complete

This module collects the following parts, each in its own section:

- `first_touch`: Actual first-touch consequences of a chronological row state
- `boundary_mode`: Boundary entry recognizes clean mode without a size test
- `clean_mode_complete`: The actual chronological clean-block mode test is complete
-/

/-! ## `first_touch` -/

section

/-!
# Actual first-touch consequences of a chronological row state

A mate-closed finite state contains all earlier regular non-F rows. If an
all-regular F source is untouched and one of its row mates reaches the
current block, that block is its actual canonical first receiver. The
actual R/equal-cost test then decides clean membership.

These are local consequences of explicit finite-state invariants. No
global chronological schedule, frontier availability, seed bound, or
decoder satisfying those invariants is asserted here.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- A smaller actual source-row mate would belong to an earlier non-F row
already in the state. Mate closure would then touch the source, contrary
to its actual untouched status. -/
theorem firstReuseReceiver_eq_of_chronological_first_touch {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i, b⟩)
    (S : Finset (SquareOccurrence (Shapes ts))) (hclosed : PairClosed ts W S)
    (hprior : ∀ b : SquareOccurrence (Shapes ts), b.1 < j →
      ¬FirstBlockStep p b.1 → RegularSquare ts p b → b ∈ S)
    (huntouched : ∀ b : Fin (Shapes ts i).squares,
      (⟨i, b⟩ : SquareOccurrence (Shapes ts)) ∉ S)
    (htouch : ∃ b : Fin (Shapes ts i).squares, (squareMate ts W ⟨i, b⟩).1 = j) :
    firstReuseReceiver ts d p h i = j := by
  obtain ⟨b0, hb0⟩ := htouch
  have hqle := firstReuseReceiver_le_squareMate_block ts d p h W i hF b0
  rw [hb0] at hqle
  apply le_antisymm hqle
  by_contra hn
  obtain ⟨b, hb⟩ := exists_squareMate_block_eq_firstReuseReceiver ts d p h W i hF hregular
  have htime : (squareMate ts W ⟨i, b⟩).1 < j := by
    rw [hb]
    exact lt_of_not_ge hn
  have hnotF := first_source_squareMate_not_first ts W ⟨i, b⟩ hF
  have hreg := (squareMate_regular_iff ts W ⟨i, b⟩).mpr (hregular b)
  have hmem := hprior (squareMate ts W ⟨i, b⟩) htime hnotF hreg
  have hback := hclosed (squareMate ts W ⟨i, b⟩) hmem
  rw [squareMate_involutive_of_regular ts W ⟨i, b⟩ (hregular b)] at hback
  exact huntouched b hback

/-- The current block may be read directly from one actual entering mate.
The chronological state, rather than that one image alone, certifies that
this is the minimum across the whole regular F source. -/
theorem firstReuseReceiver_eq_of_chronological_entering_mate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i, b⟩)
    (S : Finset (SquareOccurrence (Shapes ts))) (hclosed : PairClosed ts W S)
    (hprior : ∀ b : SquareOccurrence (Shapes ts), b.1 < j →
      ¬FirstBlockStep p b.1 → RegularSquare ts p b → b ∈ S)
    (huntouched : ∀ b : Fin (Shapes ts i).squares,
      (⟨i, b⟩ : SquareOccurrence (Shapes ts)) ∉ S)
    (b : Fin (Shapes ts i).squares) (s : RowFiber ts ⟨i, b⟩)
    (henter : (W.mate (rowFiberSlot ts ⟨i, b⟩ s)).1.1 = j) :
    firstReuseReceiver ts d p h i = j := by
  have hreg : RegularSquare ts p (slotSquare ts (rowFiberSlot ts ⟨i, b⟩ s)) := by
    rw [slotSquare_rowFiberSlot]
    exact hregular b
  have he := mate_slotSquare ts W (rowFiberSlot ts ⟨i, b⟩ s) hreg
  rw [slotSquare_rowFiberSlot] at he
  have heblock := congrArg (fun a : SquareOccurrence (Shapes ts) => a.1) he
  change (W.mate (rowFiberSlot ts ⟨i, b⟩ s)).1.1 = (squareMate ts W ⟨i, b⟩).1 at heblock
  exact firstReuseReceiver_eq_of_chronological_first_touch ts d p h W i j hF hregular
    S hclosed hprior huntouched ⟨b, heblock.symm.trans henter⟩

/-- Clean versus unmatched mode is an actual local consequence once a
chronological untouched-source first touch has occurred. No mode bit or
independent receiver time is supplied to this classification. -/
theorem cleanGoodFirstPositions_iff_chronological_first_touch {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i, b⟩)
    (S : Finset (SquareOccurrence (Shapes ts))) (hclosed : PairClosed ts W S)
    (hprior : ∀ b : SquareOccurrence (Shapes ts), b.1 < j →
      ¬FirstBlockStep p b.1 → RegularSquare ts p b → b ∈ S)
    (huntouched : ∀ b : Fin (Shapes ts i).squares,
      (⟨i, b⟩ : SquareOccurrence (Shapes ts)) ∉ S)
    (b : Fin (Shapes ts i).squares) (s : RowFiber ts ⟨i, b⟩)
    (henter : (W.mate (rowFiberSlot ts ⟨i, b⟩ s)).1.1 = j) :
    i ∈ cleanGoodFirstPositions ts p ↔ LastBlockStep p j ∧ (ts i).cost = (ts j).cost := by
  have hfirst := firstReuseReceiver_eq_of_chronological_entering_mate ts d p h W i j hF
    hregular S hclosed hprior huntouched b s henter
  simpa only [hfirst] using
    cleanGoodFirstPositions_iff_firstReceiver_R_equal_cost_of_regular ts d p h i hF hregular

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `boundary_mode` -/

section

/-!
# Boundary entry recognizes clean mode without a size test

At an untouched all-regular F source, the chronological state identifies
the actual first receiver. If the entering mate is at an outer receiver
circle, the row-closed embedding fills that receiver. Thus its R tag alone
decides clean membership; cost equality is derived from the actual mate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem cleanGoodFirstPositions_iff_R_of_boundary_first_touch {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,b⟩)
    (S : Finset (SquareOccurrence (Shapes ts))) (hclosed : PairClosed ts W S)
    (hprior : ∀ b : SquareOccurrence (Shapes ts), b.1 < j →
      ¬FirstBlockStep p b.1 → RegularSquare ts p b → b ∈ S)
    (huntouched : ∀ b : Fin (Shapes ts i).squares,
      (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∉ S)
    (b : Fin (Shapes ts i).squares) (s : RowFiber ts ⟨i,b⟩)
    (r : Fin (Shapes ts j).squares) (t : RowFiber ts ⟨j,r⟩)
    (ht : t.1.val < 2)
    (hm : W.mate (rowFiberSlot ts ⟨i,b⟩ s) = rowFiberSlot ts ⟨j,r⟩ t) :
    i ∈ cleanGoodFirstPositions ts p ↔ LastBlockStep p j := by
  have henter : (W.mate (rowFiberSlot ts ⟨i,b⟩ s)).1.1 = j :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hm
  have hfirst := firstReuseReceiver_eq_of_chronological_entering_mate
    ts d p h W i j hF hregular S hclosed hprior huntouched b s henter
  have hclean := cleanGoodFirstPositions_iff_chronological_first_touch
    ts d p h W i j hF hregular S hclosed hprior huntouched b s henter
  refine ⟨fun hi => (hclean.mp hi).1, ?_⟩
  intro hR
  obtain ⟨hij,hmin,hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  rw [hfirst] at hij hmin hshare
  have hcircle := W.mate_circle_class (rowFiberSlot ts ⟨i,b⟩ s)
  rw [hm] at hcircle
  change Quotient.mk p.circle ⟨j,t.1⟩ = Quotient.mk p.circle ⟨i,s.1⟩ at hcircle
  have hcost := first_reuse_R_cost_eq_of_boundary_touch
    ts d p h i j hij hF hR hmin hshare s.1 t.1 ht hcircle.symm
  exact hclean.mpr ⟨hR,hcost⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `clean_mode_complete` -/

section

/-!
# The actual chronological clean-block mode test is complete

A current slot's mate enters a clean F source exactly when the current
block is that source's clean receiver. In an atomic chronological state,
the explicit F/regular/untouched/R/equal-cost test is therefore equivalent
to actual clean-receiver membership. Every failed test at a non-F current
row certifies the original clean-unpaired position, including failures of
regularity or untouchedness. No mode bit is supplied independently.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- A single observed actual entering mate identifies whether its current
block is a clean receiver, using the actual clean-pair endpoint partition. -/
theorem cleanLastPositions_iff_entering_target_cleanFirst {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (i : Fin k) (hi : (W.mate a).1.1 = i) :
    a.1.1 ∈ cleanLastPositions ts d p h ↔ i ∈ cleanGoodFirstPositions ts p := by
  constructor
  · intro ha
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp ha
    have ht := (cleanGoodPair_mate_opposite_block ts d p h W r hr).2 a he.symm
    have hir : i = r := hi.symm.trans ht
    simpa only [hir] using hr
  · intro hir
    have ht := (cleanGoodPair_mate_opposite_block ts d p h W i hir).1 (W.mate a) hi
    rw [W.mate_involutive a] at ht
    exact Finset.mem_image.mpr ⟨i,hir,ht.symm⟩

/-- At a non-F current slot, actual clean-unpaired membership is precisely
failure of clean membership at its observed mate block. -/
theorem cleanUnpairedPositions_iff_entering_target_not_clean {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (hn : ¬FirstBlockStep p a.1.1) (i : Fin k) (hi : (W.mate a).1.1 = i) :
    a.1.1 ∈ cleanUnpairedPositions ts d p h ↔ i ∉ cleanGoodFirstPositions ts p := by
  classical
  have hfirst : a.1.1 ∉ cleanGoodFirstPositions ts p := by
    intro hm
    exact hn ((mem_goodFirstPositions ts p a.1.1).mp
      (cleanGoodFirstPositions_subset ts p hm)).1
  have hlast := cleanLastPositions_iff_entering_target_cleanFirst ts d p h W a i hi
  simp only [cleanUnpairedPositions, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, not_or, hfirst, not_false_eq_true, true_and, hlast]

/-- The finite online test uses the stored word, exceptional rows, current
state, and the source graph sizes. Its receiver time is the current block. -/
def ChronologicalCleanBlockMode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (SquareOccurrence (Shapes ts))) (i j : Fin k) : Prop :=
  FirstBlockStep p i ∧
    (∀ r : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,r⟩) ∧
    (∀ r : Fin (Shapes ts i).squares, (⟨i,r⟩ : SquareOccurrence (Shapes ts)) ∉ S) ∧
    LastBlockStep p j ∧ (ts i).cost = (ts j).cost

/-- The complete actual mode test. Atomic saturation gives the converse:
an actual clean receiver's observed source is entirely regular and untouched
when the current receiver row is new. Chronology certifies a successful
test uses the canonical first receiver. -/
theorem chronological_clean_mode_iff_cleanLast {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) (hb : b ∉ S)
    (hprior : ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      ¬FirstBlockStep p a.1 → RegularSquare ts p a → a ∈ S)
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
    exact (cleanGoodFirstPositions_iff_chronological_first_touch ts d p h W i b.1 hF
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
    refine ⟨hF,?_,?_,?_,?_⟩
    · exact cleanGoodFirstPositions_square_not_exceptional ts p i hclean
    · intro a ha
      exact (Finset.disjoint_left.mp hd) ha
        ((mem_cleanPairRowSupport ts _ _ ⟨i,a⟩).mpr (Or.inl rfl))
    · simpa only [hj] using hR
    · simpa only [hj] using hcost

/-- A failed test in the actual non-F source schedule certifies precisely
an actual clean-unpaired coefficient position, not an assumed branch mode. -/
theorem chronological_nonfirst_unpaired_iff_mode_failure {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) (hb : b ∉ S)
    (hn : ¬FirstBlockStep p b.1)
    (hprior : ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      ¬FirstBlockStep p a.1 → RegularSquare ts p a → a ∈ S)
    (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩)
    (hm : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t) :
    b.1 ∈ cleanUnpairedPositions ts d p h ↔ ¬ChronologicalCleanBlockMode ts p S i b.1 := by
  classical
  have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = i :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hm
  have hu := cleanUnpairedPositions_iff_entering_target_not_clean ts d p h W
    (rowFiberSlot ts b s) hn i htarget
  have he := chronological_clean_mode_iff_cleanLast ts d p h W S hS b s hb hprior i r t hm
  have hl := cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
    (rowFiberSlot ts b s) i htarget
  exact hu.trans (not_congr (he.trans hl)).symm

/-- Exceptional-row failure already certifies the unmatched branch, even
without a chronological state or a guessed canonical receiver. -/
theorem nonfirst_entering_exceptional_target_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (hn : ¬FirstBlockStep p a.1.1) (i : Fin k) (hi : (W.mate a).1.1 = i)
    (he : ∃ r : Fin (Shapes ts i).squares, ¬RegularSquare ts p ⟨i,r⟩) :
    a.1.1 ∈ cleanUnpairedPositions ts d p h := by
  apply (cleanUnpairedPositions_iff_entering_target_not_clean ts d p h W a hn i hi).mpr
  intro hclean
  obtain ⟨r,hr⟩ := he
  exact hr (cleanGoodFirstPositions_square_not_exceptional ts p i hclean r)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
