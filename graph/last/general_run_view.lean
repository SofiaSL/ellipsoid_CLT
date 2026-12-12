import graph.last.general
import graph.critical.last_tree_invariants
import graph.reference.last_tree_run
import graph.critical.last_source_candidates
import graph.reference.last
import graph.varying.prefix

/-!
# General run view

This module collects the following parts, each in its own section:

- `general_tree_invariants`: Actual initialized dictionary invariants for the general reference run
- `general_run_view`: Actual separated normalized streams for the general LAST traversal
-/

/-! ## `general_tree_invariants` -/

section

/-! # Actual initialized dictionary invariants for the general reference run

The actual ordinary symbol has no role in row regularity, tree coverage or
clean saturation. Saved-reference initialization is already unmatched, so
the complete general run supplies these invariants internally.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem generalLastTreeRun_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hreg : ∀ a ∈ S, RegularSquare ts p a) (hknown : ∀ a ∈ S, a.1 ∈ K)
    (hsat : KnownCleanSaturated ts d p h K S) :
    let R := generalLastTreeRun ts d p h W rowCode E n S hS K
    (∀ a ∈ R.compact.known, RegularSquare ts p a) ∧
      (∀ a ∈ R.compact.known, a.1 ∈ R.knownBlocks) ∧
      KnownCleanSaturated ts d p h R.knownBlocks R.compact.known := by
  induction n generalizing S K with
  | zero => exact ⟨hreg,hknown,hsat⟩
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [generalLastTreeRun_succ_none ts d p h W rowCode E n S hS K hn]
      exact ⟨hreg,hknown,hsat⟩
    | some b =>
      have ht := lastAtomicStep_tree_invariants ts d p h W E S hS K hreg hknown hsat b hn
      rw [generalLastTreeRun_succ_some ts d p h W rowCode E n S hS K b hn]
      simp only [prependPrefixTreeEvent_compact,prependCompactAtomicEvent_known,
        prependPrefixTreeEvent_knownBlocks]
      exact ih _ _ _ ht.1 ht.2.1 ht.2.2

theorem actualGeneralLastTreeRun_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hsat : KnownCleanSaturated ts d p h K ∅) :
    let R := actualGeneralLastTreeRun ts d p h W rowCode E K
    (∀ a ∈ R.compact.known, RegularSquare ts p a) ∧
      (∀ a ∈ R.compact.known, a.1 ∈ R.knownBlocks) ∧
      KnownCleanSaturated ts d p h R.knownBlocks R.compact.known := by
  exact generalLastTreeRun_tree_invariants ts d p h W rowCode E _ ∅
    (cleanBlockAtomicState_empty ts d p h W) K
    (by intro a ha; exact False.elim (Finset.notMem_empty a ha))
    (by intro a ha; exact False.elim (Finset.notMem_empty a ha))
    hsat

theorem actualReferenceLastTreeRun_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    let R := actualReferenceLastTreeRun ts d p h W
    (∀ a ∈ R.compact.known, RegularSquare ts p a) ∧
      (∀ a ∈ R.compact.known, a.1 ∈ R.knownBlocks) ∧
      KnownCleanSaturated ts d p h R.knownBlocks R.compact.known := by
  exact actualGeneralLastTreeRun_tree_invariants ts d p h W _ _ _
    (initialReferenceTreeBlocks_knownCleanSaturated ts d h W)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `general_run_view` -/

section

/-! # Actual separated normalized streams for the general LAST traversal

The raw view projects the real generalLastTreeRun. Its exact recurrence
stores normalized clean packets, first-touch trees and separate binary and
ternary streams, with no event tags or address stream.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def generalLastVisibleEvent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts)))
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (a : SquareOccurrence (Shapes ts)) (hn : nextLastRow ts p E X.decodedRows = some a) :
    PrefixVisibleEvent :=
  let S := prefixDecodedRows ts X.decodedRows
  let s := C0canonicalEnter ts E a
  let e := W.mate (rowFiberSlot ts a s)
  if hm : ChronologicalCleanBlockMode ts p S e.1.1 a.1 then
    .inl (normalizeTreeCleanPacket (actualCleanTreePacket ts d p h W e.1.1 a.1
      (last_online_clean_source_receiver ts d p h W E S hX.atomic a s hn e rfl hm).1
      (last_online_clean_source_receiver ts d p h W E S hX.atomic a s hn e rfl hm).2))
  else .inr (treeRevealBytes ts X.knownBlocks e.1.1 a.1,
    rowCode a s)

noncomputable def rawGeneralLastTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X) : RawPrefixRunResult k :=
  rawPrefixRunResult ts d p h W (generalLastTreeRun ts d p h W rowCode E n
    (prefixDecodedRows ts X.decodedRows) hX.atomic X.knownBlocks)

@[simp] theorem rawGeneralLastTreeRun_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts)))
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X) :
    rawGeneralLastTreeRun ts d p h W rowCode E 0 X hX = ⟨X,[],[],[],[]⟩ := by
  have hx := hX.image_decodedRows
  cases X
  simp only [rawGeneralLastTreeRun,generalLastTreeRun,rawPrefixRunResult,List.map_nil,hx]

theorem rawGeneralLastTreeRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (hn : nextLastRow ts p E X.decodedRows = none) :
    rawGeneralLastTreeRun ts d p h W rowCode E (n+1) X hX = ⟨X,[],[],[],[]⟩ := by
  unfold rawGeneralLastTreeRun
  rw [generalLastTreeRun_succ_none ts d p h W rowCode E n _ hX.atomic X.knownBlocks hn]
  have hx := hX.image_decodedRows
  cases X
  simp only [rawPrefixRunResult,List.map_nil,hx]

theorem rawGeneralLastTreeRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (a : SquareOccurrence (Shapes ts)) (hn : nextLastRow ts p E X.decodedRows = some a)
    (hnext : PrefixRevealValid ts d p h W (lastRevealAtomicNext ts d p h W E X a)) :
    rawGeneralLastTreeRun ts d p h W rowCode E (n+1) X hX =
      prependVisiblePrefixEvent (generalLastVisibleEvent ts d p h W rowCode E X hX a hn)
        (rawGeneralLastTreeRun ts d p h W rowCode E n (lastRevealAtomicNext ts d p h W E X a) hnext) := by
  let S := prefixDecodedRows ts X.decodedRows
  let s := C0canonicalEnter ts E a
  let e := W.mate (rowFiberSlot ts a s)
  let T := chronologicalOnlineAtomicStep ts d p h W S a s
  let hT := lastAtomicStep_atomic ts d p h W E S hX.atomic a hn
  have htail : rawGeneralLastTreeRun ts d p h W rowCode E n (lastRevealAtomicNext ts d p h W E X a) hnext =
      rawPrefixRunResult ts d p h W
        (generalLastTreeRun ts d p h W rowCode E n T hT (prefixRevealedNext X.knownBlocks e.1.1 a.1)) := by
    unfold rawGeneralLastTreeRun lastRevealAtomicNext
    dsimp only
    simp only [prefixDecodedRows_image_rawRow]
    rfl
  change rawPrefixRunResult ts d p h W
    (generalLastTreeRun ts d p h W rowCode E (n+1) S hX.atomic X.knownBlocks) = _
  rw [generalLastTreeRun_succ_some ts d p h W rowCode E n S hX.atomic X.knownBlocks a hn,htail]
  by_cases hc : ChronologicalCleanBlockMode ts p S e.1.1 a.1
  · dsimp only [S,s,e,T] at *
    simp only [generalLastAtomicEventCode,generalLastVisibleEvent,dite_eq_left hc,
      prependPrefixTreeEvent,prependCompactAtomicEvent,rawPrefixRunResult,
      prependVisiblePrefixEvent,List.map_cons,actualCleanTreePacket]
  · dsimp only [S,s,e,T] at *
    simp only [generalLastAtomicEventCode,generalLastVisibleEvent,dite_eq_right hc,
      prependPrefixTreeEvent,prependCompactAtomicEvent,rawPrefixRunResult,
      prependVisiblePrefixEvent]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
