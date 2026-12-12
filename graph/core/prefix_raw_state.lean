import graph.core.prefix_atomic_event
import graph.chronological.compact_atomic_run

/-!
# Prefix raw state

This module collects the following parts, each in its own section:

- `prefix_atomic_run`: Actual compact atomic run with prefix-local source geometry
- `prefix_raw_state`: Literal-state bridge for the actual prefix atomic run
-/

/-! ## `prefix_atomic_run` -/

section

/-!
# Actual compact atomic run with prefix-local source geometry

Row order and entering slots use prefixRank and prefixCanonicalEnter.
No globally selected component rank is used. Atomic closure and finite
source-cardinality fuel are derived at each actual step. The returned
streams store tree-valued clean packets, primary bits and sparse ternary
symbols, with no source/receiver time labels in clean packets.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem prefixAtomicStep_atomic {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b) :
    CleanBlockAtomicState ts d p h W
      (chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b)) :=
  (chronological_online_atomic_step_spec ts d p h W D hD (prefixRank ts D)
    (prefix_atomic_priority ts D p) S hS b (prefixCanonicalEnter ts D b) hn).2.2.1

noncomputable def prefixAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) :
    ℕ → (S : Finset (SquareOccurrence (Shapes ts))) →
      CleanBlockAtomicState ts d p h W S → CompactAtomicRunResult ts d p h W
  | 0,S,hS => ⟨S,hS,[],[],[]⟩
  | n+1,S,hS =>
    match hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none => ⟨S,hS,[],[],[]⟩
    | some b =>
      let s := prefixCanonicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := prefixAtomicStep_atomic ts d p h W D hD S hS b hn
      let c := actualPrefixAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl
      prependCompactAtomicEvent ts d p h W b e c
        (prefixAtomicRun ts d p h hNo W D hD n T hT)

theorem prefixAtomicRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = none) :
    prefixAtomicRun ts d p h hNo W D hD (n+1) S hS = ⟨S,hS,[],[],[]⟩ := by
  simp only [prefixAtomicRun]
  split
  · rfl
  · rename_i b hb
    rw [hn] at hb
    contradiction

theorem prefixAtomicRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b) :
    prefixAtomicRun ts d p h hNo W D hD (n+1) S hS =
      let s := prefixCanonicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      prependCompactAtomicEvent ts d p h W b e
        (actualPrefixAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl)
        (prefixAtomicRun ts d p h hNo W D hD n
          (chronologicalOnlineAtomicStep ts d p h W S b s)
          (prefixAtomicStep_atomic ts d p h W D hD S hS b hn)) := by
  simp only [prefixAtomicRun]
  split
  · rename_i he
    rw [hn] at he
    contradiction
  · rename_i c hc
    have hcb : c = b := Option.some.inj (hc.symm.trans hn)
    subst c
    rfl

theorem prefixAtomicRun_exhausts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (hfuel : (regularNonfirstRows ts D p \ S).card ≤ n) :
    regularNonfirstRows ts D p ⊆ (prefixAtomicRun ts d p h hNo W D hD n S hS).known := by
  classical
  let A := regularNonfirstRows ts D p
  change (A \ S).card ≤ n at hfuel
  induction n generalizing S with
  | zero =>
    have he : A \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Finset.sdiff_eq_empty_iff_subset.mp he
  | succ n ih =>
    cases hn : nextUndecodedRow ts A (prefixRank ts D) S with
    | none =>
      rw [prefixAtomicRun_succ_none ts d p h hNo W D hD n S hS hn]
      exact (nextUndecodedRow_none_iff ts A S (prefixRank ts D)).mp hn
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts A (prefixRank ts D) S b hn).1
      have hs := chronological_online_atomic_step_spec ts d p h W D hD
        (prefixRank ts D) (prefix_atomic_priority ts D p) S hS b
        (prefixCanonicalEnter ts D b) hn
      let T := chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b)
      have hST : S ⊆ T := hs.1
      have hbT : b ∈ T := hs.2.1
      have hstate : CleanBlockAtomicState ts d p h W T := hs.2.2.1
      have hrem : A \ T ⊆ (A \ S).erase b := by
        intro a ha
        obtain ⟨haA,haT⟩ := Finset.mem_sdiff.mp ha
        apply Finset.mem_erase.mpr
        refine ⟨?_,Finset.mem_sdiff.mpr ⟨haA,fun haS => haT (hST haS)⟩⟩
        intro hab
        subst a
        exact haT hbT
      have hc := Finset.card_le_card hrem
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbA,hbS⟩)] at hc
      have hnfuel : (A \ T).card ≤ n := by omega
      rw [prefixAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn]
      simp only [prependCompactAtomicEvent_known]
      exact ih T hstate hnfuel

noncomputable def actualPrefixAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) : CompactAtomicRunResult ts d p h W :=
  prefixAtomicRun ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅ (cleanBlockAtomicState_empty ts d p h W)

theorem actualPrefixAtomicRun_covers_regularRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    regularRowsOfCut ts (mateVertexCuts ts W) ⊆ (actualPrefixAtomicRun ts d p h hNo W).known := by
  have hsource := prefixAtomicRun_exhausts ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) (by simp)
  exact regularRows_subset_pairClosed_of_nonfirst_subset ts (mateVertexCuts ts W) W rfl _
    (actualPrefixAtomicRun ts d p h hNo W).atomic.1 hsource

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_raw_state` -/

section

/-! # Literal-state bridge for the actual prefix atomic run -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem rawRow_injective {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    Function.Injective (rawRow (ts := ts)) := by
  intro a b hab
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  have hij : i = j := congrArg Prod.fst hab
  subst j
  have hab' : a = b := Fin.ext (congrArg Prod.snd hab)
  subst b
  rfl

@[simp] theorem prefixDecodedRows_image_rawRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (SquareOccurrence (Shapes ts))) :
    prefixDecodedRows ts (S.image rawRow) = S := by
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).2
    exact rawRow_injective ts he ▸ ha
  · intro hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩

/-- The typed actual non-F source run and the raw parser select the very
same source row. No duplicated raw state or reconciliation code is stored. -/
theorem nextPrefixRow_image_rawRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) (S : Finset (SquareOccurrence (Shapes ts))) :
    nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) (S.image rawRow) =
      nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S := by
  unfold nextPrefixRow
  rw [prefixSourceRows_nonfirst,prefixDecodedRows_image_rawRow]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
