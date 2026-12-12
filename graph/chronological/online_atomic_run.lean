import graph.chronological.clean_mode_complete
import graph.core.chronological_global_forest

/-!
# Online atomic run

This module collects the following parts, each in its own section:

- `mode_synchronization`: Clean mode is synchronized by source tags and the stored cut
- `online_atomic_step`: An actual online atomic step from the least chronological non-F row
- `online_atomic_run`: The initialized finite actual chronological atomic traversal
-/

/-! ## `mode_synchronization` -/

section

/-!
# Clean mode is synchronized by source tags and the stored cut

Once entering mates agree, both decoders inspect the same target block.
The actual F/R tags, literal cut, and common known-row state determine the
whole clean-mode predicate. The proved chronological test therefore gives
identical clean/unpaired branches, rather than an independently coded mode.
This file does not construct the chronological forest or sum its weights.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Equality of literal physical cuts identifies regular rows across actual
patterns, including rows outside the currently selected source support. -/
theorem regularSquare_iff_of_mateVertexCuts_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = mateVertexCuts ts V)
    (b : SquareOccurrence (Shapes ts)) :
    RegularSquare ts p b ↔ RegularSquare ts q b := by
  rw [← square_not_mem_mateVertexCuts_iff ts W b,
    ← square_not_mem_mateVertexCuts_iff ts V b, hD]

/-- The two actual mode tests use the same state and source sizes. Every
pattern-dependent part is recovered from the cut and the block tags. -/
theorem chronologicalCleanBlockMode_iff_of_cut_and_tags {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = mateVertexCuts ts V)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (S : Finset (SquareOccurrence (Shapes ts))) (i j : Fin k) :
    ChronologicalCleanBlockMode ts p S i j ↔
      ChronologicalCleanBlockMode ts q S i j := by
  unfold ChronologicalCleanBlockMode
  have hreg : (∀ r : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,r⟩) ↔
      (∀ r : Fin (Shapes ts i).squares, RegularSquare ts q ⟨i,r⟩) := by
    apply forall_congr'
    intro r
    exact regularSquare_iff_of_mateVertexCuts_eq ts W V hD ⟨i,r⟩
  rw [hF i, hreg, hR j]

/-- A synchronized entering target and the recovered source tags force
identical clean/unpaired decisions in initialized chronological states. -/
theorem chronological_clean_branches_synchronized {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = mateVertexCuts ts V)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (S : Finset (SquareOccurrence (Shapes ts)))
    (hSp : CleanBlockAtomicState ts d p hp W S)
    (hSq : CleanBlockAtomicState ts d q hq V S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) (hb : b ∉ S)
    (hpriorp : ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      ¬FirstBlockStep p a.1 → RegularSquare ts p a → a ∈ S)
    (hpriorq : ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      ¬FirstBlockStep q a.1 → RegularSquare ts q a → a ∈ S)
    (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩)
    (hm : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t)
    (he : W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s)) :
    (b.1 ∈ cleanLastPositions ts d p hp ↔ b.1 ∈ cleanLastPositions ts d q hq) ∧
      (¬FirstBlockStep p b.1 →
        (b.1 ∈ cleanUnpairedPositions ts d p hp ↔
          b.1 ∈ cleanUnpairedPositions ts d q hq)) := by
  have hmV : V.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t := he.symm.trans hm
  have hmode := chronologicalCleanBlockMode_iff_of_cut_and_tags ts W V hD hF hR S i b.1
  have hmp := chronological_clean_mode_iff_cleanLast ts d p hp W S hSp b s hb
    hpriorp i r t hm
  have hmq := chronological_clean_mode_iff_cleanLast ts d q hq V S hSq b s hb
    hpriorq i r t hmV
  refine ⟨hmp.symm.trans (hmode.trans hmq), ?_⟩
  intro hn
  have hnq : ¬FirstBlockStep q b.1 := fun hf => hn ((hF b.1).mpr hf)
  have hup := chronological_nonfirst_unpaired_iff_mode_failure ts d p hp W S hSp
    b s hb hn hpriorp i r t hm
  have huq := chronological_nonfirst_unpaired_iff_mode_failure ts d q hq V S hSq
    b s hb hnq hpriorq i r t hmV
  exact hup.trans ((not_congr hmode).trans huq.symm)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `online_atomic_step` -/

section

/-!
# An actual online atomic step from the least chronological non-F row

Strict earlier-block priority makes every earlier regular non-F row known
at the selected least-rank row. The actual entering mate is decomposed into
its original target row slot. Its actual clean-mode test then determines
one of two justified transitions: saturate the complete clean block pair,
or add the ordinary unpaired row pair. Both preserve the initialized atomic
state, include the selected row, and extend the previous known state.

No prior-history premise or branch bit is supplied. This is one actual
transition, not a complete weighted stream or its finite codebook.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Earlier-block priority of the actual source rank supplies the complete
prior-history fact needed by the chronological first-touch theorem. -/
theorem next_nonfirst_row_prior_decoded {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (hchron : ∀ a ∈ regularNonfirstRows ts D p,
      ∀ b ∈ regularNonfirstRows ts D p, a.1 < b.1 → rank a < rank b)
    (S : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) rank S = some b) :
    ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      ¬FirstBlockStep p a.1 → RegularSquare ts p a → a ∈ S := by
  classical
  have hb := (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) rank S b hn).1).1
  intro a htime hNF hreg
  have ha : a ∈ regularNonfirstRows ts D p := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,hNF⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [← hD]
    exact (square_not_mem_mateVertexCuts_iff ts W a).mpr hreg
  exact lower_rank_mem_decoded_of_next ts (regularNonfirstRows ts D p) rank S b a
    hn ha (hchron a ha b hb htime)

/-- This decomposition introduces no free target data: it is exactly the
original block, square, circle, and Hermite ordinal of the actual mate. -/
theorem actual_row_mate_decomposition {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) :
    ∃ (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩),
      W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t := by
  let a := W.mate (rowFiberSlot ts b s)
  refine ⟨a.1.1,a.1.2.1,⟨a.1.2.2,a.2⟩,?_⟩
  rfl

/-- The branch is evaluated from the actual entering target and actual
finite state. No supplied clean/unpaired bit is an argument. -/
noncomputable def chronologicalOnlineAtomicStep {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) :
    Finset (SquareOccurrence (Shapes ts)) :=
  if ChronologicalCleanBlockMode ts p S (W.mate (rowFiberSlot ts b s)).1.1 b.1 then
    advanceCleanBlock ts d p h S (W.mate (rowFiberSlot ts b s)).1.1
  else advancePair ts W S b

/-- The least chronological eligible row makes one actual atomic step.
The returned clean branch identifies the canonical first receiver; the
unpaired branch certifies membership in the original coefficient partition. -/
theorem chronological_online_atomic_step_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (hchron : ∀ a ∈ regularNonfirstRows ts D p,
      ∀ b ∈ regularNonfirstRows ts D p, a.1 < b.1 → rank a < rank b)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) rank S = some b) :
    S ⊆ chronologicalOnlineAtomicStep ts d p h W S b s ∧
      b ∈ chronologicalOnlineAtomicStep ts d p h W S b s ∧
      CleanBlockAtomicState ts d p h W (chronologicalOnlineAtomicStep ts d p h W S b s) ∧
      ∃ (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩),
        W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t ∧
        ((ChronologicalCleanBlockMode ts p S i b.1 ∧
          i ∈ cleanGoodFirstPositions ts p ∧ firstReuseReceiver ts d p h i = b.1 ∧
          chronologicalOnlineAtomicStep ts d p h W S b s = advanceCleanBlock ts d p h S i) ∨
        (¬ChronologicalCleanBlockMode ts p S i b.1 ∧
          b.1 ∈ cleanUnpairedPositions ts d p h ∧
          chronologicalOnlineAtomicStep ts d p h W S b s = advancePair ts W S b)) := by
  classical
  obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) rank S b hn).1
  have hbNF : ¬FirstBlockStep p b.1 := (Finset.mem_filter.mp hbA).2
  have hbreg := regularNonfirstRows_regular_of_cut ts D p W hD b hbA
  have hprior := next_nonfirst_row_prior_decoded ts D W hD rank hchron S b hn
  obtain ⟨i,r,t,hm⟩ := actual_row_mate_decomposition ts W b s
  have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = i :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hm
  by_cases hmode : ChronologicalCleanBlockMode ts p S i b.1
  · have hlast := (chronological_clean_mode_iff_cleanLast ts d p h W S hS b s hbS
      hprior i r t hm).mp hmode
    have hclean := (cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
      (rowFiberSlot ts b s) i htarget).mp hlast
    have hback : W.mate (rowFiberSlot ts ⟨i,r⟩ t) = rowFiberSlot ts b s := by
      have hh := congrArg W.mate hm
      rw [W.mate_involutive] at hh
      exact hh.symm
    have henter : (W.mate (rowFiberSlot ts ⟨i,r⟩ t)).1.1 = b.1 :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hback
    have hreceiver : firstReuseReceiver ts d p h i = b.1 :=
      firstReuseReceiver_eq_of_chronological_entering_mate ts d p h W i b.1
        hmode.1 hmode.2.1 S hS.1 hprior hmode.2.2.1 r t henter
    have hstep : chronologicalOnlineAtomicStep ts d p h W S b s = advanceCleanBlock ts d p h S i := by
      simp only [chronologicalOnlineAtomicStep,htarget,ite_eq_left hmode]
    have hST : S ⊆ chronologicalOnlineAtomicStep ts d p h W S b s := by
      rw [hstep]
      exact Finset.subset_union_left
    have hbT : b ∈ chronologicalOnlineAtomicStep ts d p h W S b s := by
      rw [hstep]
      exact Finset.mem_union_right _ ((mem_cleanPairRowSupport ts _ _ b).mpr
        (Or.inr hreceiver.symm))
    have hstate : CleanBlockAtomicState ts d p h W
        (chronologicalOnlineAtomicStep ts d p h W S b s) := by
      rw [hstep]
      exact advanceCleanBlock_atomic ts d p h W S hS i hclean
    exact ⟨hST,hbT,hstate,i,r,t,hm,Or.inl ⟨hmode,hclean,hreceiver,hstep⟩⟩
  · have hu := (chronological_nonfirst_unpaired_iff_mode_failure ts d p h W S hS
      b s hbS hbNF hprior i r t hm).mpr hmode
    have hstep : chronologicalOnlineAtomicStep ts d p h W S b s = advancePair ts W S b := by
      simp only [chronologicalOnlineAtomicStep,htarget,ite_eq_right hmode]
    have hST : S ⊆ chronologicalOnlineAtomicStep ts d p h W S b s := by
      rw [hstep]
      intro a ha
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
    have hbT : b ∈ chronologicalOnlineAtomicStep ts d p h W S b s := by
      rw [hstep]
      exact Finset.mem_insert_self _ _
    have hstate : CleanBlockAtomicState ts d p h W
        (chronologicalOnlineAtomicStep ts d p h W S b s) := by
      rw [hstep]
      exact advanceUnpairedRow_atomic ts d p h W S hS b hbreg hu
    exact ⟨hST,hbT,hstate,i,r,t,hm,Or.inr ⟨hmode,hu,hstep⟩⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `online_atomic_run` -/

section

/-!
# The initialized finite actual chronological atomic traversal

Use the actual source-only chronological rank and entering slots. Each
least eligible non-F row makes the proved atomic transition. Known rows
only increase and remain atomic; every step removes its selected source
row from the remaining source support. Source-support cardinality therefore
supplies finite fuel. Starting empty, the completed actual traversal knows
all regular rows, including F rows recovered as inverse partners.

No prior history, mode bit, supplied forest, or target geometry is an input.
This file constructs no event codebook and asserts no weighted bound.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def chronologicalOnlineAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) :
    ℕ → Finset (SquareOccurrence (Shapes ts)) → Finset (SquareOccurrence (Shapes ts))
  | 0,S => S
  | n+1,S =>
    match nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S with
    | none => S
    | some b => chronologicalOnlineAtomicRun ts d p h W D n
        (chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b))

theorem chronologicalOnlineAtomicRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts)))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = none) :
    chronologicalOnlineAtomicRun ts d p h W D (n+1) S = S := by
  simp only [chronologicalOnlineAtomicRun,hn]

theorem chronologicalOnlineAtomicRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b) :
    chronologicalOnlineAtomicRun ts d p h W D (n+1) S =
      chronologicalOnlineAtomicRun ts d p h W D n
        (chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b)) := by
  simp only [chronologicalOnlineAtomicRun,hn]

theorem actual_chronological_priority {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) :
    ∀ a ∈ regularNonfirstRows ts D p, ∀ b ∈ regularNonfirstRows ts D p,
      a.1 < b.1 → chronologicalRank ts D a < chronologicalRank ts D b := by
  intro a ha b hb hab
  exact chronologicalRank_lt_of_block_lt ts D a b hab

/-- Every finite prefix extends the full known-row state and preserves
whole-clean-block saturation together with actual mate-pair closure. -/
theorem chronologicalOnlineAtomicRun_state {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S) :
    S ⊆ chronologicalOnlineAtomicRun ts d p h W D n S ∧
      CleanBlockAtomicState ts d p h W (chronologicalOnlineAtomicRun ts d p h W D n S) := by
  classical
  induction n generalizing S with
  | zero => exact ⟨Finset.Subset.rfl,hS⟩
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S with
    | none =>
      rw [chronologicalOnlineAtomicRun_succ_none ts d p h W D n S hn]
      exact ⟨Finset.Subset.rfl,hS⟩
    | some b =>
      have hs := chronological_online_atomic_step_spec ts d p h W D hD
        (chronologicalRank ts D) (actual_chronological_priority ts D p) S hS b
        (chronologicalEnter ts D b) hn
      obtain ⟨hTU,hU⟩ := ih
        (chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b)) hs.2.2.1
      rw [chronologicalOnlineAtomicRun_succ_some ts d p h W D n S b hn]
      exact ⟨hs.1.trans hTU,hU⟩

/-- Each actual atomic step adds its previously unknown selected source
row. The remaining source cardinal therefore supplies finite fuel even
when a step also marks F partners or whole clean blocks outside the support. -/
theorem chronologicalOnlineAtomicRun_exhausts_sources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (hfuel : (regularNonfirstRows ts D p \ S).card ≤ n) :
    regularNonfirstRows ts D p ⊆ chronologicalOnlineAtomicRun ts d p h W D n S := by
  classical
  let A := regularNonfirstRows ts D p
  change (A \ S).card ≤ n at hfuel
  induction n generalizing S with
  | zero =>
    have he : A \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Finset.sdiff_eq_empty_iff_subset.mp he
  | succ n ih =>
    cases hn : nextUndecodedRow ts A (chronologicalRank ts D) S with
    | none =>
      rw [chronologicalOnlineAtomicRun_succ_none ts d p h W D n S hn]
      exact (nextUndecodedRow_none_iff ts A S (chronologicalRank ts D)).mp hn
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts A (chronologicalRank ts D) S b hn).1
      have hs := chronological_online_atomic_step_spec ts d p h W D hD
        (chronologicalRank ts D) (actual_chronological_priority ts D p) S hS b
        (chronologicalEnter ts D b) hn
      let T := chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b)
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
      rw [chronologicalOnlineAtomicRun_succ_some ts d p h W D n S b hn]
      exact ih T hstate hnfuel

/-- The actual initialized traversal has no supplied cut, rank, entering
slot, mode bit, predecessor geometry, or chronological-history argument. -/
noncomputable def actualChronologicalAtomicTraversal {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) : Finset (SquareOccurrence (Shapes ts)) :=
  chronologicalOnlineAtomicRun ts d p h W (mateVertexCuts ts W)
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅

/-- The initialized actual finite run remains atomic and knows every
regular row, including every F row recovered through its non-F inverse. -/
theorem actualChronologicalAtomicTraversal_covers_regularRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    CleanBlockAtomicState ts d p h W (actualChronologicalAtomicTraversal ts d p h W) ∧
      regularRowsOfCut ts (mateVertexCuts ts W) ⊆ actualChronologicalAtomicTraversal ts d p h W := by
  let D := mateVertexCuts ts W
  let n := (regularNonfirstRows ts D p).card
  have hzero := cleanBlockAtomicState_empty ts d p h W
  have hs := chronologicalOnlineAtomicRun_state ts d p h W D rfl n ∅ hzero
  have hsource := chronologicalOnlineAtomicRun_exhausts_sources ts d p h W D rfl n ∅ hzero (by simp [n])
  exact ⟨hs.2,regularRows_subset_pairClosed_of_nonfirst_subset ts D W rfl _ hs.2.1 hsource⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
