import graph.chronological.online_atomic_run
import graph.core.chronological_global_forest
import graph.clean.block_inverse_payload
import graph.core.block_clamp

/-!
# Compact atomic run

This module collects the following parts, each in its own section:

- `actual_event_decoder`: Actual whole-block / rooted-row event reconstruction
- `compact_atomic_event`: Actual atomic events with one binary row symbol and sparse ternary symbols
- `compact_atomic_run`: The actual compact chronological atomic stream
-/

/-! ## `actual_event_decoder` -/

section

/-!
# Actual whole-block / rooted-row event reconstruction

The actual entering image fixes the partner block and the shared cut/tags
fix the event mode. A clean event extracts one actual complete payload and
recovers both block halves by involution. An ordinary event extracts one
rooted joint star and recovers both rows. Equal extracted event data give
the same actual next state and preserve every known mate.

The orientation sum is retained literally. Its restriction by nonroot
boundary entry, varying-tree-word placement, and weighted event counting
are separate obligations; this file asserts none of those bounds.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev OrientedCleanEventPayload (τ σ : BipartiteShape) :=
  CleanBlockMatePayload τ σ ⊕ CleanBlockMatePayload τ σ.transpose

noncomputable def orientedCleanEventSlotEquiv {τ σ : BipartiteShape}
    (P : OrientedCleanEventPayload τ σ) : CleanBlockSlots τ ≃ CleanBlockSlots σ :=
  match P with
  | .inl Q => cleanPayloadSlotEquiv Q
  | .inr Q => cleanPayloadSlotEquiv (σ := σ.transpose) Q

def OrientedCleanEventRealizes {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} (W : OverlapWickWitness p) (i j : Fin k)
    (P : OrientedCleanEventPayload (τ i) (τ j)) : Prop :=
  ∀ s : CleanBlockSlots (τ i), W.mate (cleanBlockSlotOccurrence i s) =
    cleanBlockSlotOccurrence j (orientedCleanEventSlotEquiv P s)

theorem actualCleanEventPayload_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hj : firstReuseReceiver ts d p h i = j) :
    ∃ P : OrientedCleanEventPayload (CorePhysical.Shapes ts i) (CorePhysical.Shapes ts j),
      OrientedCleanEventRealizes W i j P := by
  subst j
  rcases cleanBlock_actual_payload_exists ts d p h W i hi with ⟨P,hP⟩ | ⟨P,hP⟩
  · exact ⟨.inl P,hP⟩
  · exact ⟨.inr P,hP⟩

noncomputable def actualCleanEventPayload {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hj : firstReuseReceiver ts d p h i = j) :
    OrientedCleanEventPayload (CorePhysical.Shapes ts i) (CorePhysical.Shapes ts j) :=
  (actualCleanEventPayload_exists ts d p h W i j hi hj).choose

theorem actualCleanEventPayload_realizes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hj : firstReuseReceiver ts d p h i = j) :
    OrientedCleanEventRealizes W i j (actualCleanEventPayload ts d p h W i j hi hj) :=
  (actualCleanEventPayload_exists ts d p h W i j hi hj).choose_spec

/-- This is equality of genuinely extracted actual payloads. No supplied
slot realization or decoder certificate appears among the hypotheses. -/
theorem actualCleanEventPayload_determines_both_blocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (CorePhysical.Shapes ts))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hi' : i ∈ cleanGoodFirstPositions ts q)
    (hj : firstReuseReceiver ts d p hp i = j) (hj' : firstReuseReceiver ts d q hq i = j)
    (hcode : actualCleanEventPayload ts d p hp W i j hi hj =
      actualCleanEventPayload ts d q hq V i j hi' hj') :
    (∀ s : CleanBlockSlots (CorePhysical.Shapes ts i),
      W.mate (cleanBlockSlotOccurrence i s) = V.mate (cleanBlockSlotOccurrence i s)) ∧
    (∀ s : CleanBlockSlots (CorePhysical.Shapes ts j),
      W.mate (cleanBlockSlotOccurrence j s) = V.mate (cleanBlockSlotOccurrence j s)) := by
  have hW := actualCleanEventPayload_realizes ts d p hp W i j hi hj
  have hV := actualCleanEventPayload_realizes ts d q hq V i j hi' hj'
  rw [← hcode] at hV
  exact cleanBlock_slotEquiv_determines_both_blocks W V i j
    (orientedCleanEventSlotEquiv (actualCleanEventPayload ts d p hp W i j hi hj)) hW hV

namespace CorePhysical

/-- The inferred clean mode proves actual clean-source membership and the
canonical receiver equality needed for extracting the whole-block payload. -/
theorem actual_online_clean_source_receiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b)
    (e : FourierSlotOccurrence (Shapes ts)) (he : W.mate (rowFiberSlot ts b s) = e)
    (hmode : ChronologicalCleanBlockMode ts p S e.1.1 b.1) :
    e.1.1 ∈ cleanGoodFirstPositions ts p ∧ firstReuseReceiver ts d p h e.1.1 = b.1 := by
  have hprior := next_nonfirst_row_prior_decoded ts D W hD (chronologicalRank ts D)
    (actual_chronological_priority ts D p) S b hn
  have hbS := (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S b hn).1).2
  let i := e.1.1
  let r := e.1.2.1
  let t : RowFiber ts ⟨i,r⟩ := ⟨e.1.2.2,e.2⟩
  have hm : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t := he
  have hlast := (chronological_clean_mode_iff_cleanLast ts d p h W S hS b s hbS
    hprior i r t hm).mp hmode
  have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = i :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
  have hclean := (cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
    (rowFiberSlot ts b s) i htarget).mp hlast
  have hback : W.mate (rowFiberSlot ts ⟨i,r⟩ t) = rowFiberSlot ts b s := by
    have hh := congrArg W.mate hm
    rw [W.mate_involutive] at hh
    exact hh.symm
  have hbackBlock : (W.mate (rowFiberSlot ts ⟨i,r⟩ t)).1.1 = b.1 :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hback
  exact ⟨hclean, firstReuseReceiver_eq_of_chronological_entering_mate ts d p h W i b.1
    hmode.1 hmode.2.1 S hS.1 hprior hmode.2.2.1 r t hbackBlock⟩

theorem online_selected_row_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b) :
    RegularSquare ts p b :=
  regularNonfirstRows_regular_of_cut ts D p W hD b
    (Finset.mem_sdiff.mp
      (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S b hn).1).1

/-- The target slot is the already recovered entering image, not a newly
stored partner index. The event constructor is determined by the actual
shared mode test; no extra clean/unpaired bit is read. -/
noncomputable def actualOnlineAtomicEventCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b)
    (e : FourierSlotOccurrence (Shapes ts)) (he : W.mate (rowFiberSlot ts b s) = e) :
    OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕ Fin 6 :=
  if hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1 then
    .inl (actualCleanEventPayload ts d p h W e.1.1 b.1
      (actual_online_clean_source_receiver ts d p h W D hD S hS b s hn e he hm).1
      (actual_online_clean_source_receiver ts d p h W D hD S hS b s hn e he hm).2)
  else .inr (FourSlot.rootedCode (coord b s)
    (normalizedMateStar ts coord W b (online_selected_row_regular ts D p W hD S b hn)))

private theorem actual_clean_code_known_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : MatesAgreeOnRows ts W V S)
    (i j : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p) (hi' : i ∈ cleanGoodFirstPositions ts q)
    (hj : firstReuseReceiver ts d p hp i = j) (hj' : firstReuseReceiver ts d q hq i = j)
    (hcode : actualCleanEventPayload ts d p hp W i j hi hj =
      actualCleanEventPayload ts d q hq V i j hi' hj') :
    MatesAgreeOnRows ts W V (S ∪ cleanPairRowSupport ts i j) := by
  have hm := actualCleanEventPayload_determines_both_blocks ts d p q hp hq W V i j hi hi' hj hj' hcode
  intro a ha s
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hS a ha s
  · rcases (mem_cleanPairRowSupport ts i j a).mp ha with ha | ha
    · rcases a with ⟨t,b⟩
      change t = i at ha
      subst t
      exact hm.1 ⟨b,s⟩
    · rcases a with ⟨t,b⟩
      change t = j at ha
      subst t
      exact hm.2 ⟨b,s⟩

/-- Shared source tags determine the eligible support and hence the next
source row. The second next-row equation in synchronization carries no
additional row-time record. -/
theorem chronological_next_row_eq_of_first_tags {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p q : TraceOverlapPattern (Shapes ts))
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (S : Finset (SquareOccurrence (Shapes ts))) :
    nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S =
      nextUndecodedRow ts (regularNonfirstRows ts D q) (chronologicalRank ts D) S := by
  have hA : regularNonfirstRows ts D p = regularNonfirstRows ts D q := by
    ext b
    simp only [regularNonfirstRows,Finset.mem_filter]
    rw [hF b.1]
  rw [hA]

/-- Equal actual extracted event data synchronize the WHOLE atomic state,
including every row of both clean blocks, or both ordinary partner rows.
Mode and partner time are recovered from the shared cut/tags/entering image. -/
theorem actualOnlineAtomicEventCode_step_synchronized {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (S : Finset (SquareOccurrence (Shapes ts)))
    (hSp : CleanBlockAtomicState ts d p hp W S) (hSq : CleanBlockAtomicState ts d q hq V S)
    (hS : MatesAgreeOnRows ts W V S) (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b)
    (hn' : nextUndecodedRow ts (regularNonfirstRows ts D q) (chronologicalRank ts D) S = some b)
    (e : FourierSlotOccurrence (Shapes ts))
    (he : W.mate (rowFiberSlot ts b s) = e) (he' : V.mate (rowFiberSlot ts b s) = e)
    (hcode : actualOnlineAtomicEventCode ts coord d p hp W D hD S hSp b s hn e he =
      actualOnlineAtomicEventCode ts coord d q hq V D hD' S hSq b s hn' e he') :
    chronologicalOnlineAtomicStep ts d p hp W S b s = chronologicalOnlineAtomicStep ts d q hq V S b s ∧
      MatesAgreeOnRows ts W V (chronologicalOnlineAtomicStep ts d p hp W S b s) := by
  have hcut : mateVertexCuts ts W = mateVertexCuts ts V := hD.trans hD'.symm
  have hmode := chronologicalCleanBlockMode_iff_of_cut_and_tags ts W V hcut hF hR S e.1.1 b.1
  have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = e.1.1 :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
  have htarget' : (V.mate (rowFiberSlot ts b s)).1.1 = e.1.1 :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he'
  by_cases hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1
  · have hm' := hmode.mp hm
    have hc := actual_online_clean_source_receiver ts d p hp W D hD S hSp b s hn e he hm
    have hc' := actual_online_clean_source_receiver ts d q hq V D hD' S hSq b s hn' e he' hm'
    unfold actualOnlineAtomicEventCode at hcode
    rw [dite_eq_left hm,dite_eq_left hm'] at hcode
    have hpayload := Sum.inl.inj hcode
    have hstep : chronologicalOnlineAtomicStep ts d p hp W S b s = S ∪ cleanPairRowSupport ts e.1.1 b.1 := by
      simp only [chronologicalOnlineAtomicStep,htarget,ite_eq_left hm,advanceCleanBlock,hc.2]
    have hstep' : chronologicalOnlineAtomicStep ts d q hq V S b s = S ∪ cleanPairRowSupport ts e.1.1 b.1 := by
      simp only [chronologicalOnlineAtomicStep,htarget',ite_eq_left hm',advanceCleanBlock,hc'.2]
    refine ⟨hstep.trans hstep'.symm,?_⟩
    rw [hstep]
    exact actual_clean_code_known_rows ts d p q hp hq W V S hS e.1.1 b.1 hc.1 hc'.1 hc.2 hc'.2 hpayload
  · have hm' : ¬ChronologicalCleanBlockMode ts q S e.1.1 b.1 := fun hh => hm (hmode.mpr hh)
    unfold actualOnlineAtomicEventCode at hcode
    rw [dite_eq_right hm,dite_eq_right hm'] at hcode
    have hrow := Sum.inr.inj hcode
    have hstep : chronologicalOnlineAtomicStep ts d p hp W S b s = advancePair ts W S b := by
      simp only [chronologicalOnlineAtomicStep,htarget,ite_eq_right hm]
    have hstep' : chronologicalOnlineAtomicStep ts d q hq V S b s = advancePair ts V S b := by
      simp only [chronologicalOnlineAtomicStep,htarget',ite_eq_right hm']
    obtain ⟨heq,hrows⟩ := adaptive_pair_step_synchronized ts coord W V S hS b
      (online_selected_row_regular ts D p W hD S b hn)
      (online_selected_row_regular ts D q V hD' S b hn') s (he.trans he'.symm) hrow
    refine ⟨hstep.trans (heq.trans hstep'.symm),?_⟩
    rw [hstep]
    exact hrows

end CorePhysical
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `compact_atomic_event` -/

section

/-!
# Actual atomic events with one binary row symbol and sparse ternary symbols

The clean branch keeps the same actual complete block payload. The row
branch uses the actual mixed pair code: a primary binary symbol and an
optional ternary symbol only when the literal source owner is cut.
Shared cuts, tags and entering mates determine the event mode and equal
event data synchronize the whole actual atomic next state.

This is an actual event constructor and reconstruction theorem. It assumes
no supplied row transport or decoder and asserts no stream count.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def actualCompactAtomicEventCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b)
    (e : FourierSlotOccurrence (Shapes ts)) (he : W.mate (rowFiberSlot ts b s) = e) :
    OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3)) :=
  if hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1 then
    .inl (actualCleanEventPayload ts d p h W e.1.1 b.1
      (actual_online_clean_source_receiver ts d p h W D hD S hS b s hn e he hm).1
      (actual_online_clean_source_receiver ts d p h W D hD S hS b s hn e he hm).2)
  else .inr (mixedRawRowCode ts D hNo W hD b s)

/-- Equal actual compact event data synchronize BOTH whole clean blocks or
BOTH ordinary partner rows. The branch is inferred from the actual state;
no clean/unpaired bit or partner-block label is supplied as extra data. -/
theorem actualCompactAtomicEventCode_step_synchronized {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (S : Finset (SquareOccurrence (Shapes ts)))
    (hSp : CleanBlockAtomicState ts d p hp W S) (hSq : CleanBlockAtomicState ts d q hq V S)
    (hS : MatesAgreeOnRows ts W V S) (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b)
    (hn' : nextUndecodedRow ts (regularNonfirstRows ts D q) (chronologicalRank ts D) S = some b)
    (e : FourierSlotOccurrence (Shapes ts))
    (he : W.mate (rowFiberSlot ts b s) = e) (he' : V.mate (rowFiberSlot ts b s) = e)
    (hcode : actualCompactAtomicEventCode ts d p hp hNo W D hD S hSp b s hn e he =
      actualCompactAtomicEventCode ts d q hq hNo' V D hD' S hSq b s hn' e he') :
    chronologicalOnlineAtomicStep ts d p hp W S b s =
        chronologicalOnlineAtomicStep ts d q hq V S b s ∧
      MatesAgreeOnRows ts W V (chronologicalOnlineAtomicStep ts d p hp W S b s) := by
  have hcut : mateVertexCuts ts W = mateVertexCuts ts V := hD.trans hD'.symm
  have hmode := chronologicalCleanBlockMode_iff_of_cut_and_tags ts W V hcut hF hR S e.1.1 b.1
  by_cases hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1
  · have hm' := hmode.mp hm
    have hcompact := hcode
    unfold actualCompactAtomicEventCode at hcompact
    rw [dite_eq_left hm, dite_eq_left hm'] at hcompact
    have hpayload := Sum.inl.inj hcompact
    have horiginal :
        actualOnlineAtomicEventCode ts (globalPairRowCoordinates ts) d p hp W D hD
          S hSp b s hn e he =
        actualOnlineAtomicEventCode ts (globalPairRowCoordinates ts) d q hq V D hD'
          S hSq b s hn' e he' := by
      unfold actualOnlineAtomicEventCode
      rw [dite_eq_left hm, dite_eq_left hm']
      exact congrArg Sum.inl hpayload
    exact actualOnlineAtomicEventCode_step_synchronized ts (globalPairRowCoordinates ts)
      d p q hp hq W V D hD hD' hF hR S hSp hSq hS b s hn hn' e he he' horiginal
  · have hm' : ¬ChronologicalCleanBlockMode ts q S e.1.1 b.1 :=
      fun hh => hm (hmode.mpr hh)
    have hcompact := hcode
    unfold actualCompactAtomicEventCode at hcompact
    rw [dite_eq_right hm, dite_eq_right hm'] at hcompact
    have hrow := Sum.inr.inj hcompact
    have hb := online_selected_row_regular ts D p W hD S b hn
    have hb' := online_selected_row_regular ts D q V hD' S b hn'
    obtain ⟨hpair, hrows⟩ := mixed_pair_step_synchronized ts D hNo hNo' W V hD hD'
      S hS b hb hb' s (he.trans he'.symm) hrow
    have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = e.1.1 :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
    have htarget' : (V.mate (rowFiberSlot ts b s)).1.1 = e.1.1 :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he'
    have hstep : chronologicalOnlineAtomicStep ts d p hp W S b s = advancePair ts W S b := by
      simp only [chronologicalOnlineAtomicStep, htarget, ite_eq_right hm]
    have hstep' : chronologicalOnlineAtomicStep ts d q hq V S b s = advancePair ts V S b := by
      simp only [chronologicalOnlineAtomicStep, htarget', ite_eq_right hm']
    refine ⟨hstep.trans (hpair.trans hstep'.symm), ?_⟩
    rw [hstep]
    exact hrows

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `compact_atomic_run` -/

section

/-!
# The actual compact chronological atomic stream

Clean reads store the two tree values and their actual joint payload, with
no original source/receiver position indices. Ordinary reads store one
binary symbol and only the actually needed ternary symbol. Atomic state
preservation is constructed internally at every recursive step.

The clean payload retains its actual entering-slot realization. An
unrestricted sum over both orientations is not assigned one covariance
weight here. Varying-tree-word placement and the boundary/root orientation
accounting remain separate from this fixed-word actual traversal.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Tree values are part of a weighted clean payload; original time indices
are inferred from the source state and entering mate, and are not stored. -/
abbrev TreeCleanEventPayload :=
  Σ t : Quantitative.DerivationTree, Σ u : Quantitative.DerivationTree,
    OrientedCleanEventPayload (Cactus.encode t).toShape (Cactus.encode u).toShape

structure CompactAtomicRunResult {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) where
  known : Finset (SquareOccurrence (Shapes ts))
  atomic : CleanBlockAtomicState ts d p h W known
  clean : List TreeCleanEventPayload
  primary : List (Fin 2)
  secondary : List (Fin 3)

noncomputable def prependCompactAtomicEvent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (e : FourierSlotOccurrence (Shapes ts))
    (c : OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3)))
    (r : CompactAtomicRunResult ts d p h W) : CompactAtomicRunResult ts d p h W :=
  match c with
  | .inl P => { r with clean := ⟨ts e.1.1,ts b.1,P⟩ :: r.clean }
  | .inr C => { r with primary := C.1 :: r.primary, secondary := C.2.toList ++ r.secondary }

@[simp] theorem prependCompactAtomicEvent_known {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (e : FourierSlotOccurrence (Shapes ts))
    (c : OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3)))
    (r : CompactAtomicRunResult ts d p h W) :
    (prependCompactAtomicEvent ts d p h W b e c r).known = r.known := by
  cases c <;> rfl

theorem compactAtomicStep_atomic {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b) :
    CleanBlockAtomicState ts d p h W
      (chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b)) :=
  (chronological_online_atomic_step_spec ts d p h W D hD (chronologicalRank ts D)
    (actual_chronological_priority ts D p) S hS b (chronologicalEnter ts D b) hn).2.2.1

noncomputable def compactAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) :
    ℕ → (S : Finset (SquareOccurrence (Shapes ts))) →
      CleanBlockAtomicState ts d p h W S → CompactAtomicRunResult ts d p h W
  | 0,S,hS => ⟨S,hS,[],[],[]⟩
  | n+1,S,hS =>
    match hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S with
    | none => ⟨S,hS,[],[],[]⟩
    | some b =>
      let s := chronologicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := compactAtomicStep_atomic ts d p h W D hD S hS b hn
      let c := actualCompactAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl
      prependCompactAtomicEvent ts d p h W b e c
        (compactAtomicRun ts d p h hNo W D hD n T hT)

theorem compactAtomicRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = none) :
    compactAtomicRun ts d p h hNo W D hD (n+1) S hS = ⟨S,hS,[],[],[]⟩ := by
  simp only [compactAtomicRun]
  split
  · rfl
  · rename_i b hb
    rw [hn] at hb
    contradiction

theorem compactAtomicRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b) :
    compactAtomicRun ts d p h hNo W D hD (n+1) S hS =
      let s := chronologicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      prependCompactAtomicEvent ts d p h W b e
        (actualCompactAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl)
        (compactAtomicRun ts d p h hNo W D hD n
          (chronologicalOnlineAtomicStep ts d p h W S b s)
          (compactAtomicStep_atomic ts d p h W D hD S hS b hn)) := by
  simp only [compactAtomicRun]
  split
  · rename_i he
    rw [hn] at he
    contradiction
  · rename_i c hc
    have hcb : c = b := Option.some.inj (hc.symm.trans hn)
    subst c
    rfl

/-- Compact streams follow exactly the already proved actual atomic
traversal. Event extraction changes neither state nor exhaustion fuel. -/
theorem compactAtomicRun_known {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (compactAtomicRun ts d p h hNo W D hD n S hS).known =
      chronologicalOnlineAtomicRun ts d p h W D n S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S with
    | none =>
      rw [compactAtomicRun_succ_none ts d p h hNo W D hD n S hS hn,
        chronologicalOnlineAtomicRun_succ_none ts d p h W D n S hn]
    | some b =>
      rw [compactAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn,
        chronologicalOnlineAtomicRun_succ_some ts d p h W D n S b hn]
      simp only [prependCompactAtomicEvent_known]
      exact ih _ _

theorem compactAtomicRun_exhausts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (hfuel : (regularNonfirstRows ts D p \ S).card ≤ n) :
    regularNonfirstRows ts D p ⊆ (compactAtomicRun ts d p h hNo W D hD n S hS).known := by
  rw [compactAtomicRun_known]
  exact chronologicalOnlineAtomicRun_exhausts_sources ts d p h W D hD n S hS hfuel

noncomputable def actualCompactAtomicRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) : CompactAtomicRunResult ts d p h W :=
  compactAtomicRun ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅ (cleanBlockAtomicState_empty ts d p h W)

theorem actualCompactAtomicRun_covers_regularRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    regularRowsOfCut ts (mateVertexCuts ts W) ⊆ (actualCompactAtomicRun ts d p h hNo W).known := by
  have hsource := compactAtomicRun_exhausts ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) (by simp)
  exact regularRows_subset_pairClosed_of_nonfirst_subset ts (mateVertexCuts ts W) W rfl _
    (actualCompactAtomicRun ts d p h hNo W).atomic.1 hsource

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
