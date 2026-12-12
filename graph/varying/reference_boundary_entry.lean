import graph.varying.last_circle_history
import graph.critical.boundary

/-!
# Actual incoming boundary mate recovery across different tree words

Each side independently has one of three genuine cases: its current slot
is already a saved reference; its physical other slot is an already decoded
rowpair/reference; or adjacent FIRST/LAST boundaries force the direct swap.
These cases synchronize in raw addresses without revealing the current tree.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- This is an actual one-sided geometry/history trichotomy, not a decoder
hypothesis or a choice of an entering target address. -/
theorem incoming_boundary_ready_or_last_swap {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (j : Fin k) (_hj : RegularSquare ts p ⟨j,encodedRootRow ts j⟩)
    (hjl : squareLast p ⟨j,encodedRootRow ts j⟩ = j)
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → RawKnownMateEdge ts us W V x)
    (href : ∀ x ∈ criticalReferenceSlots p, RawKnownMateEdge ts us W V x)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < j →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x) = x.1.1 → RawKnownMateEdge ts us W V x) :
    RawKnownMateEdge ts us W V (criticalLeftBoundarySlot ts j) ∨
      (circleLast p (slotCircle ts (criticalLeftBoundarySlot ts j)) = j ∧
        (RawKnownMateEdge ts us W V (circleSlotSwap ts (criticalLeftBoundarySlot ts j)) ∨
          W.mate (criticalLeftBoundarySlot ts j) = circleSlotSwap ts (criticalLeftBoundarySlot ts j))) := by
  classical
  by_cases hm : BlockMiddleCircle p j (Shapes ts j).left
  · obtain ⟨hS,hd⟩ := last_root_incoming_middle_double_boundary ts d p hp j hjl hm
    exact Or.inl (href _ (criticalLeftBoundarySlot_mem_reference ts p j hS hd))
  have hlast := last_circle_of_last_square_not_middle ts d p hp
    (criticalLeftBoundarySlot ts j) hjl hm
  right
  refine ⟨hlast,?_⟩
  have hj0 : 0 < j.val := by
    by_contra hn
    have hz : j.val = 0 := by omega
    have hF := firstBlockStep_of_val_zero p j hz
    have hh := square_first_lt_last d p (fun i => Cactus.encode_index_le_two (ts i))
      (fun i => Cactus.encode_square_not_isolated (ts i)) hp ⟨j,encodedRootRow ts j⟩
    rw [hF.1,hjl] at hh
    exact (lt_irrefl j) hh
  let i : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
  have hij : j.val = i.val+1 := by dsimp only [i]; omega
  have hijlt : i < j := by change i.val < j.val; omega
  have hswap := critical_incoming_swap_eq_previous_right ts i j hij
  by_cases hi : RegularSquare ts p ⟨i,encodedRootRow ts i⟩
  · rcases criticalBoundary_regular_first_or_last ts p i (encodedRootRow ts i) hi with hif | hil
    · by_cases hmr : BlockMiddleCircle p i (Shapes ts i).right
      · obtain ⟨hS,hd⟩ := first_root_outgoing_middle_double_boundary ts d p hp i hif hmr
        left
        rw [hswap]
        exact href _ (criticalRightBoundarySlot_mem_reference ts p i hS hd)
      · have hfirst : circleFirst p ⟨i,(Shapes ts i).right⟩ = i := by
          by_contra hn
          exact hmr ⟨lt_of_le_of_ne (circleFirst_le_block p i _) hn,
            first_square_forces_circle_future d p (fun n => Cactus.encode_index_le_two (ts n))
              hp i _ _ (by rw [criticalBoundary_root_index ts i _ (Or.inr rfl)]; decide) hif⟩
        right
        exact adjacent_first_last_boundary_mate_eq_swap ts W i j hij hfirst hlast _ rfl
    · left
      rw [hswap]
      exact hprior _ hijlt hi hil
  · left
    rw [hswap]
    exact hex _ hi

private theorem raw_known_current_mate {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts)) (c : FourierSlotOccurrence (Shapes us))
    (hac : rawSlot a = rawSlot c) (ha : RawKnownMateEdge ts us W V a) :
    rawSlot (W.mate a) = rawSlot (V.mate c) := by
  obtain ⟨y,hy,_,_,hm⟩ := ha
  have he : y = c := rawSlot_injective us (hy.symm.trans hac)
  simpa only [he] using hm

private theorem raw_known_swap_against_forced {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts)) (c : FourierSlotOccurrence (Shapes us))
    (hac : rawSlot a = rawSlot c)
    (hswap : rawSlot (circleSlotSwap ts a) = rawSlot (circleSlotSwap us c))
    (ha : RawKnownMateEdge ts us W V (circleSlotSwap ts a))
    (hc : V.mate c = circleSlotSwap us c) :
    rawSlot (W.mate a) = rawSlot (V.mate c) := by
  obtain ⟨y,hy,_,_,hm⟩ := ha
  have he : y = circleSlotSwap us c := rawSlot_injective us (hy.symm.trans hswap)
  have hvc : V.mate (circleSlotSwap us c) = c := by rw [← hc,V.mate_involutive]
  have hw : W.mate (circleSlotSwap ts a) = a := by
    apply rawSlot_injective ts
    have hm' : rawSlot (W.mate (circleSlotSwap ts a)) = rawSlot c := by
      simpa only [he,hvc] using hm
    exact hm'.trans hac.symm
  have hwa : W.mate a = circleSlotSwap ts a := by
    have hh := congrArg W.mate hw
    rw [W.mate_involutive] at hh
    exact hh.symm
  rw [hwa,hc]
  exact hswap

/-- Both actual incoming boundary cases complete the common raw entering
image before reading the current source or target tree. Saved reference
and exceptional histories already include their revealed endpoints. -/
theorem raw_incoming_boundary_mates_eq_of_reference_history {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (j : Fin k) (hjp : RegularSquare ts p ⟨j,encodedRootRow ts j⟩)
    (hjq : RegularSquare us q ⟨j,encodedRootRow us j⟩)
    (hjlp : squareLast p ⟨j,encodedRootRow ts j⟩ = j)
    (hjlq : squareLast q ⟨j,encodedRootRow us j⟩ = j)
    (hexP : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → RawKnownMateEdge ts us W V x)
    (hexQ : ∀ y : FourierSlotOccurrence (Shapes us),
      ¬RegularSquare us q (slotSquare us y) → RawKnownMateEdge us ts V W y)
    (hrefP : ∀ x ∈ criticalReferenceSlots p, RawKnownMateEdge ts us W V x)
    (hrefQ : ∀ y ∈ criticalReferenceSlots q, RawKnownMateEdge us ts V W y)
    (hpriorP : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < j →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x) = x.1.1 → RawKnownMateEdge ts us W V x)
    (hpriorQ : ∀ y : FourierSlotOccurrence (Shapes us), y.1.1 < j →
      RegularSquare us q (slotSquare us y) →
      squareLast q (slotSquare us y) = y.1.1 → RawKnownMateEdge us ts V W y) :
    rawSlot (W.mate (criticalLeftBoundarySlot ts j)) =
      rawSlot (V.mate (criticalLeftBoundarySlot us j)) := by
  have hac : rawSlot (criticalLeftBoundarySlot ts j) = rawSlot (criticalLeftBoundarySlot us j) := rfl
  have hswap : rawSlot (circleSlotSwap ts (criticalLeftBoundarySlot ts j)) =
      rawSlot (circleSlotSwap us (criticalLeftBoundarySlot us j)) := by
    have hj0 : 0 < j.val := by
      by_contra hn
      have hz : j.val = 0 := by omega
      have hF := firstBlockStep_of_val_zero p j hz
      have hh := square_first_lt_last d p (fun i => Cactus.encode_index_le_two (ts i))
        (fun i => Cactus.encode_square_not_isolated (ts i)) hp ⟨j,encodedRootRow ts j⟩
      rw [hF.1,hjlp] at hh
      exact (lt_irrefl j) hh
    let i : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
    have hij : j.val = i.val+1 := by dsimp only [i]; omega
    rw [critical_incoming_swap_eq_previous_right ts i j hij,
      critical_incoming_swap_eq_previous_right us i j hij]
    rfl
  rcases incoming_boundary_ready_or_last_swap ts us d hp W V j hjp hjlp hexP hrefP hpriorP with
    hpReady | ⟨hpLast,hpSwap | hpForced⟩
  · exact raw_known_current_mate ts us W V _ _ hac hpReady
  · rcases incoming_boundary_ready_or_last_swap us ts d hq V W j hjq hjlq hexQ hrefQ hpriorQ with
      hqReady | ⟨hqLast,hqSwap | hqForced⟩
    · exact (raw_known_current_mate us ts V W _ _ hac.symm hqReady).symm
    · exact raw_last_circle_mate_forced_by_prior_last_rows ts us W V _ _ hac hswap
        hpLast hqLast hexP hexQ hpriorP hpriorQ hpSwap hqSwap
    · exact raw_known_swap_against_forced ts us W V _ _ hac hswap hpSwap hqForced
  · rcases incoming_boundary_ready_or_last_swap us ts d hq V W j hjq hjlq hexQ hrefQ hpriorQ with
      hqReady | ⟨_,hqSwap | hqForced⟩
    · exact (raw_known_current_mate us ts V W _ _ hac.symm hqReady).symm
    · exact (raw_known_swap_against_forced us ts V W _ _ hac.symm hswap.symm hqSwap hpForced).symm
    · rw [hpForced,hqForced]
      exact hswap

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
