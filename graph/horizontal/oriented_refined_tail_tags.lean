import graph.overlap.reflection_steps
import graph.horizontal.interval_labels
import graph.horizontal.refined_tail_tags

/-!
# Oriented refined tail tags

This module collects the following parts, each in its own section:

- `mirrored_interval_gap`: Actual source-at-right collision intervals force an original S step
- `oriented_refined_tail_tags`: The chronological tail alphabet for both actual endpoint orientations
-/

/-! ## `mirrored_interval_gap` -/

section

/-!
# Actual source-at-right collision intervals force an original S step

Transpose copies are treated by reversing the complete original trace with
its genuine transported Wick witness. The obtained S step is translated
back to its actual original chronological block.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

open HorizontalInterval

noncomputable def labeling {K d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) :
    TraceOccurrenceLabeling (CorePhysical.Shapes (reverseTrees ts)) d m where
  square a := l.square (squareEquiv ts a)
  circle a := l.circle (circleEquiv ts a)
  square_injective i a b h := (mirrorIso ts i).square.injective
    (l.square_injective i.rev h)
  circle_injective i a b h := (mirrorIso ts i).circle.injective
    (l.circle_injective i.rev h)
  trace_boundary i := by
    change l.circle ⟨i.rev,(mirrorIso ts i).circle (CorePhysical.Shapes (reverseTrees ts) i).right⟩=
      l.circle ⟨(nextIndex i).rev,(mirrorIso ts (nextIndex i)).circle
        (CorePhysical.Shapes (reverseTrees ts) (nextIndex i)).left⟩
    rw [(mirrorIso ts i).right,(mirrorIso ts (nextIndex i)).left]
    have h := l.trace_boundary (nextIndex i).rev
    rw [nextIndex_rev_nextIndex] at h
    exact h.symm

@[simp] theorem labeling_pattern {K d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) :
    (labeling ts l).pattern=reflected ts l.pattern := rfl

@[simp] theorem slotEquiv_symm_block {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :
    ((slotEquiv ts).symm a).1.1=a.1.1.rev := by
  have h := slotEquiv_block ts ((slotEquiv ts).symm a)
  rw [Equiv.apply_symm_apply] at h
  simpa only [Fin.rev_rev] using (congrArg Fin.rev h).symm

theorem witness_mate_original_block {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (CorePhysical.Shapes ts)) :
    ((witness ts W).mate ((slotEquiv ts).symm a)).1.1=(W.mate a).1.1.rev := by
  have h := congrArg (fun b => b.1.1) (witness_mate ts W ((slotEquiv ts).symm a))
  rw [slotEquiv_block,Equiv.apply_symm_apply] at h
  simpa only [Fin.rev_rev] using congrArg Fin.rev h

/-- The actual nonfresh, nonbacktracking or externally paired centered
transpose sector has an actual S step in its original source-at-right interval. -/
theorem actual_mirrored_interval_has_S {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (W : OverlapWickWitness l.pattern)
    (start n : ℕ) (hend : start+n+1 < K)
    (L : IntervalLabeling (reverseTrees ts) (labeling ts l) start n hend)
    (hnonfresh : ¬L.labels.Fresh)
    (hsupported : ¬L.labels.BacktracksHead ∨
      ∃ a : FourierSlotOccurrence (CorePhysical.Shapes ts),
        (a.1.1=(sourceBlock start n hend).rev ∨ a.1.1=(firstBlock start n hend).rev) ∧
          (W.mate a).1.1≠(sourceBlock start n hend).rev ∧
          (W.mate a).1.1≠(firstBlock start n hend).rev) :
    ∃ s : Fin K,(lastBlock start n hend).rev ≤ s ∧
      s ≤ (sourceBlock start n hend).rev ∧ MiddleBlockStep l.pattern s := by
  let W' : OverlapWickWitness (labeling ts l).pattern := witness ts W
  have h0 : overlapMoment d (labeling ts l).pattern≠0 :=
    overlapMoment_reflected_ne_zero ts hd W
  have hsupp : ¬L.labels.BacktracksHead ∨
      ∃ a : FourierSlotOccurrence (CorePhysical.Shapes (reverseTrees ts)),
        (a.1.1=sourceBlock start n hend ∨ a.1.1=firstBlock start n hend) ∧
          (W'.mate a).1.1≠sourceBlock start n hend ∧
          (W'.mate a).1.1≠firstBlock start n hend := by
    rcases hsupported with h | ⟨a,ha,hs,hf⟩
    · exact Or.inl h
    · right
      refine ⟨(slotEquiv ts).symm a,?_,?_,?_⟩
      · rw [slotEquiv_symm_block]
        rcases ha with h | h <;> simp only [h,Fin.rev_rev] <;> tauto
      · change ((witness ts W).mate ((slotEquiv ts).symm a)).1.1≠sourceBlock start n hend
        rw [witness_mate_original_block]
        intro he
        apply hs
        simpa only [Fin.rev_rev] using congrArg Fin.rev he
      · change ((witness ts W).mate ((slotEquiv ts).symm a)).1.1≠firstBlock start n hend
        rw [witness_mate_original_block]
        intro he
        apply hf
        simpa only [Fin.rev_rev] using congrArg Fin.rev he
  obtain ⟨s,his,hsj,hS⟩ := L.nonfresh_supported_has_S h0 W' hnonfresh hsupp
  refine ⟨s.rev,Fin.rev_le_rev.mpr hsj,Fin.rev_le_rev.mpr his,?_⟩
  exact (middleBlock_iff ts l.pattern s).mp hS

end EllipsoidFitting.Graph.OriginalEstimatesProof.TraceReflection

end

/-! ## `oriented_refined_tail_tags` -/

section

/-! # The chronological tail alphabet for both actual endpoint orientations -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open BipartiteShape FramedShape SegmentedTailTags HorizontalInterval

/-- Adjacent F/R cannot occur on any chronological family of square-disjoint
original blocks, including a refined quotient with no finite labeling. -/
theorem chronological_tail_word_mem_thresholds {K n d : ℕ}
    (ts : Fin K → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (tail : Fin (n+1) → Fin K)
    (hnext : ∀ t : Fin n,(tail t.succ).val=(tail t.castSucc).val+1)
    (hdisj : ∀ t u : Fin (n+1),t ≠ u →
      ∀ (a : Fin (CorePhysical.Shapes ts (tail t)).squares)
        (b : Fin (CorePhysical.Shapes ts (tail u)).squares),
        ¬p.square.r ⟨tail t,a⟩ ⟨tail u,b⟩) :
    (fun t => (decide (FirstBlockStep p (tail t)),decide (LastBlockStep p (tail t)))) ∈
      thresholdFRWords (Finset.univ.filter (fun t => MiddleBlockStep p (tail t))) := by
  apply word_mem_thresholdFRWords
  · intro t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · intro t
    exact encoded_first_last_disjoint ts d p hp _
  · intro t hF hR
    obtain ⟨e,hes,_⟩ := adjacent_F_R_reversed_iso ts d p hp (tail t.castSucc) (tail t.succ)
      (hnext t) hF hR
    have hpos : 0 < (CorePhysical.Shapes ts (tail t.castSucc)).squares := by
      simpa only [CorePhysical.Shapes,FramedShape.toShape_squares,Cactus.encode_squares]
        using (ts (tail t.castSucc)).cost_pos
    let a : Fin (CorePhysical.Shapes ts (tail t.castSucc)).squares := ⟨0,hpos⟩
    exact hdisj t.castSucc t.succ (by intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at this; omega)
      a (e.square a) (Quotient.exact (hes a).symm)

namespace TraceReflection

@[simp] theorem squareEquiv_block {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (a : SquareOccurrence (CorePhysical.Shapes (reverseTrees ts))) : (squareEquiv ts a).1=a.1.rev := rfl

@[simp] theorem squareEquiv_symm_block {K : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (a : SquareOccurrence (CorePhysical.Shapes ts)) : ((squareEquiv ts).symm a).1=a.1.rev := by
  have h := squareEquiv_block ts ((squareEquiv ts).symm a)
  rw [Equiv.apply_symm_apply] at h
  simpa only [Fin.rev_rev] using (congrArg Fin.rev h).symm

/-- The native order of the mirrored injective tail is still chronological. -/
def mirroredTailBlock {K : ℕ} (start n : ℕ) (hend : start+n+1 < K)
    (t : Fin (n+1)) : Fin K := (tailBlock start n hend t.rev).rev

theorem mirroredTailBlock_next {K : ℕ} (start n : ℕ) (hend : start+n+1 < K)
    (t : Fin n) : (mirroredTailBlock start n hend t.succ).val=
      (mirroredTailBlock start n hend t.castSucc).val+1 := by
  change K-(start+1+((n+1)-(t.val+1+1))+1)=
    K-(start+1+((n+1)-(t.val+1))+1)+1
  have ht := t.isLt
  omega

end TraceReflection
namespace HorizontalInterval
open TraceReflection

/-- Refinement preserves the actual mirrored chain's square separation.
The tags themselves are never reflected or permuted. -/
theorem IntervalLabeling.mirrored_refined_tail_square_disjoint {K d m : ℕ}
    {ts : Fin K → Quantitative.DerivationTree} {l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m}
    {start n : ℕ} {hend : start+n+1 < K}
    (L : IntervalLabeling (reverseTrees ts) (labeling ts l) start n hend)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts))
    (href : ∀ a b,p.square.r a b → l.pattern.square.r a b)
    (t u : Fin (n+1)) (htu : t ≠ u)
    (a : Fin (CorePhysical.Shapes ts (mirroredTailBlock start n hend t)).squares)
    (b : Fin (CorePhysical.Shapes ts (mirroredTailBlock start n hend u)).squares) :
    ¬p.square.r ⟨mirroredTailBlock start n hend t,a⟩ ⟨mirroredTailBlock start n hend u,b⟩ := by
  intro h
  let a' := (squareEquiv ts).symm ⟨mirroredTailBlock start n hend t,a⟩
  let b' := (squareEquiv ts).symm ⟨mirroredTailBlock start n hend u,b⟩
  have ha : a'.1=tailBlock start n hend t.rev := by
    simp only [a',squareEquiv_symm_block,mirroredTailBlock,Fin.rev_rev]
  have hb : b'.1=tailBlock start n hend u.rev := by
    simp only [b',squareEquiv_symm_block,mirroredTailBlock,Fin.rev_rev]
  have hab : a'.1 ≠ b'.1 := by
    intro he
    rw [ha,hb] at he
    have he' : t.rev.val=u.rev.val := by
      have hv := congrArg Fin.val he
      change start+1+t.rev.val=start+1+u.rev.val at hv
      omega
    have her : t.rev=u.rev := Fin.ext he'
    apply htu
    simpa only [Fin.rev_rev] using congrArg Fin.rev her
  have hrel : (labeling ts l).pattern.square.r a' b' := by
    change l.pattern.square.r (squareEquiv ts a') (squareEquiv ts b')
    simpa only [a',b',Equiv.apply_symm_apply] using href _ _ h
  exact L.tail_square_disjoint a'.1 b'.1
    (ha.symm ▸ source_lt_tail start n hend t.rev) (ha.symm ▸ tail_le_last start n hend t.rev)
    (hb.symm ▸ source_lt_tail start n hend u.rev) (hb.symm ▸ tail_le_last start n hend u.rev)
    hab a'.2 b'.2 hrel

theorem IntervalLabeling.mirrored_refined_tail_word_mem_thresholds {K d m d' : ℕ}
    {ts : Fin K → Quantitative.DerivationTree} {l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m}
    {start n : ℕ} {hend : start+n+1 < K}
    (L : IntervalLabeling (reverseTrees ts) (labeling ts l) start n hend)
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (hp : overlapMoment d' p ≠ 0)
    (href : ∀ a b,p.square.r a b → l.pattern.square.r a b) :
    (fun t => (decide (FirstBlockStep p (mirroredTailBlock start n hend t)),
      decide (LastBlockStep p (mirroredTailBlock start n hend t)))) ∈
      thresholdFRWords (Finset.univ.filter (fun t => MiddleBlockStep p (mirroredTailBlock start n hend t))) := by
  exact chronological_tail_word_mem_thresholds ts p hp _ (mirroredTailBlock_next start n hend)
    (L.mirrored_refined_tail_square_disjoint p href)

end HorizontalInterval
end EllipsoidFitting.Graph.OriginalEstimatesProof

end
