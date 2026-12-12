import graph.horizontal.interval_labels
import Mathlib.Order.Fin.Basic
import graph.sparse

/-!
# Global tail tag alphabet

This module collects the following parts, each in its own section:

- `tail_tags`: The actual S-free injective tail has R*F* tags
- `segmented_tail_tags`: Polynomial F/R alphabets between actual middle steps
- `global_tail_tag_alphabet`: A polynomial full-copy tag alphabet with free source tags
-/

/-! ## `tail_tags` -/

section

/-!
# The actual S-free injective tail has R*F* tags

An adjacent F/R peak shares a genuine square through its reversed graph
isomorphism. The actual injective chain labels prohibit such a square sharing
between tail factors. Therefore F is upward closed on an S-free tail and the
entire tail word is determined by one threshold in Fin (tailLength+1).
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

open BipartiteShape FramedShape

variable {K d m : ℕ} {ts : Fin K → Quantitative.DerivationTree}
  {l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m}
  {start n : ℕ} {hend : start+n+1< K}

theorem IntervalLabeling.no_adjacent_tail_FR (L : IntervalLabeling ts l start n hend)
    (h : overlapMoment d l.pattern≠0) (u r : Fin K)
    (hu : sourceBlock start n hend< u) (hrj : r≤ lastBlock start n hend)
    (hnext : r.val=u.val+1) (hF : FirstBlockStep l.pattern u) (hR : LastBlockStep l.pattern r) : False := by
  have hur : u< r := by change u.val< r.val; omega
  obtain ⟨e,hes,_⟩ := adjacent_F_R_reversed_iso ts d l.pattern h u r hnext hF hR
  have hp : 0<(Cactus.encode (ts u)).toShape.squares := by
    simpa only [FramedShape.toShape_squares,Cactus.encode_squares] using (ts u).cost_pos
  let a : Fin (Cactus.encode (ts u)).toShape.squares := ⟨0,hp⟩
  exact L.tail_square_disjoint u r hu (hur.le.trans hrj) (hu.trans hur) hrj
    (ne_of_lt hur) a (e.square a) (Quotient.exact (hes a).symm)

theorem IntervalLabeling.tail_first_monotone (L : IntervalLabeling ts l start n hend)
    (h : overlapMoment d l.pattern≠0)
    (hNoS : ∀ r, sourceBlock start n hend< r → r≤ lastBlock start n hend →
      FirstBlockStep l.pattern r ∨ LastBlockStep l.pattern r) :
    Monotone (fun t : Fin (n+1) => FirstBlockStep l.pattern (tailBlock start n hend t)) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro t hF
  rcases hNoS (tailBlock start n hend t.succ) (source_lt_tail start n hend t.succ)
    (tail_le_last start n hend t.succ) with hF' | hR'
  · exact hF'
  · exact False.elim (L.no_adjacent_tail_FR h (tailBlock start n hend t.castSucc)
      (tailBlock start n hend t.succ) (source_lt_tail start n hend t.castSucc)
      (tail_le_last start n hend t.succ) (by rfl) hF hR')

/-- One literal threshold describes every F/R tag in the actual S-free tail. -/
theorem IntervalLabeling.SFree_tail_threshold (L : IntervalLabeling ts l start n hend)
    (h : overlapMoment d l.pattern≠0)
    (hNoS : ∀ r, sourceBlock start n hend< r → r≤ lastBlock start n hend →
      FirstBlockStep l.pattern r ∨ LastBlockStep l.pattern r) :
    ∃ cut : Fin (n+2), ∀ t : Fin (n+1),
      (FirstBlockStep l.pattern (tailBlock start n hend t) ↔ cut.val≤ t.val) ∧
      (LastBlockStep l.pattern (tailBlock start n hend t) ↔ t.val< cut.val) := by
  classical
  have hmono := L.tail_first_monotone h hNoS
  let F := Finset.univ.filter (fun t : Fin (n+1) => FirstBlockStep l.pattern (tailBlock start n hend t))
  have hRiff (t : Fin (n+1)) : LastBlockStep l.pattern (tailBlock start n hend t) ↔
      ¬FirstBlockStep l.pattern (tailBlock start n hend t) := by
    constructor
    · intro hR hF
      exact encoded_first_last_disjoint ts d l.pattern h _ ⟨hF,hR⟩
    · intro hnot
      exact (hNoS _ (source_lt_tail start n hend t) (tail_le_last start n hend t)).resolve_left hnot
  by_cases hF : F.Nonempty
  · let t0 := F.min' hF
    have ht0 : FirstBlockStep l.pattern (tailBlock start n hend t0) :=
      (Finset.mem_filter.mp (Finset.min'_mem F hF)).2
    refine ⟨⟨t0.val,by have := t0.isLt; omega⟩,?_⟩
    intro t
    have hfirst : FirstBlockStep l.pattern (tailBlock start n hend t) ↔ t0.val≤ t.val := by
      constructor
      · intro ht
        exact Finset.min'_le F t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
      · intro ht
        exact hmono ht ht0
    constructor
    · exact hfirst
    · rw [hRiff t,hfirst]
      exact Nat.not_le
  · refine ⟨⟨n+1,by omega⟩,?_⟩
    intro t
    have hnF : ¬FirstBlockStep l.pattern (tailBlock start n hend t) := by
      intro ht
      exact hF ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
    constructor
    · constructor
      · exact fun ht => False.elim (hnF ht)
      · intro ht
        have ht' : n+1≤ t.val := ht
        exact False.elim ((Nat.not_le_of_gt t.isLt) ht')
    · constructor
      · intro _
        exact t.isLt
      · intro _
        exact (hRiff t).mpr hnF

/-- The threshold alphabet has only tailLength+1 possibilities. -/
def tailThresholdWord (n : ℕ) (cut : Fin (n+2)) (t : Fin (n+1)) : Bool × Bool :=
  (decide (cut.val≤ t.val),decide (t.val< cut.val))

noncomputable def tailThresholdWords (n : ℕ) : Finset (Fin (n+1) → Bool × Bool) :=
  Finset.univ.image (tailThresholdWord n)

theorem tailThresholdWords_card_le (n : ℕ) : (tailThresholdWords n).card≤ n+2 := by
  unfold tailThresholdWords
  exact (Finset.card_image_le).trans_eq (by simp)

/-- The actual decided F/R word belongs to the threshold alphabet. -/
theorem IntervalLabeling.SFree_tail_word_mem (L : IntervalLabeling ts l start n hend)
    (h : overlapMoment d l.pattern≠0)
    (hNoS : ∀ r, sourceBlock start n hend< r → r≤ lastBlock start n hend →
      FirstBlockStep l.pattern r ∨ LastBlockStep l.pattern r) :
    (fun t : Fin (n+1) =>
      (decide (FirstBlockStep l.pattern (tailBlock start n hend t)),
       decide (LastBlockStep l.pattern (tailBlock start n hend t))))∈tailThresholdWords n := by
  obtain ⟨cut,hcut⟩ := L.SFree_tail_threshold h hNoS
  apply Finset.mem_image.mpr
  refine ⟨cut,Finset.mem_univ _,?_⟩
  funext t
  apply Prod.ext
  · exact decide_eq_decide.mpr (hcut t).1.symm
  · exact decide_eq_decide.mpr (hcut t).2.symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

end

/-! ## `segmented_tail_tags` -/

section

/-!
# Polynomial F/R alphabets between actual middle steps

Fixing the locations of the S steps divides an injective tail into at most
`S.card + 1` runs. An F/R peak cannot occur inside such a run, so one threshold
per run determines every remaining tag. This removes the exponential binary
word factor from collision tails.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
namespace SegmentedTailTags

/-- Number of marked positions up to and including a location. -/
noncomputable def runIndex {n : ℕ} (S : Finset (Fin (n+1))) (t : Fin (n+1)) :
    Fin (S.card+1) :=
  ⟨(S.filter (fun s => s ≤ t)).card,
    Nat.lt_succ_of_le (Finset.card_filter_le S _)⟩

theorem runIndex_monotone {n : ℕ} (S : Finset (Fin (n+1))) :
    Monotone (runIndex S) := by
  intro u v huv
  apply Finset.card_le_card
  intro s hs
  rcases Finset.mem_filter.mp hs with ⟨hs,hst⟩
  exact Finset.mem_filter.mpr ⟨hs,hst.trans huv⟩

theorem not_mem_of_runIndex_eq_of_lt {n : ℕ} (S : Finset (Fin (n+1)))
    {u v : Fin (n+1)} (huv : u < v) (hr : runIndex S u = runIndex S v) :
    v ∉ S := by
  intro hv
  have hsub : S.filter (fun s => s ≤ u) ⊆ S.filter (fun s => s ≤ v) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs,hst⟩
    exact Finset.mem_filter.mpr ⟨hs,hst.trans huv.le⟩
  have hcard : (S.filter (fun s => s ≤ u)).card =
      (S.filter (fun s => s ≤ v)).card := congrArg Fin.val hr
  have heq := Finset.eq_of_subset_of_card_le hsub (Nat.le_of_eq hcard.symm)
  have hmem : v ∈ S.filter (fun s => s ≤ u) :=
    heq.symm ▸ Finset.mem_filter.mpr ⟨hv,le_rfl⟩
  exact (not_le_of_gt huv) (Finset.mem_filter.mp hmem).2

/-- F is upward closed within each run, including runs separated by S steps. -/
theorem first_monotone_on_run {n : ℕ} (S : Finset (Fin (n+1)))
    (F R : Fin (n+1) → Prop)
    (hS : ∀ t, t ∈ S ↔ ¬F t ∧ ¬R t)
    (hNoFR : ∀ t : Fin n, F t.castSucc → R t.succ → False)
    {u v : Fin (n+1)} (huv : u ≤ v) (hr : runIndex S u = runIndex S v)
    (hu : F u) : F v := by
  classical
  have hNoS (t : Fin (n+1)) (ht : t ∉ S) : F t ∨ R t := by
    by_cases hF : F t
    · exact Or.inl hF
    · exact Or.inr (by
        by_contra hR
        exact ht ((hS t).mpr ⟨hF,hR⟩))
  let H (q : Fin (S.card+1)) (t : Fin (n+1)) : Prop :=
    q < runIndex S t ∨ (q = runIndex S t ∧ F t)
  have hmono (q : Fin (S.card+1)) : Monotone (H q) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro t ht
    have hrank := runIndex_monotone S t.castSucc_le_succ
    by_cases hlt : q < runIndex S t.succ
    · exact Or.inl hlt
    · obtain ⟨hq,hF⟩ : q = runIndex S t.castSucc ∧ F t.castSucc := by
        rcases ht with ht | ht
        · exact False.elim (hlt (lt_of_lt_of_le ht hrank))
        · exact ht
      have heq : runIndex S t.castSucc = runIndex S t.succ := by
        apply le_antisymm hrank
        exact (not_lt.mp hlt).trans_eq hq
      have hnS := not_mem_of_runIndex_eq_of_lt S t.castSucc_lt_succ heq
      refine Or.inr ⟨hq.trans heq,?_⟩
      rcases hNoS t.succ hnS with hF' | hR'
      · exact hF'
      · exact False.elim (hNoFR t hF hR')
  have hv := hmono (runIndex S u) huv (Or.inr ⟨rfl,hu⟩)
  rcases hv with hv | hv
  · exact False.elim ((ne_of_lt hv) hr)
  · exact hv.2

/-- There is a threshold for each S-free run. -/
theorem exists_thresholds {n : ℕ} (S : Finset (Fin (n+1)))
    (F R : Fin (n+1) → Prop)
    (hS : ∀ t, t ∈ S ↔ ¬F t ∧ ¬R t)
    (hNoFR : ∀ t : Fin n, F t.castSucc → R t.succ → False) :
    ∃ cut : Fin (S.card+1) → Fin (n+2), ∀ t,
      F t ↔ t ∉ S ∧ (cut (runIndex S t)).val ≤ t.val := by
  classical
  have hex (q : Fin (S.card+1)) : ∃ a : Fin (n+2), ∀ t,
      runIndex S t = q → (F t ↔ a.val ≤ t.val) := by
    let A := Finset.univ.filter (fun t => runIndex S t = q ∧ F t)
    by_cases ha : A.Nonempty
    · let t0 := A.min' ha
      have ht0 : runIndex S t0 = q ∧ F t0 :=
        (Finset.mem_filter.mp (Finset.min'_mem A ha)).2
      refine ⟨⟨t0.val,by have := t0.isLt; omega⟩,?_⟩
      intro t ht
      constructor
      · intro hF
        exact Finset.min'_le A t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hF⟩)
      · intro hle
        exact first_monotone_on_run S F R hS hNoFR hle (ht0.1.trans ht.symm) ht0.2
    · refine ⟨⟨n+1,by omega⟩,?_⟩
      intro t ht
      have hnF : ¬F t := by
        intro hF
        exact ha ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hF⟩⟩
      constructor
      · exact fun hF => False.elim (hnF hF)
      · intro hle
        exact False.elim ((Nat.not_le_of_gt t.isLt) hle)
  choose cut hcut using hex
  refine ⟨cut,?_⟩
  intro t
  constructor
  · intro hF
    exact ⟨fun ht => ((hS t).mp ht).1 hF,(hcut _ t rfl).mp hF⟩
  · intro ht
    exact (hcut _ t rfl).mpr ht.2

noncomputable def thresholdFRWord {n : ℕ} (S : Finset (Fin (n+1)))
    (cut : Fin (S.card+1) → Fin (n+2)) (t : Fin (n+1)) : Bool × Bool :=
  if t ∈ S then (false,false)
  else (decide ((cut (runIndex S t)).val ≤ t.val),
    decide (t.val < (cut (runIndex S t)).val))

noncomputable def thresholdFRWords {n : ℕ} (S : Finset (Fin (n+1))) :
    Finset (Fin (n+1) → Bool × Bool) :=
  Finset.univ.image (thresholdFRWord S)

theorem thresholdFRWords_card_le {n : ℕ} (S : Finset (Fin (n+1))) :
    (thresholdFRWords S).card ≤ (n+2)^(S.card+1) := by
  unfold thresholdFRWords
  exact Finset.card_image_le.trans_eq (by simp)

theorem word_mem_thresholdFRWords {n : ℕ} (S : Finset (Fin (n+1)))
    (F R : Fin (n+1) → Prop)
    (hS : ∀ t, t ∈ S ↔ ¬F t ∧ ¬R t)
    (hDisj : ∀ t, ¬(F t ∧ R t))
    (hNoFR : ∀ t : Fin n, F t.castSucc → R t.succ → False) :
    (fun t => (decide (F t),decide (R t))) ∈ thresholdFRWords S := by
  classical
  obtain ⟨cut,hcut⟩ := exists_thresholds S F R hS hNoFR
  apply Finset.mem_image.mpr
  refine ⟨cut,Finset.mem_univ _,?_⟩
  funext t
  by_cases ht : t ∈ S
  · have hh := (hS t).mp ht
    simp [thresholdFRWord,ht,hh.1,hh.2]
  · have hF : F t ↔ (cut (runIndex S t)).val ≤ t.val := by
      simpa only [ht,not_false_eq_true,true_and] using hcut t
    have hR : R t ↔ t.val < (cut (runIndex S t)).val := by
      have hRF : R t ↔ ¬F t := by
        constructor
        · exact fun hR hF => hDisj t ⟨hF,hR⟩
        · intro hnF
          by_contra hnR
          exact ht ((hS t).mpr ⟨hnF,hnR⟩)
      rw [hRF,hF]
      exact Nat.not_le
    simp only [thresholdFRWord,ht,ite_false]
    exact Prod.ext (decide_eq_decide.mpr hF.symm) (decide_eq_decide.mpr hR.symm)

end SegmentedTailTags

namespace HorizontalInterval

variable {K d m : ℕ} {ts : Fin K → Quantitative.DerivationTree}
  {l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m}
  {start n : ℕ} {hend : start+n+1 < K}

noncomputable def tailMiddlePositions
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m)
    (start n : ℕ) (hend : start+n+1 < K) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun t => MiddleBlockStep l.pattern (tailBlock start n hend t))

/-- The actual tail tags have a polynomial alphabet after fixing their S set. -/
theorem IntervalLabeling.tail_word_mem_segmented_thresholds
    (L : IntervalLabeling ts l start n hend) (h : overlapMoment d l.pattern ≠ 0) :
    (fun t : Fin (n+1) =>
      (decide (FirstBlockStep l.pattern (tailBlock start n hend t)),
       decide (LastBlockStep l.pattern (tailBlock start n hend t)))) ∈
      SegmentedTailTags.thresholdFRWords (tailMiddlePositions l start n hend) := by
  apply SegmentedTailTags.word_mem_thresholdFRWords
  · intro t
    constructor
    · intro ht
      exact (Finset.mem_filter.mp ht).2
    · intro ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
  · intro t
    exact encoded_first_last_disjoint ts d l.pattern h _
  · intro t hF hR
    exact L.no_adjacent_tail_FR h (tailBlock start n hend t.castSucc)
      (tailBlock start n hend t.succ) (source_lt_tail start n hend t.castSucc)
      (tail_le_last start n hend t.succ) (by rfl) hF hR

theorem tail_segmented_thresholds_card_le :
    (SegmentedTailTags.thresholdFRWords (tailMiddlePositions l start n hend)).card ≤
      (n+2)^((tailMiddlePositions l start n hend).card+1) :=
  SegmentedTailTags.thresholdFRWords_card_le _

end HorizontalInterval
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `global_tail_tag_alphabet` -/

section

/-! # A polynomial full-copy tag alphabet with free source tags -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.SegmentedTailTags

abbrev FRTag := Bool × Bool

noncomputable def assembleCopyWords {c n : ℕ} (source : Fin c → FRTag)
    (tail : Fin c → Fin (n+1) → FRTag) (a : Fin (c*(n+2))) : FRTag :=
  let z := finProdFinEquiv.symm a
  Fin.cases (source z.1) (tail z.1) z.2

noncomputable def globalThresholdWords {c n : ℕ} (S : Fin c → Finset (Fin (n+1))) :
    Finset (Fin (c*(n+2)) → FRTag) :=
  Finset.univ.image (fun z : (Fin c → FRTag) ×
      (∀ i : Fin c,{w : Fin (n+1) → FRTag // w ∈ thresholdFRWords (S i)}) =>
    assembleCopyWords z.1 (fun i => (z.2 i).val))

/-- Only the one source tag per copy is free. Every S-free tail run has
one threshold, so no exponential binary word factor remains. -/
theorem globalThresholdWords_card_le {c n : ℕ} (S : Fin c → Finset (Fin (n+1))) :
    (globalThresholdWords S).card ≤ 4^c*(n+2)^((∑ i,(S i).card)+c) := by
  classical
  calc
    _ ≤ Fintype.card ((Fin c → FRTag) ×
        (∀ i : Fin c,{w : Fin (n+1) → FRTag // w ∈ thresholdFRWords (S i)})) :=
      Finset.card_image_le.trans_eq (Finset.card_univ)
    _ = 4^c*∏ i,(thresholdFRWords (S i)).card := by
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
        Fintype.card_pi,Fintype.card_coe,FRTag]
    _ ≤ 4^c*∏ i,(n+2)^((S i).card+1) := by
      apply Nat.mul_le_mul_left
      apply Finset.prod_le_prod
      intro i _
      exact thresholdFRWords_card_le (S i)
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp [Finset.sum_add_distrib]

/-- Membership reconstructs the literal global word from its one source
restriction and its actual tail restriction in every copy. -/
theorem word_mem_globalThresholdWords {c n : ℕ} (S : Fin c → Finset (Fin (n+1)))
    (W : Fin (c*(n+2)) → FRTag)
    (htail : ∀ i : Fin c,(fun j : Fin (n+1) => W (finProdFinEquiv (i,j.succ))) ∈
      thresholdFRWords (S i)) : W ∈ globalThresholdWords S := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨((fun i => W (finProdFinEquiv (i,0))),
    (fun i => ⟨(fun j => W (finProdFinEquiv (i,j.succ))),htail i⟩)),Finset.mem_univ _,?_⟩
  funext a
  let z : Fin c × Fin (n+2) := finProdFinEquiv.symm a
  have hz : finProdFinEquiv z=a := finProdFinEquiv.apply_symm_apply a
  change Fin.cases (W (finProdFinEquiv (z.1,0)))
    (fun j => W (finProdFinEquiv (z.1,j.succ))) z.2=W a
  have hlocal : Fin.cases (W (finProdFinEquiv (z.1,0)))
      (fun j => W (finProdFinEquiv (z.1,j.succ))) z.2=
      W (finProdFinEquiv (z.1,z.2)) := by
    refine Fin.cases ?_ (fun j => ?_) z.2 <;> rfl
  exact hlocal.trans (congrArg W hz)

noncomputable def copyTailPositions {c n : ℕ} (S : Finset (Fin (c*(n+2))))
    (i : Fin c) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun j => finProdFinEquiv (i,j.succ) ∈ S)

theorem sum_copyTailPositions_card_le {c n : ℕ} (S : Finset (Fin (c*(n+2)))) :
    (∑ i,(copyTailPositions S i).card) ≤ S.card := by
  classical
  let A := Finset.univ.sigma (copyTailPositions S)
  let f : (Σ i : Fin c,Fin (n+1)) → Fin (c*(n+2)) :=
    fun z => finProdFinEquiv (z.1,z.2.succ)
  have hf : Function.Injective f := by
    intro a b hab
    have hp : (a.1,a.2.succ)=(b.1,b.2.succ) := finProdFinEquiv.injective hab
    have hfst : a.1=b.1 := congrArg Prod.fst hp
    cases a with
    | mk i a =>
      cases b with
      | mk j b =>
        dsimp only at hfst
        subst j
        have hs : a.succ=b.succ := congrArg Prod.snd hp
        have ha : a=b := Fin.succ_injective _ hs
        cases ha
        rfl
  calc
    _ = A.card := (Finset.card_sigma _ _).symm
    _ = (A.image f).card := (Finset.card_image_of_injective A hf).symm
    _ ≤ S.card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).2

/-- The local middle-step fiber sum costs no more than the original S set. -/
theorem globalThresholdWords_copyTailPositions_card_le {c n : ℕ}
    (S : Finset (Fin (c*(n+2)))) :
    (globalThresholdWords (copyTailPositions S)).card ≤ 4^c*(n+2)^(S.card+c) := by
  exact (globalThresholdWords_card_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (Nat.add_le_add_right (sum_copyTailPositions_card_le S) c)))

end EllipsoidFitting.Graph.OriginalEstimatesProof.SegmentedTailTags

end
