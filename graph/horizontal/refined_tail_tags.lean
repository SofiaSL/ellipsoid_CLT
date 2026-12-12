import graph.horizontal.global_tail_tag_alphabet

/-!
# Refined tail tags

This module collects the following parts, each in its own section:

- `oriented_tail_tag_alphabet`: The polynomial tag alphabet when a known copy source is at either end
- `refined_tail_tags`: Generated quotient tails inherit the actual no-peak geometry
-/

/-! ## `oriented_tail_tag_alphabet` -/

section

/-!
# The polynomial tag alphabet when a known copy source is at either end

All tags are chronological FIRST/LAST tags of the one actual global pattern.
The known orientation changes only which endpoint is encoded freely and
which contiguous tail restriction uses the threshold alphabet.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.SegmentedTailTags

def sourcePosition (n : ℕ) (flip : Bool) : Fin (n+2) :=
  if flip then Fin.last (n+1) else 0

def tailPosition {n : ℕ} (flip : Bool) (t : Fin (n+1)) : Fin (n+2) :=
  if flip then t.castSucc else t.succ

noncomputable def assembleOrientedCopyWords {c n : ℕ} (flip : Fin c → Bool)
    (source : Fin c → FRTag) (tail : Fin c → Fin (n+1) → FRTag)
    (a : Fin (c*(n+2))) : FRTag :=
  let z := finProdFinEquiv.symm a
  if flip z.1 then Fin.lastCases (source z.1) (tail z.1) z.2
  else Fin.cases (source z.1) (tail z.1) z.2

noncomputable def orientedGlobalThresholdWords {c n : ℕ} (flip : Fin c → Bool)
    (S : Fin c → Finset (Fin (n+1))) : Finset (Fin (c*(n+2)) → FRTag) :=
  Finset.univ.image (fun z : (Fin c → FRTag) ×
      (∀ i : Fin c,{w : Fin (n+1) → FRTag // w ∈ thresholdFRWords (S i)}) =>
    assembleOrientedCopyWords flip z.1 (fun i => (z.2 i).val))

theorem orientedGlobalThresholdWords_card_le {c n : ℕ} (flip : Fin c → Bool)
    (S : Fin c → Finset (Fin (n+1))) :
    (orientedGlobalThresholdWords flip S).card ≤ 4^c*(n+2)^((∑ i,(S i).card)+c) := by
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

theorem word_mem_orientedGlobalThresholdWords {c n : ℕ} (flip : Fin c → Bool)
    (S : Fin c → Finset (Fin (n+1))) (W : Fin (c*(n+2)) → FRTag)
    (htail : ∀ i : Fin c,(fun j : Fin (n+1) =>
        W (finProdFinEquiv (i,tailPosition (flip i) j))) ∈ thresholdFRWords (S i)) :
    W ∈ orientedGlobalThresholdWords flip S := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨((fun i => W (finProdFinEquiv (i,sourcePosition n (flip i)))),
    (fun i => ⟨(fun j => W (finProdFinEquiv (i,tailPosition (flip i) j))),htail i⟩)),
    Finset.mem_univ _,?_⟩
  funext a
  let z : Fin c × Fin (n+2) := finProdFinEquiv.symm a
  have hz : finProdFinEquiv z=a := finProdFinEquiv.apply_symm_apply a
  have hlocal :
      (if flip z.1 then
        Fin.lastCases (W (finProdFinEquiv (z.1,sourcePosition n (flip z.1))))
          (fun j => W (finProdFinEquiv (z.1,tailPosition (flip z.1) j))) z.2
      else Fin.cases (W (finProdFinEquiv (z.1,sourcePosition n (flip z.1))))
          (fun j => W (finProdFinEquiv (z.1,tailPosition (flip z.1) j))) z.2)=
        W (finProdFinEquiv (z.1,z.2)) := by
    cases hf : flip z.1
    · simp only [Bool.false_eq_true,ite_false,sourcePosition,tailPosition]
      refine Fin.cases ?_ (fun j => ?_) z.2 <;> rfl
    · simp only [ite_true,sourcePosition,tailPosition]
      refine Fin.lastCases ?_ (fun j => ?_) z.2 <;> simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
  exact hlocal.trans (congrArg W hz)

noncomputable def orientedCopyTailPositions {c n : ℕ} (flip : Fin c → Bool)
    (S : Finset (Fin (c*(n+2)))) (i : Fin c) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun j => finProdFinEquiv (i,tailPosition (flip i) j) ∈ S)

theorem sum_orientedCopyTailPositions_card_le {c n : ℕ} (flip : Fin c → Bool)
    (S : Finset (Fin (c*(n+2)))) :
    (∑ i,(orientedCopyTailPositions flip S i).card) ≤ S.card := by
  classical
  let A := Finset.univ.sigma (orientedCopyTailPositions flip S)
  let f : (Σ i : Fin c,Fin (n+1)) → Fin (c*(n+2)) :=
    fun z => finProdFinEquiv (z.1,tailPosition (flip z.1) z.2)
  have hf : Function.Injective f := by
    intro a b hab
    have hp : (a.1,tailPosition (flip a.1) a.2)=(b.1,tailPosition (flip b.1) b.2) :=
      finProdFinEquiv.injective hab
    have hfst : a.1=b.1 := congrArg Prod.fst hp
    cases a with
    | mk i a =>
      cases b with
      | mk j b =>
        dsimp only at hfst
        subst j
        have hs : tailPosition (flip i) a=tailPosition (flip i) b := congrArg Prod.snd hp
        have ha : a=b := by
          cases hi : flip i
          · exact Fin.succ_injective _ (by simpa only [tailPosition,hi,Bool.false_eq_true,ite_false] using hs)
          · exact Fin.castSucc_injective _ (by simpa only [tailPosition,hi,ite_true] using hs)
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

theorem orientedGlobalThresholdWords_copyTailPositions_card_le {c n : ℕ}
    (flip : Fin c → Bool) (S : Finset (Fin (c*(n+2)))) :
    (orientedGlobalThresholdWords flip (orientedCopyTailPositions flip S)).card ≤
      4^c*(n+2)^(S.card+c) := by
  exact (orientedGlobalThresholdWords_card_le _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (Nat.add_le_add_right (sum_orientedCopyTailPositions_card_le flip S) c)))

end EllipsoidFitting.Graph.OriginalEstimatesProof.SegmentedTailTags

end

/-! ## `refined_tail_tags` -/

section

/-!
# Generated quotient tails inherit the actual no-peak geometry

Only square-refinement into the actual original labeling is needed. Thus
this applies to generated minimal Wick quotients even when their vertex
classes exceed the original finite label pools.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

open BipartiteShape FramedShape SegmentedTailTags

variable {K d m : ℕ} {ts : Fin K → Quantitative.DerivationTree}
  {l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m}
  {start n : ℕ} {hend : start+n+1 < K}

theorem IntervalLabeling.refined_no_adjacent_tail_FR
    (L : IntervalLabeling ts l start n hend)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    {d' : ℕ} (hp : overlapMoment d' p ≠ 0)
    (href : ∀ a b,p.square.r a b → l.pattern.square.r a b)
    (u r : Fin K) (hu : sourceBlock start n hend < u)
    (hr : r ≤ lastBlock start n hend) (hnext : r.val=u.val+1)
    (hF : FirstBlockStep p u) (hR : LastBlockStep p r) : False := by
  have hur : u < r := by change u.val < r.val; omega
  obtain ⟨e,hes,_⟩ := adjacent_F_R_reversed_iso ts d' p hp u r hnext hF hR
  have hpos : 0 < (Cactus.encode (ts u)).toShape.squares := by
    simpa only [FramedShape.toShape_squares,Cactus.encode_squares] using (ts u).cost_pos
  let a : Fin (Cactus.encode (ts u)).toShape.squares := ⟨0,hpos⟩
  exact L.tail_square_disjoint u r hu (hur.le.trans hr) (hu.trans hur) hr
    (ne_of_lt hur) a (e.square a) (href _ _ (Quotient.exact (hes a).symm))

noncomputable def patternTailMiddlePositions
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (start n : ℕ) (hend : start+n+1 < K) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun t => MiddleBlockStep p (tailBlock start n hend t))

/-- The actual minimal quotient uses the same polynomial run alphabet,
without assuming that it has an original-dimension finite labeling. -/
theorem IntervalLabeling.refined_tail_word_mem_segmented_thresholds
    (L : IntervalLabeling ts l start n hend)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    {d' : ℕ} (hp : overlapMoment d' p ≠ 0)
    (href : ∀ a b,p.square.r a b → l.pattern.square.r a b) :
    (fun t : Fin (n+1) =>
      (decide (FirstBlockStep p (tailBlock start n hend t)),
       decide (LastBlockStep p (tailBlock start n hend t)))) ∈
      thresholdFRWords (patternTailMiddlePositions p start n hend) := by
  apply word_mem_thresholdFRWords
  · intro t
    constructor
    · intro ht
      exact (Finset.mem_filter.mp ht).2
    · intro ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
  · intro t
    exact encoded_first_last_disjoint ts d' p hp _
  · intro t hF hR
    exact L.refined_no_adjacent_tail_FR p hp href (tailBlock start n hend t.castSucc)
      (tailBlock start n hend t.succ) (source_lt_tail start n hend t.castSucc)
      (tail_le_last start n hend t.succ) (by rfl) hF hR

end EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

end
