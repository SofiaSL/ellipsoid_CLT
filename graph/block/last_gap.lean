import graph.block.peak_existence

/-!
# Last-appearance witnesses for strict containing R receivers

The latest earlier reuse of an R block is the time-reversed counterpart of
the first later reuse of an F block. Partial reuse produces an actual middle
separator whose vertex has last appearance in the R receiver. A strict-size
containing receiver cannot be completely reused at that latest earlier time.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- No target coordinate is used strictly between the earlier time and its
R receiver. The target graph, rather than the earlier graph, is quantified. -/
def NoIntermediateTargetReuse {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) : Prop :=
  ∀ t, i < t → t < j → ∀ b e, 0 < (τ j).index b e →
    ¬CoordinateReusedAt p j b e t

/-- A real middle vertex at the charge time ends in the specified receiver. -/
def LastGapWitness {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (j i : Fin k) : Prop :=
  (∃ b : Fin (τ i).squares, squareLast p ⟨i, b⟩ = j ∧ BlockMiddleSquare p i b) ∨
  (∃ e : Fin (τ i).circles, circleLast p ⟨i, e⟩ = j ∧ BlockMiddleCircle p i e)

/-- At an F block only its incoming boundary can be a middle vertex. -/
theorem firstBlock_middle_weight_le_one {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hF : FirstBlockStep p i) :
    2 * (middleSquares p i).card + (middleCircles p i).card ≤ 1 := by
  classical
  have hs : middleSquares p i = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro b _ hb
    have hm := hb.1
    rw [hF.1 b] at hm
    exact (lt_irrefl i) hm
  have hc : middleCircles p i ⊆ {(τ i).left} := by
    intro e he
    have hm := (Finset.mem_filter.mp he).2
    by_cases hel : e = (τ i).left
    · exact Finset.mem_singleton.mpr hel
    · have hf := hm.1
      rw [hF.2 e hel] at hf
      exact False.elim ((lt_irrefl i) hf)
  have hh := Finset.card_le_card hc
  rw [hs]
  simp only [Finset.card_empty, mul_zero, zero_add]
  simpa only [Finset.card_singleton] using hh

/-- A coordinate missing at the latest earlier reuse must occur before it. -/
theorem unreused_target_coordinate_occurs_earlier {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i j : Fin k) (hR : LastBlockStep p j) (_hij : i < j)
    (hmin : NoIntermediateTargetReuse p i j)
    (b : Fin (τ j).squares) (e : Fin (τ j).circles)
    (he : 0 < (τ j).index b e) (hn : ¬CoordinateReusedAt p j b e i) :
    ∃ t, t < i ∧ CoordinateReusedAt p j b e t := by
  obtain ⟨t, htj, ht⟩ := active_coordinate_repeats d p hindex h j b e he
  obtain ⟨b', e', he', hbs, hcs⟩ := ht
  have hlast := le_lastAppearance p.square Sigma.fst
    (⟨t, b'⟩ : SquareOccurrence τ)
  have heq : squareLast p ⟨t, b'⟩ = squareLast p ⟨j, b⟩ :=
    congrArg (lastAppearance p.square Sigma.fst) hbs
  change t ≤ squareLast p ⟨t, b'⟩ at hlast
  rw [heq, hR.1 b] at hlast
  have htjlt : t < j := lt_of_le_of_ne hlast htj
  have hreused : CoordinateReusedAt p j b e t := ⟨b', e', he', hbs, hcs⟩
  have hnotgt : ¬i < t := fun hit => hmin t hit htjlt b e he hreused
  have hne : t ≠ i := by
    intro hti
    subst t
    exact hn hreused
  exact ⟨t, lt_of_le_of_ne (le_of_not_gt hnotgt) hne, hreused⟩

private theorem lastGap_mixed_square_transfers {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i j : Fin k) (hR : LastBlockStep p j) (hij : i < j)
    (hmin : NoIntermediateTargetReuse p i j) (b : Fin (τ j).squares)
    (hm : CactusSeparatorProof.SquareMixed (τ j)
      (fun b e => decide (CoordinateReusedAt p j b e i)) b) :
    ∃ b' : Fin (τ i).squares,
      Quotient.mk p.square ⟨i, b'⟩ = Quotient.mk p.square ⟨j, b⟩ ∧
      BlockMiddleSquare p i b' := by
  classical
  obtain ⟨r, blue, _, hblue, hr, hn⟩ := mixed_decide_red_blue _ _ hm
  obtain ⟨b', e', _, hbs, _⟩ := hr
  obtain ⟨t, hti, b'', e'', _, hb'', _⟩ :=
    unreused_target_coordinate_occurs_earlier d p hindex h i j hR hij hmin b blue hblue hn
  refine ⟨b', hbs, ?_⟩
  have hlast : squareLast p ⟨i, b'⟩ = j := by
    change lastAppearance p.square Sigma.fst (Quotient.mk p.square ⟨i, b'⟩) = j
    rw [hbs]
    exact hR.1 b
  have hfirst := firstAppearance_le p.square Sigma.fst
    (⟨t, b''⟩ : SquareOccurrence τ)
  have heq : squareFirst p ⟨t, b''⟩ = squareFirst p ⟨i, b'⟩ :=
    congrArg (firstAppearance p.square Sigma.fst) (hb''.trans hbs.symm)
  change squareFirst p ⟨t, b''⟩ ≤ t at hfirst
  rw [heq] at hfirst
  exact ⟨hfirst.trans_lt hti, by rw [hlast]; exact hij⟩

private theorem lastGap_mixed_circle_transfers {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i j : Fin k) (hR : LastBlockStep p j) (hij : i < j)
    (hmin : NoIntermediateTargetReuse p i j) (e : Fin (τ j).circles)
    (hm : CactusSeparatorProof.CircleMixed (τ j)
      (fun b e => decide (CoordinateReusedAt p j b e i)) e) :
    ∃ e' : Fin (τ i).circles,
      Quotient.mk p.circle ⟨i, e'⟩ = Quotient.mk p.circle ⟨j, e⟩ ∧
      BlockMiddleCircle p i e' := by
  classical
  obtain ⟨r, blue, _, hblue, hr, hn⟩ := mixed_decide_red_blue _ _ hm
  obtain ⟨b', e', _, _, hcs⟩ := hr
  obtain ⟨t, hti, b'', e'', _, _, hc''⟩ :=
    unreused_target_coordinate_occurs_earlier d p hindex h i j hR hij hmin blue e hblue hn
  refine ⟨e', hcs, ?_⟩
  have hlast := block_le_circleLast p j e
  have hlast_eq : circleLast p ⟨j, e⟩ = circleLast p ⟨i, e'⟩ :=
    congrArg (lastAppearance p.circle Sigma.fst) hcs.symm
  rw [hlast_eq] at hlast
  have hfirst := circleFirst_le_block p t e''
  have heq : circleFirst p ⟨t, e''⟩ = circleFirst p ⟨i, e'⟩ :=
    congrArg (firstAppearance p.circle Sigma.fst) (hc''.trans hcs.symm)
  rw [heq] at hfirst
  exact ⟨hfirst.trans_lt hti, hij.trans_le hlast⟩

/-- Partial latest earlier reuse of an actual R block has a middle separator
and a witness whose actual last appearance is that R receiver. -/
theorem partial_latest_reuse_has_gap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hR : LastBlockStep p j)
    (hij : i < j) (hmin : NoIntermediateTargetReuse p i j)
    (hsome : ∃ b e, 0 < (Cactus.encode (ts j)).toShape.index b e ∧
      CoordinateReusedAt p j b e i)
    (hmiss : ∃ b e, 0 < (Cactus.encode (ts j)).toShape.index b e ∧
      ¬CoordinateReusedAt p j b e i) :
    2 * (middleSquares p i).card + (middleCircles p i).card ≥ 2 ∧
      LastGapWitness p j i := by
  classical
  let color (b : Fin (Cactus.encode (ts j)).toShape.squares)
      (e : Fin (Cactus.encode (ts j)).toShape.circles) : Bool :=
    decide (CoordinateReusedAt p j b e i)
  have hindex : ∀ t b e, (Cactus.encode (ts t)).toShape.index b e ≤ 2 :=
    fun t => Cactus.encode_index_le_two (ts t)
  obtain ⟨br, er, hred, hr⟩ := hsome
  obtain ⟨bb, eb, hblue, hb⟩ := hmiss
  have hcolor : ∃ s b u c,
      0 < (Cactus.encode (ts j)).toShape.index s b ∧
      0 < (Cactus.encode (ts j)).toShape.index u c ∧ color s b ≠ color u c := by
    refine ⟨br, er, bb, eb, hred, hblue, ?_⟩
    intro heq
    exact hb ((decide_eq_decide.mp heq).mp hr)
  let S := Finset.univ.filter (CactusSeparatorProof.SquareMixed
    (Cactus.encode (ts j)).toShape color)
  let T := Finset.univ.filter (CactusSeparatorProof.CircleMixed
    (Cactus.encode (ts j)).toShape color)
  have hsep : 2 * S.card + T.card ≥ 2 :=
    CactusSeparatorProof.cactus_two_color_separator (ts j) color hcolor
  have hsq (b) (hb : b ∈ S) := lastGap_mixed_square_transfers d p hindex h i j hR hij hmin b
    (Finset.mem_filter.mp hb).2
  have hci (e) (he : e ∈ T) := lastGap_mixed_circle_transfers d p hindex h i j hR hij hmin e
    (Finset.mem_filter.mp he).2
  have hsq_card : S.card ≤ (middleSquares p i).card := by
    apply finite_card_le_of_matching S (middleSquares p i)
      (fun b => Quotient.mk p.square ⟨j, b⟩) (fun b => Quotient.mk p.square ⟨i, b⟩)
    · intro a b hab
      exact p.square_injective j a b (Quotient.exact hab)
    · intro b hb
      obtain ⟨b', heq, hmid⟩ := hsq b hb
      exact ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩, heq⟩
  have hci_card : T.card ≤ (middleCircles p i).card := by
    apply finite_card_le_of_matching T (middleCircles p i)
      (fun e => Quotient.mk p.circle ⟨j, e⟩) (fun e => Quotient.mk p.circle ⟨i, e⟩)
    · intro a b hab
      exact p.circle_injective j a b (Quotient.exact hab)
    · intro e he
      obtain ⟨e', heq, hmid⟩ := hci e he
      exact ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩, heq⟩
  refine ⟨by omega, ?_⟩
  by_cases hs : S.Nonempty
  · obtain ⟨b, hb⟩ := hs
    obtain ⟨b', heq, hmid⟩ := hsq b hb
    left
    refine ⟨b', ?_, hmid⟩
    change lastAppearance p.square Sigma.fst (Quotient.mk p.square ⟨i, b'⟩) = j
    rw [heq]
    exact hR.1 b
  · have hS : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs)
    have htwo : 2 ≤ T.card := by omega
    have hex : ∃ e ∈ T, e ≠ (Cactus.encode (ts j)).toShape.right := by
      by_contra hn
      have hsub : T ⊆ {(Cactus.encode (ts j)).toShape.right} := by
        intro e he
        have heq : e = (Cactus.encode (ts j)).toShape.right := by
          by_contra hne
          exact hn ⟨e, he, hne⟩
        simpa only [Finset.mem_singleton] using heq
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨e, he, hne⟩ := hex
    obtain ⟨e', heq, hmid⟩ := hci e he
    right
    refine ⟨e', ?_, hmid⟩
    change lastAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e'⟩) = j
    rw [heq]
    exact hR.2 e hne

/-- Distinct R-receiver times consume distinct actual last-appearance values
among the middle vertices of one charge block. -/
theorem lastGapWitness_charge_count {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (targets : Finset (Fin k))
    (h : ∀ j ∈ targets, LastGapWitness p j i) :
    targets.card ≤ (middleSquares p i).card + (middleCircles p i).card := by
  classical
  let S := (middleSquares p i).image (fun b => squareLast p ⟨i, b⟩)
  let T := (middleCircles p i).image (fun e => circleLast p ⟨i, e⟩)
  have hsub : targets ⊆ S ∪ T := by
    intro j hj
    rcases h j hj with ⟨b, hlast, hmiddle⟩ | ⟨e, hlast, hmiddle⟩
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiddle⟩, hlast⟩
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨e,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiddle⟩, hlast⟩
  calc
    targets.card ≤ (S ∪ T).card := Finset.card_le_card hsub
    _ ≤ S.card + T.card := Finset.card_union_le S T
    _ ≤ (middleSquares p i).card + (middleCircles p i).card :=
      Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)

/-- Strict-size containing R receivers admit an intervening S block with an
actual last-appearance witness. A receiver's shared source is an F block at
its first later active-coordinate reuse, with no intermediate reuse. -/
theorem strict_size_R_receiver_has_last_gap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hF : FirstBlockStep p i)
    (hR : LastBlockStep p j) (hij : i < j) (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j)
    (hcost : (ts i).cost < (ts j).cost) :
    ∃ s, i < s ∧ s < j ∧ MiddleBlockStep p s ∧ LastGapWitness p j s := by
  classical
  obtain ⟨b, e, he, bj, ej, hej, hbs, hcs⟩ := hshare
  let U := Finset.univ.filter fun s => s < j ∧
    ∃ a c, 0 < (Cactus.encode (ts j)).toShape.index a c ∧ CoordinateReusedAt p j a c s
  have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij,
    bj, ej, hej, b, e, he, hbs.symm, hcs.symm⟩
  have hU : U.Nonempty := ⟨i, hiU⟩
  let s := U.max' hU
  have hs := (Finset.mem_filter.mp (Finset.max'_mem U hU)).2
  have his : i ≤ s := Finset.le_max' U i hiU
  have hsmin : NoIntermediateTargetReuse p s j := by
    intro t hst htj a c hac hreused
    have htU : t ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj, a, c, hac, hreused⟩
    have hts := Finset.le_max' U t htU
    exact (not_lt_of_ge hts) hst
  have hnotall : ¬∀ a c, 0 < (Cactus.encode (ts j)).toShape.index a c →
      CoordinateReusedAt p j a c s := by
    intro hall
    have hsi : s = i := by
      by_contra hne
      have hislt : i < s := lt_of_le_of_ne his (Ne.symm hne)
      obtain ⟨a, c, hac, has, hct⟩ := hall bj ej hej
      exact hmin s hislt hs.1 b e he ⟨a, c, hac, has.trans hbs, hct.trans hcs⟩
    have hrows : ∀ a : Fin (Cactus.encode (ts j)).toShape.squares,
        ∃ c : Fin (Cactus.encode (ts i)).toShape.squares,
          Quotient.mk p.square ⟨i, c⟩ = Quotient.mk p.square ⟨j, a⟩ := by
      intro a
      obtain ⟨z, hz⟩ := Cactus.encode_square_not_isolated (ts j) a
      obtain ⟨c, v, _, hca, _⟩ := hall a z (Nat.pos_of_ne_zero hz)
      have H : (∃ c : Fin (Cactus.encode (ts s)).toShape.squares,
          Quotient.mk p.square ⟨s, c⟩ = Quotient.mk p.square ⟨j, a⟩) := ⟨c, hca⟩
      have EqP := congrArg (fun t : Fin k =>
        ∃ c : Fin (Cactus.encode (ts t)).toShape.squares,
          Quotient.mk p.square ⟨t, c⟩ = Quotient.mk p.square ⟨j, a⟩) hsi
      exact Eq.mp EqP H
    let F : Fin (Cactus.encode (ts j)).toShape.squares →
        Fin (Cactus.encode (ts i)).toShape.squares := fun a => (hrows a).choose
    have hFinj : Function.Injective F := by
      intro a c heq
      apply p.square_injective j a c
      apply Quotient.exact
      calc
        Quotient.mk p.square ⟨j, a⟩ = Quotient.mk p.square ⟨i, F a⟩ := (hrows a).choose_spec.symm
        _ = Quotient.mk p.square ⟨i, F c⟩ := congrArg (fun z => Quotient.mk p.square ⟨i, z⟩) heq
        _ = Quotient.mk p.square ⟨j, c⟩ := (hrows c).choose_spec
    have hc := Fintype.card_le_of_injective F hFinj
    simp only [Fintype.card_fin, FramedShape.toShape_squares, Cactus.encode_squares] at hc
    omega
  have hmiss : ∃ a c, 0 < (Cactus.encode (ts j)).toShape.index a c ∧
      ¬CoordinateReusedAt p j a c s := by
    obtain ⟨a, ha⟩ := not_forall.mp hnotall
    obtain ⟨c, hc⟩ := not_forall.mp ha
    exact ⟨a, c, not_imp.mp hc⟩
  have hgap := partial_latest_reuse_has_gap ts d p h s j hR hs.1 hsmin hs.2 hmiss
  have hsF : ¬FirstBlockStep p s := by
    intro hf
    have := firstBlock_middle_weight_le_one p s hf
    omega
  have hsR : ¬LastBlockStep p s := by
    intro hr
    have := lastBlock_middle_weight_le_one p s hr
    omega
  have hislt : i < s := by
    apply lt_of_le_of_ne his
    intro hisEq
    exact hsF (by simpa only [hisEq] using hF)
  exact ⟨s, hislt, hs.1, ⟨hsF, hsR⟩, hgap.2⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof
