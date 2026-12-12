import roadmap.critical_first_excess_circle_series
import roadmap.critical_survivor_middle_count

/-! # Free row addresses above the first minimum

A middle block with no middle columns has the original root as a middle
row. A known root and its Wick neighbor locate two rows of their class.
Disjoint neighbor pairs locate the rest with one free address per pair.
Together with the non-root middle row budget, this bounds the number of
free addresses in every Wick-live column fiber by its dimension deficit.
-/

open scoped BigOperators Classical
open Filter Topology
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof ActualMixedCollision CorePhysical
  HorizontalJoin ProfileEscape
open private defectPort_sigma_filter_card from graph.defect_port_cut
open private ends ends_card expand expand_self expand_step mate_neighbor
  from roadmap.critical_first_exceptional_rows
open private compare_filter_card from roadmap.critical_first_minimum_structure
open private count_square_addresses from roadmap.critical_first_circle_count
open private wick_localized_row_record_count from roadmap.critical_first_row_count
open private branch_rows_at_deficit expand_mono class_seeds from roadmap.critical_first_excess_circle_count

open private extensions_of_fixed_deficit from roadmap.critical_first_excess_circle_series

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Rows (ts : Pos → DerivationTree) := SquareOccurrence (Shapes ts)

private noncomputable def nonrootMiddle {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) :=
  (middleOccurrences p.square Sigma.fst).filter fun a => a.2 ≠ encodedRootRow ts a.1

private theorem nonroot_card {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) :
    (nonrootMiddle p).card = ∑ i, ((middleSquares p i).erase (encodedRootRow ts i)).card := by
  let P (i : Pos) (a : Fin (Shapes ts i).squares) := BlockMiddleSquare p i a ∧ a ≠ encodedRootRow ts i
  have h : nonrootMiddle p = Finset.univ.filter (fun a : Rows ts => P a.1 a.2) := by
    ext a
    constructor
    · intro ha
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hm).2,hn⟩
    · intro ha
      obtain ⟨hm,hn⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,hn⟩
  rw [h]
  have hh := defectPort_sigma_filter_card (ν:=fun i => (Shapes ts i).squares) P
  apply (compare_filter_card (fun a : Rows ts => P a.1 a.2) _ _ _ _).trans (hh.trans ?_)
  apply Finset.sum_congr rfl
  intro i _
  apply (compare_filter_card (P i) _ _ _ (fun a => instDecidableAnd)).trans
  congr 1
  ext a
  constructor
  · intro h
    obtain ⟨hm,hn⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_erase.mpr ⟨hn,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  · intro h
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hm).2,hn⟩

/-- The baseline uses one middle step in each surviving copy. The leftover
weight pays for the off-root portion of the middle rows as well as for half
of the total middle rows. -/
theorem first_excess_root_row_budget {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) :
    ((middleOccurrences p.square Sigma.fst).card + 2*(nonrootMiddle p).card + middleStepCount p : ℕ) ≤
      4*(dimensionDeficit ts p).toNat := by
  have hp := overlapMoment_ne_zero_of_witness ts (by decide : 0 < 1) p W
  let M (i : Pos) := (middleSquares p i).card
  let N (i : Pos) := ((middleSquares p i).erase (encodedRootRow ts i)).card
  let C (i : Pos) := (middleCircles p i).card
  have point (i : Pos) : M i + 2*N i + (if MiddleBlockStep p i then 3 else 0) ≤
      2*(if MiddleBlockStep p i then 2*M i+C i else 0) := by
    by_cases hS : MiddleBlockStep p i
    · simp only [hS,ite_true]
      have hsep : 2*M i+C i ≥ 2 := encoded_S_step_weighted_middle_separator ts 1 p hp i hS
      have hN : N i ≤ M i := Finset.card_le_card (Finset.erase_subset ..)
      by_cases hc : C i = 0
      · have ha : encodedRootRow ts i ∈ middleSquares p i := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,S_root_middle_of_no_middle_circles ts 1 p hp i hS hc⟩
        have hn : N i = M i - 1 := Finset.card_erase_of_mem ha
        omega
      · omega
    · have hm : middleSquares p i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun b hb => hS (middleSquare_forces_middleBlock p i b (Finset.mem_filter.mp hb).2)
      change (middleSquares p i).card + 2*((middleSquares p i).erase _).card + _ ≤ _
      rw [hm,Finset.erase_empty]
      simp only [Finset.card_empty,hS,ite_false]
      decide
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => point i)
  have h3 : (∑ i : Pos, if MiddleBlockStep p i then 3 else 0) = 3*middleStepCount p := by
    calc _ = 3*(∑ i : Pos, if MiddleBlockStep p i then 1 else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              split_ifs <;> decide
         _ = _ := by simp only [Finset.sum_boole,middleStepCount,Nat.cast_id]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,h3] at hsum
  change (∑ i, M i) + 2*(∑ i, N i) + 3*middleStepCount p ≤ 2*middleStepWeight p at hsum
  have he := weightedMiddleTotal_eq_deficit ts 1 p hp
  change (weightedMiddleTotal p : ℤ) = 16-2+2*dimensionDeficit ts p at he
  have hu := middleStepWeight_add_arity_le ts 1 p hp
  change middleStepWeight p + 16 ≤ weightedMiddleTotal p + middleStepCount p + 2 at hu
  rw [exceptionalExcess_middle_occurrence_card,nonroot_card]
  change (∑ i,M i) + 2*(∑ i,N i) + middleStepCount p ≤ _
  omega

/-- Choose disjoint pairs until every remaining pair meets a chosen one. -/
private theorem pack {α : Type*} [DecidableEq α] (f : α → α) (hne : ∀ a, f a ≠ a) (T : Finset α) :
    ∃ E ⊆ T, 2*E.card ≤ T.card ∧ ∀ a ∈ T, f a ∈ T →
      a ∈ E ∨ a ∈ E.image f ∨ f a ∈ E ∨ f a ∈ E.image f := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∃ a ∈ T, f a ∈ T
    · obtain ⟨a,ha,hf⟩ := h
      let R := (T.erase a).erase (f a)
      have hR : R ⊂ T := (Finset.erase_subset ..).trans_ssubset (Finset.erase_ssubset ha)
      have hsize : R.card + 2 = T.card := by
        rw [show R = _ from rfl,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne _,hf⟩),
          Finset.card_erase_of_mem ha]
        have h2 := Finset.one_lt_card.mpr ⟨f a,hf,a,ha,hne _⟩
        omega
      obtain ⟨E,hs,hcard,hdom⟩ := ih R hR
      refine ⟨insert a E,Finset.insert_subset ha (hs.trans hR.subset),?_,?_⟩
      · have := Finset.card_insert_le a E
        omega
      · intro b hb hfb
        by_cases h₁ : b=a
        · exact .inl (Finset.mem_insert.mpr (.inl h₁))
        by_cases h₂ : b=f a
        · exact .inr (.inl (Finset.mem_image.mpr ⟨a,Finset.mem_insert_self ..,h₂.symm⟩))
        by_cases h₃ : f b=a
        · exact .inr (.inr (.inl (Finset.mem_insert.mpr (.inl h₃))))
        by_cases h₄ : f b=f a
        · exact .inr (.inr (.inr (Finset.mem_image.mpr ⟨a,Finset.mem_insert_self ..,h₄.symm⟩)))
        have s := Finset.subset_insert a E
        have v := Finset.image_mono (f:=f) s
        rcases hdom b (Finset.mem_erase.mpr ⟨h₂,Finset.mem_erase.mpr ⟨h₁,hb⟩⟩)
          (Finset.mem_erase.mpr ⟨h₄,Finset.mem_erase.mpr ⟨h₃,hfb⟩⟩) with u | u | u | u
        · exact .inl (s u)
        · exact .inr (.inl (v u))
        · exact .inr (.inr (.inl (s u)))
        · exact .inr (.inr (.inr (v u)))
    · exact ⟨∅,Finset.empty_subset _,by simp,fun a ha hf => (h ⟨a,ha,hf⟩).elim⟩

private theorem root_class {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p)
    (c : Quotient p.square) {u : Rows ts} (hu : u ∈ squareClassOccurrenceSet p c)
    (hroot : u ∈ rootRowSupport ts Finset.univ) :
    ∃ E : Finset (Rows ts), 2*E.card ≤ (squareClassOccurrenceSet p c).card-2 ∧
      squareClassOccurrenceSet p c ⊆ firstExceptionalRowPool ts p.circle E := by
  let S := squareClassOccurrenceSet p c
  let f := squareMate ts W
  have same {a : Rows ts} (h : a ∈ S) : f a ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(squareMate_class ts W a).trans (Finset.mem_filter.mp h).2⟩
  let T := (S.erase u).erase (f u)
  have hT : T.card ≤ S.card-2 := by
    rw [show T = _ from rfl,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨squareMate_ne ts W u,same hu⟩),
      Finset.card_erase_of_mem hu]
    dsimp only [S]
    omega
  obtain ⟨E,hE,hc,hdom⟩ := pack f (squareMate_ne ts W) T
  let U := rootRowSupport ts Finset.univ ∪ E
  let V := expand p.circle U
  have inV {a : Rows ts} (ha : a ∈ U) : a ∈ V := expand_self _ _ ha
  have forward {A : Finset (Rows ts)} {a : Rows ts} (ha : a ∈ A) : f a ∈ expand p.circle A := by
    obtain ⟨_,h₁,h₂⟩ := mate_neighbor W a
    exact expand_step _ ha h₁ h₂
  have back {A : Finset (Rows ts)} {a : Rows ts} (ha : f a ∈ A) : a ∈ expand p.circle A := by
    obtain ⟨_,h₁,h₂⟩ := mate_neighbor W a
    exact expand_step _ ha h₂ h₁
  have whole {a : Rows ts} (ha : a ∈ S) : a ∈ V ∨ a ∈ T := by
    by_cases h : a=u
    · exact .inl (h ▸ inV (Finset.mem_union_left _ hroot))
    by_cases h' : a=f u
    · exact .inl (h' ▸ forward (Finset.mem_union_left _ hroot))
    exact .inr (Finset.mem_erase.mpr ⟨h',Finset.mem_erase.mpr ⟨h,ha⟩⟩)
  have source {a : Rows ts} (ha : a ∈ E) : a ∈ V := inV (Finset.mem_union_right _ ha)
  have target {a : Rows ts} (ha : a ∈ E.image f) : a ∈ V := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact forward (Finset.mem_union_right _ ht)
  refine ⟨E,hc.trans hT,?_⟩
  intro a ha
  rcases whole ha with h | h
  · exact expand_self _ _ h
  rcases whole (same ha) with hh | hh
  · exact back hh
  rcases hdom a h hh with b | b | b | b
  · exact expand_self _ _ (source b)
  · exact expand_self _ _ (target b)
  · exact back (source b)
  · exact back (target b)

private noncomputable def classMiddle {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (A : Finset (Rows ts)) (c : Quotient p.square) := A.filter fun a => Quotient.mk p.square a = c

private theorem class_balance {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) (c : Quotient p.square) :
    (squareClassOccurrenceSet p c).card-2 ≤ (classMiddle p (middleOccurrences p.square Sigma.fst) c).card := by
  let S := squareClassOccurrenceSet p c
  let M := middleOccurrences p.square Sigma.fst
  have he := ends_card p c
  change (S \ M).card ≤ 2 at he
  have h := Finset.card_sdiff_add_card_inter S M
  have hi : S ∩ M = classMiddle p M c := by
    ext a
    constructor
    · intro ha
      obtain ⟨hs,hm⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_filter.mpr ⟨hm,(Finset.mem_filter.mp hs).2⟩
    · intro ha
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,hm⟩
  rw [hi] at h
  change S.card-2 ≤ (classMiddle p M c).card
  omega

private theorem seed_class {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p)
    (c : exceptionalSquares p) :
    ∃ E : Finset (Rows ts), 2*E.card ≤
      (classMiddle p (middleOccurrences p.square Sigma.fst) c.val).card + (classMiddle p (nonrootMiddle p) c.val).card ∧
      squareClassOccurrenceSet p c.val ⊆ firstExceptionalRowPool ts p.circle E := by
  let S := squareClassOccurrenceSet p c.val
  let M := classMiddle p (middleOccurrences p.square Sigma.fst) c.val
  let N := classMiddle p (nonrootMiddle p) c.val
  have hb : S.card-2 ≤ M.card := class_balance p c.val
  by_cases h : ∃ u ∈ S, u ∈ rootRowSupport ts Finset.univ
  · obtain ⟨u,hu,hr⟩ := h
    obtain ⟨E,he,hpool⟩ := root_class p W c.val hu hr
    exact ⟨E,(he.trans hb).trans (Nat.le_add_right ..),hpool⟩
  · have hsub : M ⊆ N := by
      intro a ha
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ha
      have hn : a.2 ≠ encodedRootRow ts a.1 := fun he => h ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,
        (mem_rootRowSupport_iff ..).mpr ⟨Finset.mem_univ _,he⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hn⟩,hc⟩
    obtain ⟨E,_,he,hpool⟩ := class_seeds p W c
    have hc : E.card = S.card-2 := by rw [he,squareClassOccurrenceSet_card]
    have hn := Finset.card_le_card hsub
    refine ⟨E,by change 2*E.card ≤ M.card+N.card; omega,?_⟩
    exact hpool.trans ((expand_mono p.circle Finset.subset_union_right).trans (expand_self _ _))


/-- Non-root middle rows and all middle rows together use at most twice
the dimension deficit. This estimate works on every Wick-live pattern. -/
theorem first_middle_rows_add_nonroots {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) :
    (middleOccurrences p.square Sigma.fst).card + (nonrootMiddle p).card ≤ 2*(dimensionDeficit ts p).toNat := by
  have hp := overlapMoment_ne_zero_of_witness ts (by decide : 0 < 1) p W
  let M (i : Pos) := (middleSquares p i).card
  let N (i : Pos) := ((middleSquares p i).erase (encodedRootRow ts i)).card
  let C (i : Pos) := (middleCircles p i).card
  have point (i : Pos) : M i + N i + (if MiddleBlockStep p i then 1 else 0) ≤
      (if MiddleBlockStep p i then 2*M i+C i else 0) := by
    by_cases hS : MiddleBlockStep p i
    · simp only [hS,ite_true]
      have hN : N i ≤ M i := Finset.card_le_card (Finset.erase_subset ..)
      by_cases hc : C i = 0
      · have ha : encodedRootRow ts i ∈ middleSquares p i := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,S_root_middle_of_no_middle_circles ts 1 p hp i hS hc⟩
        have hn : N i = M i - 1 := Finset.card_erase_of_mem ha
        have hm : 0 < M i := Finset.card_pos.mpr ⟨_,ha⟩
        omega
      · omega
    · have hm : middleSquares p i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun b hb => hS (middleSquare_forces_middleBlock p i b (Finset.mem_filter.mp hb).2)
      change (middleSquares p i).card + ((middleSquares p i).erase _).card + _ ≤ _
      rw [hm,Finset.erase_empty]
      simp only [Finset.card_empty,hS,ite_false,zero_add,le_refl]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => point i)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at hsum
  change (∑ i, M i) + (∑ i, N i) + middleStepCount p ≤ middleStepWeight p at hsum
  have he := weightedMiddleTotal_eq_deficit ts 1 p hp
  change (weightedMiddleTotal p : ℤ) = 16-2+2*dimensionDeficit ts p at he
  have hu := middleStepWeight_add_arity_le ts 1 p hp
  change middleStepWeight p + 16 ≤ weightedMiddleTotal p + middleStepCount p + 2 at hu
  rw [exceptionalExcess_middle_occurrence_card,nonroot_card]
  change (∑ i,M i)+(∑ i,N i) ≤ _
  omega

/-- Twice the number of free addresses is bounded by the middle rows plus
those middle rows that are off the tree roots. -/
theorem first_wick_nonroot_pair_addresses {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) :
    ∃ E : Finset (Rows ts), 2*E.card ≤ (middleOccurrences p.square Sigma.fst).card + (nonrootMiddle p).card ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool ts p.circle E := by
  let T (c : exceptionalSquares p) := (seed_class p W c).choose
  let E := Finset.univ.biUnion T
  have totals (A : Finset (Rows ts)) : (∑ c : exceptionalSquares p, (classMiddle p A c.val).card) ≤ A.card := by
    rw [Finset.sum_coe_sort (exceptionalSquares p) (fun c : Quotient p.square => (classMiddle p A c).card)]
    unfold classMiddle
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_le ..
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun c (_ : c ∈ Finset.univ) => (seed_class p W c).choose_spec.1)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  have he := Nat.mul_le_mul_left 2 (Finset.card_biUnion_le (s:=Finset.univ) (t:=T))
  have h := he.trans (hsum.trans (Nat.add_le_add (totals _) (totals _)))
  refine ⟨E,h,?_⟩
  intro a ha
  let c : exceptionalSquares p := ⟨Quotient.mk p.square a,(Finset.mem_filter.mp ha).2⟩
  have hmem : a ∈ squareClassOccurrenceSet p c.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have he : T c ⊆ E := Finset.subset_biUnion_of_mem T (Finset.mem_univ c)
  exact expand_mono p.circle (expand_mono p.circle (Finset.union_subset_union (by exact Finset.Subset.rfl) he))
    ((seed_class p W c).choose_spec.2 hmem)

/-- The exceptional squares in any Wick-live sixteen-tree word can be
located from at most z free row addresses using two steps in the prescribed
column neighborhoods. -/
theorem first_wick_root_pair_addresses {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) :
    ∃ E : Finset (Rows ts), E.card ≤ (dimensionDeficit ts p).toNat ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool ts p.circle E := by
  obtain ⟨E,he,cover⟩ := first_wick_nonroot_pair_addresses p W
  have bound := he.trans (first_middle_rows_add_nonroots p W)
  exact ⟨E,by omega,cover⟩

/-- All square extensions of a prescribed column relation cost at most z
powers of total tree size at deficit z. -/
theorem first_excess_patterns_le_root_pair_column_count (z : ℕ) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (fun i => (w i).val) p ≤ z) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^z*(F.image TraceOverlapPattern.circle).card := by
  let D := 129^2*(16+z)
  refine ⟨2^(D*D)*16^(3*(z+7)),?_⟩
  intro f w F hF
  let ts := fun i => (w i).val
  apply count_square_addresses w F z _ (fun p E => exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool ts p.circle E.val)
  · intro p hp
    obtain ⟨⟨W⟩,hz⟩ := hF _ hp
    obtain ⟨E,he,hsub⟩ := first_wick_root_pair_addresses p W
    exact ⟨⟨E,by omega⟩,hsub⟩
  · intro r hr E
    obtain ⟨p₀,h₀,rfl⟩ := Finset.mem_image.mp hr
    have hc := (firstExceptionalRowPool_card ts p₀ E.val).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left E.property 16))
    have hbr := branch_rows_at_deficit p₀ (hF p₀ h₀).1.some z (hF p₀ h₀).2
    apply le_trans _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hc hc))
      (Nat.pow_le_pow_right (by decide : 0 < 16) hbr))
    apply wick_localized_row_record_count w _ p₀.circle (firstExceptionalRowPool ts p₀.circle E.val)
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨h₁,h₂,h₃⟩ := hp
    exact ⟨(hF _ h₁).1,h₂,h₂ ▸ h₃⟩

/-- The geometric row-extension discount starts at five powers of the
tree scale and applies to any subset of Wick-live patterns. -/
theorem first_root_pair_extensions_per_deficit :
    ∃ K : ℕ, ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i, (w i).val.cost
      F.card ≤ K*X^5*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card := by
  apply extensions_of_fixed_deficit 5 (fun p => Nonempty (OverlapWickWitness p)) (fun _ h => h)
  intro j
  obtain ⟨K,hK⟩ := first_excess_patterns_le_root_pair_column_count (5+j)
  exact ⟨K,fun w F hF => (hK w F hF).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by positivity) (by omega))))⟩

/-- In an actual first collision with eight or more middle blocks the row
extension costs at most 2z−4 free addresses. -/
theorem first_surviving_excess_patterns_le_circle_count (z : ℕ) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ 8 ≤ middleStepCount p ∧ dimensionDeficit (fun i => (w i).val) p ≤ z) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^(2*z-4)*(F.image TraceOverlapPattern.circle).card := by
  obtain ⟨K,hK⟩ := first_excess_patterns_le_root_pair_column_count z
  refine ⟨K,fun w F hF => ?_⟩
  by_cases h : F.Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨⟨W⟩,hm,hz⟩ := hF p hp
    have hmid := middleStepCount_le_twice_deficit _ 1 p (overlapMoment_ne_zero_of_witness _ (by decide) p W)
    exact (hK w F (fun s hs => ⟨(hF _ hs).1,(hF _ hs).2.2⟩)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof ActualMixedCollision CorePhysical
  HorizontalJoin ProfileEscape
open private extensions_of_fixed_deficit from roadmap.critical_first_excess_circle_series
open private exists_sample_for_sector from roadmap.critical_remainder_first_centering

/-- Every positive-excess pattern counted by the physical selector has at
least eight middle blocks, including when the chosen dimension is too small
to realize all its labels. -/
theorem first_unpaid_excess_middle {f : DerivationTree →₀ ℝ} {ε : ℝ} {d T : ℕ}
    {w : Pos → f.support} {p : TraceOverlapPattern (Shapes (fun i => (w i).val))}
    (hp : p ∈ firstUnpaidExcessPatterns ε d T w) :
    Nonempty (OverlapWickWitness p) ∧ 8 ≤ middleStepCount p := by
  simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  obtain ⟨hsec,W,_⟩ := hp
  let X : SupportedOriginalWickInput f (2*4*(0+2)) := ⟨w,⟨p,W⟩⟩
  obtain ⟨d',m',hd,ht⟩ := exists_sample_for_sector (fun _ : Fin (2*4) => false) X
    ⟨hsec,by simp [uniformBlockMarks]⟩
  exact ⟨⟨W⟩,twice_order_le_survivor_middleStepCount hd _ X ht⟩

/-- Uniform row extension bound with six initial addresses and a geometric
cost for higher deficits. -/
theorem first_surviving_excess_extensions_per_deficit :
    ∃ K : ℕ, ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, (Nonempty (OverlapWickWitness p) ∧ 8 ≤ middleStepCount p) ∧
        dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i, (w i).val.cost
      F.card ≤ K*X^6*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card := by
  apply extensions_of_fixed_deficit 6 (fun p => Nonempty (OverlapWickWitness p) ∧ 8 ≤ middleStepCount p) (fun _ h => h.1)
  intro j
  simpa only [show 2*(5+j)-4 = 6+2*j by omega,and_assoc] using first_surviving_excess_patterns_le_circle_count (5+j)

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof ActualMixedCollision CorePhysical
  HorizontalJoin ShortCollision ProperRecursion
open private calibrated_transfer_of_row_extensions from roadmap.critical_first_excess_circle_series

/-- Five powers of the retained tree scale suffice on arbitrary Wick-live
selectors at positive excess. -/
theorem calibrated_first_excess_root_pair_circle_transfer {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ P : FirstExcessSelector f,
        (∀ w p, p ∈ P w → Nonempty (OverlapWickWitness p)) →
        firstSelectedExcessCount d f P ≤ A*(d:ℝ)^(5*exponent ε)*firstSelectedExcessCircleCount d f P :=
  calibrated_transfer_of_row_extensions (fun p => Nonempty (OverlapWickWitness p)) 5
    first_root_pair_extensions_per_deficit hε hu fam

/-- The positive-excess square-to-column transfer on every physical subset
costs six powers of the retained tree scale. -/
theorem calibrated_first_surviving_excess_circle_transfer {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ P : FirstExcessSelector f,
        (∀ w p, p ∈ P w → Nonempty (OverlapWickWitness p) ∧ 8 ≤ middleStepCount p) →
        firstSelectedExcessCount d f P ≤ A*(d:ℝ)^(6*exponent ε)*firstSelectedExcessCircleCount d f P :=
  calibrated_transfer_of_row_extensions (fun p => Nonempty (OverlapWickWitness p) ∧ 8 ≤ middleStepCount p) 6
    first_surviving_excess_extensions_per_deficit hε hu fam

end EllipsoidFitting.Roadmap.ProfileEscape
