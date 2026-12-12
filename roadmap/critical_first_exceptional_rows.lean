import roadmap.critical_first_row_partners

/-! # Locating exceptional square occurrences at the first minimum

The column relation determines which rows have a common occupied column.
Each such neighborhood has bounded size, uniformly in the tree costs. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private footprint_mem from roadmap.critical_first_row_partners

private abbrev Positions := Fin (2*4*(0+2))
private abbrev Rows (ts : Positions → DerivationTree) := SquareOccurrence (Shapes ts)
private abbrev Columns (ts : Positions → DerivationTree) := CircleOccurrence (Shapes ts)

private noncomputable def rowsAt {ts : Positions → DerivationTree} (r : Setoid (Columns ts)) (z : Quotient r) :
    Finset (Rows ts) := Finset.univ.filter fun a => z ∈ firstRowFootprint r a

private theorem rowsAt_card {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (z : Quotient p.circle) : (rowsAt p.circle z).card ≤ 32 := by
  have bound (i : Positions) : (∑ a : Fin (Shapes ts i).squares,
      if z ∈ firstRowFootprint p.circle ⟨i,a⟩ then 1 else 0) ≤ 2 := by
    by_cases h : ∃ e : Fin (Shapes ts i).circles, Quotient.mk p.circle ⟨i,e⟩ = z
    · obtain ⟨e,he⟩ := h
      apply (Finset.sum_le_sum (g:=fun a => (Shapes ts i).index a e) fun a _ => ?_).trans (encoded_column_sum_le_two (ts i) e)
      split_ifs with ha
      · obtain ⟨c,hc,hz⟩ := (footprint_mem ..).mp ha
        have heq := p.circle_injective i c e (Quotient.exact (hz.trans he.symm))
        subst c
        exact Nat.pos_of_ne_zero hc
      · omega
    · apply (Finset.sum_eq_zero fun a _ => ?_).le.trans (Nat.zero_le _)
      apply ite_eq_right
      intro ha
      obtain ⟨c,_,hc⟩ := (footprint_mem ..).mp ha
      exact h ⟨c,hc⟩
  unfold rowsAt
  rw [Finset.card_filter,Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : Positions, (2:ℕ) := Finset.sum_le_sum fun i _ => bound i
    _ = 32 := by simp

private theorem footprint_card {ts : Positions → DerivationTree} (r : Setoid (Columns ts)) (a : Rows ts) :
    (firstRowFootprint r a).card ≤ 4 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_filter]
  apply (Finset.sum_le_sum (g:=fun e => (Shapes ts a.1).index a.2 e) fun e _ => ?_).trans_eq
    (Cactus.encode_row_sum (ts a.1) a.2)
  split_ifs <;> omega

private noncomputable def expand {ts : Positions → DerivationTree} (r : Setoid (Columns ts))
    (S : Finset (Rows ts)) : Finset (Rows ts) := S ∪ S.biUnion
      (fun a => (firstRowFootprint r a).biUnion (rowsAt r))

private theorem expand_self {ts : Positions → DerivationTree} (r : Setoid (Columns ts)) (S : Finset (Rows ts)) :
    S ⊆ expand r S := Finset.subset_union_left

private theorem expand_step {ts : Positions → DerivationTree} (r : Setoid (Columns ts))
    {S : Finset (Rows ts)} {a b : Rows ts} (ha : a ∈ S)
    {c : Quotient r} (hc : c ∈ firstRowFootprint r a) (hb : c ∈ firstRowFootprint r b) : b ∈ expand r S :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr
    ⟨c,hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩⟩)

private theorem expand_card {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (Rows ts)) : (expand p.circle S).card ≤ 129*S.card := by
  have h (a : Rows ts) : ((firstRowFootprint p.circle a).biUnion (rowsAt p.circle)).card ≤ 128 := by
    apply Finset.card_biUnion_le.trans
    have h := Finset.sum_le_sum (s:=firstRowFootprint p.circle a) (fun z _ => rowsAt_card p z)
    rw [Finset.sum_const,nsmul_eq_mul] at h
    change (∑ z ∈ firstRowFootprint p.circle a, (rowsAt p.circle z).card) ≤ (firstRowFootprint p.circle a).card*32 at h
    have := footprint_card p.circle a
    omega
  have h' := Finset.sum_le_sum (s:=S) (fun a _ => h a)
  rw [Finset.sum_const,nsmul_eq_mul] at h'
  change _ ≤ S.card*128 at h'
  have hB : _ ≤ S.card*128 := (Finset.card_biUnion_le (s:=S) (t:=fun a => (firstRowFootprint p.circle a).biUnion (rowsAt p.circle))).trans h'
  apply (Finset.card_union_le _ _).trans
  omega

/-- Original roots, chosen rows, and every row sharing an occupied column with one of them. -/
noncomputable def firstExceptionalRowNeighbors (ts : Positions → DerivationTree) (r : Setoid (Columns ts))
    (E : Finset (Rows ts)) := expand r (rootRowSupport ts Finset.univ ∪ E)

theorem firstExceptionalRowNeighbors_card (ts : Positions → DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (E : Finset (Rows ts)) : (firstExceptionalRowNeighbors ts p.circle E).card ≤ 129*(16+E.card) := by
  have h := Finset.card_union_le (rootRowSupport ts Finset.univ) E
  rw [rootRowSupport_card,Finset.card_univ,Fintype.card_fin] at h
  exact (expand_card p _).trans (Nat.mul_le_mul_left 129 h)

/-- All original roots and freely chosen rows, together with their first
and second neighbors along the prescribed occupied column classes. -/
noncomputable def firstExceptionalRowPool (ts : Positions → DerivationTree) (r : Setoid (Columns ts))
    (E : Finset (Rows ts)) := expand r (firstExceptionalRowNeighbors ts r E)

theorem firstExceptionalRowPool_card (ts : Positions → DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (E : Finset (Rows ts)) : (firstExceptionalRowPool ts p.circle E).card ≤ 129^2*(16+E.card) := by
  exact (expand_card p _).trans ((Nat.mul_le_mul_left 129 (firstExceptionalRowNeighbors_card ts p E)).trans_eq (by ring))

private theorem mate_neighbor {ts : Positions → DerivationTree} {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : Rows ts) : ∃ z : Quotient p.circle,
      z ∈ firstRowFootprint p.circle a ∧ z ∈ firstRowFootprint p.circle (squareMate ts W a) := by
  have hz (s : FourierSlotOccurrence (Shapes ts)) :
      Quotient.mk p.circle (slotCircle ts s) ∈ firstRowFootprint p.circle (slotSquare ts s) :=
    (footprint_mem ..).mpr ⟨s.1.2.2,Nat.ne_of_gt (Nat.zero_lt_of_lt s.2.isLt),rfl⟩
  let s := squareSeed ts a
  refine ⟨Quotient.mk p.circle (slotCircle ts s),?_,?_⟩
  · simpa only [s,slotSquare_squareSeed] using hz s
  · change Quotient.mk p.circle (slotCircle ts s) ∈ firstRowFootprint p.circle (slotSquare ts (W.mate s))
    rw [←show Quotient.mk p.circle (slotCircle ts (W.mate s)) = Quotient.mk p.circle (slotCircle ts s) from W.mate_circle_class s]
    exact hz _

/-- Original rows outside the strictly middle occurrences in one square class. -/
private noncomputable def ends {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (c : Quotient p.square) := (squareClassOccurrenceSet p c) \ middleOccurrences p.square Sigma.fst

private theorem ends_mem {ts : Positions → DerivationTree} {p : TraceOverlapPattern (Shapes ts)}
    {a : Rows ts} {c : Quotient p.square} :
    a ∈ ends p c ↔ Quotient.mk p.square a = c ∧ a ∉ middleOccurrences p.square Sigma.fst := by
  simp [ends,squareClassOccurrenceSet]

private theorem ends_card {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (c : Quotient p.square) : (ends p c).card ≤ 2 := by
  have hinj : Set.InjOn (fun a : Rows ts => a.1) (ends p c : Set (Rows ts)) := by
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb hij
    change i = j at hij
    subst j
    exact congrArg (Sigma.mk i) (p.square_injective i a b (Quotient.exact ((ends_mem.mp ha).1.trans (ends_mem.mp hb).1.symm)))
  have sub : (ends p c).image Sigma.fst ⊆ {firstAppearance p.square Sigma.fst c,lastAppearance p.square Sigma.fst c} := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hc,hn⟩ := ends_mem.mp ha
    have hf := firstAppearance_le p.square Sigma.fst a
    have hl := le_lastAppearance p.square Sigma.fst a
    rw [hc] at hf hl
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra! h
    apply hn
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold MiddleAppearance
    rw [hc]
    exact ⟨lt_of_le_of_ne hf h.1.symm,lt_of_le_of_ne hl h.2⟩
  rw [←Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card sub).trans Finset.card_le_two

private theorem first_row_exists {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (c : Quotient p.square) : ∃ a ∈ ends p c, a.1 = firstAppearance p.square Sigma.fst c := by
  have h := Finset.min'_mem _ (appearanceBlocks_nonempty p.square Sigma.fst c)
  obtain ⟨a,hi,hc⟩ := (Finset.mem_filter.mp h).2
  refine ⟨a,ends_mem.mpr ⟨hc,?_⟩,hi⟩
  intro hm
  have ht := (Finset.mem_filter.mp hm).2.1
  change firstAppearance p.square Sigma.fst (Quotient.mk p.square a) < a.1 at ht
  rw [hc,hi] at ht
  exact lt_irrefl _ ht

private theorem cover_ends {ts : Positions → DerivationTree} {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) {c : Quotient p.square} {S : Finset (Rows ts)}
    (hM : middleOccurrences p.square Sigma.fst ⊆ S)
    {u : Rows ts} (hu : u ∈ ends p c) (hU : u ∈ S)
    {a : Rows ts} (hc : Quotient.mk p.square a = c) : a ∈ expand p.circle S := by
  by_cases h : a ∈ middleOccurrences p.square Sigma.fst
  · exact expand_self _ _ (hM h)
  by_cases he : a = u
  · exact he ▸ expand_self _ _ hU
  let b := squareMate ts W a
  have hb : Quotient.mk p.square b = c := (squareMate_class ts W a).trans hc
  obtain ⟨z,hza,hzb⟩ := mate_neighbor W a
  by_cases hm : b ∈ middleOccurrences p.square Sigma.fst
  · exact expand_step _ (hM hm) hzb hza
  have hba : b ≠ a := squareMate_ne ts W a
  have eq : b = u := by
    by_contra hne
    have hx := Finset.two_lt_card_iff.mpr ⟨a,u,b,ends_mem.mpr ⟨hc,h⟩,hu,ends_mem.mpr ⟨hb,hm⟩,
      he,hba.symm,Ne.symm hne⟩
    exact (Nat.not_lt_of_ge (ends_card p c)) hx
  have hbm : b ∈ S := eq.symm ▸ hU
  exact expand_step _ hbm hzb hza

private theorem middle_budget {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) ts) :
    middleOccurrences p.square Sigma.fst ⊆ rootRowSupport ts Finset.univ ∧
      (middleOccurrences p.square Sigma.fst).card ≤ 8 := by
  obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  have hM := overlapMoment_ne_zero_of_witness ts (by decide : 0 < 1) p W
  have hcrit : (middleStepCount p : ℤ) = 2 * dimensionDeficit ts p := by rw [hz,hm]; norm_num
  rw [middle_rows_eq_separator_roots ts p hM hcrit]
  constructor
  · intro a ha
    have h := (mem_rootRowSupport_iff ..).mp ha
    exact (mem_rootRowSupport_iff ..).mpr ⟨Finset.mem_univ _,h.2⟩
  · rw [rootRowSupport_card]
    have h := internal_circles_add_square_separators_le ts p hM hcrit
    omega

/-- One first endpoint per exceptional class covers all exceptional rows,
using a single step along the fixed column neighborhoods. -/
theorem first_minimum_exceptional_rows_eight {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    let ts := fun i => (w i).val
    ∃ E : Finset (SquareOccurrence (Shapes ts)), E.card ≤ 8 ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowNeighbors ts p.circle E := by
  let ts := fun i => (w i).val
  let E := (exceptionalSquares p).image (fun c => (first_row_exists p c).choose)
  have hm := middle_budget p hp
  refine ⟨E,Finset.card_image_le.trans ((exceptionalClasses_card_le_middleOccurrences p.square Sigma.fst).trans hm.2),?_⟩
  intro a ha
  let c := Quotient.mk p.square a
  have hc : c ∈ exceptionalSquares p := (Finset.mem_filter.mp ha).2
  let u := (first_row_exists p c).choose
  have hu : u ∈ E := Finset.mem_image_of_mem _ hc
  obtain ⟨W⟩ := (Finset.mem_filter.mp hp).2.2.2.2
  exact cover_ends W (hm.1.trans Finset.subset_union_left) (first_row_exists p c).choose_spec.1
    (Finset.mem_union_right _ hu) rfl

/-- First row of each square class with at least two strictly middle occurrences. -/
noncomputable def firstFreeRowEndpoints {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) :
    Finset (Rows ts) :=
  ((exceptionalSquares p).filter (fun c =>
    2 ≤ ((middleOccurrences p.square Sigma.fst).filter (fun a => Quotient.mk p.square a = c)).card)).image
    (fun c => (first_row_exists p c).choose)

/-- Every freely chosen first endpoint can be charged to two distinct
middle rows of its own class. A class with a single middle root obtains
its first known endpoint from the Wick mate of that root. -/
theorem firstFreeRowEndpoints_spec {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    let ts := fun i => (w i).val
    2*(firstFreeRowEndpoints p).card ≤ (middleOccurrences p.square Sigma.fst).card ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool ts p.circle (firstFreeRowEndpoints p) := by
  let ts := fun i => (w i).val
  let M := middleOccurrences p.square Sigma.fst
  let Q := Quotient.mk p.square
  let H := (exceptionalSquares p).filter fun c => 2 ≤ (M.filter fun a => Q a = c).card
  let E := H.image fun c => (first_row_exists p c).choose
  let S := rootRowSupport ts Finset.univ ∪ E
  have hM : M ⊆ S := (middle_budget p hp).1.trans Finset.subset_union_left
  have hcount : 2*H.card ≤ M.card := by
    have h := Finset.sum_le_sum (s:=H) (f:=fun _ => 2) (g:=fun c => (M.filter fun a => Q a = c).card)
      fun c hc => (Finset.mem_filter.mp hc).2
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_card_fiberwise_eq_card_filter] at h
    exact (Nat.mul_comm _ _).le.trans (h.trans (Finset.card_filter_le ..))
  refine ⟨(Nat.mul_le_mul_left 2 (Finset.card_image_le (f:=fun c => (first_row_exists p c).choose) (s:=H))).trans hcount,?_⟩
  intro a ha
  let c := Q a
  have hc : c ∈ exceptionalSquares p := (Finset.mem_filter.mp ha).2
  obtain ⟨W⟩ := (Finset.mem_filter.mp hp).2.2.2.2
  by_cases h : c ∈ H
  · let u := (first_row_exists p c).choose
    have hu : u ∈ E := Finset.mem_image_of_mem _ h
    exact cover_ends W (hM.trans (expand_self _ _)) (first_row_exists p c).choose_spec.1 (expand_self _ _ (Finset.mem_union_right _ hu)) rfl
  · have small : (M.filter fun a => Q a = c).card ≤ 1 := by
      by_contra! hh
      exact h (Finset.mem_filter.mpr ⟨hc,hh⟩)
    obtain ⟨v,hv,hcV⟩ := exists_middleOccurrence_of_three_appearances p.square Sigma.fst c (Finset.mem_filter.mp hc).2
    let u := squareMate ts W v
    have hu : Q u = c := (squareMate_class ts W v).trans hcV
    have hout : u ∉ M := fun hm => squareMate_ne ts W v (Finset.card_le_one.mp small
      u (Finset.mem_filter.mpr ⟨hm,hu⟩) v (Finset.mem_filter.mpr ⟨hv,hcV⟩))
    obtain ⟨z,hzv,hzu⟩ := mate_neighbor W v
    exact cover_ends W (hM.trans (expand_self _ _)) (ends_mem.mpr ⟨hu,hout⟩) (expand_step _ (hM hv) hzv hzu) rfl

/-- Two middle rows suffice to pay for each free original row address. -/
theorem first_minimum_exceptional_rows_middle_bound {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    let ts := fun i => (w i).val
    ∃ E : Finset (SquareOccurrence (Shapes ts)), 2*E.card ≤ (middleOccurrences p.square Sigma.fst).card ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool ts p.circle E :=
  ⟨firstFreeRowEndpoints p,firstFreeRowEndpoints_spec w p hp⟩

/-- The four potential row addresses and the internal middle circles spend
the same eight separators: each chosen row costs two, each internal circle one. -/
theorem first_minimum_exceptional_rows_and_internal_circles {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    let ts := fun i => (w i).val
    ∃ E : Finset (SquareOccurrence (Shapes ts)),
      2*E.card + (internalMiddleStepCircleOccurrences p).card ≤ 8 ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool ts p.circle E := by
  obtain ⟨E,hE,hs⟩ := first_minimum_exceptional_rows_middle_bound w p hp
  obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  let ts := fun i => (w i).val
  have hM := overlapMoment_ne_zero_of_witness ts (by decide : 0 < 1) p W
  have hcrit : (middleStepCount p : ℤ) = 2 * dimensionDeficit ts p := by rw [hz,hm]; norm_num
  rw [middle_rows_eq_separator_roots ts p hM hcrit,rootRowSupport_card] at hE
  have h := internal_circles_add_square_separators_le ts p hM hcrit
  exact ⟨E,by omega,hs⟩

/-- At the first minimum, all exceptional row addresses are determined up
to a bounded pool by at most four free original rows and the column relation. -/
theorem first_minimum_exceptional_rows_localized {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    let ts := fun i => (w i).val
    ∃ E : Finset (SquareOccurrence (Shapes ts)), E.card ≤ 4 ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool ts p.circle E := by
  obtain ⟨E,hE,hs⟩ := first_minimum_exceptional_rows_middle_bound w p hp
  have h := (middle_budget p hp).2
  exact ⟨E,by omega,hs⟩

end EllipsoidFitting.Roadmap.ShortCollision
