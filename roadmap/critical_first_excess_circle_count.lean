import roadmap.critical_first_circle_count
import roadmap.critical_first_excess_matchings

/-! # Counting the square extensions at positive first deficit

In each exceptional square class two occurrences can be recovered from
neighbors along the prescribed column relation. The remaining occurrences
can be specified using one row address per unit of square appearance excess.
This argument uses the Wick witness and works without saturation. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private expand expand_step expand_self expand_card mate_neighbor from roadmap.critical_first_exceptional_rows
open private rows_on_columns from roadmap.critical_first_row_partners
open private wick_localized_row_record_count wick_row_record_count from roadmap.critical_first_row_count
open private count_square_addresses from roadmap.critical_first_circle_count

private abbrev Positions := Fin (2*4*(0+2))
private abbrev Rows (ts : Positions → DerivationTree) := SquareOccurrence (Shapes ts)

/-- Two vertices of a set with no isolated points can be read off from the
neighborhoods of the remaining vertices whenever the set has size at least three. -/
private theorem two_recoverable {α : Type*} [DecidableEq α] (S : Finset α) (hS : 2 < S.card)
    (N : α → α → Prop) (symm : ∀ a b, N a b → N b a)
    (mate : ∀ a ∈ S, ∃ b ∈ S, a ≠ b ∧ N a b) :
    ∃ E ⊆ S, E.card = S.card - 2 ∧ ∀ a ∈ S, a ∈ E ∨ ∃ b ∈ E, N b a := by
  have two {a b u v : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
      (hu : u ∈ S) (hv : v ∈ S) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
      (h₁ : N u a) (h₂ : N v b) :
      ∃ E ⊆ S, E.card = S.card - 2 ∧ ∀ t ∈ S, t ∈ E ∨ ∃ c ∈ E, N c t := by
    let E := (S.erase a).erase b
    have hm {t} (ht : t ∈ S) (hta : t ≠ a) (htb : t ≠ b) : t ∈ E :=
      Finset.mem_erase.mpr ⟨htb,Finset.mem_erase.mpr ⟨hta,ht⟩⟩
    refine ⟨E,(Finset.erase_subset ..).trans (Finset.erase_subset ..),?_,?_⟩
    · rw [show E = (S.erase a).erase b from rfl,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,hb⟩),
        Finset.card_erase_of_mem ha]
      omega
    · intro t ht
      by_cases ea : t = a
      · exact ea ▸ Or.inr ⟨u,hm hu hua hub,h₁⟩
      by_cases eb : t = b
      · exact eb ▸ Or.inr ⟨v,hm hv hva hvb,h₂⟩
      exact Or.inl (hm ht ea eb)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb,hab,edge⟩ := mate a ha
  obtain ⟨c,hc⟩ : ((S.erase a).erase b).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,hb⟩),Finset.card_erase_of_mem ha]
    omega
  obtain ⟨hcb,hc'⟩ := Finset.mem_erase.mp hc
  obtain ⟨hca,hc⟩ := Finset.mem_erase.mp hc'
  obtain ⟨u,hu,hcu,eu⟩ := mate c hc
  by_cases h : u = a
  · subst u
    exact two hb hc hcb.symm ha ha hab hca.symm hab hca.symm edge (symm _ _ eu)
  · exact two ha hc hca.symm hb hu hab.symm hcb.symm h hcu.symm (symm _ _ edge) (symm _ _ eu)

private theorem class_seeds {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) (x : exceptionalSquares p) :
    ∃ E ⊆ squareClassOccurrenceSet p x.val, E.card = (appearanceBlocks p.square Sigma.fst x.val).card - 2 ∧
      squareClassOccurrenceSet p x.val ⊆ expand p.circle E := by
  let S := squareClassOccurrenceSet p x.val
  let N := fun a b : Rows ts => ∃ c, c ∈ firstRowFootprint p.circle a ∧ c ∈ firstRowFootprint p.circle b
  have hS : 2 < S.card := (squareClassOccurrenceSet_card p x.val).symm ▸ (Finset.mem_filter.mp x.property).2
  obtain ⟨E,he,hcard,hd⟩ := two_recoverable S hS N (fun _ _ ⟨c,ha,hb⟩ => ⟨c,hb,ha⟩) (fun a ha =>
    ⟨squareMate ts W a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(squareMate_class ts W a).trans (Finset.mem_filter.mp ha).2⟩,
      (squareMate_ne ts W a).symm,mate_neighbor W a⟩)
  refine ⟨E,he,hcard.trans (congrArg (·-2) (squareClassOccurrenceSet_card p x.val)),?_⟩
  intro a ha
  rcases hd a ha with h | ⟨b,hb,c,cb,ca⟩
  · exact expand_self _ _ h
  · exact expand_step _ hb cb ca

private theorem expand_mono {ts : Positions → DerivationTree} (r : Setoid (CircleOccurrence (Shapes ts)))
    {A B : Finset (Rows ts)} (h : A ⊆ B) : expand r A ⊆ expand r B :=
  by
    apply Finset.union_subset_union h
    intro c hc
    obtain ⟨a,ha,hca⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨a,h ha,hca⟩

/-- All exceptional rows at deficit z are one column-neighborhood step from
at most 2z rows, even when middle rows occur away from the original roots. -/
theorem first_wick_exceptional_row_seeds {ts : Positions → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p) (z : ℕ) (hz : dimensionDeficit ts p ≤ z) :
    ∃ E : Finset (Rows ts), E.card ≤ 2*z ∧ exceptionalSquareOccurrences p ⊆ expand p.circle E := by
  let E (x : exceptionalSquares p) := (class_seeds p W x).choose
  let U := Finset.univ.biUnion E
  have hc := exceptional_square_appearance_excess_le_middle_occurrences p
  rw [← Finset.sum_coe_sort (exceptionalSquares p)] at hc
  have hM := middleSquares_total_le_twice_deficit ts 1 p (overlapMoment_ne_zero_of_witness ts (by decide) p W)
  have hcost : (middleOccurrences p.square Sigma.fst).card ≤ 2*z := by
    rw [exceptionalExcess_middle_occurrence_card]
    omega
  refine ⟨U,Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun x _ => (class_seeds p W x).choose_spec.2.1.le)).trans
    (hc.trans hcost)),?_⟩
  intro a ha
  let x : exceptionalSquares p := ⟨Quotient.mk p.square a,(Finset.mem_filter.mp ha).2⟩
  have hs : a ∈ squareClassOccurrenceSet p x.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  exact expand_mono p.circle (Finset.subset_biUnion_of_mem E (Finset.mem_univ x)) ((class_seeds p W x).choose_spec.2.2 hs)

private theorem branch_rows_at_deficit {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) (z : ℕ) (hz : dimensionDeficit ts p ≤ z) :
    (firstTreeBranchRows p.circle).card ≤ 3*(z+7) := by
  have he := weightedMiddleTotal_eq_deficit ts 1 p (overlapMoment_ne_zero_of_witness ts (by decide) p W)
  have hc := exceptionalCircleOccurrences_card_le_three_middle p
  have hr := rows_on_columns p (exceptionalCircles p)
  change 4*(firstTreeBranchRows p.circle).card ≤ 2*(exceptionalCircleOccurrences p).card at hr
  have hm : weightedMiddleTotal p ≤ 2*z+14 := by
    change (weightedMiddleTotal p:ℤ) = 16-2+2*dimensionDeficit ts p at he
    omega
  unfold weightedMiddleTotal at hm
  simp only [Finset.sum_add_distrib] at hm
  omega

/-- All Wick-live square completions of a prescribed column relation, at any
fixed deficit bound z, cost O_z((1+R)^(2z)) on a word of total tree cost R. -/
theorem first_excess_patterns_le_circle_count (z : ℕ) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (fun i => (w i).val) p ≤ z) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^(2*z)*(F.image TraceOverlapPattern.circle).card := by
  let k := 2*z
  let D := 129*k
  refine ⟨2^(D*D)*16^(3*(z+7)),?_⟩
  intro f w F hF
  let ts := fun i => (w i).val
  apply count_square_addresses w F k _ (fun p E => exceptionalSquareOccurrences p ⊆ expand p.circle E.val)
  · intro p hp
    obtain ⟨E,he,hsub⟩ := first_wick_exceptional_row_seeds p (hF p hp).1.some z (hF p hp).2
    exact ⟨⟨E,he⟩,hsub⟩
  · intro r hr E
    obtain ⟨p₀,h₀,rfl⟩ := Finset.mem_image.mp hr
    have hc := (expand_card p₀ E.val).trans (Nat.mul_le_mul_left 129 E.property)
    have hbr := branch_rows_at_deficit p₀ (hF p₀ h₀).1.some z (hF p₀ h₀).2
    apply le_trans _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hc hc))
      (Nat.pow_le_pow_right (by decide : 0 < 16) hbr))
    apply wick_localized_row_record_count w _ p₀.circle (expand p₀.circle E.val)
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨h₁,h₂,h₃⟩ := hp
    exact ⟨(hF _ h₁).1,h₂,h₂ ▸ h₃⟩

/-- One pointer to a class representative for each of its other occurrences. -/
private noncomputable def rowStars {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) :
    Finset (Rows ts × Rows ts) :=
  (exceptionalSquares p).biUnion fun c => ((squareClassOccurrenceSet p c).erase c.out).image fun a => (a,c.out)

private theorem star_mem {ts : Positions → DerivationTree} {p : TraceOverlapPattern (Shapes ts)} {a b : Rows ts} :
    (a,b) ∈ rowStars p ↔ a ∈ exceptionalSquareOccurrences p ∧ a ≠ b ∧ b = (Quotient.mk p.square a).out := by
  constructor
  · intro h
    obtain ⟨c,hc,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    have he := (Finset.mem_filter.mp hx).2
    change Quotient.mk p.square x = c at he
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hc⟩,hne,congrArg Quotient.out he.symm⟩
  · rintro ⟨ha,hne,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨Quotient.mk p.square a,(Finset.mem_filter.mp ha).2,
      Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩,rfl⟩⟩

private theorem star_card {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) (z : ℕ) (hz : dimensionDeficit ts p ≤ z) : (rowStars p).card ≤ 4*z := by
  apply Finset.card_biUnion_le.trans
  have hc (c : Quotient p.square) (h : c ∈ exceptionalSquares p) :
      (((squareClassOccurrenceSet p c).erase c.out).image fun a => (a,c.out)).card ≤
        2*((appearanceBlocks p.square Sigma.fst c).card - 2) := by
    apply Finset.card_image_le.trans
    have hrep : c.out ∈ squareClassOccurrenceSet p c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq c⟩
    rw [Finset.card_erase_of_mem hrep,
      squareClassOccurrenceSet_card]
    have := (Finset.mem_filter.mp h).2
    omega
  apply (Finset.sum_le_sum hc).trans
  rw [←Finset.mul_sum]
  have hM := middleSquares_total_le_twice_deficit ts 1 p (overlapMoment_ne_zero_of_witness ts (by decide) p W)
  have hb := exceptional_square_appearance_excess_le_middle_occurrences p
  rw [exceptionalExcess_middle_occurrence_card] at hb
  omega

private noncomputable def starRep {α : Type*} [DecidableEq α] (G : Finset (α × α)) (a : α) : α :=
  if h : ∃ b, (a,b) ∈ G then h.choose else a

private theorem starRep_eq {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (a : Rows ts) (ha : a ∈ exceptionalSquareOccurrences p) :
    starRep (rowStars p) a = (Quotient.mk p.square a).out := by
  unfold starRep
  split_ifs with h
  · exact (star_mem.mp h.choose_spec).2.2
  · by_contra hne
    exact h ⟨_,star_mem.mpr ⟨ha,hne,rfl⟩⟩

private theorem star_nodes {ts : Positions → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) : exceptionalSquareOccurrences p = (rowStars p).image Prod.fst ∪ (rowStars p).image Prod.snd := by
  ext a
  constructor
  · intro ha
    by_cases h : a = (Quotient.mk p.square a).out
    · let b := squareMate ts W a
      have hb : b ∈ exceptionalSquareOccurrences p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (squareMate_class ts W a) ▸ (Finset.mem_filter.mp ha).2⟩
      have he : a = (Quotient.mk p.square b).out := h.trans (congrArg Quotient.out (squareMate_class ts W a).symm)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b,a),star_mem.mpr ⟨hb,squareMate_ne ts W a,he⟩,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,_),star_mem.mpr ⟨ha,h,rfl⟩,rfl⟩)
  · intro ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨⟨b,c⟩,hm,rfl⟩ := Finset.mem_image.mp h
      exact (star_mem.mp hm).1
    · obtain ⟨⟨b,c⟩,hm,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hb,_,rfl⟩ := star_mem.mp hm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change Quotient.mk p.square (Quotient.mk p.square b).out ∈ _
      rw [Quotient.out_eq]
      exact (Finset.mem_filter.mp hb).2

private theorem star_fiber {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (r : Setoid (CircleOccurrence (Shapes (fun i => (w i).val))))
    (G : Finset (Rows (fun i => (w i).val) × Rows (fun i => (w i).val)))
    (hF : ∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ p.circle = r ∧ rowStars p = G) :
    F.card ≤ 16^(firstTreeBranchRows r).card := by
  let U := G.image Prod.fst ∪ G.image Prod.snd
  have Ueq (p) (hp : p ∈ F) : exceptionalSquareOccurrences p = U := by
    rw [star_nodes p (hF _ hp).1.some,(hF _ hp).2.2]
  have read (p) (hp : p ∈ F) (a) (ha : a ∈ U) : starRep G a = (Quotient.mk p.square a).out := by
    rw [←(hF _ hp).2.2]
    exact starRep_eq p a (Ueq p hp ▸ ha)
  apply (wick_row_record_count w F r U (fun p hp => ⟨(hF p hp).1,(hF p hp).2.1,(Ueq p hp).subset⟩)
    Unit (fun _ => ()) (fun u v _ a ha b hb => ?_)).trans_eq (by simp)
  have iff (x : F) : x.val.square.r a b ↔ starRep G a = starRep G b := by
    rw [read x.val x.property a ha, read x.val x.property b hb]
    exact ⟨fun h => congrArg Quotient.out (Quotient.sound h),fun h => Quotient.exact (Quotient.out_injective h)⟩
  exact (iff u).trans (iff v).symm

/-- Uniform in the deficit: the number of ways to fill rows over each column
relation is at most exponential in z times (1+R)^(8z). -/
theorem first_excess_patterns_le_uniform_circle_count (z : ℕ) {f : DerivationTree →₀ ℝ} (w : Positions → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val))))
    (hF : ∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (fun i => (w i).val) p ≤ z) :
    F.card ≤ 16^(3*(z+7))*(1+∑ i, (w i).val.cost)^(8*z)*(F.image TraceOverlapPattern.circle).card := by
  let ts := fun i => (w i).val
  let Code := BoundedExceptionalSubset (Rows ts × Rows ts) (4*z)
  let code (p : F) : Code := ⟨rowStars p.val,star_card p.val (hF _ p.property).1.some z (hF _ p.property).2⟩
  have nc : Fintype.card Code ≤ (1+∑ i, (w i).val.cost)^(8*z) := by
    have h := card_boundedExceptionalSubset_le (α := Rows ts × Rows ts) (4*z)
    have he : Fintype.card (Rows ts) = ∑ i, (w i).val.cost := by
      rw [←Nat.card_eq_fintype_card]
      exact square_occurrence_card_eq_total_cost ts
    rw [Fintype.card_prod,he] at h
    rw [←Nat.card_eq_fintype_card (α:=Code),show 8*z = 2*(4*z) by omega,pow_mul]
    have sqbound (n : ℕ) : n*n+1 ≤ (1+n)^2 := by nlinarith
    exact h.trans (Nat.pow_le_pow_left (sqbound _) _)
  let C := F.image TraceOverlapPattern.circle
  have one (r) (hr : r ∈ C) : (F.filter (fun p => p.circle = r)).card ≤
      16^(3*(z+7))*(1+∑ i, (w i).val.cost)^(8*z) := by
    obtain ⟨p₀,h₀,rfl⟩ := Finset.mem_image.mp hr
    let V := fun E : Code => F.filter fun p => p.circle = p₀.circle ∧ rowStars p = E.val
    have sub : (F.filter fun p => p.circle = p₀.circle) ⊆ Finset.univ.biUnion V := by
      intro p hp
      obtain ⟨hf,hr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨code ⟨p,hf⟩,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hf,hr,rfl⟩⟩
    calc _ ≤ ∑ E, (V E).card := (Finset.card_le_card sub).trans Finset.card_biUnion_le
         _ ≤ ∑ _ : Code, 16^(3*(z+7)) := Finset.sum_le_sum (fun E _ =>
            (star_fiber w (V E) p₀.circle E.val (fun p hp => ⟨(hF p (Finset.mem_filter.mp hp).1).1,
              (Finset.mem_filter.mp hp).2⟩)).trans (Nat.pow_le_pow_right (by decide) (branch_rows_at_deficit p₀
                (hF p₀ h₀).1.some z (hF p₀ h₀).2)))
         _ = 16^(3*(z+7))*Fintype.card Code := by simp [Nat.mul_comm]
         _ ≤ _ := Nat.mul_le_mul_left _ nc
  calc F.card = ∑ r ∈ C, (F.filter fun p => p.circle = r).card :=
        Finset.card_eq_sum_card_fiberwise fun _ h => Finset.mem_image_of_mem _ h
       _ ≤ ∑ _ ∈ C, 16^(3*(z+7))*(1+∑ i, (w i).val.cost)^(8*z) := Finset.sum_le_sum one
       _ = _ := by simp [C,Nat.mul_comm]

end EllipsoidFitting.Roadmap.ShortCollision
