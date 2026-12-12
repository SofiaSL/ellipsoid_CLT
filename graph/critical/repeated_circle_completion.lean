import graph.critical.even_restriction_confinement
import graph.defect_port_cut
import graph.core.square

/-!
# Repeated circle completion

This module collects the following parts, each in its own section:

- `middle_circle_ports`: Literal ports of middle circles
- `internal_circle_budget`: Half of the critical middle-circle budget is internal
- `repeated_circle_completion`: One actual mate determines a repeated-column pair
-/

/-! ## `middle_circle_ports` -/

section

/-!
# Literal ports of middle circles

Middle circles need not be internal or meet both row directions, even at
critical deficit. This file keeps the degree-one boundary case and both
degree-two internal cases. A FIRST/LAST mixed column is necessarily the
two-distinct-rows case and has exactly one slot on its LAST side.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem circlePort_two_terms_le_sum {α : Type*} [Fintype α]
    (w : α → ℕ) (a b : α) (hab : a ≠ b) : w a + w b ≤ ∑ x, w x := by
  classical
  have hs : ({a,b} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hs
    (fun x _ _ => Nat.zero_le (w x))
  simpa only [Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_singleton, hab, not_false_eq_true] using hh

private theorem circlePort_three_terms_le_sum {α : Type*} [Fintype α]
    (w : α → ℕ) (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    w a + (w b + w c) ≤ ∑ x, w x := by
  classical
  have hs : ({a,b,c} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hs
    (fun x _ _ => Nat.zero_le (w x))
  simpa only [Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, hab, hac, hbc,
    or_self, not_false_eq_true] using hh

private theorem circlePort_sum_two_cases {α : Type*} [Fintype α]
    (w : α → ℕ) (h : (∑ a, w a) = 2) :
    (∃ a, w a = 2 ∧ ∀ b, b ≠ a → w b = 0) ∨
      (∃ a b, a ≠ b ∧ w a = 1 ∧ w b = 1 ∧
        ∀ c, c ≠ a → c ≠ b → w c = 0) := by
  classical
  have hex : ∃ a, w a ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz : (∑ a, w a) = 0 := Finset.sum_eq_zero (fun a _ => hn a)
    omega
  obtain ⟨a,ha⟩ := hex
  have ha_le : w a ≤ 2 := by
    have hh := Finset.single_le_sum (fun x (_ : x ∈ Finset.univ) => Nat.zero_le (w x))
      (Finset.mem_univ a)
    omega
  by_cases ha2 : w a = 2
  · left
    refine ⟨a,ha2,?_⟩
    intro b hba
    have hh := circlePort_two_terms_le_sum w a b (Ne.symm hba)
    omega
  · have ha1 : w a = 1 := by omega
    have hex' : ∃ b, b ≠ a ∧ w b ≠ 0 := by
      by_contra hn
      push Not at hn
      have hs : (∑ x, w x) = w a := by
        apply Finset.sum_eq_single a
        · intro b _ hba
          exact hn b hba
        · simp
      omega
    obtain ⟨b,hba,hb⟩ := hex'
    have hh := circlePort_two_terms_le_sum w a b (Ne.symm hba)
    have hb1 : w b = 1 := by omega
    right
    refine ⟨a,b,Ne.symm hba,ha1,hb1,?_⟩
    intro c hca hcb
    have hh' := circlePort_three_terms_le_sum w a b c
      (Ne.symm hba) (Ne.symm hca) (Ne.symm hcb)
    omega

/-- The original column sum retains the literal degree-one boundary case. -/
theorem encoded_circle_column_sum {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (c : Fin (Shapes ts i).circles) :
    (∑ a : Fin (Shapes ts i).squares, (Shapes ts i).index a c) =
      if c = (Shapes ts i).left ∨ c = (Shapes ts i).right then 1 else 2 := by
  have hh := columnSlot_card ts ⟨i,c⟩
  simpa only [ColumnSlot, Nat.card_sigma, Nat.card_fin] using hh

/-- Both original boundary columns contain just the root's index-one slot. -/
theorem encoded_boundary_circle_index {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (c : Fin (Shapes ts i).circles)
    (hc : c = (Shapes ts i).left ∨ c = (Shapes ts i).right)
    (a : Fin (Shapes ts i).squares) :
    (Shapes ts i).index a c = if a = encodedRootRow ts i then 1 else 0 := by
  have ha : a = encodedRootRow ts i ↔ a.val = 0 := by
    constructor
    · intro hh
      exact congrArg Fin.val hh
    · intro hh
      exact Fin.ext hh
  rcases hc with rfl | rfl
  · have hh := (Cactus.encode_rootedBoundary (ts i) a.val).1
    change (Shapes ts i).index a (Shapes ts i).left = if a.val = 0 then 1 else 0 at hh
    simpa only [ha] using hh
  · have hh := (Cactus.encode_rootedBoundary (ts i) a.val).2
    change (Shapes ts i).index a (Shapes ts i).right = if a.val = 0 then 1 else 0 at hh
    simpa only [ha] using hh

/-- An interior column is either one repeated index-two edge or two
distinct index-one edges. No appearance or direction assumption is made. -/
theorem encoded_interior_circle_cases {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (c : Fin (Shapes ts i).circles)
    (hl : c ≠ (Shapes ts i).left) (hr : c ≠ (Shapes ts i).right) :
    (∃ a, (Shapes ts i).index a c = 2 ∧
      ∀ b, b ≠ a → (Shapes ts i).index b c = 0) ∨
    (∃ a b, a ≠ b ∧ (Shapes ts i).index a c = 1 ∧
      (Shapes ts i).index b c = 1 ∧
      ∀ e, e ≠ a → e ≠ b → (Shapes ts i).index e c = 0) := by
  apply circlePort_sum_two_cases
  simpa only [hl,hr,or_self,ite_false] using encoded_circle_column_sum ts i c

/-- A circle that actually joins FIRST and LAST rows is internal, middle,
and has exactly those two index-one incidences. This conclusion is
conditional on the two actual row directions. -/
theorem first_last_circle_ports {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (a b : Fin (Shapes ts i).squares)
    (c : Fin (Shapes ts i).circles)
    (ha : squareFirst p ⟨i,a⟩ = i) (hb : squareLast p ⟨i,b⟩ = i)
    (hac : 0 < (Shapes ts i).index a c) (hbc : 0 < (Shapes ts i).index b c) :
    a ≠ b ∧ c ≠ (Shapes ts i).left ∧ c ≠ (Shapes ts i).right ∧
      BlockMiddleCircle p i c ∧ (Shapes ts i).index a c = 1 ∧
      (Shapes ts i).index b c = 1 ∧
      ∀ e, e ≠ a → e ≠ b → (Shapes ts i).index e c = 0 := by
  classical
  have hab : a ≠ b := by
    intro he
    subst b
    have hh := square_first_lt_last d p
      (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i,a⟩
    rw [ha,hb] at hh
    exact (lt_irrefl i) hh
  have hnb : ¬(c = (Shapes ts i).left ∨ c = (Shapes ts i).right) := by
    intro hc
    have hia := encoded_boundary_circle_index ts i c hc a
    have hib := encoded_boundary_circle_index ts i c hc b
    have har : a = encodedRootRow ts i := by
      by_contra hn
      rw [ite_eq_right hn] at hia
      omega
    have hbr : b = encodedRootRow ts i := by
      by_contra hn
      rw [ite_eq_right hn] at hib
      omega
    exact hab (har.trans hbr.symm)
  have hl : c ≠ (Shapes ts i).left := fun hc => hnb (Or.inl hc)
  have hr : c ≠ (Shapes ts i).right := fun hc => hnb (Or.inr hc)
  have hsum : (∑ e : Fin (Shapes ts i).squares, (Shapes ts i).index e c) = 2 := by
    simpa only [hl,hr,or_self,ite_false] using encoded_circle_column_sum ts i c
  have htwo := circlePort_two_terms_le_sum (fun e => (Shapes ts i).index e c) a b hab
  have ha1 : (Shapes ts i).index a c = 1 := by omega
  have hb1 : (Shapes ts i).index b c = 1 := by omega
  refine ⟨hab,hl,hr,?_,ha1,hb1,?_⟩
  · exact ⟨last_square_forces_circle_past d p
      (fun j => Cactus.encode_index_le_two (ts j)) h i b c hbc hb,
      first_square_forces_circle_future d p
      (fun j => Cactus.encode_index_le_two (ts j)) h i a c hac ha⟩
  · intro e hea heb
    have hh := circlePort_three_terms_le_sum (fun e => (Shapes ts i).index e c)
      a b e hab (Ne.symm hea) (Ne.symm heb)
    omega

/-- At an actual mixed circle, the LAST-side original Fourier slot is
unique. This spends one slot, not the whole two-slot column. -/
theorem first_last_circle_last_slot_unique {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (a b : Fin (Shapes ts i).squares)
    (c : Fin (Shapes ts i).circles)
    (ha : squareFirst p ⟨i,a⟩ = i) (hb : squareLast p ⟨i,b⟩ = i)
    (hac : 0 < (Shapes ts i).index a c) (hbc : 0 < (Shapes ts i).index b c)
    (s t : ColumnSlot ts ⟨i,c⟩)
    (hs : squareLast p ⟨i,s.1⟩ = i) (ht : squareLast p ⟨i,t.1⟩ = i) : s = t := by
  have hp := first_last_circle_ports ts d p h i a b c ha hb hac hbc
  have hrow (x : ColumnSlot ts ⟨i,c⟩) (hx : squareLast p ⟨i,x.1⟩ = i) : x.1 = b := by
    have hne : x.1 ≠ a := by
      intro he
      have hh := square_first_lt_last d p
        (fun j => Cactus.encode_index_le_two (ts j))
        (fun j => Cactus.encode_square_not_isolated (ts j)) h ⟨i,a⟩
      have hx' : squareLast p ⟨i,a⟩ = i := he ▸ hx
      rw [ha,hx'] at hh
      exact (lt_irrefl i) hh
    by_contra hn
    have hz := hp.2.2.2.2.2.2 x.1 hne hn
    have hpos : 0 < (Shapes ts i).index x.1 c := Fin.pos x.2
    exact (Nat.ne_of_gt hpos) hz
  have hsrow : s.1 = b := hrow s hs
  have htrow : t.1 = b := hrow t ht
  rcases s with ⟨u,n⟩
  rcases t with ⟨v,m⟩
  change u = b at hsrow
  change v = b at htrow
  subst u
  subst v
  have hn : n.val = 0 := by
    have hh : n.val < 1 := lt_of_lt_of_le n.isLt (Nat.le_of_eq hp.2.2.2.2.2.1)
    omega
  have hm : m.val = 0 := by
    have hh : m.val < 1 := lt_of_lt_of_le m.isLt (Nat.le_of_eq hp.2.2.2.2.2.1)
    omega
  have he : n = m := Fin.ext (hn.trans hm.symm)
  cases he
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `internal_circle_budget` -/

section

/-!
# Half of the critical middle-circle budget is internal

At a zero-middle-square S step the actual root row is FIRST or LAST.
The incoming trace circle is already past and the outgoing one still
future. Consequently a FIRST root forces the left boundary to be middle;
a LAST root forces the right boundary to be middle. A critical circle
step has just two middle circles, leaving at most one internal circle.

This is an actual source-port budget. It does not assert that boundary
mate references have already been recovered by a global decoder.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def internalMiddleCircles {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (i : Fin k) :=
  (middleCircles p i).filter (fun c => c ≠ (τ i).left ∧ c ≠ (τ i).right)

theorem internalMiddleCircles_subset {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (i : Fin k) :
    internalMiddleCircles p i ⊆ middleCircles p i := Finset.filter_subset _ _

/-- This direction-dependent boundary is a literal actual middle circle,
including in the pure-FIRST and pure-LAST counterexamples. -/
theorem S_root_direction_forces_middle_boundary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hM : (middleSquares p i).card = 0) :
    (squareFirst p ⟨i,encodedRootRow ts i⟩ = i ∧
      BlockMiddleCircle p i (Shapes ts i).left) ∨
    (squareLast p ⟨i,encodedRootRow ts i⟩ = i ∧
      BlockMiddleCircle p i (Shapes ts i).right) := by
  have hn : ¬BlockMiddleSquare p i (encodedRootRow ts i) := by
    intro hm
    have hp : 0 < (middleSquares p i).card := Finset.card_pos.mpr
      ⟨encodedRootRow ts i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    omega
  have hleft : (Shapes ts i).index (encodedRootRow ts i) (Shapes ts i).left = 1 := by
    simpa only [ite_true] using encoded_boundary_circle_index ts i (Shapes ts i).left
      (Or.inl rfl) (encodedRootRow ts i)
  have hright : (Shapes ts i).index (encodedRootRow ts i) (Shapes ts i).right = 1 := by
    simpa only [ite_true] using encoded_boundary_circle_index ts i (Shapes ts i).right
      (Or.inr rfl) (encodedRootRow ts i)
  obtain ⟨hpast,hfuture⟩ := S_boundary_circle_past_future ts p i hS
  rcases square_first_or_last_of_not_middle p i (encodedRootRow ts i) hn with hf | hl
  · exact Or.inl ⟨hf,hpast,first_square_forces_circle_future d p
      (fun j => Cactus.encode_index_le_two (ts j)) h i (encodedRootRow ts i)
      (Shapes ts i).left (by rw [hleft]; decide) hf⟩
  · exact Or.inr ⟨hl,last_square_forces_circle_past d p
      (fun j => Cactus.encode_index_le_two (ts j)) h i (encodedRootRow ts i)
      (Shapes ts i).right (by rw [hright]; decide) hl,hfuture⟩

/-- A zero-square S block has a middle boundary outside its internal set. -/
theorem internalMiddleCircles_card_add_one_le_of_no_middle_squares {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hM : (middleSquares p i).card = 0) :
    (internalMiddleCircles p i).card + 1 ≤ (middleCircles p i).card := by
  classical
  have hex : ∃ c : Fin (Shapes ts i).circles,
      c ∈ middleCircles p i ∧ c ∉ internalMiddleCircles p i := by
    rcases S_root_direction_forces_middle_boundary ts d p h i hS hM with
      ⟨_,hc⟩ | ⟨_,hc⟩
    · refine ⟨(Shapes ts i).left,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,?_⟩
      intro hi
      exact (Finset.mem_filter.mp hi).2.1 rfl
    · refine ⟨(Shapes ts i).right,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,?_⟩
      intro hi
      exact (Finset.mem_filter.mp hi).2.2 rfl
  obtain ⟨c,hc,hci⟩ := hex
  have hsub : insert c (internalMiddleCircles p i) ⊆ middleCircles p i := by
    intro e he
    rcases Finset.mem_insert.mp he with he | he
    · exact he.symm ▸ hc
    · exact internalMiddleCircles_subset p i he
  have hh := Finset.card_le_card hsub
  simpa only [Finset.card_insert_of_notMem hci] using hh

theorem internalMiddleCircles_card_le_one_of_critical {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    (internalMiddleCircles p i).card ≤ 1 := by
  have hsub := Finset.card_le_card (internalMiddleCircles_subset p i)
  rcases S_step_middle_cases_of_critical ts d p h hcritical i hS with
    ⟨_,hC⟩ | ⟨hM,hC⟩
  · omega
  · have hh := internalMiddleCircles_card_add_one_le_of_no_middle_squares ts d p h i hS hM
    omega

/-- Two slots per internal critical S-middle circle spend no more than the
entire actual S-middle-circle budget. Boundary handling stays separate. -/
theorem twice_internalMiddleCircles_card_le_of_critical {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p)
    (i : Fin k) (hS : MiddleBlockStep p i) :
    2*(internalMiddleCircles p i).card ≤ (middleCircles p i).card := by
  have hsub := Finset.card_le_card (internalMiddleCircles_subset p i)
  have hsmall := internalMiddleCircles_card_le_one_of_critical ts d p h hcritical i hS
  rcases S_step_middle_cases_of_critical ts d p h hcritical i hS with
    ⟨_,hC⟩ | ⟨_,hC⟩
  · omega
  · omega

noncomputable def internalMiddleStepCircleOccurrences {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Finset (CircleOccurrence τ) :=
  Finset.univ.filter (fun a => MiddleBlockStep p a.1 ∧ BlockMiddleCircle p a.1 a.2 ∧
    a.2 ≠ (τ a.1).left ∧ a.2 ≠ (τ a.1).right)

theorem internalMiddleStepCircleOccurrences_card {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (internalMiddleStepCircleOccurrences p).card =
      ∑ i, if MiddleBlockStep p i then (internalMiddleCircles p i).card else 0 := by
  classical
  let P := fun a : CircleOccurrence τ => MiddleBlockStep p a.1 ∧
    BlockMiddleCircle p a.1 a.2 ∧ a.2 ≠ (τ a.1).left ∧ a.2 ≠ (τ a.1).right
  have hcard : (internalMiddleStepCircleOccurrences p).card =
      ∑ a : CircleOccurrence τ, if P a then 1 else 0 := by
    simpa only [internalMiddleStepCircleOccurrences,P,Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) P Finset.univ).symm
  rw [hcard,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hS : MiddleBlockStep p i
  · simp only [P,hS,true_and,ite_true]
    rw [show (internalMiddleCircles p i) = Finset.univ.filter
        (fun c : Fin (τ i).circles => BlockMiddleCircle p i c ∧
          c ≠ (τ i).left ∧ c ≠ (τ i).right) by
      ext c
      simp only [internalMiddleCircles,middleCircles,Finset.mem_filter,
        Finset.mem_univ,true_and]]
    simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ)
      (fun c : Fin (τ i).circles => BlockMiddleCircle p i c ∧
        c ≠ (τ i).left ∧ c ≠ (τ i).right) Finset.univ
  · simp only [P,hS,false_and,ite_false,Finset.sum_const_zero]

/-- Global critical source-port budget, using literal S-circle occurrences. -/
theorem twice_internalMiddleStepCircleOccurrences_card_le_of_critical {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p) :
    2*(internalMiddleStepCircleOccurrences p).card ≤
      (middleStepCircleOccurrences p).card := by
  rw [internalMiddleStepCircleOccurrences_card,middleStepCircleOccurrences_card,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hS : MiddleBlockStep p i
  · simp only [hS,ite_true]
    exact twice_internalMiddleCircles_card_le_of_critical ts d p h hcritical i hS
  · simp only [hS,ite_false,mul_zero,le_refl]

/-- Both original slots of every internal S-middle circle together fit
inside C. This does not count independent target images for the boundaries. -/
theorem internalMiddleStepColumnSlots_card_le_of_critical {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hcritical : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p) :
    Nat.card (Σ a : internalMiddleStepCircleOccurrences p, ColumnSlot ts a.val) ≤
      (middleStepCircleOccurrences p).card := by
  classical
  calc
    _ = ∑ a : internalMiddleStepCircleOccurrences p, Nat.card (ColumnSlot ts a.val) :=
      Nat.card_sigma
    _ = ∑ _a : internalMiddleStepCircleOccurrences p, 2 := by
      apply Finset.sum_congr rfl
      intro a _
      have ha := (Finset.mem_filter.mp a.property).2
      rw [columnSlot_card]
      simp only [ha.2.2.1,ha.2.2.2,or_self,ite_false]
    _ = 2*(internalMiddleStepCircleOccurrences p).card := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
      omega
    _ ≤ _ := twice_internalMiddleStepCircleOccurrences_card_le_of_critical ts d p h hcritical

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `repeated_circle_completion` -/

section

/-!
# One actual mate determines a repeated-column pair

When the intrinsic two slots of a physical circle lie on one regular
square, their mates lie on one target square. Circle-class injectivity in
that target block then puts the two target slots at one physical circle.
Thus the Wick mate commutes with the intrinsic circle swap in this case,
even when the circle is middle or deleted. No corresponding assertion is
made for a column with two distinct source square rows.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem repeatedCircle_node_eq_of_block_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts))
    (x y : FourierSlotOccurrence (Shapes ts)) (hb : x.1.1 = y.1.1)
    (hc : Quotient.mk p.circle (slotCircle ts x) =
      Quotient.mk p.circle (slotCircle ts y)) : slotNode ts x = slotNode ts y := by
  rcases x with ⟨⟨i,⟨a,c⟩⟩,n⟩
  rcases y with ⟨⟨j,⟨b,e⟩⟩,m⟩
  change i = j at hb
  subst j
  have hce : c = e := p.circle_injective i c e (Quotient.exact hc)
  subst e
  rfl

/-- Target-node compatibility here follows from the actual regular-square
mate, not a supplied transport or retained-circle hypothesis. -/
theorem mate_circleSlotSwap_commute_of_same_regular_square {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : RegularSquare ts p (slotSquare ts a))
    (hsquare : slotSquare ts (circleSlotSwap ts a) = slotSquare ts a) :
    W.mate (circleSlotSwap ts a) = circleSlotSwap ts (W.mate a) := by
  have hsreg : RegularSquare ts p (slotSquare ts (circleSlotSwap ts a)) :=
    hsquare.symm ▸ ha
  have hmatesquare : slotSquare ts (W.mate (circleSlotSwap ts a)) =
      slotSquare ts (W.mate a) :=
    (mate_slotSquare ts W (circleSlotSwap ts a) hsreg).trans
      ((congrArg (squareMate ts W) hsquare).trans (mate_slotSquare ts W a ha).symm)
  have hsourcecircle : Quotient.mk p.circle (slotCircle ts (circleSlotSwap ts a)) =
      Quotient.mk p.circle (slotCircle ts a) := by
    rw [← nodeClass_slotNode, ← nodeClass_slotNode, slotNode_circleSlotSwap]
  have htargetcircle :
      Quotient.mk p.circle (slotCircle ts (W.mate (circleSlotSwap ts a))) =
        Quotient.mk p.circle (slotCircle ts (W.mate a)) :=
    (W.mate_circle_class (circleSlotSwap ts a)).trans
      (hsourcecircle.trans (W.mate_circle_class a).symm)
  have htargetnode := repeatedCircle_node_eq_of_block_class ts p
    (W.mate (circleSlotSwap ts a)) (W.mate a)
    (congrArg (fun b : SquareOccurrence (Shapes ts) => b.1) hmatesquare) htargetcircle
  have hne : W.mate a ≠ W.mate (circleSlotSwap ts a) := by
    intro hh
    exact circleSlotSwap_ne ts a (W.mate.injective hh).symm
  exact (circleSlotSwap_eq_of_node_eq_of_ne ts (W.mate a)
    (W.mate (circleSlotSwap ts a)) htargetnode.symm hne).symm

/-- Two actual slots in the same square and physical circle are forced to
be each other's intrinsic circle swap before applying the preceding result. -/
theorem mate_other_slot_eq_circle_swap_of_same_regular_square {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (a b : FourierSlotOccurrence (Shapes ts))
    (ha : RegularSquare ts p (slotSquare ts a))
    (hsquare : slotSquare ts b = slotSquare ts a)
    (hcircle : slotNode ts a = slotNode ts b) (hab : a ≠ b) :
    W.mate b = circleSlotSwap ts (W.mate a) := by
  have hswap := circleSlotSwap_eq_of_node_eq_of_ne ts a b hcircle hab
  have hs : slotSquare ts (circleSlotSwap ts a) = slotSquare ts a := by
    rw [hswap]
    exact hsquare
  simpa only [hswap] using mate_circleSlotSwap_commute_of_same_regular_square ts W a ha hs

/-- This is an actual local one-reference reconstruction statement for the
index-two/same-row case, valid across different original overlap patterns. -/
theorem repeated_circle_other_mate_eq_of_one_mate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a b : FourierSlotOccurrence (Shapes ts))
    (ha : RegularSquare ts p (slotSquare ts a))
    (ha' : RegularSquare ts q (slotSquare ts a))
    (hsquare : slotSquare ts b = slotSquare ts a)
    (hcircle : slotNode ts a = slotNode ts b) (hab : a ≠ b)
    (hknown : W.mate a = V.mate a) : W.mate b = V.mate b := by
  rw [mate_other_slot_eq_circle_swap_of_same_regular_square ts W a b ha hsquare hcircle hab,
    mate_other_slot_eq_circle_swap_of_same_regular_square ts V a b ha' hsquare hcircle hab,
    hknown]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
