import graph.core.square
import graph.core.physical
import graph.wick.matching_edge_chart
import graph.wick.slot_color_relation_equiv
import graph.finite.exceptional_count

/-!
# Exceptional encoding

This module collects the following parts, each in its own section:

- `ambient_count`: Exact sizes of the actual physical source alphabets
- `block_boundary_entry`: A physical step between original blocks enters through a boundary
- `exceptional_encoding`: Actual exceptional-square slot and partition records
-/

/-! ## `ambient_count` -/

section

/-!
# Exact sizes of the actual physical source alphabets

Each encoded square has four Fourier slots and each trace-glued physical
circle has two. Double-counting the same original slots gives exactly two
physical circle nodes per square, including the empty trace.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def rowSlotTotalEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    (Σ b : SquareOccurrence (Shapes ts), RowFiber ts b) ≃
      FourierSlotOccurrence (Shapes ts) where
  toFun a := rowFiberSlot ts a.1 a.2
  invFun a := ⟨slotSquare ts a, ⟨a.1.2.2, a.2⟩⟩
  left_inv := by rintro ⟨⟨i, b⟩, ⟨c, n⟩⟩; rfl
  right_inv := by rintro ⟨⟨i, b, c⟩, n⟩; rfl

theorem original_slot_card_eq_four_square_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Nat.card (FourierSlotOccurrence (Shapes ts)) =
      4 * Nat.card (SquareOccurrence (Shapes ts)) := by
  rw [← Nat.card_congr (rowSlotTotalEquiv ts), Nat.card_sigma]
  have hrow (b : SquareOccurrence (Shapes ts)) : Nat.card (RowFiber ts b) = 4 := by
    rw [Nat.card_congr (rowFiberNumbering ts b), Nat.card_fin]
  simp only [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

theorem original_slot_card_eq_two_circle_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Nat.card (FourierSlotOccurrence (Shapes ts)) = 2 * Nat.card (CircleNode ts) := by
  rw [← Nat.card_congr (circleSlotTotalEquiv ts), Nat.card_sigma]
  have hcircle (x : CircleNode ts) : Fintype.card (CircleSlotFiber ts x) = 2 := by
    simpa only [Nat.card_eq_fintype_card] using circleSlotFiber_card ts x
  simp only [Nat.card_eq_fintype_card, hcircle, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  exact Nat.mul_comm _ _

theorem square_occurrence_card_eq_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Nat.card (SquareOccurrence (Shapes ts)) = ∑ i, (ts i).cost := by
  simp only [SquareOccurrence, Nat.card_sigma, Nat.card_fin, Shapes,
    FramedShape.toShape_squares, Cactus.encode_squares]

theorem physical_circle_card_eq_twice_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Nat.card (CircleNode ts) = 2 * ∑ i, (ts i).cost := by
  have hr := original_slot_card_eq_four_square_card ts
  have hc := original_slot_card_eq_two_circle_card ts
  rw [square_occurrence_card_eq_total_cost] at hr
  omega

theorem original_slot_card_eq_four_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Nat.card (FourierSlotOccurrence (Shapes ts)) = 4 * ∑ i, (ts i).cost := by
  rw [original_slot_card_eq_four_square_card, square_occurrence_card_eq_total_cost]

theorem total_cost_le_arity_vertex_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (Dv : ℕ)
    (hDv : ∀ i, (Shapes ts i).vertexCount ≤ Dv) :
    (∑ i, (ts i).cost) ≤ k * Dv := by
  calc
    _ ≤ ∑ _i : Fin k, Dv := by
      apply Finset.sum_le_sum
      intro i _
      have hc : (ts i).cost = (Shapes ts i).squares := by
        simp only [Shapes, FramedShape.toShape_squares, Cactus.encode_squares]
      rw [hc]
      exact (Nat.le_add_right _ _).trans (hDv i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]

theorem physical_circle_card_le_twice_arity_vertex_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (Dv : ℕ)
    (hDv : ∀ i, (Shapes ts i).vertexCount ≤ Dv) :
    Nat.card (CircleNode ts) ≤ 2 * (k * Dv) := by
  rw [physical_circle_card_eq_twice_total_cost]
  exact Nat.mul_le_mul_left 2 (total_cost_le_arity_vertex_budget ts Dv hDv)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `block_boundary_entry` -/

section

/-!
# A physical step between original blocks enters through a boundary

The only physical identifications in the original trace source are the
right boundary of one block and the next block's left boundary. Internal
circle occurrences remain private to their original blocks. Consequently,
first entering a new block along the physical source graph provides a
boundary incidence, before any overlap or Wick information is used.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def BoundaryCircleOccurrence {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : CircleOccurrence (Shapes ts)) : Prop :=
  a.2 = (Shapes ts a.1).left ∨ a.2 = (Shapes ts a.1).right

theorem boundaryCircleOccurrence_of_outgoing_node {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : CircleOccurrence (Shapes ts))
    (i : Fin k) (ha : occurrenceNode ts a = .inr i) : BoundaryCircleOccurrence ts a := by
  rcases (occurrenceNode_outgoing_iff ts a i).mp ha with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Shared physical circles in distinct blocks are boundary circles in
both blocks. This uses physical trace gluing, not quotient class equality. -/
theorem boundary_of_shared_node_and_block_ne {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a b : CircleOccurrence (Shapes ts))
    (hne : a.1 ≠ b.1) (hnode : occurrenceNode ts a = occurrenceNode ts b) :
    BoundaryCircleOccurrence ts a ∧ BoundaryCircleOccurrence ts b := by
  cases hn : occurrenceNode ts a with
  | inl z =>
      have ha := (occurrenceNode_internal_iff ts a z).mp hn
      have hb := (occurrenceNode_internal_iff ts b z).mp (hnode.symm.trans hn)
      exact False.elim (hne (congrArg (fun c : CircleOccurrence (Shapes ts) => c.1)
        (ha.trans hb.symm)))
  | inr i =>
      exact ⟨boundaryCircleOccurrence_of_outgoing_node ts a i hn,
        boundaryCircleOccurrence_of_outgoing_node ts b i (hnode.symm.trans hn)⟩

theorem slot_boundaries_of_shared_node_and_block_ne {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a b : FourierSlotOccurrence (Shapes ts))
    (hne : a.1.1 ≠ b.1.1) (hnode : slotNode ts a = slotNode ts b) :
    BoundaryCircleOccurrence ts (slotCircle ts a) ∧
      BoundaryCircleOccurrence ts (slotCircle ts b) :=
  boundary_of_shared_node_and_block_ne ts (slotCircle ts a) (slotCircle ts b) hne hnode

/-- A known predecessor in another block forces the next row's entering
slot to be a boundary slot. No orientation bit is stored by this fact. -/
theorem entering_boundary_of_other_block_predecessor {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a b : SquareOccurrence (Shapes ts))
    (hne : a.1 ≠ b.1) (c : CircleNode ts)
    (hbc : Adjacent ts (.inl b) (.inr c)) (enter : RowFiber ts a)
    (henter : slotNode ts (rowFiberSlot ts a enter) = c) :
    BoundaryCircleOccurrence ts (slotCircle ts (rowFiberSlot ts a enter)) := by
  obtain ⟨e, he, hnode⟩ := hbc
  let s : RowFiber ts b := ⟨e, ⟨0, Nat.pos_of_ne_zero he⟩⟩
  exact (slot_boundaries_of_shared_node_and_block_ne ts
    (rowFiberSlot ts a enter) (rowFiberSlot ts b s) hne (henter.trans hnode.symm)).1

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `exceptional_encoding` -/

section

/-!
# Actual exceptional-square slot and partition records

The exceptional square occurrences are a union of entire actual square
classes. Their original Fourier slots therefore form a mate-invariant set
of size four times the number of exceptional occurrences. The actual Wick
mate restricts to a legal pairing on that set, whose target alphabet is the
exceptional slots themselves.

An anchor on each exceptional square occurrence records its restricted
actual partition. The anchor is an actual exceptional occurrence of the
same class. These records, decoded regular-row mates, and the recovered
circle setoid reconstruct the original pattern and Wick witness. This is
finite reconstruction and a local Wick-choice count; it does not assert a
global decoder or a variance-weighted overlap bound.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Original slots above a literal set of square occurrences. This type
depends on that set and the original shapes, rather than an overlap pattern. -/
abbrev ExceptionalSlot {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) :=
  {a : FourierSlotOccurrence (Shapes ts) // slotSquare ts a ∈ E}

/-- Regrouping exceptional slots by their original square rows adds no
independent labels or slot choices. -/
def exceptionalSlotRowsEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    ExceptionalSlot ts E ≃ Σ b : E, RowFiber ts b.val where
  toFun a := ⟨⟨slotSquare ts a.val, a.property⟩, ⟨a.val.1.2.2, a.val.2⟩⟩
  invFun a := ⟨rowFiberSlot ts a.1.val a.2, by
    rw [slotSquare_rowFiberSlot]
    exact a.1.property⟩
  left_inv a := by rcases a with ⟨⟨⟨i, b, c⟩, n⟩, ha⟩; rfl
  right_inv a := by rcases a with ⟨⟨⟨i, b⟩, hb⟩, ⟨c, n⟩⟩; rfl

theorem exceptionalSlot_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    Nat.card (ExceptionalSlot ts E) = 4 * E.card := by
  classical
  have hrow (b : E) : Nat.card (RowFiber ts b.val) = 4 := by
    exact (Nat.card_congr (rowFiberNumbering ts b.val)).trans (Nat.card_fin 4)
  calc
    _ = Nat.card (Σ b : E, RowFiber ts b.val) := Nat.card_congr (exceptionalSlotRowsEquiv ts E)
    _ = ∑ b : E, Nat.card (RowFiber ts b.val) := Nat.card_sigma
    _ = ∑ _b : E, 4 := Finset.sum_congr rfl (fun b _ => hrow b)
    _ = 4 * E.card := by simp [Nat.mul_comm]

/-- Actual exceptional-square slots are closed under the original Wick mate. -/
theorem exceptionalSlot_mate_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts)) :
    slotSquare ts (W.mate a) ∈ exceptionalSquareOccurrences p ↔
      slotSquare ts a ∈ exceptionalSquareOccurrences p :=
  exceptionalSquareOccurrence_mem_congr ts p _ _ (W.mate_square_class a)

/-- The actual mate restricted to its exceptional square-slot support. -/
noncomputable def exceptionalMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    Equiv.Perm (ExceptionalSlot ts (exceptionalSquareOccurrences p)) where
  toFun a := ⟨W.mate a.val, (exceptionalSlot_mate_iff ts W a.val).mpr a.property⟩
  invFun a := ⟨W.mate a.val, (exceptionalSlot_mate_iff ts W a.val).mpr a.property⟩
  left_inv a := Subtype.ext (W.mate_involutive a.val)
  right_inv a := Subtype.ext (W.mate_involutive a.val)

@[simp] theorem exceptionalMate_val {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : ExceptionalSlot ts (exceptionalSquareOccurrences p)) :
    (exceptionalMate ts W a).val = W.mate a.val := rfl

theorem exceptionalMate_involutive {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : Function.Involutive (exceptionalMate ts W) := by
  intro a
  exact Subtype.ext (W.mate_involutive a.val)

theorem exceptionalMate_ne {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : ExceptionalSlot ts (exceptionalSquareOccurrences p)) :
    exceptionalMate ts W a ≠ a := by
  intro hh
  exact W.mate_ne a.val (congrArg Subtype.val hh)

/-- Legal restricted Wick choices use only the actual exceptional slots as
their alphabet. Their colors remain original incidence labels. -/
abbrev ExceptionalMateMatching {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) :=
  Wick.Pairing (fun a : ExceptionalSlot ts E => a.val.1)

noncomputable def exceptionalMateMatching {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    ExceptionalMateMatching ts (exceptionalSquareOccurrences p) :=
  ⟨exceptionalMate ts W, exceptionalMate_involutive ts W,
    fun a => W.mate_factor_ne a.val⟩

/-- One target choice per contracted exceptional pair suffices for an upper
bound. This counts only the restricted Wick matching, not class partitions. -/
theorem exceptionalMateMatching_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    Nat.card (ExceptionalMateMatching ts E) ≤ (4 * E.card) ^ (2 * E.card) := by
  classical
  have hc : Fintype.card (ExceptionalSlot ts E) = 4 * E.card := by
    simpa only [Nat.card_eq_fintype_card] using exceptionalSlot_card ts E
  have hh := Wick.pairing_card_le_pow_half (fun a : ExceptionalSlot ts E => a.val.1)
  rw [hc] at hh
  have he : 4 * E.card / 2 = 2 * E.card := by omega
  simpa only [he] using hh

/-- A literal support and a legal pairing on that support. The ambient type
does not contain a latent overlap pattern or Wick witness. -/
abbrev ExceptionalMateRecord {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  Σ E : Finset (SquareOccurrence (Shapes ts)), ExceptionalMateMatching ts E

noncomputable def exceptionalMateRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : ExceptionalMateRecord ts :=
  ⟨exceptionalSquareOccurrences p, exceptionalMateMatching ts W⟩

/-- A proof-independent accessor allows records with different dependent
support types to be compared at the same original slot. -/
noncomputable def exceptionalRecordMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (R : ExceptionalMateRecord ts)
    (a : FourierSlotOccurrence (Shapes ts)) : Option (FourierSlotOccurrence (Shapes ts)) :=
  if ha : slotSquare ts a ∈ R.1 then some ((R.2.val ⟨a, ha⟩).val) else none

theorem exceptionalRecordMate_actual {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotSquare ts a ∈ exceptionalSquareOccurrences p) :
    exceptionalRecordMate ts (exceptionalMateRecord ts W) a = some (W.mate a) := by
  change (if _ : slotSquare ts a ∈ exceptionalSquareOccurrences p then
    some (W.mate a) else none) = some (W.mate a)
  split_ifs
  rfl

theorem mate_eq_on_exceptional_of_record_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hrec : exceptionalMateRecord ts W = exceptionalMateRecord ts V)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotSquare ts a ∈ exceptionalSquareOccurrences p) : W.mate a = V.mate a := by
  have hset : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q :=
    congrArg Sigma.fst hrec
  have haq : slotSquare ts a ∈ exceptionalSquareOccurrences q := hset ▸ ha
  have hh := congrArg (fun R : ExceptionalMateRecord ts => exceptionalRecordMate ts R a) hrec
  rw [exceptionalRecordMate_actual ts W a ha, exceptionalRecordMate_actual ts V a haq] at hh
  exact Option.some.inj hh

/-- Decoded regular-row maps together with the restricted exceptional
matching recover every original Fourier-slot mate. -/
theorem mate_eq_of_exceptionalRecord_and_regular_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hrec : exceptionalMateRecord ts W = exceptionalMateRecord ts V)
    (hregular : ∀ b, RegularSquare ts p b → ∀ a : RowFiber ts b,
      W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a)) :
    W.mate = V.mate := by
  apply Equiv.ext
  intro a
  by_cases ha : slotSquare ts a ∈ exceptionalSquareOccurrences p
  · exact mate_eq_on_exceptional_of_record_eq ts W V hrec a ha
  · have hr : RegularSquare ts p (slotSquare ts a) :=
      (regularSquare_iff_not_exceptionalOccurrence ts p _).mpr ha
    exact hregular (slotSquare ts a) hr ⟨a.1.2.2, a.2⟩

/-- The later half of the regular rows need not be separately recorded. -/
theorem mate_eq_of_exceptionalRecord_and_earlier {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hrec : exceptionalMateRecord ts W = exceptionalMateRecord ts V)
    (hearlier : ∀ a : FourierSlotOccurrence (Shapes ts),
      slotSquare ts a ∈ earlierRegularSquareOccurrences p → W.mate a = V.mate a) :
    W.mate = V.mate := by
  apply W.mate_eq_of_exceptional_and_earlier V
  · intro a ha
    exact mate_eq_on_exceptional_of_record_eq ts W V hrec a ha
  · exact hearlier

/-- An actual class representative inside the exceptional subset, expressed
as an original square occurrence for a common ambient alphabet. -/
noncomputable def exceptionalSquareAnchor {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : exceptionalSquareOccurrences p) : SquareOccurrence (Shapes ts) :=
  (finiteSetoidCode (Setoid.comap Subtype.val p.square) b).val

theorem exceptionalSquareAnchor_mem {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : exceptionalSquareOccurrences p) :
    exceptionalSquareAnchor ts p b ∈ exceptionalSquareOccurrences p :=
  (finiteSetoidCode (Setoid.comap Subtype.val p.square) b).property

theorem exceptionalSquareAnchor_same_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : exceptionalSquareOccurrences p) :
    p.square.r (exceptionalSquareAnchor ts p b) b.val := by
  exact Quotient.mk_out (s := Setoid.comap Subtype.val p.square) b

theorem exceptionalSquareAnchor_eq_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b c : exceptionalSquareOccurrences p) :
    exceptionalSquareAnchor ts p b = exceptionalSquareAnchor ts p c ↔
      p.square.r b.val c.val := by
  have hh := finiteSetoidCode_eq_iff (Setoid.comap Subtype.val p.square) b c
  constructor
  · intro he
    exact hh.mp (Subtype.ext he)
  · intro he
    exact congrArg Subtype.val (hh.mpr he)

abbrev ExceptionalSquareAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :=
  Σ E : Finset (SquareOccurrence (Shapes ts)), E → SquareOccurrence (Shapes ts)

noncomputable def exceptionalSquareAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    ExceptionalSquareAnchorRecord ts :=
  ⟨exceptionalSquareOccurrences p, exceptionalSquareAnchor ts p⟩

noncomputable def exceptionalRecordAnchor {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (R : ExceptionalSquareAnchorRecord ts)
    (b : SquareOccurrence (Shapes ts)) : Option (SquareOccurrence (Shapes ts)) :=
  if hb : b ∈ R.1 then some (R.2 ⟨b, hb⟩) else none

theorem exceptionalRecordAnchor_actual {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : SquareOccurrence (Shapes ts)) (hb : b ∈ exceptionalSquareOccurrences p) :
    exceptionalRecordAnchor ts (exceptionalSquareAnchorRecord ts p) b =
      some (exceptionalSquareAnchor ts p ⟨b, hb⟩) := by
  change (if h : b ∈ exceptionalSquareOccurrences p then
    some (exceptionalSquareAnchor ts p ⟨b, h⟩) else none) = _
  split_ifs
  rfl

/-- Equal anchor records recover the restricted actual exceptional-square
relation, even when the patterns themselves have different dependent types. -/
theorem exceptionalSquare_relation_of_anchorRecord_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p q : TraceOverlapPattern (Shapes ts))
    (hrec : exceptionalSquareAnchorRecord ts p = exceptionalSquareAnchorRecord ts q)
    (b c : SquareOccurrence (Shapes ts)) (hb : b ∈ exceptionalSquareOccurrences p)
    (hc : c ∈ exceptionalSquareOccurrences p) : p.square.r b c ↔ q.square.r b c := by
  have hset : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q :=
    congrArg Sigma.fst hrec
  have hbq : b ∈ exceptionalSquareOccurrences q := hset ▸ hb
  have hcq : c ∈ exceptionalSquareOccurrences q := hset ▸ hc
  have hanchor (a : SquareOccurrence (Shapes ts))
      (ha : a ∈ exceptionalSquareOccurrences p) (haq : a ∈ exceptionalSquareOccurrences q) :
      exceptionalSquareAnchor ts p ⟨a, ha⟩ = exceptionalSquareAnchor ts q ⟨a, haq⟩ := by
    have hh := congrArg (fun R : ExceptionalSquareAnchorRecord ts =>
      exceptionalRecordAnchor ts R a) hrec
    rw [exceptionalRecordAnchor_actual ts p a ha,
      exceptionalRecordAnchor_actual ts q a haq] at hh
    exact Option.some.inj hh
  calc
    _ ↔ exceptionalSquareAnchor ts p ⟨b, hb⟩ = exceptionalSquareAnchor ts p ⟨c, hc⟩ :=
      (exceptionalSquareAnchor_eq_iff ts p _ _).symm
    _ ↔ exceptionalSquareAnchor ts q ⟨b, hbq⟩ = exceptionalSquareAnchor ts q ⟨c, hcq⟩ := by
      rw [hanchor b hb hbq, hanchor c hc hcq]
    _ ↔ _ := exceptionalSquareAnchor_eq_iff ts q _ _

/-- The explicit exceptional records and decoded regular-row mates recover
both the actual overlap and all original Wick choices once circle classes
have been reconstructed. No latent pattern occurs in either record type. -/
theorem patternWick_eq_of_exceptionalRecords_and_regular_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hslot : exceptionalMateRecord ts W = exceptionalMateRecord ts V)
    (hsquare : exceptionalSquareAnchorRecord ts p = exceptionalSquareAnchorRecord ts q)
    (hregular : ∀ b, RegularSquare ts p b → ∀ a : RowFiber ts b,
      W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a))
    (hcircle : p.circle = q.circle) :
    (⟨p, W⟩ : PatternWickWitness (Shapes ts)) = ⟨q, V⟩ := by
  have hm := mate_eq_of_exceptionalRecord_and_regular_rows ts W V hslot hregular
  have hset : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q :=
    congrArg Sigma.fst hsquare
  have hp : p = q := pattern_eq_of_square_mates_and_exceptional ts W V hset
    (by intro b _; exact congrArg (slotSquare ts) (Equiv.congr_fun hm (squareSeed ts b)))
    (fun b hb c hc => exceptionalSquare_relation_of_anchorRecord_eq ts p q hsquare b c hb hc) hcircle
  cases hp
  have hW : W = V := OverlapWickWitness.mate_injective hm
  exact congrArg (Sigma.mk p) hW

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
