import graph.core.circle
import graph.regular.mate_transport

/-!
# Square

This module collects the following parts, each in its own section:

- `square_mate`: The actual mate involution on regular physical square occurrences
- `square_stars`: Full actual Wick stars at globally transported regular rows
- `square_classes`: Reconstructing actual square classes from their mates
-/

/-! ## `square_mate` -/

section

/-!
# The actual mate involution on regular physical square occurrences

All four slots of a twice-appearing square class have their mates in its
unique other square occurrence. Choosing one slot identifies that occurrence;
it introduces no independently chosen partner. The resulting square map is
an involution, preserves the exceptional cut, and carries the full original
row-slot equivalence. Partner blocks may vary between adjacent rows.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable local instance coreSquareMateQuotientFintype {ι : Type*}
    [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

def slotSquare {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (s : FourierSlotOccurrence (Shapes ts)) : SquareOccurrence (Shapes ts) :=
  ⟨s.1.1,s.1.2.1⟩

abbrev RowFiber {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (b : SquareOccurrence (Shapes ts)) := (Shapes ts b.1).RowSlot b.2

noncomputable def rowFiberNumbering {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) :
    RowFiber ts b ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by
    simp only [RowFiber, BipartiteShape.RowSlot, Fintype.card_sigma, Fintype.card_fin]
    exact Cactus.encode_row_sum (ts b.1) b.2)

def rowFiberSlot {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (b : SquareOccurrence (Shapes ts)) (a : RowFiber ts b) :
    FourierSlotOccurrence (Shapes ts) := ⟨⟨b.1,b.2,a.1⟩,a.2⟩

@[simp] theorem slotSquare_rowFiberSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts))
    (a : RowFiber ts b) : slotSquare ts (rowFiberSlot ts b a) = b := by
  rcases b with ⟨i,b⟩
  rfl

noncomputable def squareSeed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) :
    FourierSlotOccurrence (Shapes ts) :=
  rowFiberSlot ts b ((rowFiberNumbering ts b).symm 0)

@[simp] theorem slotSquare_squareSeed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) :
    slotSquare ts (squareSeed ts b) = b := slotSquare_rowFiberSlot ts b _

def RegularSquare {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (b : SquareOccurrence (Shapes ts)) : Prop :=
  Quotient.mk p.square b ∉ exceptionalSquares p

noncomputable def squareMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) :
    SquareOccurrence (Shapes ts) := slotSquare ts (W.mate (squareSeed ts b))

theorem squareMate_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) :
    Quotient.mk p.square (squareMate ts W b) = Quotient.mk p.square b := by
  exact (W.mate_square_class (squareSeed ts b)).trans
    (congrArg (Quotient.mk p.square) (slotSquare_squareSeed ts b))

theorem squareMate_regular_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) :
    RegularSquare ts p (squareMate ts W b) ↔ RegularSquare ts p b := by
  unfold RegularSquare
  rw [squareMate_class]

theorem squareMate_ne {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) :
    squareMate ts W b ≠ b := by
  intro he
  have hblock := congrArg Sigma.fst he
  exact W.mate_block_ne (squareSeed ts b) hblock

theorem regularSquare_appearance_card_two {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) :
    (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square b)).card = 2 := by
  classical
  have hhi : (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square b)).card < 3 := by
    by_contra hn
    apply hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have hmem : b.1 ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square b) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨b,rfl,rfl⟩
  have hmate : (squareMate ts W b).1 ∈
      appearanceBlocks p.square Sigma.fst (Quotient.mk p.square b) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr
      ⟨squareMate ts W b,rfl,squareMate_class ts W b⟩
  have hne : b.1 ≠ (squareMate ts W b).1 :=
    (W.mate_block_ne (squareSeed ts b)).symm
  have hlo := Finset.one_lt_card.mpr ⟨b.1,hmem,(squareMate ts W b).1,hmate,hne⟩
  omega

/-- Every original slot in a regular row goes to the same uniquely forced
other row. No common partner is asserted for a whole trace component. -/
theorem mate_slotSquare {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (ha : RegularSquare ts p (slotSquare ts a)) :
    slotSquare ts (W.mate a) = squareMate ts W (slotSquare ts a) := by
  have hc := regularSquare_appearance_card_two ts W (slotSquare ts a) ha
  have hs : (appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨(squareSeed ts (slotSquare ts a)).1.1,
        (squareSeed ts (slotSquare ts a)).1.2.1⟩)).card = 2 := by
    change (appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square (slotSquare ts (squareSeed ts (slotSquare ts a))))).card = 2
    rw [slotSquare_squareSeed]
    exact hc
  have hcases := (W.regularSquare_class_eq_iff_occurrence_or_mate
    (squareSeed ts (slotSquare ts a)) hs (slotSquare ts (W.mate a))).mp (by
      change Quotient.mk p.square (slotSquare ts (W.mate a)) =
        Quotient.mk p.square (slotSquare ts (squareSeed ts (slotSquare ts a)))
      rw [slotSquare_squareSeed]
      exact W.mate_square_class a)
  change slotSquare ts (W.mate a) = slotSquare ts (squareSeed ts (slotSquare ts a)) ∨
    slotSquare ts (W.mate a) = squareMate ts W (slotSquare ts a) at hcases
  rw [slotSquare_squareSeed] at hcases
  rcases hcases with he | he
  · exact False.elim (W.mate_block_ne a
      (congrArg (fun b : SquareOccurrence (Shapes ts) => b.1) he))
  · exact he

theorem squareMate_involutive_of_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) : squareMate ts W (squareMate ts W b) = b := by
  have hm := (squareMate_regular_iff ts W b).mpr hb
  have he := mate_slotSquare ts W (W.mate (squareSeed ts b)) hm
  rw [W.mate_involutive, slotSquare_squareSeed] at he
  exact he.symm

/-- The square component of the actual Wick mate restricts to a permutation
of the actual regular occurrences. -/
noncomputable def regularSquareMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    Equiv.Perm {b : SquareOccurrence (Shapes ts) // RegularSquare ts p b} where
  toFun b := ⟨squareMate ts W b.val,(squareMate_regular_iff ts W b.val).mpr b.property⟩
  invFun b := ⟨squareMate ts W b.val,(squareMate_regular_iff ts W b.val).mpr b.property⟩
  left_inv b := Subtype.ext (squareMate_involutive_of_regular ts W b.val b.property)
  right_inv b := Subtype.ext (squareMate_involutive_of_regular ts W b.val b.property)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `square_stars` -/

section

/-!
# Full actual Wick stars at globally transported regular rows

The unique other row of a regular square class gives an actual full row-slot
equivalence. Its image is the original global Wick mate, including all
repeated-Hermite slot permutations. No fixed component partner block is
introduced. This supplies the local stars for global rooted reconstruction.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem squareMate_block_ne {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) :
    (squareMate ts W b).1 ≠ b.1 := W.mate_block_ne (squareSeed ts b)

theorem regularSquare_class_eq_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (c : SquareOccurrence (Shapes ts)) :
    Quotient.mk p.square c = Quotient.mk p.square b ↔
      c = b ∨ c = squareMate ts W b := by
  have hc := regularSquare_appearance_card_two ts W b hb
  have hs : (appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square (slotSquare ts (squareSeed ts b)))).card = 2 := by
    rw [slotSquare_squareSeed]
    exact hc
  have he := W.regularSquare_class_eq_iff_occurrence_or_mate (squareSeed ts b) hs c
  change (Quotient.mk p.square c = Quotient.mk p.square (slotSquare ts (squareSeed ts b)) ↔
    c = slotSquare ts (squareSeed ts b) ∨ c = squareMate ts W b) at he
  rw [slotSquare_squareSeed] at he
  exact he

theorem regularSquare_class_exclusive {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (i : Fin k) (a : Fin (Shapes ts i).squares)
    (ha : Quotient.mk p.square ⟨i,a⟩ = Quotient.mk p.square b) :
    i = b.1 ∨ i = (squareMate ts W b).1 := by
  rcases (regularSquare_class_eq_iff ts W b hb ⟨i,a⟩).mp ha with he | he
  · exact Or.inl (congrArg Sigma.fst he)
  · exact Or.inr (congrArg Sigma.fst he)

/-- One full actual local star, with both its source and target occurrences
forced by the original Wick witness. -/
noncomputable def mateRowEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) : RowFiber ts b ≃ RowFiber ts (squareMate ts W b) :=
  (W.regularRowTransport b.1 (squareMate ts W b).1 (squareMate_block_ne ts W b).symm
    b.2 (squareMate ts W b).2 (squareMate_class ts W b)
    (regularSquare_class_exclusive ts W b hb)).val

theorem mateRowEquiv_actual_slot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (a : RowFiber ts b) :
    W.mate (rowFiberSlot ts b a) =
      rowFiberSlot ts (squareMate ts W b) (mateRowEquiv ts W b hb a) := by
  exact W.regularRowTransport_mate b.1 (squareMate ts W b).1
    (squareMate_block_ne ts W b).symm b.2 (squareMate ts W b).2
    (squareMate_class ts W b) (regularSquare_class_exclusive ts W b hb) a

theorem mateRowEquiv_circle_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (a : RowFiber ts b) :
    Quotient.mk p.circle ⟨(squareMate ts W b).1,(mateRowEquiv ts W b hb a).1⟩ =
      Quotient.mk p.circle ⟨b.1,a.1⟩ :=
  (W.regularRowTransport b.1 (squareMate ts W b).1 (squareMate_block_ne ts W b).symm
    b.2 (squareMate ts W b).2 (squareMate_class ts W b)
    (regularSquare_class_exclusive ts W b hb)).property a

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `square_classes` -/

section

/-!
# Reconstructing actual square classes from their mates

The exceptional square occurrence set is a union of actual square classes.
Its restricted class relation therefore records every relation involving an
exceptional square. Outside that set, the actual Wick mate identifies the
unique other occurrence. Equal actual regular mates and the common
exceptional restricted relation determine the original square setoid.

This is a finite reconstruction lemma for actual overlap patterns. No
decoder, independently selected partner, or weighted count is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem regularSquare_iff_not_exceptionalOccurrence {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : SquareOccurrence (Shapes ts)) :
    RegularSquare ts p b ↔ b ∉ exceptionalSquareOccurrences p := by
  classical
  simp only [RegularSquare, exceptionalSquareOccurrences, exceptionalOccurrences,
    exceptionalSquares, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The actual exceptional occurrence set is stable under its original
square class. Consequently it has no class links to regular occurrences. -/
theorem exceptionalSquareOccurrence_mem_congr {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b c : SquareOccurrence (Shapes ts))
    (hbc : Quotient.mk p.square b = Quotient.mk p.square c) :
    b ∈ exceptionalSquareOccurrences p ↔ c ∈ exceptionalSquareOccurrences p := by
  classical
  simp only [exceptionalSquareOccurrences, exceptionalOccurrences,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hbc]

/-- Equal actual regular square mates and the exceptional restricted
relation recover every square-class comparison. The exceptional record
contains only pairs of exceptional square occurrences. -/
theorem square_class_relation_iff_of_mates_and_exceptional {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (Wp : OverlapWickWitness p) (Wq : OverlapWickWitness q)
    (hset : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q)
    (hmate : ∀ b, b ∉ exceptionalSquareOccurrences p →
      squareMate ts Wp b = squareMate ts Wq b)
    (hrecord : ∀ b, b ∈ exceptionalSquareOccurrences p →
      ∀ c, c ∈ exceptionalSquareOccurrences p → (p.square.r b c ↔ q.square.r b c))
    (b c : SquareOccurrence (Shapes ts)) :
    Quotient.mk p.square b = Quotient.mk p.square c ↔
      Quotient.mk q.square b = Quotient.mk q.square c := by
  classical
  by_cases hb : b ∈ exceptionalSquareOccurrences p
  · constructor
    · intro hbc
      have hc : c ∈ exceptionalSquareOccurrences p :=
        (exceptionalSquareOccurrence_mem_congr ts p b c hbc).mp hb
      exact Quotient.sound ((hrecord b hb c hc).mp (Quotient.exact hbc))
    · intro hbc
      have hbq : b ∈ exceptionalSquareOccurrences q := hset ▸ hb
      have hcq : c ∈ exceptionalSquareOccurrences q :=
        (exceptionalSquareOccurrence_mem_congr ts q b c hbc).mp hbq
      have hc : c ∈ exceptionalSquareOccurrences p := hset.symm ▸ hcq
      exact Quotient.sound ((hrecord b hb c hc).mpr (Quotient.exact hbc))
  · have hbp : RegularSquare ts p b :=
      (regularSquare_iff_not_exceptionalOccurrence ts p b).mpr hb
    have hbq' : b ∉ exceptionalSquareOccurrences q := by simpa only [hset] using hb
    have hbq : RegularSquare ts q b :=
      (regularSquare_iff_not_exceptionalOccurrence ts q b).mpr hbq'
    calc
      _ ↔ Quotient.mk p.square c = Quotient.mk p.square b := eq_comm
      _ ↔ c = b ∨ c = squareMate ts Wp b := regularSquare_class_eq_iff ts Wp b hbp c
      _ ↔ c = b ∨ c = squareMate ts Wq b := by rw [hmate b hb]
      _ ↔ Quotient.mk q.square c = Quotient.mk q.square b :=
        (regularSquare_class_eq_iff ts Wq b hbq c).symm
      _ ↔ _ := eq_comm

/-- Reconstruct the original square setoid from the actual mate and
exceptional data, without choosing a global partner block. -/
theorem square_setoid_eq_of_mates_and_exceptional {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (Wp : OverlapWickWitness p) (Wq : OverlapWickWitness q)
    (hset : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q)
    (hmate : ∀ b, b ∉ exceptionalSquareOccurrences p →
      squareMate ts Wp b = squareMate ts Wq b)
    (hrecord : ∀ b, b ∈ exceptionalSquareOccurrences p →
      ∀ c, c ∈ exceptionalSquareOccurrences p → (p.square.r b c ↔ q.square.r b c)) :
    p.square = q.square := by
  apply Setoid.ext
  intro b c
  have hrel := square_class_relation_iff_of_mates_and_exceptional ts Wp Wq hset hmate
    hrecord b c
  constructor
  · intro hbc
    have hq : Quotient.mk q.square b = Quotient.mk q.square c :=
      hrel.mp (Quotient.sound hbc)
    exact Quotient.exact hq
  · intro hbc
    have hp : Quotient.mk p.square b = Quotient.mk p.square c :=
      hrel.mpr (Quotient.sound hbc)
    exact Quotient.exact hp

/-- Combine the actual square reconstruction with a recovered circle
setoid to recover the entire original overlap pattern. -/
theorem pattern_eq_of_square_mates_and_exceptional {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (Wp : OverlapWickWitness p) (Wq : OverlapWickWitness q)
    (hset : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q)
    (hmate : ∀ b, b ∉ exceptionalSquareOccurrences p →
      squareMate ts Wp b = squareMate ts Wq b)
    (hrecord : ∀ b, b ∈ exceptionalSquareOccurrences p →
      ∀ c, c ∈ exceptionalSquareOccurrences p → (p.square.r b c ↔ q.square.r b c))
    (hcircle : p.circle = q.circle) : p = q :=
  traceOverlapPattern_ext (square_setoid_eq_of_mates_and_exceptional ts Wp Wq hset hmate
    hrecord) hcircle

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
