import graph.core.circle_anchors
import graph.sparse
import graph.core.exceptional_encoding
import graph.core.mate_owner_partition

/-!
# Bounded metadata

This module collects the following parts, each in its own section:

- `circle_anchor_count`: Polynomial-size actual circle reconstruction records
- `exceptional_record_count`: Counting the combined actual exceptional-square record
- `bounded_metadata`: One bounded actual metadata alphabet and its reconstruction theorem
-/

/-! ## `circle_anchor_count` -/

section

/-!
# Polynomial-size actual circle reconstruction records

The retained-preferred anchor record used by the actual circle-setoid
decoder lies in a finite alphabet with at most one ambient reference per
cut node. The literal support and its anchors are counted together.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev BoundedCircleAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (r : ℕ) :=
  SparseAnchorRecord (CircleNode ts) r

noncomputable def boundedCircleAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (r : ℕ) (hr : (expandedCircleCuts ts W).card ≤ r) :
    BoundedCircleAnchorRecord ts r :=
  ⟨⟨expandedCircleCuts ts W, hr⟩, fun x => preferredCircleAnchor ts W x.val⟩

def forgetBoundedCircleAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (r : ℕ) :
    BoundedCircleAnchorRecord ts r → CircleAnchorRecord ts := fun x => ⟨x.1.val, x.2⟩

@[simp] theorem forget_boundedCircleAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (r : ℕ) (hr : (expandedCircleCuts ts W).card ≤ r) :
    forgetBoundedCircleAnchorRecord ts r (boundedCircleAnchorRecord ts W r hr) =
      circleAnchorRecord ts W := rfl

theorem boundedCircleAnchorRecord_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (r : ℕ) :
    Nat.card (BoundedCircleAnchorRecord ts r) ≤
      (r + 1) * (max 1 (2 * ∑ i, (ts i).cost)) ^ (2 * r) := by
  have h := sparseAnchorRecord_natCard_le (CircleNode ts) r
  simpa only [physical_circle_card_eq_twice_total_cost] using h

/-- A common bounded record determines the full circle setoid once the
retained actual mates are decoded. No cut-to-all-node relation is supplied. -/
theorem circle_setoid_eq_of_bounded_anchor_record {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (r : ℕ) (hrp : (expandedCircleCuts ts W).card ≤ r)
    (hrq : (expandedCircleCuts ts V).card ≤ r)
    (hrec : boundedCircleAnchorRecord ts W r hrp = boundedCircleAnchorRecord ts V r hrq)
    (hmate : ∀ x, x ∉ expandedCircleCuts ts W → circleMate ts W x = circleMate ts V x) :
    p.circle = q.circle := by
  apply circle_setoid_eq_of_mates_and_anchor_record ts hp hq W V
  · exact congrArg (forgetBoundedCircleAnchorRecord ts r) hrec
  · exact hmate

/-- In the actual positive-deficit greedy core, the support is bounded by
`36δ`. This counts support and anchors with exponent `72δ`. It does not
claim the final weighted moment exponent or covariance allocation. -/
noncomputable def greedyCoreCircleAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    BoundedCircleAnchorRecord
      (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (36 * (dimensionDeficit ts p).toNat) :=
  boundedCircleAnchorRecord _ W _
    (greedy_core_expandedCircleCuts_card_le_thirty_six_deficit ts d p h hδ W)

theorem greedyCoreCircleAnchorRecord_alphabet_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) :
    Nat.card (BoundedCircleAnchorRecord
      (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (36 * (dimensionDeficit ts p).toNat)) ≤
      (36 * (dimensionDeficit ts p).toNat + 1) *
      (max 1 (2 * ∑ i, (ts ((greedyActualPeakCore d k ts p h).keep i)).cost)) ^
        (72 * (dimensionDeficit ts p).toNat) := by
  have hcount := boundedCircleAnchorRecord_card_le
    (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
    (36 * (dimensionDeficit ts p).toNat)
  simpa only [← Nat.mul_assoc] using hcount

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `exceptional_record_count` -/

section

/-!
# Counting the combined actual exceptional-square record

The literal exceptional support is stored once. It carries one original
square anchor per occurrence and a legal pairing on its original Fourier
slots. The pairing's alphabet has only four times the support size, so its
count does not introduce arbitrary ambient slot references.

The bounds here count this metadata only. They do not count regular-row
transport choices or assert variance-weighted overlap summation.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- One common support for the exceptional anchors and slot matching. -/
abbrev BoundedExceptionalSquareRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (r : ℕ) :=
  Σ R : SparseAnchorRecord (SquareOccurrence (Shapes ts)) r,
    ExceptionalMateMatching ts R.1.val

noncomputable def boundedExceptionalSquareRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (r : ℕ) (hr : (exceptionalSquareOccurrences p).card ≤ r) :
    BoundedExceptionalSquareRecord ts r :=
  ⟨⟨⟨exceptionalSquareOccurrences p, hr⟩, exceptionalSquareAnchor ts p⟩,
    exceptionalMateMatching ts W⟩

def forgetBoundedExceptionalSquareAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (r : ℕ) :
    BoundedExceptionalSquareRecord ts r → ExceptionalSquareAnchorRecord ts :=
  fun R => ⟨R.1.1.val, R.1.2⟩

def forgetBoundedExceptionalMateRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (r : ℕ) :
    BoundedExceptionalSquareRecord ts r → ExceptionalMateRecord ts :=
  fun R => ⟨R.1.1.val, R.2⟩

@[simp] theorem forget_boundedExceptionalSquareAnchorRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (r : ℕ) (hr : (exceptionalSquareOccurrences p).card ≤ r) :
    forgetBoundedExceptionalSquareAnchorRecord ts r
      (boundedExceptionalSquareRecord ts W r hr) = exceptionalSquareAnchorRecord ts p := rfl

@[simp] theorem forget_boundedExceptionalMateRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (r : ℕ) (hr : (exceptionalSquareOccurrences p).card ≤ r) :
    forgetBoundedExceptionalMateRecord ts r
      (boundedExceptionalSquareRecord ts W r hr) = exceptionalMateRecord ts W := rfl

/-- Equality of the common record recovers both actual records without
storing or counting the exceptional support twice. -/
theorem boundedExceptionalSquareRecord_eq_forgets {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (r : ℕ) (hrp : (exceptionalSquareOccurrences p).card ≤ r)
    (hrq : (exceptionalSquareOccurrences q).card ≤ r)
    (hrec : boundedExceptionalSquareRecord ts W r hrp =
      boundedExceptionalSquareRecord ts V r hrq) :
    exceptionalSquareAnchorRecord ts p = exceptionalSquareAnchorRecord ts q ∧
      exceptionalMateRecord ts W = exceptionalMateRecord ts V := by
  exact ⟨congrArg (forgetBoundedExceptionalSquareAnchorRecord ts r) hrec,
    congrArg (forgetBoundedExceptionalMateRecord ts r) hrec⟩

/-- The support and anchors cost the sparse-anchor alphabet. The extra
pairing costs one exceptional target choice for each exceptional slot pair. -/
theorem boundedExceptionalSquareRecord_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (r : ℕ) :
    Nat.card (BoundedExceptionalSquareRecord ts r) ≤
      (r + 1) * (max 1 (Nat.card (SquareOccurrence (Shapes ts)))) ^ (2 * r) *
        (max 1 (4 * r)) ^ (2 * r) := by
  classical
  let B := max 1 (4 * r)
  have hB : 1 ≤ B := le_max_left _ _
  have hfiber (R : SparseAnchorRecord (SquareOccurrence (Shapes ts)) r) :
      Nat.card (ExceptionalMateMatching ts R.1.val) ≤ B ^ (2 * r) := by
    have hs : R.1.val.card ≤ r := R.1.property
    calc
      _ ≤ (4 * R.1.val.card) ^ (2 * R.1.val.card) :=
        exceptionalMateMatching_card_le ts R.1.val
      _ ≤ B ^ (2 * R.1.val.card) :=
        Nat.pow_le_pow_left ((Nat.mul_le_mul_left 4 hs).trans (le_max_right _ _)) _
      _ ≤ B ^ (2 * r) :=
        Nat.pow_le_pow_right hB (Nat.mul_le_mul_left 2 hs)
  have hanchor : Nat.card (SparseAnchorRecord (SquareOccurrence (Shapes ts)) r) ≤
      (r + 1) * (max 1 (Nat.card (SquareOccurrence (Shapes ts)))) ^ (2 * r) := by
    exact sparseAnchorRecord_natCard_le (SquareOccurrence (Shapes ts)) r
  calc
    _ = ∑ R : SparseAnchorRecord (SquareOccurrence (Shapes ts)) r,
        Nat.card (ExceptionalMateMatching ts R.1.val) := Nat.card_sigma
    _ ≤ ∑ _R : SparseAnchorRecord (SquareOccurrence (Shapes ts)) r, B ^ (2 * r) :=
      Finset.sum_le_sum (fun R _ => hfiber R)
    _ = Nat.card (SparseAnchorRecord (SquareOccurrence (Shapes ts)) r) * B ^ (2 * r) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ((r + 1) * (max 1 (Nat.card (SquareOccurrence (Shapes ts)))) ^ (2 * r)) *
        B ^ (2 * r) := Nat.mul_le_mul_right _ hanchor
    _ = _ := rfl

theorem boundedExceptionalSquareRecord_card_le_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (r : ℕ) :
    Nat.card (BoundedExceptionalSquareRecord ts r) ≤
      (r + 1) * (max 1 (∑ i, (ts i).cost)) ^ (2 * r) *
        (max 1 (4 * r)) ^ (2 * r) := by
  simpa only [square_occurrence_card_eq_total_cost] using
    boundedExceptionalSquareRecord_card_le ts r

/-- The actual exceptional support budget, expressed in natural deficit
units for the finite metadata alphabet. Nonzero moments already force a
nonnegative deficit; no positivity assumption is needed for this bound. -/
theorem exceptionalSquareOccurrences_card_le_six_deficit_toNat {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) :
    (exceptionalSquareOccurrences p).card ≤ 6 * (dimensionDeficit ts p).toNat := by
  have he := exceptionalSquareOccurrences_card_le_six_deficit ts d p h
  have hδ : 0 ≤ dimensionDeficit ts p := by omega
  have hcast : ((dimensionDeficit ts p).toNat : ℤ) = dimensionDeficit ts p :=
    Int.toNat_of_nonneg hδ
  omega

noncomputable def deficitExceptionalSquareRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    BoundedExceptionalSquareRecord ts (6 * (dimensionDeficit ts p).toNat) :=
  boundedExceptionalSquareRecord ts W _
    (exceptionalSquareOccurrences_card_le_six_deficit_toNat ts d p h)

theorem deficitExceptionalSquareRecord_alphabet_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    Nat.card (BoundedExceptionalSquareRecord ts (6 * (dimensionDeficit ts p).toNat)) ≤
      (6 * (dimensionDeficit ts p).toNat + 1) *
      (max 1 (∑ i, (ts i).cost)) ^ (12 * (dimensionDeficit ts p).toNat) *
      (max 1 (24 * (dimensionDeficit ts p).toNat)) ^ (12 * (dimensionDeficit ts p).toNat) := by
  simpa only [← Nat.mul_assoc] using
    boundedExceptionalSquareRecord_card_le_total_cost ts (6 * (dimensionDeficit ts p).toNat)

/-- The combined bounded record can be used directly in actual pattern/Wick
reconstruction. Regular-row data and circle reconstruction remain explicit. -/
theorem patternWick_eq_of_boundedExceptionalSquareRecord_and_regular_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (r : ℕ) (hrp : (exceptionalSquareOccurrences p).card ≤ r)
    (hrq : (exceptionalSquareOccurrences q).card ≤ r)
    (hrec : boundedExceptionalSquareRecord ts W r hrp =
      boundedExceptionalSquareRecord ts V r hrq)
    (hregular : ∀ b, RegularSquare ts p b → ∀ a : RowFiber ts b,
      W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a))
    (hcircle : p.circle = q.circle) :
    (⟨p, W⟩ : PatternWickWitness (Shapes ts)) = ⟨q, V⟩ := by
  have hboth := boundedExceptionalSquareRecord_eq_forgets ts W V r hrp hrq hrec
  exact patternWick_eq_of_exceptionalRecords_and_regular_rows ts W V hboth.2 hboth.1
    hregular hcircle

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `bounded_metadata` -/

section

/-!
# One bounded actual metadata alphabet and its reconstruction theorem

Exceptional square support, square anchors and exceptional slot pairings
share a single support. Circle-cut support and preferred circle anchors
form the second sparse record. Their product, together with decoded
regular rows, recovers the actual overlap and Wick witness.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev BoundedCoreMetadata {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ) :=
  BoundedExceptionalSquareRecord ts e × BoundedCircleAnchorRecord ts c

noncomputable def boundedCoreMetadata {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (e c : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c) : BoundedCoreMetadata ts e c :=
  (boundedExceptionalSquareRecord ts W e he, boundedCircleAnchorRecord ts W c hc)

theorem boundedCoreMetadata_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ) :
    Nat.card (BoundedCoreMetadata ts e c) ≤
      ((e + 1) * (max 1 (∑ i, (ts i).cost)) ^ (2 * e) *
        (max 1 (4 * e)) ^ (2 * e)) *
      ((c + 1) * (max 1 (2 * ∑ i, (ts i).cost)) ^ (2 * c)) := by
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (boundedExceptionalSquareRecord_card_le_total_cost ts e)
    (boundedCircleAnchorRecord_card_le ts c)

/-- This is injectivity for actual overlaps with decoded row mates. It
contains no unknown circle relation or overlap pattern in its finite code. -/
theorem patternWick_eq_of_boundedCoreMetadata_and_regular_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (e c : ℕ) (hep : (exceptionalSquareOccurrences p).card ≤ e)
    (heq : (exceptionalSquareOccurrences q).card ≤ e)
    (hcp : (expandedCircleCuts ts W).card ≤ c)
    (hcq : (expandedCircleCuts ts V).card ≤ c)
    (hrec : boundedCoreMetadata ts W e c hep hcp = boundedCoreMetadata ts V e c heq hcq)
    (hregular : ∀ b, RegularSquare ts p b → ∀ a : RowFiber ts b,
      W.mate (rowFiberSlot ts b a) = V.mate (rowFiberSlot ts b a)) :
    (⟨p, W⟩ : PatternWickWitness (Shapes ts)) = ⟨q, V⟩ := by
  have hE := boundedExceptionalSquareRecord_eq_forgets ts W V e hep heq
    (congrArg Prod.fst hrec)
  have hC : circleAnchorRecord ts W = circleAnchorRecord ts V :=
    congrArg (forgetBoundedCircleAnchorRecord ts c) (congrArg Prod.snd hrec)
  exact patternWick_eq_of_compact_records_and_regular_rows ts hp hq W V
    hE.2 hE.1 hC hregular

theorem mateVertexCuts_eq_of_boundedCoreMetadata {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (e c : ℕ) (hep : (exceptionalSquareOccurrences p).card ≤ e)
    (heq : (exceptionalSquareOccurrences q).card ≤ e)
    (hcp : (expandedCircleCuts ts W).card ≤ c)
    (hcq : (expandedCircleCuts ts V).card ≤ c)
    (hrec : boundedCoreMetadata ts W e c hep hcp = boundedCoreMetadata ts V e c heq hcq) :
    mateVertexCuts ts W = mateVertexCuts ts V := by
  have hE := boundedExceptionalSquareRecord_eq_forgets ts W V e hep heq
    (congrArg Prod.fst hrec)
  exact mateVertexCuts_eq_of_compact_records ts W V hE.2
    (congrArg (forgetBoundedCircleAnchorRecord ts c) (congrArg Prod.snd hrec))

/-- The actual positive-deficit greedy core supplies every support-size
hypothesis internally, measured in units of the original deficit. -/
noncomputable def greedyCoreMetadata {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    BoundedCoreMetadata
      (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (6 * (dimensionDeficit ts p).toNat) (36 * (dimensionDeficit ts p).toNat) := by
  let r := greedyActualPeakCore d k ts p h
  apply boundedCoreMetadata _ W
  · have he := exceptionalSquareOccurrences_card_le_six_deficit_toNat
      (fun i => ts (r.keep i)) d r.pattern r.moment_ne_zero
    rw [r.deficit_eq] at he
    exact he
  · exact greedy_core_expandedCircleCuts_card_le_thirty_six_deficit ts d p h hδ W

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
