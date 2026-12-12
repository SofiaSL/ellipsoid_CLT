import graph.block.appearances
import random_matrix.hermite_wick
import graph.overlap.dimension_bound
import graph.dimension_deficit
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rough count

This module collects the following parts, each in its own section:

- `positivity`: Nonnegative Gaussian overlap weights
- `rotation`: Cyclic reindexing of actual trace overlap patterns
- `rotation_peak`: Moving a cyclic adjacent pair to the last two trace positions
- `rough_count`: Finite upper bounds on actual Wick contraction counts
-/

/-! ## `positivity` -/

section

/-!
# Nonnegative Gaussian overlap weights

The full finite-family Hermite Wick formula makes each scalar coordinate
moment nonnegative. The descending factorials counting injective quotient
labels are nonnegative as well. No dimension or graph-degree restriction is
needed for these facts.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem overlapCoordinateMoment_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (s : Quotient p.square) (c : Quotient p.circle) :
    0 ≤ overlapCoordinateMoment d p s c := by
  classical
  let I := Σ i : Fin k, Fin (τ i).squares × Fin (τ i).circles
  let degree (a : I) : ℕ :=
    if Quotient.mk p.square ⟨a.1, a.2.1⟩ = s ∧
        Quotient.mk p.circle ⟨a.1, a.2.2⟩ = c
    then (τ a.1).index a.2.1 a.2.2 else 0
  have h := Wick.integral_hermite_product_nonneg d degree
  simpa only [overlapCoordinateMoment, I, degree, Fintype.prod_sigma,
    Fintype.prod_prod_type, apply_ite, sampleHermite_zero, eval_one] using h

theorem overlapMoment_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) : 0 ≤ overlapMoment d p := by
  unfold overlapMoment
  exact Finset.prod_nonneg (fun s _ =>
    Finset.prod_nonneg (fun c _ => overlapCoordinateMoment_nonneg d p s c))

theorem overlapWeight_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (p : TraceOverlapPattern τ) : 0 ≤ overlapWeight d m p := by
  unfold overlapWeight
  change 0 ≤ (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (overlapMoment_nonneg d p)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `rotation` -/

section

/-!
# Cyclic reindexing of actual trace overlap patterns

A permutation commuting with the cyclic successor pulls an overlap pattern
back to the reordered blocks. The construction transports the occurrence
setoids themselves, retaining their quotient classes and scalar moments.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

/-- The reordered square occurrences map to their original occurrences. -/
def reindexSquareOccurrence {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Fin k ≃ Fin k) : SquareOccurrence (fun i => τ (e i)) ≃ SquareOccurrence τ :=
  Equiv.sigmaCongrLeft (β := fun i => Fin (τ i).squares) e

/-- The reordered circle occurrences map to their original occurrences. -/
def reindexCircleOccurrence {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Fin k ≃ Fin k) : CircleOccurrence (fun i => τ (e i)) ≃ CircleOccurrence τ :=
  Equiv.sigmaCongrLeft (β := fun i => Fin (τ i).circles) e

@[simp] theorem reindexSquareOccurrence_apply {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Fin k ≃ Fin k) (i : Fin k) (b : Fin (τ (e i)).squares) :
    reindexSquareOccurrence τ e ⟨i, b⟩ = ⟨e i, b⟩ := rfl

@[simp] theorem reindexCircleOccurrence_apply {k : ℕ} (τ : Fin k → BipartiteShape)
    (e : Fin k ≃ Fin k) (i : Fin k) (c : Fin (τ (e i)).circles) :
    reindexCircleOccurrence τ e ⟨i, c⟩ = ⟨e i, c⟩ := rfl

/-- Pull back both equality partitions along a cyclic reindexing. -/
def TraceOverlapPattern.reindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    TraceOverlapPattern (fun i => τ (e i)) where
  square := Setoid.comap (reindexSquareOccurrence τ e) p.square
  circle := Setoid.comap (reindexCircleOccurrence τ e) p.circle
  square_injective i b c h := p.square_injective (e i) b c h
  circle_injective i b c h := p.circle_injective (e i) b c h
  trace_boundary i := by
    change p.circle.r ⟨e i, (τ (e i)).right⟩
      ⟨e (nextIndex i), (τ (e (nextIndex i))).left⟩
    have hnext := congrArg
      (fun j : Fin k => (⟨j, (τ j).left⟩ : CircleOccurrence τ)) (he i)
    rw [hnext]
    exact p.trace_boundary (e i)

/-- Reindexing preserves square classes by an explicit quotient equivalence. -/
def TraceOverlapPattern.reindexSquareClassEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    Quotient (p.reindex e he).square ≃ Quotient p.square :=
  Quotient.congr (reindexSquareOccurrence τ e) (fun _ _ => Iff.rfl)

/-- Reindexing preserves circle classes by an explicit quotient equivalence. -/
def TraceOverlapPattern.reindexCircleClassEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    Quotient (p.reindex e he).circle ≃ Quotient p.circle :=
  Quotient.congr (reindexCircleOccurrence τ e) (fun _ _ => Iff.rfl)

@[simp] theorem TraceOverlapPattern.reindexSquareClassEquiv_mk
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (e : Fin k ≃ Fin k) (he : ∀ i, e (nextIndex i) = nextIndex (e i))
    (i : Fin k) (b : Fin (τ (e i)).squares) :
    p.reindexSquareClassEquiv e he (Quotient.mk (p.reindex e he).square ⟨i, b⟩) =
      Quotient.mk p.square ⟨e i, b⟩ := rfl

@[simp] theorem TraceOverlapPattern.reindexCircleClassEquiv_mk
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (e : Fin k ≃ Fin k) (he : ∀ i, e (nextIndex i) = nextIndex (e i))
    (i : Fin k) (c : Fin (τ (e i)).circles) :
    p.reindexCircleClassEquiv e he (Quotient.mk (p.reindex e he).circle ⟨i, c⟩) =
      Quotient.mk p.circle ⟨e i, c⟩ := rfl

@[simp] theorem TraceOverlapPattern.reindex_square_card
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (e : Fin k ≃ Fin k) (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    Nat.card (Quotient (p.reindex e he).square) = Nat.card (Quotient p.square) :=
  Nat.card_congr (p.reindexSquareClassEquiv e he)

@[simp] theorem TraceOverlapPattern.reindex_circle_card
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (e : Fin k ≃ Fin k) (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    Nat.card (Quotient (p.reindex e he).circle) = Nat.card (Quotient p.circle) :=
  Nat.card_congr (p.reindexCircleClassEquiv e he)

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- A coordinate product integral is unchanged when the blocks and their
classes are reindexed together. -/
theorem overlapCoordinateMoment_reindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i))
    (s : Quotient (p.reindex e he).square) (c : Quotient (p.reindex e he).circle) :
    overlapCoordinateMoment d (p.reindex e he) s c =
      overlapCoordinateMoment d p (p.reindexSquareClassEquiv e he s)
        (p.reindexCircleClassEquiv e he c) := by
  classical
  apply integral_congr_ae
  filter_upwards [] with x
  change (∏ i, ∏ b : Fin (τ (e i)).squares, ∏ a : Fin (τ (e i)).circles,
    if Quotient.mk (p.reindex e he).square ⟨i, b⟩ = s ∧
      Quotient.mk (p.reindex e he).circle ⟨i, a⟩ = c
    then (sampleHermite d ((τ (e i)).index b a)).eval x else 1) = _
  apply Fintype.prod_equiv e
  intro i
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro a _
  have hs : (Quotient.mk p.square ⟨e i, b⟩ = p.reindexSquareClassEquiv e he s) ↔
      Quotient.mk (p.reindex e he).square ⟨i, b⟩ = s :=
    (p.reindexSquareClassEquiv e he).injective.eq_iff
      (a := Quotient.mk (p.reindex e he).square ⟨i, b⟩) (b := s)
  have hc : (Quotient.mk p.circle ⟨e i, a⟩ = p.reindexCircleClassEquiv e he c) ↔
      Quotient.mk (p.reindex e he).circle ⟨i, a⟩ = c :=
    (p.reindexCircleClassEquiv e he).injective.eq_iff
      (a := Quotient.mk (p.reindex e he).circle ⟨i, a⟩) (b := c)
  simp only [hs, hc]

/-- Exact scalar overlap moments are invariant under cyclic block reindexing. -/
theorem overlapMoment_reindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    overlapMoment d (p.reindex e he) = overlapMoment d p := by
  classical
  change (∏ s : Quotient (p.reindex e he).square,
    ∏ c : Quotient (p.reindex e he).circle,
      overlapCoordinateMoment d (p.reindex e he) s c) =
    ∏ s : Quotient p.square, ∏ c : Quotient p.circle, overlapCoordinateMoment d p s c
  apply Fintype.prod_equiv (p.reindexSquareClassEquiv e he)
  intro s
  apply Fintype.prod_equiv (p.reindexCircleClassEquiv e he)
  intro c
  exact overlapCoordinateMoment_reindex d p e he s c

/-- In particular, nonvanishing is preserved independently of the dimension. -/
theorem overlapMoment_reindex_ne_zero_iff {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    overlapMoment d (p.reindex e he) ≠ 0 ↔ overlapMoment d p ≠ 0 := by
  rw [overlapMoment_reindex]

/-- At unit dimension the scalar Wick formula is the natural contraction
count, which therefore inherits the same cyclic invariance. -/
theorem overlapContractionCount_reindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    overlapContractionCount (p.reindex e he) = overlapContractionCount p := by
  have h := overlapMoment_reindex 1 p e he
  rw [overlapMoment_eq_contraction_product, overlapMoment_eq_contraction_product] at h
  simpa only [Nat.cast_one, inv_one, one_pow, mul_one, Nat.cast_inj] using h

/-- Finite label multiplicities and the scalar moment are both unchanged. -/
theorem overlapWeight_reindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (p : TraceOverlapPattern τ) (e : Fin k ≃ Fin k)
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    overlapWeight d m (p.reindex e he) = overlapWeight d m p := by
  change (m.descFactorial (Nat.card (Quotient (p.reindex e he).square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient (p.reindex e he).circle)) : ℝ) *
      overlapMoment d (p.reindex e he) =
    (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
      (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p
  rw [TraceOverlapPattern.reindex_square_card, TraceOverlapPattern.reindex_circle_card,
    overlapMoment_reindex]

/-- Reordering encoded blocks preserves the exact integer deficit. -/
theorem dimensionDeficit_reindex {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (e : Fin k ≃ Fin k) (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    dimensionDeficit (fun i => ts (e i)) (p.reindex e he) = dimensionDeficit ts p := by
  have hsum := Equiv.sum_comp e (fun i => (ts i).cost)
  simp only [dimensionDeficit, TraceOverlapPattern.reindex_square_card,
    TraceOverlapPattern.reindex_circle_card]
  rw [hsum]

/-- The cyclic successor used by trace patterns is addition by one. -/
theorem nextIndex_eq_add_one {k : ℕ} [NeZero k] (i : Fin k) : nextIndex i = i + 1 := by
  apply Fin.ext
  simp only [nextIndex, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Every cyclic translation commutes with the trace successor. -/
theorem finCycle_nextIndex {k : ℕ} (s i : Fin k) :
    finCycle s (nextIndex i) = nextIndex (finCycle s i) := by
  let : NeZero k := s.neZero
  simp only [finCycle_apply, nextIndex_eq_add_one]
  ac_rfl

/-- A concrete cyclic rotation, with new block `i` equal to old block `i+s`. -/
def TraceOverlapPattern.rotate {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Fin k) :
    TraceOverlapPattern (fun i => τ (finCycle s i)) :=
  p.reindex (finCycle s) (finCycle_nextIndex s)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `rotation_peak` -/

section

/-! # Moving a cyclic adjacent pair to the last two trace positions -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- New block `n` is old block `n+i+2`; thus the last two new blocks are
old blocks `i` and its cyclic successor. -/
def peakRotation {n : ℕ} (i : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) :=
  finCycle (nextIndex (nextIndex i))

theorem peakRotation_nextIndex {n : ℕ} (i a : Fin (n + 2)) :
    peakRotation i (nextIndex a) = nextIndex (peakRotation i a) :=
  finCycle_nextIndex _ _

theorem peakRotation_last {n : ℕ} (i : Fin (n + 2)) :
    peakRotation i (Fin.last (n + 1)) = nextIndex i := by
  have hl : Fin.last (n + 1) = -(1 : Fin (n + 2)) :=
    neg_eq_iff_eq_neg.mp (Fin.neg_last (n + 1))
  simp only [peakRotation, finCycle_apply, nextIndex_eq_add_one, hl]
  abel

theorem peakRotation_penultimate {n : ℕ} (i : Fin (n + 2)) :
    peakRotation i (Fin.last n).castSucc = i := by
  have hn : nextIndex (Fin.last n).castSucc = Fin.last (n + 1) := by
    rw [nextIndex_eq_add_one, Fin.coeSucc_eq_succ, Fin.succ_last]
  have hsum : peakRotation i (Fin.last n).castSucc + 1 = i + 1 := by
    calc
      _ = nextIndex (peakRotation i (Fin.last n).castSucc) :=
        (nextIndex_eq_add_one _).symm
      _ = peakRotation i (nextIndex (Fin.last n).castSucc) :=
        (peakRotation_nextIndex i _).symm
      _ = peakRotation i (Fin.last (n + 1)) := congrArg (peakRotation i) hn
      _ = nextIndex i := peakRotation_last i
      _ = i + 1 := nextIndex_eq_add_one i
  exact add_right_cancel hsum

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `rough_count` -/

section

/-!
# Finite upper bounds on actual Wick contraction counts

These bounds forget the pairing restrictions and then the overlap deficit.
They give an unconditional finite envelope; they do not replace the sharper
deficit-indexed reconstruction count needed for the uniform scalar bias.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

theorem pairing_card_le_factorial {α ι : Type*} [Fintype α] (color : α → ι) :
    Nat.card (Pairing color) ≤ (Fintype.card α).factorial := by
  have h : Nat.card (Pairing color) ≤ Nat.card (Equiv.Perm α) :=
    Nat.card_le_card_of_injective (f := fun p : Pairing color => p.val) Subtype.val_injective
  simpa only [Nat.card_perm, Nat.card_eq_fintype_card (α := α)] using h

theorem pairing_card_le_pow {α ι : Type*} [Fintype α] (color : α → ι) :
    Nat.card (Pairing color) ≤ Fintype.card α ^ Fintype.card α :=
  (pairing_card_le_factorial color).trans (Nat.factorial_le_pow _)

end EllipsoidFitting.Graph.Wick

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance overlap_rough_countFintype0 {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance overlap_rough_countFintype1 {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

theorem overlapCoordinateContractions_le_factorial {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) :
    overlapCoordinateContractions p q ≤ (overlapCoordinateTotal p q).factorial := by
  simpa only [overlapCoordinateContractions, overlapCoordinateTotal,
    Fintype.card_sigma, Fintype.card_fin] using
    Wick.pairing_card_le_factorial
      (fun s : Σ a : OverlapIncidence τ, Fin (overlapCoordinateDegree p q a) => s.1)

theorem overlapCoordinateContractions_le_pow {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) :
    overlapCoordinateContractions p q ≤
      overlapCoordinateTotal p q ^ overlapCoordinateTotal p q :=
  (overlapCoordinateContractions_le_factorial p q).trans (Nat.factorial_le_pow _)

/-- The product of all independent coordinate contraction choices is bounded
by the number of all functions on the complete slot set. -/
theorem overlapContractionCount_le_total_pow {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    overlapContractionCount p ≤
      (∑ q : OverlapCoordinate p, overlapCoordinateTotal p q) ^
        (∑ q : OverlapCoordinate p, overlapCoordinateTotal p q) := by
  classical
  let T := ∑ q : OverlapCoordinate p, overlapCoordinateTotal p q
  have hq (q : OverlapCoordinate p) : overlapCoordinateTotal p q ≤ T := by
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  calc
    overlapContractionCount p ≤ ∏ q : OverlapCoordinate p,
        T ^ overlapCoordinateTotal p q := by
      apply Finset.prod_le_prod
      intro q _
      exact (overlapCoordinateContractions_le_pow p q).trans
        (Nat.pow_le_pow_left (hq q) _)
    _ = T ^ T :=
      Finset.prod_pow_eq_pow_sum Finset.univ (fun q => overlapCoordinateTotal p q) T

/-- An encoded word of total cost `K` has exactly `4K` slots. This rough
bound holds even for zero contributions and zero deficit. -/
theorem overlapContractionCount_encoded_le {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    overlapContractionCount p ≤ (4 * ∑ i, (ts i).cost) ^ (4 * ∑ i, (ts i).cost) := by
  simpa only [sum_overlapCoordinateTotal_encoded ts p] using
    overlapContractionCount_le_total_pow p

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
