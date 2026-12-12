import roadmap.critical_minimum_deficit
import graph.exceptional.wick
import graph.marked.quotient_extension_encoding
import graph.finite.partition.sparse_encoding

/-!
# Critical nonback deficit mass

This module collects the following parts, each in its own section:

- `critical_minimum_deficit_wicks`: Wick multiplicities in minimum-deficit fibers
- `critical_paid_cost_proof`: Proof of `PaidCostFiberBound`
- `critical_nonback_deficit_count`: Counting Wick diagrams of a fixed cost and deficit
- `critical_nonback_deficit_mass`: Absolute mass of full-size collision diagrams with a linear excess
-/

/-! ## `critical_minimum_deficit_wicks` -/

section

/-! # Wick multiplicities in minimum-deficit fibers

Each nonexceptional row class occurs twice. Its exact Wick multiplicity
squared is the intrinsic factorial weight of those two original rows. The
remaining classes occupy at most three rows per square-separator block.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical

open private cleanPair_encoded_factorial_product from graph.clean.block_inverse_payload

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- Product of the intrinsic Hermite factorials in one row. -/
def rowFactor {k : ℕ} (ts : Fin k → DerivationTree) (a : SquareOccurrence (Shapes ts)) : ℕ :=
  ∏ c : Fin (Shapes ts a.1).circles, ((Shapes ts a.1).index a.2 c).factorial

private theorem regular_class_factor {k d : ℕ} (ts : Fin k → DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (s : Quotient p.square) (hs : s ∉ exceptionalSquares p) :
    (squareClassContractionPayload p s)^2 = ∏ a ∈ squareClassOccurrenceSet p s, rowFactor ts a := by
  have he (a : SquareOccurrence (Shapes ts)) (ha : a ∈ squareClassOccurrenceSet p s) :
      rowFactor ts a = squareClassContractionPayload p s := by
    have hh : Quotient.mk p.square a = s := (Finset.mem_filter.mp ha).2
    have hr : RegularSquare ts p a := by change Quotient.mk p.square a ∉ exceptionalSquares p; rwa [hh]
    rw [←hh]
    exact (regularSquare_contraction_product_eq d p (fun i => Cactus.encode_index_le_two (ts i)) hp a.1
      (squareMate ts W a).1 (squareMate_block_ne ts W a).symm a.2 (squareMate ts W a).2
      (squareMate_class ts W a) (regularSquare_class_exclusive ts W a hr)).symm
  have hcard : (squareClassOccurrenceSet p s).card = 2 := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep s
    exact (squareClassOccurrenceSet_card p _).trans (regularSquare_appearance_card_two ts W a hs)
  calc
    _ = ∏ _a ∈ squareClassOccurrenceSet p s, squareClassContractionPayload p s := by
      rw [Finset.prod_const,hcard]
    _ = _ := Finset.prod_congr rfl fun a ha => (he a ha).symm

private theorem prod_class_factors {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) :
    (∏ s : Quotient p.square, ∏ a ∈ squareClassOccurrenceSet p s, rowFactor ts a) =
      2^(∑ i, (ts i).leafCount) := by
  rw [show (∏ s : Quotient p.square, ∏ a ∈ squareClassOccurrenceSet p s, rowFactor ts a) =
      ∏ a, rowFactor ts a from Finset.prod_fiberwise Finset.univ _ _]
  rw [Fintype.prod_sigma]
  unfold rowFactor
  simp_rw [cleanPair_encoded_factorial_product]
  exact Finset.prod_pow_eq_pow_sum ..

/-- The unfiltered Gaussian pairing count on a fixed pattern, multiplied by
the intrinsic factorials of its exceptional rows, is determined exactly by
its tree leaf counts and its exceptional-class contractions. -/
theorem wick_multiplicity_square_identity {k d : ℕ} (ts : Fin k → DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p) :
    (Nat.card (OverlapWickWitness p))^2 *
        (∏ s ∈ exceptionalSquares p, ∏ a ∈ squareClassOccurrenceSet p s, rowFactor ts a) =
      (exceptionalSquareContractionPayload p)^2 * 2^(∑ i, (ts i).leafCount) := by
  let U := squareClassContractionPayload p
  let V (s : Quotient p.square) := ∏ a ∈ squareClassOccurrenceSet p s, rowFactor ts a
  have hu : Nat.card (OverlapWickWitness p) = ∏ s, U s := by
    rw [overlapWickWitness_card]
    exact Fintype.prod_prod_type ..
  have he (s : Quotient p.square) :
      U s ^ 2 * (if s ∈ exceptionalSquares p then V s else 1) =
        (if s ∈ exceptionalSquares p then U s else 1)^2 * V s := by
    by_cases hs : s ∈ exceptionalSquares p
    · simp [hs]
    · simpa [hs] using regular_class_factor ts hp W s hs
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl fun s _ => he s
  simp only [Finset.prod_mul_distrib,Finset.prod_pow,← Finset.prod_filter] at h
  rw [hu,←prod_class_factors ts p]
  simpa only [U,V,exceptionalSquareContractionPayload,Finset.filter_mem_eq_inter,Finset.univ_inter] using h

/-- In the fiber with r square separators the exceptional Wick factor costs at
most (2k+1)^(24r) in the squared multiplicity, independently of all tree costs. -/
theorem minimum_wick_count_le {k d : ℕ} (ts : Fin k → DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (hsat : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p) :
    (Nat.card (OverlapWickWitness p))^2 ≤
      (2*k+1)^(24*(squareSeparatorBlocks p).card) * 2^(∑ i, (ts i).leafCount) := by
  classical
  have ho := exceptionalOccurrences_card_le_three_middle p.square Sigma.fst (by
    rintro ⟨i,a⟩ ⟨j,b⟩ hij hab
    change i=j at hij
    subst j
    exact congrArg (Sigma.mk i) (p.square_injective i a b hab))
  rw [middle_rows_eq_separator_roots ts p hp hsat,rootRowSupport_card] at ho
  change (exceptionalSquareOccurrences p).card ≤ _ at ho
  have hE : exceptionalSquareContractionPayload p ≤ (2*k+1)^(12*(squareSeparatorBlocks p).card) := by
    calc
      _ ≤ ∏ s ∈ exceptionalSquares p, ∏ c : Quotient p.circle,
          (2*k+1)^overlapCoordinateTotal p (s,c) := Finset.prod_le_prod (fun s _ =>
            Finset.prod_le_prod (fun c _ => overlapCoordinateContractions_le_arity_pow_degree ts p (s,c)))
      _ = (2*k+1)^(4*(exceptionalSquareOccurrences p).card) := by
        simp_rw [Finset.prod_pow_eq_pow_sum,exceptional_square_coordinate_degree_sum ts p]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 0 < ∏ s ∈ exceptionalSquares p, ∏ a ∈ squareClassOccurrenceSet p s, rowFactor ts a :=
    Finset.prod_pos fun s _ => Finset.prod_pos fun a _ => Finset.prod_pos fun c _ => Nat.factorial_pos _
  exact ((Nat.le_mul_of_pos_right _ hpos).trans_eq (wick_multiplicity_square_identity ts hp W)).trans
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hE 2).trans_eq (by rw [← pow_mul]; congr 1; omega)))

/-- With no square separators every row class occurs exactly twice.
The square of the number of all Wick witnesses on this pattern is therefore
exactly two to the total number of leaves, at all tree costs. -/
theorem circle_only_wick_count {k d : ℕ} (ts : Fin k → DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (hsat : (middleStepCount p : ℤ) = 2*dimensionDeficit ts p)
    (hcircle : (squareSeparatorBlocks p).card = 0) :
    (Nat.card (OverlapWickWitness p))^2 = 2^(∑ i, (ts i).leafCount) := by
  have hn := exceptionalClasses_card_le_middleOccurrences p.square Sigma.fst
  rw [middle_rows_eq_separator_roots ts p hp hsat,rootRowSupport_card,hcircle] at hn
  have he : exceptionalSquares p = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  simpa [exceptionalSquareContractionPayload,he] using wick_multiplicity_square_identity ts hp W

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_paid_cost_proof` -/

section

/-! # Proof of `PaidCostFiberBound`

The words of total cost `R` number at most `48^R`, each carries at most `(4R+1)^(8R)` Wick diagrams,
the coefficients contribute at most `5^R`, and a paid diagram's label factor is at most
`d^(1-q) / (2^R (240+4R)^(9R))` by `label_factor_at_order`. The product is at most `2^(-R) d^(1-q)`
because `48 · 5 = 240 ≤ 240 + 4R`. This is the counting argument of `paidCollisionDeficitMass_le`
at a fixed cost. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical
  CostConstrainedWords

open private word_diagram_count cost_word_count from graph.polynomial.collision.large_deficit
open EllipsoidFitting.Roadmap.ShortCollision (wordCost)

noncomputable local instance paidCostWitnessFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- **The fixed-cost paid mass bound.**

Paper: not in the paper (roadmap counting task). -/
theorem paidCostFiberBound : PaidCostFiberBound := by
  intro f d m k q R hd hm hc
  classical
  let T := fun w : Fin k → f.support => ∑ i, (w i).val.cost
  let U := Finset.univ.filter (fun w : Fin k → f.support => T w = R)
  let B : ℝ := 240 + 4 * (R : ℝ)
  have hBp : 0 < B := by dsimp [B]; positivity
  let y : ℝ := (d : ℝ) ^ (1 - (q : ℝ))
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let F := fun w : Fin k → f.support =>
    ∑ Y : PatternWickWitness (Shapes (fun i => (w i).val)),
      if wordCost (Sigma.mk w Y : SupportedOriginalWickInput f k) = R ∧
          PaidAtOrder d q (Sigma.mk w Y : SupportedOriginalWickInput f k)
        then supportedOriginalWickWeight d m (Sigma.mk w Y : SupportedOriginalWickInput f k) else 0
  have he : paidCostFiber f d m k q R = ∑ w, F w := by
    unfold paidCostFiber
    rw [Fintype.sum_sigma]
  have hzero : ∀ w ∈ (Finset.univ : Finset (Fin k → f.support)), w ∉ U → F w = 0 := by
    intro w _ hw
    have hne : T w ≠ R := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    apply Finset.sum_eq_zero
    intro Y _
    rw [ite_eq_right_iff]
    rintro ⟨h, _⟩
    exact absurd h hne
  rw [he, ← Finset.sum_subset (Finset.subset_univ U) hzero]
  have hn : U.card ≤ 48 ^ R := by
    apply le_trans _ cost_word_count
    exact family_card_le_of_total_cost U (fun w i => (w i).val)
      (fun w z h => funext fun i => Subtype.ext (congrFun h i)) R
      (fun w hw => (Finset.mem_filter.mp hw).2.le)
  have hC : 0 < (2 : ℝ) ^ R * B ^ (9 * R) := by positivity
  have hW (w : Fin k → f.support) (hw : w ∈ U) :
      F w ≤ B ^ (8 * R) * (5 ^ R * (y / ((2 : ℝ) ^ R * B ^ (9 * R)))) := by
    let ts := fun i => (w i).val
    have hT : ∑ i, (ts i).cost = R := (Finset.mem_filter.mp hw).2
    have hN := word_diagram_count ts
    rw [hT] at hN
    have hbc : ((4 * R + 1 : ℕ) : ℝ) ≤ B := by dsimp [B]; push_cast; linarith
    have hN' : (Nat.card (PatternWickWitness (Shapes ts)) : ℝ) ≤ B ^ (8 * R) := by
      apply le_trans (by exact_mod_cast hN : (Nat.card (PatternWickWitness (Shapes ts)) : ℝ) ≤
        ((4 * R + 1 : ℕ) : ℝ) ^ (8 * R))
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbc _
    have hcoeff : (∏ i, |f (ts i)|) ≤ (5 : ℝ) ^ R := by
      calc _ ≤ ∏ i, (5 : ℝ) ^ (ts i).cost :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hc _ (w i).property)
        _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hT]
    calc F w ≤ ∑ _Y : PatternWickWitness (Shapes ts), 5 ^ R * (y / ((2 : ℝ) ^ R * B ^ (9 * R))) := by
          apply Finset.sum_le_sum
          intro Y _
          split_ifs with hY
          · obtain ⟨hcost, hpaid⟩ := hY
            have hpaid' : (q : ℤ) ≤ dimensionDeficit ts Y.1 ∧
                (2 : ℝ) ^ (∑ i, (ts i).cost) * (240 + 4 * ((∑ i, (ts i).cost : ℕ) : ℝ)) ^
                  (9 * ∑ i, (ts i).cost) ≤ (d : ℝ) ^ ((dimensionDeficit ts Y.1 : ℝ) - (q : ℝ)) := hpaid
            rw [hT] at hpaid'
            have hl := label_factor_at_order (q := q) hd hm ts Y.1 Y.2
              (C := (2 : ℝ) ^ R * B ^ (9 * R)) hpaid'.2
            change (∏ i, |f (ts i)|) * actualWickLabelFactor ts d m Y.1 ≤ _
            apply mul_le_mul hcoeff ((le_div_iff₀ hC).mpr _) (actualWickLabelFactor_nonneg _ _ _ _)
              (by positivity)
            linarith only [hl, mul_comm (actualWickLabelFactor ts d m Y.1) ((2 : ℝ) ^ R * B ^ (9 * R))]
          · positivity
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
          exact (mul_le_mul_of_nonneg_right hN' (by positivity))
  calc ∑ w ∈ U, F w ≤ ∑ _w ∈ U, B ^ (8 * R) * (5 ^ R * (y / ((2 : ℝ) ^ R * B ^ (9 * R)))) :=
        Finset.sum_le_sum hW
    _ ≤ (48 : ℝ) ^ R * (B ^ (8 * R) * (5 ^ R * (y / ((2 : ℝ) ^ R * B ^ (9 * R))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ R * y := by
        have h240 : (240 : ℝ) ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) R]
        have ht : (48 : ℝ) ^ R * 5 ^ R ≤ B ^ R := by
          rw [← mul_pow, show (48 : ℝ) * 5 = 240 by norm_num]
          exact pow_le_pow_left₀ (by norm_num) h240 _
        have hb : (48 : ℝ) ^ R * (B ^ (8 * R) * 5 ^ R) ≤ B ^ (9 * R) := by
          convert mul_le_mul_of_nonneg_right ht (pow_nonneg hBp.le (8 * R)) using 1
          · ring
          · rw [← pow_add]; congr 1; omega
        have hpos : 0 < B ^ (9 * R) := by positivity
        calc _ = ((48 : ℝ) ^ R * (B ^ (8 * R) * 5 ^ R)) * (y / ((2 : ℝ) ^ R * B ^ (9 * R))) := by ring
          _ ≤ B ^ (9 * R) * (y / ((2 : ℝ) ^ R * B ^ (9 * R))) :=
              mul_le_mul_of_nonneg_right hb (by positivity)
          _ = (1 / 2 : ℝ) ^ R * y := by
              rw [one_div, inv_pow]; field_simp

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_deficit_count` -/

section

/-! # Counting Wick diagrams of a fixed cost and deficit

A row contains four Fourier slots. Once the row partition is known, a mate
needs only its destination block and a number from zero to three. Its forced
circle identifications can then be recovered. Only identifications in excess
of the forced quotient require further pointers. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical MinimalMarkedWick

private noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

theorem count_fibers {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (B : β → ℕ)
    (h : ∀ b, Nat.card {a // f a=b} ≤ B b) : Nat.card α ≤ ∑ b,B b := by
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  exact Finset.sum_le_sum fun b _ => h b

/-- Storing the set of sources as a subset uses one bit per source. Only
the anchor destinations incur a power of the size of the ambient set. -/
private theorem sparse_count (α : Type*) [Fintype α] (r N : ℕ) (hN : Nat.card α ≤ N) :
    Nat.card (SparseAnchorRecord α r) ≤ 2^N*(N+1)^r := by
  let U := {s : Finset α // s.card ≤ r}
  have hc : Nat.card U ≤ 2^N := by
    apply (Nat.card_le_card_of_injective (fun s : U => s.val) Subtype.val_injective).trans
    simpa only [Nat.card_eq_fintype_card,Fintype.card_finset] using
      Nat.pow_le_pow_right (by decide : 0<2) (show Fintype.card α≤ N by simpa only [Nat.card_eq_fintype_card] using hN)
  rw [SparseAnchorRecord,Nat.card_sigma]
  calc
    _ ≤ ∑ _s : U,(N+1)^r := by
      apply Finset.sum_le_sum
      intro s _
      rw [Nat.card_fun]
      have hs : Nat.card s.val = s.val.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
      rw [hs]
      exact (Nat.pow_le_pow_left (by omega : Nat.card α≤ N+1) _).trans
        (Nat.pow_le_pow_right (by omega) s.property)
    _ ≤ _ := by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card] using
                  Nat.mul_le_mul_right ((N+1)^r) hc

private def noMarks {k : ℕ} (ts : Fin k → DerivationTree) :
    WithinCopyCollisionMarks (Shapes ts) (fun _ => ()) := ⟨∅,∅,by simp,by simp,by simp,by simp⟩

private theorem noMarks_realized {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) : (noMarks ts).Realized p := by
  simp [noMarks,WithinCopyCollisionMarks.Realized]

private abbrev Diag {k : ℕ} (ts : Fin k → DerivationTree) := PatternWickWitness (Shapes ts)
private abbrev Slots {k : ℕ} (ts : Fin k → DerivationTree) := FourierSlotOccurrence (Shapes ts)

private noncomputable def forced {k : ℕ} (ts : Fin k → DerivationTree) (X : Diag ts) : Diag ts :=
  ⟨pattern X.2 (noMarks ts) (noMarks_realized _ _),witness X.2 (noMarks ts) (noMarks_realized _ _)⟩

private theorem forced_mate {k : ℕ} (ts : Fin k → DerivationTree) (X : Diag ts) :
    (forced ts X).2.mate = X.2.mate := Equiv.ext (witness_mate _ _ _)

private theorem deficit_nonneg {k : ℕ} (ts : Fin k → DerivationTree) (X : Diag ts) :
    0≤ dimensionDeficit ts X.1 :=
  dimensionDeficit_nonneg ts 1 X.1 (overlapMoment_ne_zero_of_witness ts (by decide) X.1 X.2)

private theorem row_loss {k : ℕ} (ts : Fin k → DerivationTree) (X : Diag ts) (a : ℕ)
    (ha : dimensionDeficit ts X.1=(a:ℤ)) :
    Nat.card (SquareOccurrence (Shapes ts))-Nat.card (Quotient X.1.square) ≤ (∑ i,(ts i).cost)/2+a := by
  have hm := overlapMoment_ne_zero_of_witness ts (d:=1) (by decide) X.1 X.2
  have h := aspect_square_cost_balance ts 1 X.1 hm
  have h' := middleSquares_total_le_twice_deficit ts 1 X.1 hm
  rw [square_occurrence_card_eq_total_cost]
  omega

private noncomputable def localPort {k : ℕ} (ts : Fin k → DerivationTree) (v : Slots ts) : Fin 4 :=
  rowFiberNumbering ts (slotSquare ts v) ⟨v.1.2.2,v.2⟩

private theorem slot_eq {k : ℕ} (ts : Fin k → DerivationTree) {x y : Slots ts}
    (hr : slotSquare ts x=slotSquare ts y) (hp : localPort ts x=localPort ts y) : x=y := by
  rcases x with ⟨⟨i,b,c⟩,u⟩
  rcases y with ⟨⟨i',b',c'⟩,u'⟩
  cases hr
  have h := (rowFiberNumbering ts ⟨i,b⟩).injective hp
  exact congrArg (rowFiberSlot ts ⟨i,b⟩) h

private noncomputable def ports {k : ℕ} (ts : Fin k → DerivationTree) (X : Diag ts) :
    Slots ts → Fin k × Fin 4 :=
  fun v => ((X.2.mate v).1.1,localPort ts (X.2.mate v))

private theorem mate_eq_of_ports {k : ℕ} (ts : Fin k → DerivationTree) (X Y : Diag ts)
    (hs : X.1.square=Y.1.square) (hp : ports ts X=ports ts Y) : X.2.mate=Y.2.mate := by
  apply Equiv.ext
  intro v
  have hz := congrFun hp v
  have hr : X.1.square.r (slotSquare ts (X.2.mate v)) (slotSquare ts (Y.2.mate v)) := by
    have hx := Quotient.exact (X.2.mate_square_class v)
    have hy := Quotient.exact (Y.2.mate_square_class v)
    rw [←hs] at hy
    exact X.1.square.trans hx (X.1.square.symm hy)
  have hi : (X.2.mate v).1.1=(Y.2.mate v).1.1 := congrArg Prod.fst hz
  apply slot_eq ts _ (congrArg Prod.snd hz)
  have sameRow {x y : SquareOccurrence (Shapes ts)} (hr : X.1.square.r x y) (hb : x.1=y.1) : x=y := by
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    dsimp only at hb
    subst j
    exact congrArg (Sigma.mk i) (X.1.square_injective i b c hr)
  exact sameRow hr hi

private theorem pool_le {k : ℕ} (ts : Fin k → DerivationTree) :
    occurrencePool (Shapes ts) ≤ 4*∑ i,(ts i).cost := by
  have hk : k ≤ ∑ i,(ts i).cost := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ => 1) (g:=fun i => (ts i).cost) (fun i _ => (ts i).cost_pos)
  have hcircle : Nat.card (CircleOccurrence (Shapes ts)) = 2*(∑ i,(ts i).cost)+k := by
    simp only [CircleOccurrence,Nat.card_sigma,Nat.card_fin,Shapes,Cactus.encode_circles,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,Finset.mul_sum]
  rw [occurrencePool,square_occurrence_card_eq_total_cost,hcircle]
  omega

private abbrev Stratum {k : ℕ} (ts : Fin k → DerivationTree) (z a : ℕ) :=
  {X : Diag ts // dimensionDeficit ts X.1=(z:ℤ) ∧ dimensionDeficit ts (forced ts X).1=(a:ℤ)}

private theorem stratum_card {k : ℕ} (ts : Fin k → DerivationTree) {z a : ℕ} (ha : a≤ z) :
    let R := ∑ i,(ts i).cost
    Nat.card (Stratum ts z a) ≤ 2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z) := by
  classical
  intro R
  let S := SquareOccurrence (Shapes ts)
  let r := R/2+a
  let A := SparseAnchorRecord S r
  let B := Slots ts → Fin k × Fin 4
  let sq (x : Stratum ts z a) : ExcessPartitions.BoundedClassLoss S r :=
    ⟨(forced ts x.val).1.square,row_loss ts (forced ts x.val) a x.property.2⟩
  let code (x : Stratum ts z a) : A × B := (ExcessPartitions.record r (sq x),ports ts (forced ts x.val))
  have hm {x y : Stratum ts z a} (hc : code x=code y) : x.val.2.mate=y.val.2.mate := by
    rw [←forced_mate ts x.val,←forced_mate ts y.val]
    exact mate_eq_of_ports ts _ _ (congrArg Subtype.val
      (ExcessPartitions.record_injective r (congrArg Prod.fst hc))) (congrArg Prod.snd hc)
  have he {x y : Stratum ts z a} (hc : code x=code y) : (forced ts x.val).1=(forced ts y.val).1 :=
    pattern_eq_of_mate_eq x.val.2 y.val.2 (noMarks ts) (noMarks_realized _ _) (noMarks_realized _ _) (hm hc)
  let N := 4*R
  let E := 2^N*(N+1)^(z-a)
  have hfib (j : A × B) : Nat.card {x // code x=j} ≤ E := by
    let F := {x // code x=j}
    by_cases hn : Nonempty F
    · let y := hn.some
      let p := (forced ts y.val.val).1
      have he' (x : F) : (forced ts x.val.val).1=p := he (x.property.trans y.property.symm)
      let enc (x : F) : BoundedPatternExtensions p (z-a) := by
        have hrel := pattern_le_original x.val.val.2 (noMarks ts) (noMarks_realized _ _)
        have hl := dimensionDeficit_sub_pattern ts x.val.val.2 (noMarks ts) (noMarks_realized _ _)
        change (forced ts x.val.val).1.square≤_ ∧ (forced ts x.val.val).1.circle≤_ at hrel
        change dimensionDeficit ts x.val.val.1-dimensionDeficit ts (forced ts x.val.val).1 =
          (weightedClassLoss (forced ts x.val.val).1 x.val.val.1:ℤ) at hl
        rw [x.val.property.1,x.val.property.2] at hl
        rw [he' x] at hl hrel
        exact ⟨x.val.val.1,hrel.1,hrel.2,by omega⟩
      have hinj : Function.Injective enc := by
        intro x y h
        have hh : x.val.val.1=y.val.val.1 := congrArg Subtype.val h
        have hmate := hm (x.property.trans y.property.symm)
        apply Subtype.ext
        apply Subtype.ext
        obtain ⟨⟨⟨p,W⟩,hx⟩,hx'⟩ := x
        obtain ⟨⟨⟨q,V⟩,hy⟩,hy'⟩ := y
        change p=q at hh
        subst q
        exact congrArg (Sigma.mk p) (OverlapWickWitness.mate_injective hmate)
      exact ((Nat.card_le_card_of_injective enc hinj).trans
        (Nat.card_le_card_of_injective (extensionRecord p (z-a)) (extensionRecord_injective p (z-a)))).trans
          (sparse_count _ _ N ((pooledClass_card_le_occurrencePool p).trans (pool_le ts)))
    · have : IsEmpty F := not_nonempty_iff.mp hn
      change Nat.card F ≤ E
      simp
  have hc := count_fibers code (fun _ => E) hfib
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,←Nat.card_eq_fintype_card,Nat.card_prod] at hc
  have hA : Nat.card A ≤ 2^R*(N+1)^r := by
    have h := sparse_count S r R (square_occurrence_card_eq_total_cost ts).le
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [N]; omega) _))
  have hB : Nat.card B = (4*k)^(4*R) := by
    simp only [B,Slots,Nat.card_fun,Nat.card_prod,Nat.card_fin,original_slot_card_eq_four_total_cost,R,mul_comm k 4]
  rw [hB] at hc
  apply hc.trans ((Nat.mul_le_mul_right E (Nat.mul_le_mul_right _ hA)).trans_eq ?_)
  dsimp only [E,r,N]
  rw [show 5*R=R+4*R by omega,show R/2+z=R/2+a+(z-a) by omega,pow_add,pow_add]
  ring

/-- At total tree cost R and dimension deficit z, all Wick witnesses on one
word cost only a fixed-order exponential times (4R+1)^(floor(R/2)+z).
The exponent includes both the recovered row partition and the excess
identifications after the Wick mates have been specified. -/
theorem word_deficit_diagram_card {k : ℕ} (ts : Fin k → DerivationTree) (z : ℕ) :
    let R := ∑ i,(ts i).cost
    Nat.card {X : Diag ts // dimensionDeficit ts X.1=(z:ℤ)} ≤
      (z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z) := by
  intro R
  let D := {X : Diag ts // dimensionDeficit ts X.1=(z:ℤ)}
  let g (x : D) : Fin (z+1) :=
    ⟨(dimensionDeficit ts (forced ts x.val).1).toNat,by
      have hh := dimensionDeficit_pattern_le ts x.val.2 (noMarks ts) (noMarks_realized _ _)
      change dimensionDeficit ts (forced ts x.val).1 ≤ _ at hh
      rw [x.property] at hh
      omega⟩
  let B := 2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z)
  have hf (a : Fin (z+1)) : Nat.card {x // g x=a} ≤ B := by
    let inc (v : {x // g x=a}) : Stratum ts z a.val := by
      refine ⟨v.val.val,v.val.property,?_⟩
      have hv := congrArg Fin.val v.property
      change (dimensionDeficit ts (forced ts v.val.val).1).toNat=a.val at hv
      have hnon := deficit_nonneg ts (forced ts v.val.val)
      omega
    apply (Nat.card_le_card_of_injective inc (fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun v => v.val) h)))).trans
    exact stratum_card ts (by have := a.isLt; omega)
  have h := count_fibers g (fun _ => B) hf
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  exact h.trans_eq (by dsimp only [B]; ring)

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_deficit_mass` -/

section

/-! # Absolute mass of full-size collision diagrams with a linear excess

At fixed trace order the cost of the row and slot encoding is absorbed on the
actual witness, even for trees of polynomial size. All counts are taken on
the original supported words with their Gaussian label factors. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical CostConstrainedWords
open private cost_word_count from graph.polynomial.collision.large_deficit
open EllipsoidFitting.Roadmap.ShortCollision (count_fibers)

private def charge (k q : ℕ) := 240*2^12*(4*k)^4*5^q

private theorem payment {k q R z : ℕ} (hk : 0< k) (hR : 0< R) (hz : z≤2*R+1)
    (hs : R≤10*(z-q)) :
    2^(R+z)*48^R*5^R*((z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z)) ≤
      ((charge k q)^10*(4*R+1)^6)^(z-q) := by
  let e := z-q
  have hq : q≤ z := by omega
  have h2 : z+1≤2^z := Nat.lt_two_pow_self
  have h5 (n : ℕ) : 4*n+1 ≤ 5^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have ha : (4*R+1)^(R/2+z) ≤ (5^q)^R*((4*R+1)^6)^e := by
    calc _ ≤ (4*R+1)^(q+6*e) := Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
         _ ≤ _ := by
           rw [pow_add,pow_mul,←pow_mul 5 q R,Nat.mul_comm q R,pow_mul]
           exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h5 R) _)
  have hb : 2^(R+z)*(z+1)*2^(5*R) ≤ (2^12)^R := by
    calc _ ≤ 2^(R+z)*2^z*2^(5*R) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
         _ ≤ _ := by
           rw [←pow_add,←pow_add,←pow_mul]
           exact Nat.pow_le_pow_right (by decide) (by omega)
  have hC : 0< charge k q := by dsimp [charge]; positivity
  calc
    _ ≤ (2^(R+z)*(z+1)*2^(5*R)) * (48^R*5^R*(4*k)^(4*R)) * ((5^q)^R*((4*R+1)^6)^e) := by
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)) (le_of_eq ?_)
      ring
    _ ≤ (charge k q)^R*((4*R+1)^6)^e := by
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)) (le_of_eq ?_)
      simp only [charge,mul_pow,pow_mul]
      rw [show (240:ℕ)=48*5 by decide,mul_pow]
      ring
    _ ≤ _ := by
      rw [mul_pow,←pow_mul (charge k q)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC hs)

private abbrev Wd (f : DerivationTree →₀ ℝ) (k : ℕ) := Fin k → f.support
private def cost {k : ℕ} {f : DerivationTree →₀ ℝ} (w : Wd f k) := ∑ i,(w i).val.cost
private noncomputable def Z {k : ℕ} {f : DerivationTree →₀ ℝ} (X : SupportedOriginalWickInput f k) :=
  (dimensionDeficit X.trees X.pattern).toNat

/-- Diagrams whose excess dimension deficit pays at least one unit per
ten units of total tree cost. -/
def linearExcess {k : ℕ} {f : DerivationTree →₀ ℝ} (q : ℕ) (X : SupportedOriginalWickInput f k) : Prop :=
  cost X.1 ≤ 10*(Z X-q)

private abbrev Fiber (f : DerivationTree →₀ ℝ) (k R z : ℕ) :=
  {X : SupportedOriginalWickInput f k // cost X.1=R ∧ dimensionDeficit X.trees X.pattern=(z:ℤ)}

private theorem fiber_card (f : DerivationTree →₀ ℝ) (k R z : ℕ) :
    Nat.card (Fiber f k R z) ≤ 48^R*((z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z)) := by
  let U := Finset.univ.filter (fun w : Wd f k => cost w=R)
  let B := (z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z)
  let t (x : Fiber f k R z) : U := ⟨x.val.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property.1⟩⟩
  have hU : Nat.card U ≤ 48^R := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    apply le_trans _ cost_word_count
    exact family_card_le_of_total_cost U (fun w i => (w i).val)
      (fun w z h => funext fun i => Subtype.ext (congrFun h i)) R
      (fun w hw => (Finset.mem_filter.mp hw).2.le)
  have hW (w : U) : Nat.card {x // t x=w} ≤ B := by
    let ts := fun i => (w.val i).val
    let D := {Y : PatternWickWitness (Shapes ts) // dimensionDeficit ts Y.1=(z:ℤ)}
    have hr : (∑ i,(ts i).cost)=R := (Finset.mem_filter.mp w.property).2
    let g (y : D) : {x // t x=w} := ⟨⟨⟨w.val,y.val⟩,hr,y.property⟩,Subtype.ext rfl⟩
    have hg : Function.Surjective g := by
      rintro ⟨⟨⟨u,Y⟩,_,hz⟩,hu⟩
      have hu' : u=w.val := congrArg Subtype.val hu
      subst u
      exact ⟨⟨Y,hz⟩,rfl⟩
    apply (Nat.card_le_card_of_surjective g hg).trans
    have hh := word_deficit_diagram_card ts z
    simpa only [D,B,hr] using hh
  have h := count_fibers t (fun _ => B) hW
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,←Nat.card_eq_fintype_card] at h
  exact h.trans (Nat.mul_le_mul_right _ hU)

private theorem Z_cast {k : ℕ} {f : DerivationTree →₀ ℝ} (X : SupportedOriginalWickInput f k) :
    (Z X : ℤ)=dimensionDeficit X.trees X.pattern := Int.toNat_of_nonneg
      (dimensionDeficit_nonneg X.trees 1 X.pattern
        (overlapMoment_ne_zero_of_witness X.trees (by decide) X.pattern X.witness))

private noncomputable def bins {k : ℕ} (f : DerivationTree →₀ ℝ) (R z : ℕ) :=
  Finset.univ.filter (fun X : SupportedOriginalWickInput f k => (cost X.1,Z X)=(R,z))

private theorem bin_bound {d m k q R z : ℕ} (hk : 0< k) (hd : 0< d)
    (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (f : DerivationTree →₀ ℝ)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost) (P : ℕ → ℕ → Prop)
    (pay : k≤ R → z≤2*R+1 → P R z → q≤ z ∧
      2^(R+z)*48^R*5^R*((z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z)) ≤ d^(z-q)) :
    (∑ X ∈ bins (k:=k) f R z, if P (cost X.1) (Z X) then supportedOriginalWickWeight d m X else 0) ≤
      (1/2:ℝ)^R*(1/2:ℝ)^z*(d:ℝ)^(1-(q:ℝ)) := by
  let V := bins (k:=k) f R z
  let y := (d:ℝ)^(1-(q:ℝ))
  have hh {X : SupportedOriginalWickInput f k} (h : X∈V) : cost X.1=R ∧ Z X=z :=
    Prod.mk.inj (Finset.mem_filter.mp h).2
  by_cases hpaid : P R z
  · by_cases hne : V.Nonempty
    · obtain ⟨X,hx⟩ := hne
      have hlen : k≤ R := by
        rw [←(hh hx).1,cost]
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
          Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ => 1) (g:=fun i => (X.1 i).val.cost)
            (fun i _ => (X.1 i).val.cost_pos)
      have hz : z≤2*R+1 := by
        rw [←(hh hx).1,←(hh hx).2]
        exact dimensionDeficit_toNat_le X.trees X.pattern
      let U := 48^R*((z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z))
      have hu : 0< U := by dsimp [U]; positivity
      let C := (2:ℕ)^(R+z)*5^R*U
      have hC : 0< C := by dsimp [C]; positivity
      obtain ⟨hq,hpay⟩ := pay hlen hz hpaid
      have hCn : C≤ d^(z-q) :=
        (le_of_eq (by dsimp [C,U]; ring)).trans hpay
      have hV : V.card≤ U := by
        rw [←Fintype.card_coe,←Nat.card_eq_fintype_card]
        let inc (x : V) : Fiber f k R z := ⟨x.val,(hh x.property).1,
          (Z_cast x.val).symm.trans (by rw [(hh x.property).2])⟩
        exact (Nat.card_le_card_of_injective inc (fun _ _ h => Subtype.ext (congrArg (fun x : Fiber f k R z => x.val) h))).trans
          (fiber_card f k R z)
      have hY (X : SupportedOriginalWickInput f k) (hx : X∈V) :
          (if P (cost X.1) (Z X) then supportedOriginalWickWeight d m X else 0) ≤ (5:ℝ)^R*(y/(C:ℝ)) := by
        rw [ite_eq_left (show P (cost X.1) (Z X) by simpa only [(hh hx).1,(hh hx).2] using hpaid)]
        have hcoeff : (∏ i,|f (X.trees i)|) ≤ (5:ℝ)^R := by
          apply (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hc _ (X.1 i).property)).trans_eq
          rw [Finset.prod_pow_eq_pow_sum]
          exact congrArg (fun n : ℕ => (5:ℝ)^n) (hh hx).1
        have hexp : (dimensionDeficit X.trees X.pattern:ℝ)-(q:ℝ) = ((z-q:ℕ):ℝ) := by
          rw [←Z_cast X,(hh hx).2,Nat.cast_sub hq]
          norm_cast
        have hl := label_factor_at_order (q:=q) hd hm X.trees X.pattern X.witness (C:=(C:ℝ))
          (by rw [hexp,Real.rpow_natCast]; exact_mod_cast hCn)
        exact mul_le_mul hcoeff ((le_div_iff₀ (by exact_mod_cast hC : (0:ℝ)< C)).mpr
          ((mul_comm _ _).le.trans hl)) (actualWickLabelFactor_nonneg ..) (by positivity)
      calc
        _ ≤ ∑ _X ∈ V, (5:ℝ)^R*(y/(C:ℝ)) := Finset.sum_le_sum hY
        _ ≤ (U:ℝ)*((5:ℝ)^R*(y/(C:ℝ))) := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by dsimp [y]; positivity)
        _ = _ := by
          dsimp only [C]
          push_cast
          rw [pow_add]
          change _ = (1/2:ℝ)^R*(1/2:ℝ)^z*y
          have hU : (U:ℝ)≠0 := by exact_mod_cast hu.ne'
          simp only [one_div,inv_pow]
          field_simp
    · rw [show bins (k:=k) f R z=∅ from Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
      positivity
  · have hzero (X : SupportedOriginalWickInput f k) (hx : X∈V) : ¬P (cost X.1) (Z X) := by
      simpa only [(hh hx).1,(hh hx).2] using hpaid
    rw [Finset.sum_eq_zero (fun X hx => ite_eq_right (hzero X hx))]
    positivity

private theorem region_mass {d m k q M : ℕ} (hk : 0< k) (hd : 0< d)
    (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (f : DerivationTree →₀ ℝ)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost)
    (hM : ∀ w : Fin k → f.support, ∑ i,(w i).val.cost ≤ M) (P : ℕ → ℕ → Prop)
    (pay : ∀ R z : ℕ, R≤ M → k≤ R → z≤2*R+1 → P R z → q≤ z ∧
      2^(R+z)*48^R*5^R*((z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z)) ≤ d^(z-q)) :
    (∑ X : SupportedOriginalWickInput f k,
      if P (cost X.1) (Z X) then supportedOriginalWickWeight d m X else 0) ≤ 4*(d:ℝ)^(1-(q:ℝ)) := by
  let J := Finset.range (M+1) ×ˢ Finset.range (2*M+2)
  let g (X : SupportedOriginalWickInput f k) := (cost X.1,Z X)
  let y := (d:ℝ)^(1-(q:ℝ))
  have hy : 0≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hg (X : SupportedOriginalWickInput f k) (_ : X∈Finset.univ) : g X∈J := by
    have hcost := hM X.1
    have hz := dimensionDeficit_toNat_le X.trees X.pattern
    change _ ≤ 2*(cost X.1)+1 at hz
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcost),
      Finset.mem_range.mpr (by change (dimensionDeficit X.trees X.pattern).toNat < _; change cost X.1 ≤ M at hcost; omega)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=J) (g:=g) hg]
  apply (Finset.sum_le_sum (f:=fun p => _) (g:=fun p : ℕ × ℕ => (1/2:ℝ)^p.1*(1/2:ℝ)^p.2*y)
    (fun p hp => bin_bound hk hd hm f hc P (pay _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).1))))).trans
  rw [←Finset.sum_mul,Finset.sum_product]
  have geo (n : ℕ) : ∑ j ∈ Finset.range n,(1/2:ℝ)^j ≤ 2 := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).sum_le_tsum
      (Finset.range n) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)] at h
    exact h.trans_eq (by norm_num)
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hy
  exact (mul_le_mul (geo _) (geo _) (by positivity) (by norm_num)).trans_eq (by norm_num)

/-- All diagrams with linear excess together meet the absolute trace budget,
uniformly over the word weights bounded by the retained coefficient envelope. -/
theorem linearExcess_mass {d m k q M : ℕ} (hk : 0< k) (hd : 0< d)
    (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (f : DerivationTree →₀ ℝ)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost)
    (hM : ∀ w : Fin k → f.support, ∑ i,(w i).val.cost ≤ M)
    (hroom : (240*2^12*(4*k)^4*5^q)^10*(4*M+1)^6≤ d) :
    (∑ X : SupportedOriginalWickInput f k,
      if linearExcess q X then supportedOriginalWickWeight d m X else 0) ≤ 4*(d:ℝ)^(1-(q:ℝ)) := by
  apply region_mass hk hd hm f hc hM (fun R z => R≤10*(z-q))
  intro R z hR hkR hz hs
  have hr := hk.trans_le hkR
  refine ⟨by omega,?_⟩
  apply (payment hk hr hz hs).trans
  apply Nat.pow_le_pow_left _ (z-q)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 4*R+1≤4*M+1) 6)).trans hroom

end EllipsoidFitting.Roadmap.ShortCollision

end
