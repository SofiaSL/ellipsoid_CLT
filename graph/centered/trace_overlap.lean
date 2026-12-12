import graph.centered.hermite_copy_moments
import graph.overlap.wick_global_pairing

/-!
# Trace overlap

This module collects the following parts, each in its own section:

- `overlap_label_moments`: Actual centered label-product moments as surviving overlap Wick witnesses
- `trace_overlap`: Exact centered copy expansion over trace overlap patterns
-/

/-! ## `overlap_label_moments` -/

section

/-!
# Actual centered label-product moments as surviving overlap Wick witnesses

This is the graph specialization of the original-factor Gaussian centering
formula. Class labels are injective, and all graph factors and exact means
are evaluated at their actual labeled numeric coordinates.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance centeredOverlapLabelSquareFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance centeredOverlapLabelCircleFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

noncomputable local instance centeredOverlapLabelWitnessFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

noncomputable local instance centeredOverlapLabelPairingFintype
    {k : ℕ} (τ : Fin k → BipartiteShape) :
    Fintype (Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1)) := Fintype.ofFinite _

def overlapCoordinateLabel {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) {d m : ℕ}
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d) :
    OverlapCoordinate p ↪ Fin m × Fin d := {
  toFun := fun q => (s q.1,c q.2)
  inj' := fun _a _b h => Prod.ext (s.injective (congrArg Prod.fst h))
    (c.injective (congrArg Prod.snd h)) }

/-- The original graph-factor product belonging to one ordered residual
copy, with the fixed overlap labels used literally. -/
noncomputable def overlapCopyLabelingWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) {d m : ℕ}
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d)
    {C : Type*} (copy : Fin k → C) (r : C) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ a : OverlapIncidence τ, if copy a.1 = r then
    (sampleHermite d ((τ a.1).index a.2.1 a.2.2)).eval
      (v (s (Quotient.mk p.square ⟨a.1,a.2.1⟩))
        (c (Quotient.mk p.circle ⟨a.1,a.2.2⟩))) else 1

theorem originalSlot_fiberCount {k : ℕ} (τ : Fin k → BipartiteShape)
    (a : OverlapIncidence τ) :
    Wick.fiberCount (fun x : FourierSlotOccurrence τ => x.1) a =
      (τ a.1).index a.2.1 a.2.2 := by
  classical
  let E : {x : FourierSlotOccurrence τ // x.1 = a} ≃
      Fin ((τ a.1).index a.2.1 a.2.2) := {
    toFun := fun x => by rcases x with ⟨⟨b,u⟩,h⟩; cases h; exact u
    invFun := fun u => ⟨⟨a,u⟩,rfl⟩
    left_inv := by rintro ⟨⟨b,u⟩,h⟩; cases h; rfl
    right_inv := fun _ => rfl }
  have h := Fintype.card_congr E
  simp only [Fintype.card_fin] at h
  unfold Wick.fiberCount
  convert h using 1
  congr!

theorem hermiteCopyProduct_eq_overlapCopyLabelingWeight
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) {d m : ℕ}
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d)
    {C : Type*} (copy : Fin k → C) (r : C) :
    Wick.hermiteCopyProduct (fun a : FourierSlotOccurrence τ => a.1)
      (fun a => overlapCoordinateLabel p s c (overlapCoordinateOf p a))
      (fun a => copy a.1) r = overlapCopyLabelingWeight p s c copy r := by
  classical
  funext v
  simp only [Wick.hermiteCopyProduct,originalSlot_fiberCount,overlapCopyLabelingWeight,
    overlapCoordinateLabel,overlapCoordinateOf]
  rfl

/-- Taking the exact mean of each labeled copy removes exactly the overlap
Wick witnesses with an isolated copy. This statement retains the full
original graph factors and imposes no collision-loss conclusion. -/
theorem integral_centered_overlapCopyLabelingWeight_eq_surviving
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) {d m : ℕ}
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d)
    {C : Type*} [Fintype C] (copy : Fin k → C) :
    (∫ v : Fin m → Fin d → ℝ,
      ∏ r : C, (overlapCopyLabelingWeight p s c copy r v -
        ∫ w : Fin m → Fin d → ℝ,overlapCopyLabelingWeight p s c copy r w
          ∂gaussianSample d m) ∂gaussianSample d m) =
    ∑ W : OverlapWickWitness p,
      if wickIsolatedCopies copy W = ∅ then
        (d : ℝ)⁻¹^(Fintype.card (FourierSlotOccurrence τ)/2) else 0 := by
  classical
  have h := Wick.integral_centered_hermiteCopyProduct_eq_surviving
    (fun a : FourierSlotOccurrence τ => a.1)
    (fun a => overlapCoordinateLabel p s c (overlapCoordinateOf p a))
    (fun a => copy a.1)
  simp only [hermiteCopyProduct_eq_overlapCopyLabelingWeight] at h
  rw [h]
  simp_rw [Wick.preservesPartition_embedding_iff]
  let pred := fun P : Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1) =>
    Wick.PreservesPartition (fun a => overlapCoordinateOf p a.1) P
  let value := fun P : Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1) =>
    if Wick.isolatedCopies (fun a : FourierSlotOccurrence τ => copy a.1.1) P = ∅
      then (d : ℝ)⁻¹^(Fintype.card (FourierSlotOccurrence τ)/2) else 0
  calc
    _ = ∑ P ∈ Finset.univ.filter pred,value P := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro P _
      dsimp [pred,value]
      by_cases hp : Wick.PreservesPartition (fun a => overlapCoordinateOf p a.1) P
      · by_cases hi : Wick.isolatedCopies (fun a : FourierSlotOccurrence τ => copy a.1.1) P = ∅
        · simp only [hp,hi,and_self,ite_true]
        · simp only [hp,hi,and_false,ite_false,ite_true]
      · simp only [hp,false_and,ite_false]
    _ = ∑ P : {P // pred P},value P.val :=
      Finset.sum_subtype _ (fun P => by simp) value
    _ = _ := by
      symm
      apply Fintype.sum_equiv (overlapWickGlobalPairingEquiv p)
      intro W
      dsimp [value]
      rw [overlapWickGlobalPairingEquiv_isolatedCopies]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `trace_overlap` -/

section

/-!
# Exact centered copy expansion over trace overlap patterns

The starting sum is over the actual within-block injective labelings and
the actual trace boundary equalities. Regrouping by equality of occurrence
labels introduces exactly the two descending factorials. The remaining Wick
sum retains only witnesses without an isolated copy.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance centeredTraceOverlapWitnessFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Literal original incidence factors belonging to one copy of a concrete
trace-compatible labeling. -/
noncomputable def TraceOccurrenceLabeling.copyWeight
    {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) {C : Type*} (copy : Fin k → C) (r : C)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ a : OverlapIncidence τ,if copy a.1 = r then
    (sampleHermite d ((τ a.1).index a.2.1 a.2.2)).eval
      (v (l.square ⟨a.1,a.2.1⟩) (l.circle ⟨a.1,a.2.2⟩)) else 1

noncomputable def TraceOccurrenceLabeling.centeredCopyProduct
    {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) {C : Type*} [Fintype C]
    (copy : Fin k → C) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ r : C,(l.copyWeight copy r v -
    ∫ w : Fin m → Fin d → ℝ,l.copyWeight copy r w ∂gaussianSample d m)

/-- The actual centered Gaussian factor of one overlap partition. -/
noncomputable def centeredOverlapMoment {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) {C : Type*} [Fintype C] (copy : Fin k → C)
    (p : TraceOverlapPattern τ) : ℝ :=
  ∑ W : OverlapWickWitness p,if wickIsolatedCopies copy W = ∅ then
    (d : ℝ)⁻¹^(Fintype.card (FourierSlotOccurrence τ)/2) else 0

/-- The exact finite-dimensional label multiplicity, with no collision
pattern or label-depletion terms discarded. -/
noncomputable def centeredOverlapWeight {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) {C : Type*} [Fintype C] (copy : Fin k → C)
    (p : TraceOverlapPattern τ) : ℝ :=
  (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * centeredOverlapMoment d copy p

theorem integral_centeredCopyProduct_ofClassLabels {k : ℕ}
    {τ : Fin k → BipartiteShape} {d m : ℕ} (p : TraceOverlapPattern τ)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d)
    {C : Type*} [Fintype C] (copy : Fin k → C) :
    (∫ v : Fin m → Fin d → ℝ,(p.ofClassLabels s c).centeredCopyProduct copy v
      ∂gaussianSample d m) = centeredOverlapMoment d copy p :=
  integral_centered_overlapCopyLabelingWeight_eq_surviving p s c copy

/-- The centered labeling moment depends exactly on its actual equality
partition, including copies replaced by their individual Gaussian means. -/
theorem integral_traceOccurrenceLabeling_centeredCopyProduct {k : ℕ}
    {τ : Fin k → BipartiteShape} {d m : ℕ} (l : TraceOccurrenceLabeling τ d m)
    {C : Type*} [Fintype C] (copy : Fin k → C) :
    (∫ v : Fin m → Fin d → ℝ,l.centeredCopyProduct copy v ∂gaussianSample d m) =
      centeredOverlapMoment d copy l.pattern := by
  have h := integral_centeredCopyProduct_ofClassLabels l.pattern
    (Function.Embedding.mk (Setoid.kerLift l.square) (Setoid.kerLift_injective _))
    (Function.Embedding.mk (Setoid.kerLift l.circle) (Setoid.kerLift_injective _)) copy
  exact h

/-- Exact regrouping of the actual finite trace-compatible labeling sum.
The no-isolated-copy condition is already inside each overlap weight. -/
theorem sum_integral_traceOccurrenceLabeling_centeredCopyProduct {k : ℕ}
    (τ : Fin k → BipartiteShape) (d m : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) :
    (∑ l : TraceOccurrenceLabeling τ d m,
      ∫ v : Fin m → Fin d → ℝ,l.centeredCopyProduct copy v ∂gaussianSample d m) =
      ∑ p : TraceOverlapPattern τ,centeredOverlapWeight d m copy p := by
  simp_rw [integral_traceOccurrenceLabeling_centeredCopyProduct]
  rw [sum_traceOccurrenceLabelings]
  apply Finset.sum_congr rfl
  intro p _
  rfl

theorem TraceOccurrenceLabeling.copyWeight_isPolyFn
    {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) {C : Type*} (copy : Fin k → C) (r : C) :
    IsPolyFn (l.copyWeight copy r) := by
  classical
  unfold TraceOccurrenceLabeling.copyWeight
  apply IsPolyFn.prod
  intro a _
  by_cases ha : copy a.1 = r
  · simp only [ha,ite_true]
    simp_rw [Polynomial.eval_eq_sum_range]
    apply IsPolyFn.sum
    intro n _
    exact ((IsPolyFn.coord (l.square ⟨a.1,a.2.1⟩)
      (l.circle ⟨a.1,a.2.2⟩)).pow n).smul _
  · simp only [ha,ite_false]
    exact IsPolyFn.const _

theorem TraceOccurrenceLabeling.centeredCopyProduct_isPolyFn
    {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) {C : Type*} [Fintype C] (copy : Fin k → C) :
    IsPolyFn (l.centeredCopyProduct copy) := by
  unfold TraceOccurrenceLabeling.centeredCopyProduct
  apply IsPolyFn.prod
  intro r _
  simpa only [sub_eq_add_neg] using (l.copyWeight_isPolyFn copy r).add
    (IsPolyFn.const (-(∫ w : Fin m → Fin d → ℝ,l.copyWeight copy r w
      ∂gaussianSample d m)))

/-- The actual Gaussian expectation of the full finite centered trace-label
sum equals the surviving-Wick overlap expansion. No domination is assumed. -/
theorem integral_sum_traceOccurrenceLabeling_centeredCopyProduct {k : ℕ}
    (τ : Fin k → BipartiteShape) (d m : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) :
    (∫ v : Fin m → Fin d → ℝ,
      ∑ l : TraceOccurrenceLabeling τ d m,l.centeredCopyProduct copy v
      ∂gaussianSample d m) =
      ∑ p : TraceOverlapPattern τ,centeredOverlapWeight d m copy p := by
  rw [integral_finsetSum]
  · exact sum_integral_traceOccurrenceLabeling_centeredCopyProduct τ d m copy
  · intro l _
    exact (l.centeredCopyProduct_isPolyFn copy).integrable

/-- A geometric sector is tested on the actual equality partition of each
labeling. Regrouping preserves the sector exactly, without replacing it by
a moment domination or a condition on surrogate labels. -/
theorem sum_integral_traceOccurrenceLabeling_centeredCopyProduct_filter {k : ℕ}
    (τ : Fin k → BipartiteShape) (d m : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C)
    (sector : TraceOverlapPattern τ → Prop) :
    (∑ l ∈ (Finset.univ : Finset (TraceOccurrenceLabeling τ d m)).filter
        (fun l => sector l.pattern),
      ∫ v : Fin m → Fin d → ℝ,l.centeredCopyProduct copy v ∂gaussianSample d m) =
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern τ)).filter sector,
        centeredOverlapWeight d m copy p := by
  classical
  calc
    _ = ∑ l : TraceOccurrenceLabeling τ d m,
        if sector l.pattern then centeredOverlapMoment d copy l.pattern else 0 := by
      simp_rw [integral_traceOccurrenceLabeling_centeredCopyProduct]
      rw [Finset.sum_filter]
    _ = ∑ p : TraceOverlapPattern τ,
        (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
          (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
            (if sector p then centeredOverlapMoment d copy p else 0) :=
      sum_traceOccurrenceLabelings τ d m (fun p =>
        if sector p then centeredOverlapMoment d copy p else 0)
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp only [centeredOverlapWeight,mul_zero]

/-- Exact sector-restricted Gaussian expectation, including the original
trace-label compatibility and the original no-isolated-copy Wick filter. -/
theorem integral_sum_traceOccurrenceLabeling_centeredCopyProduct_filter {k : ℕ}
    (τ : Fin k → BipartiteShape) (d m : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C)
    (sector : TraceOverlapPattern τ → Prop) :
    (∫ v : Fin m → Fin d → ℝ,
      ∑ l ∈ (Finset.univ : Finset (TraceOccurrenceLabeling τ d m)).filter
        (fun l => sector l.pattern),l.centeredCopyProduct copy v
      ∂gaussianSample d m) =
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern τ)).filter sector,
        centeredOverlapWeight d m copy p := by
  classical
  rw [integral_finsetSum]
  · exact sum_integral_traceOccurrenceLabeling_centeredCopyProduct_filter
      τ d m copy sector
  · intro l _
    exact (l.centeredCopyProduct_isPolyFn copy).integrable

/-- A nonzero actual centered overlap factor supplies a genuine surviving
graph Wick witness, in the precise form used by geometric deficit lemmas. -/
theorem exists_centeredWickCopyCoefficient_ne_zero_of_centeredOverlapMoment_ne_zero
    {k : ℕ} {τ : Fin k → BipartiteShape} (d : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) (p : TraceOverlapPattern τ)
    (h : centeredOverlapMoment d copy p ≠ 0) :
    ∃ W : OverlapWickWitness p,centeredWickCopyCoefficient copy W ≠ 0 := by
  classical
  by_contra hn
  apply h
  unfold centeredOverlapMoment
  apply Finset.sum_eq_zero
  intro W _
  have hi : wickIsolatedCopies copy W ≠ ∅ := by
    intro he
    apply hn
    refine ⟨W,?_⟩
    rw [centeredWickCopyCoefficient_eq,ite_eq_left he]
    norm_num
  rw [ite_eq_right hi]

theorem centeredOverlapMoment_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) {C : Type*} [Fintype C] (copy : Fin k → C) (p : TraceOverlapPattern τ) :
    0 ≤ centeredOverlapMoment d copy p := by
  unfold centeredOverlapMoment
  apply Finset.sum_nonneg
  intro W _
  split_ifs <;> positivity

theorem centeredOverlapWeight_nonneg {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) {C : Type*} [Fintype C] (copy : Fin k → C) (p : TraceOverlapPattern τ) :
    0 ≤ centeredOverlapWeight d m copy p := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (centeredOverlapMoment_nonneg d copy p)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
