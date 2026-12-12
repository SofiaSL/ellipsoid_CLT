import graph.centered.trace_overlap
import graph.partially_centered_hermite_moments

/-!
# Exact overlap expansion with marked groups and uncentered tails

The marked original-factor groups are centered by their actual Gaussian
means. Every unmarked group remains random in the same integral. Thus this
expansion applies to a compensated original square times its random tail;
it does not replace that statistic by the centered product of square and
tail. Numeric labels, trace boundaries, and sector restrictions are literal.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance partialTraceOverlapSquareFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance partialTraceOverlapCircleFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

noncomputable local instance partialTraceOverlapWitnessFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

noncomputable local instance partialTraceOverlapPairingFintype
    {k : ℕ} (τ : Fin k → BipartiteShape) :
    Fintype (Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1)) := Fintype.ofFinite _

/-- Literal fixed-label partial centering, with unmarked groups left inside
the Gaussian integral and only the marked isolation conditions canceled. -/
theorem integral_partially_centered_overlapCopyLabelingWeight_eq_surviving
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) {d m : ℕ}
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ r ∈ marked,(overlapCopyLabelingWeight p s c copy r v -
        ∫ w : Fin m → Fin d → ℝ,overlapCopyLabelingWeight p s c copy r w
          ∂gaussianSample d m)) *
      (∏ r ∈ (Finset.univ : Finset C) \ marked,
        overlapCopyLabelingWeight p s c copy r v) ∂gaussianSample d m) =
    ∑ W : OverlapWickWitness p,
      if Disjoint marked (wickIsolatedCopies copy W) then
        (d : ℝ)⁻¹^(Fintype.card (FourierSlotOccurrence τ)/2) else 0 := by
  classical
  have h := Wick.integral_partially_centered_hermiteCopyProduct_eq_surviving
    (fun a : FourierSlotOccurrence τ => a.1)
    (fun a => overlapCoordinateLabel p s c (overlapCoordinateOf p a))
    (fun a => copy a.1) marked
  simp only [hermiteCopyProduct_eq_overlapCopyLabelingWeight] at h
  rw [h]
  simp_rw [Wick.preservesPartition_embedding_iff]
  let pred := fun P : Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1) =>
    Wick.PreservesPartition (fun a => overlapCoordinateOf p a.1) P
  let value := fun P : Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1) =>
    if Disjoint marked (Wick.isolatedCopies (fun a : FourierSlotOccurrence τ => copy a.1.1) P)
      then (d : ℝ)⁻¹^(Fintype.card (FourierSlotOccurrence τ)/2) else 0
  calc
    _ = ∑ P ∈ Finset.univ.filter pred,value P := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro P _
      dsimp [pred,value]
      by_cases hp : Wick.PreservesPartition (fun a => overlapCoordinateOf p a.1) P
      · by_cases hi : Disjoint marked
            (Wick.isolatedCopies (fun a : FourierSlotOccurrence τ => copy a.1.1) P)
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

noncomputable def TraceOccurrenceLabeling.partiallyCenteredCopyProduct
    {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) {C : Type*} [Fintype C]
    (copy : Fin k → C) (marked : Finset C) (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏ r ∈ marked,(l.copyWeight copy r v -
    ∫ w : Fin m → Fin d → ℝ,l.copyWeight copy r w ∂gaussianSample d m)) *
    (∏ r ∈ (Finset.univ : Finset C) \ marked,l.copyWeight copy r v)

noncomputable def partiallyCenteredOverlapMoment
    {k : ℕ} {τ : Fin k → BipartiteShape} (d : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (p : TraceOverlapPattern τ) : ℝ :=
  ∑ W : OverlapWickWitness p,if Disjoint marked (wickIsolatedCopies copy W) then
    (d : ℝ)⁻¹^(Fintype.card (FourierSlotOccurrence τ)/2) else 0

noncomputable def partiallyCenteredOverlapWeight
    {k : ℕ} {τ : Fin k → BipartiteShape} (d m : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (p : TraceOverlapPattern τ) : ℝ :=
  (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
      partiallyCenteredOverlapMoment d copy marked p

theorem integral_partiallyCenteredCopyProduct_ofClassLabels {k : ℕ}
    {τ : Fin k → BipartiteShape} {d m : ℕ} (p : TraceOverlapPattern τ)
    (s : Quotient p.square ↪ Fin m) (c : Quotient p.circle ↪ Fin d)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C) :
    (∫ v : Fin m → Fin d → ℝ,
      (p.ofClassLabels s c).partiallyCenteredCopyProduct copy marked v
      ∂gaussianSample d m) = partiallyCenteredOverlapMoment d copy marked p :=
  integral_partially_centered_overlapCopyLabelingWeight_eq_surviving p s c copy marked

theorem integral_traceOccurrenceLabeling_partiallyCenteredCopyProduct {k : ℕ}
    {τ : Fin k → BipartiteShape} {d m : ℕ} (l : TraceOccurrenceLabeling τ d m)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C) :
    (∫ v : Fin m → Fin d → ℝ,l.partiallyCenteredCopyProduct copy marked v
      ∂gaussianSample d m) = partiallyCenteredOverlapMoment d copy marked l.pattern := by
  have h := integral_partiallyCenteredCopyProduct_ofClassLabels l.pattern
    (Function.Embedding.mk (Setoid.kerLift l.square) (Setoid.kerLift_injective _))
    (Function.Embedding.mk (Setoid.kerLift l.circle) (Setoid.kerLift_injective _)) copy marked
  exact h

theorem sum_integral_traceOccurrenceLabeling_partiallyCenteredCopyProduct {k : ℕ}
    (τ : Fin k → BipartiteShape) (d m : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C) :
    (∑ l : TraceOccurrenceLabeling τ d m,
      ∫ v : Fin m → Fin d → ℝ,l.partiallyCenteredCopyProduct copy marked v
        ∂gaussianSample d m) =
      ∑ p : TraceOverlapPattern τ,partiallyCenteredOverlapWeight d m copy marked p := by
  simp_rw [integral_traceOccurrenceLabeling_partiallyCenteredCopyProduct]
  rw [sum_traceOccurrenceLabelings]
  apply Finset.sum_congr rfl
  intro p _
  rfl

theorem TraceOccurrenceLabeling.partiallyCenteredCopyProduct_isPolyFn
    {k : ℕ} {τ : Fin k → BipartiteShape} {d m : ℕ}
    (l : TraceOccurrenceLabeling τ d m) {C : Type*} [Fintype C]
    (copy : Fin k → C) (marked : Finset C) :
    IsPolyFn (l.partiallyCenteredCopyProduct copy marked) := by
  unfold TraceOccurrenceLabeling.partiallyCenteredCopyProduct
  apply IsPolyFn.mul
  · apply IsPolyFn.prod
    intro r _
    simpa only [sub_eq_add_neg] using (l.copyWeight_isPolyFn copy r).add
      (IsPolyFn.const (-(∫ w : Fin m → Fin d → ℝ,l.copyWeight copy r w
        ∂gaussianSample d m)))
  · exact IsPolyFn.prod _ fun r _ => l.copyWeight_isPolyFn copy r

/-- Exact sector-restricted trace-label regrouping for compensated marked
factors and their original uncentered tails. -/
theorem integral_sum_traceOccurrenceLabeling_partiallyCenteredCopyProduct_filter
    {k : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (sector : TraceOverlapPattern τ → Prop) :
    (∫ v : Fin m → Fin d → ℝ,
      ∑ l ∈ (Finset.univ : Finset (TraceOccurrenceLabeling τ d m)).filter
        (fun l => sector l.pattern),l.partiallyCenteredCopyProduct copy marked v
      ∂gaussianSample d m) =
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern τ)).filter sector,
        partiallyCenteredOverlapWeight d m copy marked p := by
  classical
  rw [integral_finsetSum]
  · calc
      _ = ∑ l : TraceOccurrenceLabeling τ d m,
          if sector l.pattern then partiallyCenteredOverlapMoment d copy marked l.pattern else 0 := by
        simp_rw [integral_traceOccurrenceLabeling_partiallyCenteredCopyProduct]
        rw [Finset.sum_filter]
      _ = ∑ p : TraceOverlapPattern τ,
          (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
            (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
              (if sector p then partiallyCenteredOverlapMoment d copy marked p else 0) :=
        sum_traceOccurrenceLabelings τ d m (fun p =>
          if sector p then partiallyCenteredOverlapMoment d copy marked p else 0)
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> simp only [partiallyCenteredOverlapWeight,mul_zero]
  · intro l _
    exact (l.partiallyCenteredCopyProduct_isPolyFn copy marked).integrable

theorem integral_sum_traceOccurrenceLabeling_partiallyCenteredCopyProduct {k : ℕ}
    (τ : Fin k → BipartiteShape) (d m : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C) :
    (∫ v : Fin m → Fin d → ℝ,
      ∑ l : TraceOccurrenceLabeling τ d m,l.partiallyCenteredCopyProduct copy marked v
      ∂gaussianSample d m) =
      ∑ p : TraceOverlapPattern τ,partiallyCenteredOverlapWeight d m copy marked p := by
  rw [integral_finsetSum]
  · exact sum_integral_traceOccurrenceLabeling_partiallyCenteredCopyProduct τ d m copy marked
  · intro l _
    exact (l.partiallyCenteredCopyProduct_isPolyFn copy marked).integrable

/-- Each marked group of a surviving witness has an actual original slot
mated outside the group. No condition is imposed on an unmarked tail. -/
theorem crossing_slot_of_marked_disjoint_isolatedCopies
    {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (W : OverlapWickWitness p) (h : Disjoint marked (wickIsolatedCopies copy W))
    (r : C) (hr : r ∈ marked) :
    ∃ a : FourierSlotOccurrence τ,copy a.1.1 = r ∧ copy (W.mate a).1.1 ≠ r := by
  classical
  by_contra hn
  have hi : WickCopyIsolated copy W r := by
    intro a ha
    by_contra hneq
    exact hn ⟨a,ha,hneq⟩
  exact Finset.disjoint_left.mp h hr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

theorem exists_marked_survivor_of_partiallyCenteredOverlapMoment_ne_zero
    {k : ℕ} {τ : Fin k → BipartiteShape} (d : ℕ)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (p : TraceOverlapPattern τ) (h : partiallyCenteredOverlapMoment d copy marked p ≠ 0) :
    ∃ W : OverlapWickWitness p,Disjoint marked (wickIsolatedCopies copy W) := by
  classical
  by_contra hn
  apply h
  unfold partiallyCenteredOverlapMoment
  apply Finset.sum_eq_zero
  intro W _
  have hd : ¬Disjoint marked (wickIsolatedCopies copy W) := fun hW => hn ⟨W,hW⟩
  rw [ite_eq_right hd]

end EllipsoidFitting.Graph.OriginalEstimatesProof
