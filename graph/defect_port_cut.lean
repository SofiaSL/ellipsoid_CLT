import graph.exceptional.zero
import graph.square.endpoint_balance
import graph.scalar.count_budget
import graph.overlap.wick_witness

/-!
# Defect port cut

This module collects the following parts, each in its own section:

- `occurrence_defect_budget`: Exceptional occurrences are paid by actual middle occurrences
- `defect_port_cut`: Actual Fourier cuts with a deficit-only port budget
-/

/-! ## `occurrence_defect_budget` -/

section

/-!
# Exceptional occurrences are paid by actual middle occurrences

Within-block injectivity allows at most one first and one last occurrence
per class. Every other occurrence is middle. Thus all occurrences of classes
appearing at least three times number at most three times the middle count.
For squares, the actual S-step deficit budget removes the arity baseline.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem occurrenceDefect_endpoint_card_le {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k)
    (hinj : ∀ a b, block a = block b → r.r a b → a = b)
    (endpoint : Quotient r → Fin k) :
    ((exceptionalOccurrences r block).filter
      (fun a => block a = endpoint (Quotient.mk r a))).card ≤
      (exceptionalClasses r block).card := by
  classical
  let E := (exceptionalOccurrences r block).filter
    (fun a => block a = endpoint (Quotient.mk r a))
  let f : E → exceptionalClasses r block := fun a =>
    ⟨Quotient.mk r (a : ι), (Finset.mem_filter.mp (Finset.mem_filter.mp a.property).1).2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hclass : Quotient.mk r (a : ι) = Quotient.mk r (b : ι) :=
      congrArg Subtype.val hab
    apply Subtype.ext
    apply hinj a b
    · exact (Finset.mem_filter.mp a.property).2.trans
        ((congrArg endpoint hclass).trans (Finset.mem_filter.mp b.property).2.symm)
    · exact Quotient.exact hclass
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe] using hcard

/-- No factor of the arity is needed to count exceptional square
occurrences from square middles. -/
theorem exceptionalSquareOccurrences_card_le_three_middle {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (exceptionalSquareOccurrences p).card ≤ 3 * ∑ i, (middleSquares p i).card := by
  classical
  have h := exceptionalOccurrences_card_le_three_middle p.square Sigma.fst
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ hij hab
      change i = j at hij
      subst j
      have heq := p.square_injective i a b hab
      subst b
      rfl)
  rw [middleOccurrences_sigma_card] at h
  have hfilter (i : Fin k) :
      Finset.univ.filter (fun b : Fin (τ i).squares =>
        MiddleAppearance p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) i) =
      middleSquares p i := by
    ext b
    constructor
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  simp_rw [hfilter] at h
  exact h

theorem exceptionalCircleOccurrences_card_le_three_middle {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (exceptionalCircleOccurrences p).card ≤ 3 * ∑ i, (middleCircles p i).card := by
  classical
  have h := exceptionalOccurrences_card_le_three_middle p.circle Sigma.fst
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ hij hab
      change i = j at hij
      subst j
      have heq := p.circle_injective i a b hab
      subst b
      rfl)
  rw [middleOccurrences_sigma_card] at h
  have hfilter (i : Fin k) :
      Finset.univ.filter (fun b : Fin (τ i).circles =>
        MiddleAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨i, b⟩) i) =
      middleCircles p i := by
    ext b
    constructor
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  simp_rw [hfilter] at h
  exact h

/-- The full exceptional-square cut set has at most six occurrences per
integer deficit, independently of the trace arity and graph budget. -/
theorem exceptionalSquareOccurrences_card_le_six_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((exceptionalSquareOccurrences p).card : ℤ) ≤ 6 * dimensionDeficit ts p := by
  have hs : ((exceptionalSquareOccurrences p).card : ℤ) ≤
      3 * ((∑ i, (middleSquares p i).card : ℕ) : ℤ) := by
    exact_mod_cast exceptionalSquareOccurrences_card_le_three_middle p
  have hm := middleSquares_total_le_twice_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `defect_port_cut` -/

section

/-!
# Actual Fourier cuts with a deficit-only port budget

Cut all exceptional square occurrences and only middle circle occurrences
at S blocks. The repeated F-left/R-right backbone circles remain. Encoded
degrees four and at most two give at most 32 Fourier ports per integer
deficit. This is a concrete cut-set bound, not an injective decoder claim.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Middle circle occurrences at actual S steps; F/R backbone middles are
excluded from this cut. -/
noncomputable def middleStepCircleOccurrences {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (CircleOccurrence τ) :=
  Finset.univ.filter (fun a => MiddleBlockStep p a.1 ∧ BlockMiddleCircle p a.1 a.2)

/-- Among actual middle circles, the ones left outside this cut are exactly
the F-incoming and R-outgoing trace boundaries. -/
theorem middleCircle_not_middleStep_iff_backbone {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (c : Fin (τ i).circles)
    (hm : BlockMiddleCircle p i c) :
    (⟨i, c⟩ : CircleOccurrence τ) ∉ middleStepCircleOccurrences p ↔
      (FirstBlockStep p i ∧ c = (τ i).left) ∨
      (LastBlockStep p i ∧ c = (τ i).right) := by
  classical
  constructor
  · intro hn
    have hnotS : ¬MiddleBlockStep p i := by
      intro hS
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hm⟩)
    rcases blockStep_trichotomy p i with hF | hR | hS
    · refine Or.inl ⟨hF, ?_⟩
      by_contra hne
      exact (ne_of_lt hm.1) (hF.2 c hne)
    · refine Or.inr ⟨hR, ?_⟩
      by_contra hne
      exact (ne_of_lt hm.2) (hR.2 c hne).symm
    · exact False.elim (hnotS hS)
  · intro hback hmem
    have hS := (Finset.mem_filter.mp hmem).2.1
    rcases hback with ⟨hF, _⟩ | ⟨hR, _⟩
    · exact hS.1 hF
    · exact hS.2 hR

/-- The actual vertex cut within one factor. -/
noncomputable def defectVertices {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (τ i).Vertex :=
  Finset.univ.filter (fun v => match v with
    | .inl b => (⟨i, b⟩ : SquareOccurrence τ) ∈ exceptionalSquareOccurrences p
    | .inr c => (⟨i, c⟩ : CircleOccurrence τ) ∈ middleStepCircleOccurrences p)

noncomputable def defectSquareSlots {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (FourierSlotOccurrence τ) :=
  Finset.univ.filter (fun s =>
    (⟨s.1.1, s.1.2.1⟩ : SquareOccurrence τ) ∈ exceptionalSquareOccurrences p)

noncomputable def defectCircleSlots {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (FourierSlotOccurrence τ) :=
  Finset.univ.filter (fun s =>
    (⟨s.1.1, s.1.2.2⟩ : CircleOccurrence τ) ∈ middleStepCircleOccurrences p)

/-- A slot with either endpoint deleted is recorded once, including when
both endpoints belong to the cut. -/
noncomputable def defectPortCut {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (FourierSlotOccurrence τ) :=
  defectSquareSlots p ∪ defectCircleSlots p

theorem mem_defectPortCut_iff {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : FourierSlotOccurrence τ) :
    s ∈ defectPortCut p ↔
      (.inl s.1.2.1 : (τ s.1.1).Vertex) ∈ defectVertices p s.1.1 ∨
      (.inr s.1.2.2 : (τ s.1.1).Vertex) ∈ defectVertices p s.1.1 := by
  classical
  simp only [defectPortCut, Finset.mem_union, defectSquareSlots, defectCircleSlots,
    defectVertices, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem defectPort_sigma_filter_card {k : ℕ} {ν : Fin k → ℕ}
    (P : (i : Fin k) → Fin (ν i) → Prop) :
    (Finset.univ.filter (fun a : Σ i, Fin (ν i) => P a.1 a.2)).card =
      ∑ i, (Finset.univ.filter (P i)).card := by
  classical
  rw [show (Finset.univ.filter (fun a : Σ i, Fin (ν i) => P a.1 a.2)).card =
      ∑ a : Σ i, Fin (ν i), if P a.1 a.2 then 1 else 0 by
    simpa only [Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun a : Σ i, Fin (ν i) => P a.1 a.2)
        Finset.univ).symm]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ) (P i) Finset.univ

theorem middleStepCircleOccurrences_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (middleStepCircleOccurrences p).card =
      ∑ i, if MiddleBlockStep p i then (middleCircles p i).card else 0 := by
  classical
  unfold middleStepCircleOccurrences
  calc
    _ = ∑ i, (Finset.univ.filter (fun c : Fin (τ i).circles =>
        MiddleBlockStep p i ∧ BlockMiddleCircle p i c)).card := by
      have hh := defectPort_sigma_filter_card (ν := fun i => (τ i).circles)
        (fun i c => MiddleBlockStep p i ∧ BlockMiddleCircle p i c)
      convert hh using 1 <;> congr!
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hS : MiddleBlockStep p i <;> simp [hS, middleCircles]

theorem middleStepCircleOccurrences_card_le_middleStepWeight {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (middleStepCircleOccurrences p).card ≤ middleStepWeight p := by
  classical
  rw [middleStepCircleOccurrences_card, middleStepWeight]
  apply Finset.sum_le_sum
  intro i _
  by_cases hS : MiddleBlockStep p i <;> simp only [hS, ite_true, ite_false] <;> omega

theorem middleStepCircleOccurrences_card_le_four_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((middleStepCircleOccurrences p).card : ℤ) ≤ 4 * dimensionDeficit ts p := by
  have hc : ((middleStepCircleOccurrences p).card : ℤ) ≤ (middleStepWeight p : ℤ) := by
    exact_mod_cast middleStepCircleOccurrences_card_le_middleStepWeight p
  exact hc.trans (middleStepWeight_le_four_deficit ts d p h)

private noncomputable def defectSquareSlotEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : defectSquareSlots p ≃ ExceptionalSquarePort p where
  toFun s := by
    rcases s with ⟨⟨⟨i, b, c⟩, r⟩, hs⟩
    exact ⟨⟨⟨i, b⟩, (Finset.mem_filter.mp hs).2⟩, c, r⟩
  invFun x := by
    rcases x with ⟨⟨⟨i, b⟩, hb⟩, c, r⟩
    exact ⟨⟨⟨i, b, c⟩, r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  left_inv s := by rcases s with ⟨⟨⟨i, b, c⟩, r⟩, hs⟩; rfl
  right_inv x := by rcases x with ⟨⟨⟨i, b⟩, hb⟩, c, r⟩; rfl

private abbrev MiddleStepCirclePort {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :=
  Σ a : middleStepCircleOccurrences p,
    Σ b : Fin (τ a.val.1).squares, Fin ((τ a.val.1).index b a.val.2)

private noncomputable def defectCircleSlotEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : defectCircleSlots p ≃ MiddleStepCirclePort p where
  toFun s := by
    rcases s with ⟨⟨⟨i, b, c⟩, r⟩, hs⟩
    exact ⟨⟨⟨i, c⟩, (Finset.mem_filter.mp hs).2⟩, b, r⟩
  invFun x := by
    rcases x with ⟨⟨⟨i, c⟩, hc⟩, b, r⟩
    exact ⟨⟨⟨i, b, c⟩, r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  left_inv s := by rcases s with ⟨⟨⟨i, b, c⟩, r⟩, hs⟩; rfl
  right_inv x := by rcases x with ⟨⟨⟨i, c⟩, hc⟩, b, r⟩; rfl

theorem defectSquareSlots_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    (defectSquareSlots p).card = 4 * (exceptionalSquareOccurrences p).card := by
  calc
    _ = Nat.card (ExceptionalSquarePort p) := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
        Fintype.card_congr (defectSquareSlotEquiv p)
    _ = _ := exceptionalSquarePort_card ts p

theorem defectCircleSlots_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    (defectCircleSlots p).card ≤ 2 * (middleStepCircleOccurrences p).card := by
  classical
  calc
    _ = Nat.card (MiddleStepCirclePort p) := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
        Fintype.card_congr (defectCircleSlotEquiv p)
    _ = ∑ a : middleStepCircleOccurrences p,
        ∑ b : Fin (Cactus.encode (ts a.val.1)).toShape.squares,
          (Cactus.encode (ts a.val.1)).toShape.index b a.val.2 := by
      simp only [MiddleStepCirclePort, Nat.card_eq_fintype_card,
        Fintype.card_sigma, Fintype.card_fin]
    _ ≤ ∑ _a : middleStepCircleOccurrences p, 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact encoded_column_sum_le_two (ts a.val.1) a.val.2
    _ = _ := by simp [Nat.mul_comm]

/-- This cut excludes the ordinary repeated backbone circles. Its full
positive Fourier-slot union has a deficit-only bound. -/
theorem defectPortCut_card_le_thirtyTwo_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((defectPortCut p).card : ℤ) ≤ 32 * dimensionDeficit ts p := by
  have hu : ((defectPortCut p).card : ℤ) ≤
      ((defectSquareSlots p).card : ℤ) + ((defectCircleSlots p).card : ℤ) := by
    exact_mod_cast (Finset.card_union_le (s := defectSquareSlots p) (t := defectCircleSlots p))
  have hs : ((defectSquareSlots p).card : ℤ) =
      4 * ((exceptionalSquareOccurrences p).card : ℤ) := by
    exact_mod_cast defectSquareSlots_card ts p
  have hc : ((defectCircleSlots p).card : ℤ) ≤
      2 * ((middleStepCircleOccurrences p).card : ℤ) := by
    exact_mod_cast defectCircleSlots_card_le ts p
  have hsq := exceptionalSquareOccurrences_card_le_six_deficit ts d p h
  have hci := middleStepCircleOccurrences_card_le_four_deficit ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
