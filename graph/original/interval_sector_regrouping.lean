import graph.original.interval_kernel
import graph.core.physical_circle

/-!
# Interval sector regrouping

This module collects the following parts, each in its own section:

- `marked_pair_groups`: Canonical groups of literal compensated adjacent original pairs
- `interval_sector_regrouping`: Actual interval sectors and original-slot Wick regrouping
-/

/-! ## `marked_pair_groups` -/

section

/-!
# Canonical groups of literal compensated adjacent original pairs

The marked groups are constructed from a disjoint set of original adjacent
pairs.  The complete unmarked original product is retained.  This closes the
identification between actual matched-pair subtractions and the group-centering
operation in the original-slot Wick formula.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Sources of disjoint cyclic adjacent pairs. -/
def AdjacentPairSeparated {K : ℕ} (S : Finset (Fin K)) : Prop :=
  ∀ s ∈ S, nextIndex s ∉ S

noncomputable def adjacentPairGroup {K : ℕ} (S : Finset (Fin K)) (i : Fin K) : Fin K :=
  if i ∈ S then nextIndex i else i

def adjacentPairMarks {K : ℕ} (S : Finset (Fin K)) : Finset (Fin K) :=
  S.image nextIndex

theorem adjacentPairGroup_fiber {K : ℕ} (S : Finset (Fin K))
    (hS : AdjacentPairSeparated S) (s : Fin K) (hs : s ∈ S) (i : Fin K) :
    adjacentPairGroup S i=nextIndex s ↔ i=s ∨ i=nextIndex s := by
  by_cases hi : i ∈ S
  · simp only [adjacentPairGroup,hi,ite_true]
    constructor
    · intro h
      exact Or.inl (traceNextIndex_injective h)
    · rintro (rfl | rfl)
      · rfl
      · exact False.elim (hS s hs hi)
  · simp only [adjacentPairGroup,hi,ite_false]
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      · exact False.elim (hi hs)
      · exact h

theorem adjacentPairGroup_mem_marks {K : ℕ} (S : Finset (Fin K))
    (hS : AdjacentPairSeparated S) (i : Fin K) :
    adjacentPairGroup S i ∈ adjacentPairMarks S ↔ i ∈ S ∪ adjacentPairMarks S := by
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp h
    rcases (adjacentPairGroup_fiber S hS s hs i).mp he.symm with rfl | rfl
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
  · intro h
    rcases Finset.mem_union.mp h with hi | hi
    · exact Finset.mem_image.mpr ⟨i,hi,by simp only [adjacentPairGroup,hi,ite_true]⟩
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨s,hs,
        (adjacentPairGroup_fiber S hS s hs _).mpr (Or.inr rfl) |>.symm⟩

noncomputable def TraceOccurrenceLabeling.adjacentPairCenteredProduct
    {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (l : TraceOccurrenceLabeling τ d m) (S : Finset (Fin K))
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏ s ∈ S,(l.factorWeight s v*l.factorWeight (nextIndex s) v-
    ∫ w : Fin m → Fin d → ℝ,l.factorWeight s w*l.factorWeight (nextIndex s) w
      ∂gaussianSample d m)) *
    (∏ i ∈ (Finset.univ : Finset (Fin K)) \ (S ∪ adjacentPairMarks S),l.factorWeight i v)

/-- A canonical marked group contains the two literal original factors,
and their Gaussian mean is exactly the mean subtracted by partial centering. -/
theorem TraceOccurrenceLabeling.adjacentPair_copyWeight
    {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (l : TraceOccurrenceLabeling τ d m) (S : Finset (Fin K))
    (hS : AdjacentPairSeparated S) (s : Fin K) (hs : s ∈ S)
    (v : Fin m → Fin d → ℝ) :
    l.copyWeight (adjacentPairGroup S) (nextIndex s) v=
      l.factorWeight s v*l.factorWeight (nextIndex s) v := by
  apply l.copyWeight_eq_pair
  · intro he
    exact hS s hs (he ▸ hs)
  · exact adjacentPairGroup_fiber S hS s hs

/-- Exact whole-word identification; unmarked original tail factors are
kept pointwise, without any Gaussian averaging. -/
theorem TraceOccurrenceLabeling.partiallyCentered_eq_adjacentPairProduct
    {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (l : TraceOccurrenceLabeling τ d m) (S : Finset (Fin K))
    (hS : AdjacentPairSeparated S) (v : Fin m → Fin d → ℝ) :
    l.partiallyCenteredCopyProduct (adjacentPairGroup S) (adjacentPairMarks S) v=
      l.adjacentPairCenteredProduct S v := by
  unfold TraceOccurrenceLabeling.partiallyCenteredCopyProduct
    TraceOccurrenceLabeling.adjacentPairCenteredProduct
  congr 1
  · rw [adjacentPairMarks,Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro s hs
      simp_rw [l.adjacentPair_copyWeight S hS s hs]
    · exact fun _ _ _ _ h => traceNextIndex_injective h
  · have hc (r : Fin K) : l.copyWeight (adjacentPairGroup S) r v=
        ∏ i ∈ (Finset.univ : Finset (Fin K)).filter (fun i => adjacentPairGroup S i=r),
          l.factorWeight i v := by
      rw [l.copyWeight_eq_factorProduct,Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> rfl
    simp_rw [hc]
    rw [Finset.prod_fiberwise_eq_prod_filter]
    apply Finset.prod_congr
    · ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
        adjacentPairGroup_mem_marks S hS]
    · intro i _
      rfl

/-- Reversed original quotient labels identify the literal two factor
monomials. This does not assume a chain-labeling witness. -/
theorem TraceOccurrenceLabeling.factorWeight_eq_of_quotientReversedIso
    {K d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m)
    (i j : Fin K) (h : QuotientReversedIso ts l.pattern i j)
    (v : Fin m → Fin d → ℝ) : l.factorWeight i v=l.factorWeight j v := by
  obtain ⟨e,hs,hc⟩ := h
  unfold TraceOccurrenceLabeling.factorWeight
  apply HorizontalJoin.labelingWeight_eq_of_labels e
  · intro a
    exact (Quotient.exact (hs a)).symm
  · intro b
    exact (Quotient.exact (hc b)).symm

/-- On the actual full-backtrack sector, every marked subtraction is the
centered Hermite square of its original first-tail factor. -/
theorem TraceOccurrenceLabeling.adjacentPairCenteredProduct_eq_matchedSquares
    {K d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m)
    (S : Finset (Fin K))
    (hB : ∀ s ∈ S,QuotientReversedIso ts l.pattern s (nextIndex s))
    (v : Fin m → Fin d → ℝ) :
    l.adjacentPairCenteredProduct S v=
      (∏ s ∈ S,((l.factorWeight (nextIndex s) v)^2-
        (Cactus.encode (ts (nextIndex s))).toShape.hermiteNorm d)) *
      (∏ i ∈ (Finset.univ : Finset (Fin K)) \ (S ∪ adjacentPairMarks S),l.factorWeight i v) := by
  unfold TraceOccurrenceLabeling.adjacentPairCenteredProduct
  congr 1
  apply Finset.prod_congr rfl
  intro s hs
  have he (w : Fin m → Fin d → ℝ) :=
    l.factorWeight_eq_of_quotientReversedIso ts s (nextIndex s) (hB s hs) w
  simp_rw [he,← pow_two]
  congr 1
  unfold TraceOccurrenceLabeling.factorWeight
  exact BipartiteShape.integral_labelingWeight_sq _
    (Cactus.encode_index_le_two (ts (nextIndex s))) _ _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `interval_sector_regrouping` -/

section

/-!
# Actual interval sectors and original-slot Wick regrouping

A literal interval specification chooses the actual nonbacktracking or matched
sector.  Its original-pattern filter constructs the unique injective chain
labeling; no interval-labeling witness is an extra assumption.  Canonical
adjacent marked groups then identify the compensated squares, with all other
original factors retained pointwise, and give the exact surviving Wick sum.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open HorizontalInterval HorizontalJoin

/-- A positive tail and its preceding source in the original, unwrapped word. -/
structure OriginalCollisionInterval (K : ℕ) where
  start : ℕ
  tailPred : ℕ
  end_lt : start+tailPred+1 < K
  centered : Bool

namespace OriginalCollisionInterval

variable {K : ℕ}

abbrev source (I : OriginalCollisionInterval K) : Fin K :=
  sourceBlock I.start I.tailPred I.end_lt

abbrev first (I : OriginalCollisionInterval K) : Fin K :=
  firstBlock I.start I.tailPred I.end_lt

abbrev last (I : OriginalCollisionInterval K) : Fin K :=
  lastBlock I.start I.tailPred I.end_lt

theorem next_source (I : OriginalCollisionInterval K) : nextIndex I.source=I.first := by
  apply Fin.ext
  change (I.start+1)%K=I.start+1
  exact Nat.mod_eq_of_lt (by have := I.end_lt; omega)

/-- Literal original-pattern support of one of the two random collision
sectors.  The norm correction is treated separately. -/
def Sector (ts : Fin K → Quantitative.DerivationTree) (I : OriginalCollisionInterval K)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : Prop :=
  OriginalTailKernel ts I.start I.tailPred I.end_lt p ∧
    if I.centered then QuotientReversedIso ts p I.source I.first else
      IntervalNonfresh p I.source I.first I.last ∧
        ¬QuotientReversedIso ts p I.source I.first

/-- This uses the actual finite PairLabeling sector, including its actual
injective tail, rather than a supplied compatibility witness. -/
def ActualSector {d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (I : OriginalCollisionInterval K)
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m) : Prop :=
  ∃ L : IntervalLabeling ts l I.start I.tailPred I.end_lt,
    if I.centered then L.labels.BacktracksHead else ¬L.labels.Fresh ∧ ¬L.labels.BacktracksHead

/-- The original filter is exactly the actual product-label sector. -/
theorem actualSector_iff {d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
    (I : OriginalCollisionInterval K)
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m) :
    I.ActualSector ts l ↔ I.Sector ts l.pattern := by
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L.originalTailKernel ts l I.start I.tailPred I.end_lt,?_⟩
    cases hc : I.centered
    · simp only [hc,Bool.false_eq_true,ite_false] at hL ⊢
      exact ⟨L.nonfresh_iff.mp hL.1,fun h => hL.2 (L.backtracksHead_iff.mpr h)⟩
    · simp only [hc,ite_true] at hL ⊢
      exact L.backtracksHead_iff.mp hL
  · rintro ⟨hK,h⟩
    let L := IntervalLabeling.of_originalTailKernel ts l I.start I.tailPred I.end_lt hK
    refine ⟨L,?_⟩
    cases hc : I.centered
    · simp only [hc,Bool.false_eq_true,ite_false] at h ⊢
      exact ⟨L.nonfresh_iff.mpr h.1,fun hB => h.2 (L.backtracksHead_iff.mp hB)⟩
    · simp only [hc,ite_true] at h ⊢
      exact L.backtracksHead_iff.mpr h

end OriginalCollisionInterval

/-- All random sectors of a fixed original word. -/
def originalCollisionSectors {K : ℕ} {R : Type*} [Fintype R]
    (ts : Fin K → Quantitative.DerivationTree) (I : R → OriginalCollisionInterval K)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : Prop :=
  ∀ r,(I r).Sector ts p

noncomputable def originalCenteredSources {K : ℕ} {R : Type*} [Fintype R]
    (I : R → OriginalCollisionInterval K) : Finset (Fin K) :=
  (Finset.univ.filter fun r => (I r).centered=true).image fun r => (I r).source

theorem originalCenteredSources_backtracks {K d m : ℕ} {R : Type*} [Fintype R]
    (ts : Fin K → Quantitative.DerivationTree) (I : R → OriginalCollisionInterval K)
    (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m)
    (h : originalCollisionSectors ts I l.pattern)
    (s : Fin K) (hs : s ∈ originalCenteredSources I) :
    QuotientReversedIso ts l.pattern s (nextIndex s) := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
  have hc := (Finset.mem_filter.mp hr).2
  have hb := (h r).2
  simp only [hc,ite_true] at hb
  rw [(I r).next_source]
  exact hb

/-- On trace-compatible original labels this is exactly the original-pattern
sector.  Off the trace support the matrix-unit product has zero trace. -/
def originalLabelSector {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (sector : TraceOverlapPattern τ → Prop) (L : OriginalFactorLabels τ d m) : Prop :=
  ∃ h : traceFactorCondition τ L,
    sector ((traceFactorOccurrenceEquiv τ d m) ⟨L,h⟩).pattern

theorem originalLabelSector_of_trace {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (sector : TraceOverlapPattern τ → Prop) (l : TraceOccurrenceLabeling τ d m) :
    originalLabelSector τ sector l.originalFactorLabels ↔ sector l.pattern := by
  have he (h : traceFactorCondition τ l.originalFactorLabels) :
      (traceFactorOccurrenceEquiv τ d m) ⟨l.originalFactorLabels,h⟩=l :=
    TraceOccurrenceLabeling.ext rfl rfl
  constructor
  · rintro ⟨h,hp⟩
    rwa [he h] at hp
  · intro hp
    exact ⟨l.trace_boundary,by rwa [he l.trace_boundary]⟩

/-- Exact filtered trace regrouping with the actual canonical pair groups. -/
theorem trace_sum_original_pair_sector_units {K d m : ℕ}
    (τ : Fin K → BipartiteShape) (S : Finset (Fin K)) (hS : AdjacentPairSeparated S)
    (sector : TraceOverlapPattern τ → Prop) (hK : 0 < K)
    (v : Fin m → Fin d → ℝ) :
    (∑ L : OriginalFactorLabels τ d m,
      (if originalLabelSector τ sector L then
        originalPartiallyCenteredProduct L (adjacentPairGroup S) (adjacentPairMarks S) v
        else 0) •
          (List.ofFn (fun i => Matrix.single ((L i).2 (τ i).left)
            ((L i).2 (τ i).right) (1 : ℝ))).prod).trace=
    ∑ l ∈ (Finset.univ : Finset (TraceOccurrenceLabeling τ d m)).filter
      (fun l => sector l.pattern),l.adjacentPairCenteredProduct S v := by
  rw [trace_sum_original_units τ _ hK,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  simp only [originalLabelSector_of_trace,
    TraceOccurrenceLabeling.originalPartiallyCenteredProduct_eq,
    l.partiallyCentered_eq_adjacentPairProduct S hS]

/-- The integral has precisely the actual marked-surviving Wick witnesses,
with no assumed sector expansion or probabilistic estimate. -/
theorem integral_trace_sum_original_pair_sector_units {K d m : ℕ}
    (τ : Fin K → BipartiteShape) (S : Finset (Fin K)) (hS : AdjacentPairSeparated S)
    (sector : TraceOverlapPattern τ → Prop) (hK : 0 < K) :
    (∫ v : Fin m → Fin d → ℝ,
      (∑ L : OriginalFactorLabels τ d m,
        (if originalLabelSector τ sector L then
          originalPartiallyCenteredProduct L (adjacentPairGroup S) (adjacentPairMarks S) v
          else 0) •
            (List.ofFn (fun i => Matrix.single ((L i).2 (τ i).left)
              ((L i).2 (τ i).right) (1 : ℝ))).prod).trace ∂gaussianSample d m)=
    ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern τ)).filter sector,
      partiallyCenteredOverlapWeight d m (adjacentPairGroup S) (adjacentPairMarks S) p := by
  simp_rw [trace_sum_original_pair_sector_units τ S hS sector hK,
    ← TraceOccurrenceLabeling.partiallyCentered_eq_adjacentPairProduct _ S hS]
  exact integral_sum_traceOccurrenceLabeling_partiallyCenteredCopyProduct_filter
    τ d m (adjacentPairGroup S) (adjacentPairMarks S) sector

/-- For the actual collision filters the deterministic scalar consists
literally of centered matched squares and every other original factor. -/
theorem trace_sum_original_collision_sector_units {K d m : ℕ}
    {R : Type*} [Fintype R] (ts : Fin K → Quantitative.DerivationTree)
    (I : R → OriginalCollisionInterval K)
    (hI : AdjacentPairSeparated (originalCenteredSources I)) (hK : 0 < K)
    (v : Fin m → Fin d → ℝ) :
    (∑ L : OriginalFactorLabels (fun i => (Cactus.encode (ts i)).toShape) d m,
      (if originalLabelSector _ (originalCollisionSectors ts I) L then
        originalPartiallyCenteredProduct L (adjacentPairGroup (originalCenteredSources I))
          (adjacentPairMarks (originalCenteredSources I)) v else 0) •
          (List.ofFn (fun i => Matrix.single
            ((L i).2 (Cactus.encode (ts i)).toShape.left)
            ((L i).2 (Cactus.encode (ts i)).toShape.right) (1 : ℝ))).prod).trace=
    ∑ l ∈ (Finset.univ : Finset (TraceOccurrenceLabeling
        (fun i => (Cactus.encode (ts i)).toShape) d m)).filter
      (fun l => originalCollisionSectors ts I l.pattern),
      (∏ s ∈ originalCenteredSources I,((l.factorWeight (nextIndex s) v)^2-
        (Cactus.encode (ts (nextIndex s))).toShape.hermiteNorm d)) *
      (∏ i ∈ (Finset.univ : Finset (Fin K)) \
        (originalCenteredSources I ∪ adjacentPairMarks (originalCenteredSources I)),
          l.factorWeight i v) := by
  rw [trace_sum_original_pair_sector_units _ _ hI _ hK]
  apply Finset.sum_congr rfl
  intro l hl
  exact l.adjacentPairCenteredProduct_eq_matchedSquares ts _
    (originalCenteredSources_backtracks ts I l (Finset.mem_filter.mp hl).2) v

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
