import graph.cut.slot_budget
import graph.exceptional.zero
import graph.finite.exceptional_count
import graph.budgeted_wick_compression
import graph.compressed.wick
import graph.physical.component_card

/-!
# Physical budget

This module collects the following parts, each in its own section:

- `components`: The actual number of regular components in an overlap word
- `fiber_count`: Counting payloads over bounded physical exceptional partitions
- `fiber_budget`: The earlier-row budget is fixed by the exceptional tag
- `physical_budget`: Physical budgets determined by the stored exceptional partitions
-/

/-! ## `components` -/

section

/-!
# The actual number of regular components in an overlap word

Delete each block's exceptional vertex occurrences. Its remaining components
need at most one starting point plus four per removed vertex. The existing
occurrence bound then controls the total number of starting points by the
trace length and actual integer dimension deficit.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance exceptional_componentsFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

/-- Exactly those vertices of a block whose overlap class appears in at least
three blocks. -/
noncomputable def exceptionalBlockVertices {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (τ i).Vertex :=
  Finset.univ.filter (fun v => match v with
    | .inl b => Quotient.mk p.square ⟨i, b⟩ ∈ exceptionalSquares p
    | .inr c => Quotient.mk p.circle ⟨i, c⟩ ∈ exceptionalCircles p)

private noncomputable def exceptionalBlockOccurrenceEquiv
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (Σ i, exceptionalBlockVertices p i) ≃
      exceptionalSquareOccurrences p ⊕ exceptionalCircleOccurrences p where
  toFun x := by
    rcases x with ⟨i, v, hv⟩
    cases v with
    | inl b =>
      left
      refine ⟨⟨i, b⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    | inr c =>
      right
      refine ⟨⟨i, c⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  invFun x := by
    cases x with
    | inl a =>
      exact ⟨a.val.1, ⟨.inl a.val.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp a.property).2⟩⟩⟩
    | inr a =>
      exact ⟨a.val.1, ⟨.inr a.val.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp a.property).2⟩⟩⟩
  left_inv x := by
    rcases x with ⟨i, v, hv⟩
    cases v <;> rfl
  right_inv x := by
    cases x with
    | inl a => cases a with | mk a ha => cases a; rfl
    | inr a => cases a with | mk a ha => cases a; rfl

/-- Removing exceptional vertices counts each actual exceptional occurrence
once, across all blocks and both vertex sorts. -/
theorem sum_exceptionalBlockVertices_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) :
    (∑ i, (exceptionalBlockVertices p i).card) =
      (exceptionalSquareOccurrences p).card + (exceptionalCircleOccurrences p).card := by
  classical
  simpa only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_coe] using
    Fintype.card_congr (exceptionalBlockOccurrenceEquiv p)

noncomputable def exceptionalComponentCount {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : ℕ :=
  ∑ i, Nat.card (TraceCut.Component (Cactus.encode (ts i)).toShape.Adjacent
    (fun _ _ h => h.symm) (exceptionalBlockVertices p i))

/-- The number of actual connected regular pieces has only a linear cost in
the number of actual exceptional occurrences. -/
theorem exceptionalComponentCount_le_occurrences {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    exceptionalComponentCount ts p ≤ k +
      4 * ((exceptionalSquareOccurrences p).card + (exceptionalCircleOccurrences p).card) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    encoded_cut_component_card_le_removed (ts i) (exceptionalBlockVertices p i))
  simpa only [exceptionalComponentCount, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum,
    sum_exceptionalBlockVertices_card] using h

/-- The component-start entropy is controlled by the actual deficit, with the
trace-boundary baseline explicitly retained. -/
theorem exceptionalComponentCount_le_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (exceptionalComponentCount ts p : ℤ) ≤
      (k : ℤ) + 4 * (k : ℤ) * ((k : ℤ) - 2 + 2 * dimensionDeficit ts p) := by
  have hc : (exceptionalComponentCount ts p : ℤ) ≤ (k : ℤ) +
      4 * ((exceptionalSquareOccurrences p).card + (exceptionalCircleOccurrences p).card : ℕ) := by
    exact_mod_cast exceptionalComponentCount_le_occurrences ts p
  have ho := exceptionalOccurrences_card_le_deficit ts d p h
  nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `fiber_count` -/

section

/-!
# Counting payloads over bounded physical exceptional partitions

Both vertex sorts retain their actual restricted partitions. An upper bound
on each payload fiber multiplies by the linear-exponent partition count;
there is no separate unconstrained choice of physical vertex cuts.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev BoundedExceptionalTags (α β : Type*) (E : ℕ) :=
  BoundedExceptionalPartition α E × BoundedExceptionalPartition β E

theorem card_boundedExceptionalTags_le {α β : Type*} [Fintype α] [Fintype β] (E : ℕ) :
    Nat.card (BoundedExceptionalTags α β E) ≤
      (Fintype.card α + 1) ^ (2 * E) * (Fintype.card β + 1) ^ (2 * E) := by
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (card_boundedExceptionalPartition_le E)
    (card_boundedExceptionalPartition_le E)

/-- Count complete physical encodings over their two bounded exceptional
partitions. The caller must provide the bound on its actual payload fibers. -/
theorem card_exceptionalPayload_le {α β : Type*} [Fintype α] [Fintype β]
    (E : ℕ) (Payload : BoundedExceptionalTags α β E → Type*)
    [∀ tag, Finite (Payload tag)] (M : ℕ)
    (hPayload : ∀ tag, Nat.card (Payload tag) ≤ M) :
    Nat.card (Σ tag, Payload tag) ≤
      (Fintype.card α + 1) ^ (2 * E) *
        (Fintype.card β + 1) ^ (2 * E) * M := by
  classical
  let : Fintype (BoundedExceptionalTags α β E) := Fintype.ofFinite _
  calc
    _ = ∑ tag, Nat.card (Payload tag) := Nat.card_sigma
    _ ≤ ∑ _tag : BoundedExceptionalTags α β E, M :=
      Finset.sum_le_sum (fun tag _ => hPayload tag)
    _ = Nat.card (BoundedExceptionalTags α β E) * M := by simp
    _ ≤ _ := Nat.mul_le_mul_right M (card_boundedExceptionalTags_le E)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `fiber_budget` -/

section

/-!
# The earlier-row budget is fixed by the exceptional tag

For every nonzero encoded overlap, the regular rows occur in pairs. Once the
physical exceptional square subset has been stored, its earlier-row budget
is therefore a deterministic integer depending only on that outer tag.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance exceptionalFiberBudgetQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

/-- Half the nonexceptional physical rows. This is an ambient integer,
containing no quotient pattern or pairing witness. -/
noncomputable def exceptionalTagEarlierBudget {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) : ℕ :=
  ((∑ i, (ts i).encode.toShape.squares) - E.1.1.card) / 2

private theorem encoded_twice_earlier_add_exceptional {k : ℕ}
    (ts : Fin k → SquareTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (h : overlapMoment d p ≠ 0) :
    2 * (earlierRegularSquareOccurrences p).card + (exceptionalSquareOccurrences p).card =
      ∑ i, (ts i).encode.toShape.squares := by
  have hbase : ∀ (q : TraceOverlapPattern (fun i => (Cactus.encode ((ts i).compress)).toShape)),
      overlapMoment d q ≠ 0 →
      2 * (earlierRegularSquareOccurrences q).card + (exceptionalSquareOccurrences q).card =
        ∑ i, (Cactus.encode ((ts i).compress)).toShape.squares :=
    fun q hq => twice_earlierRegularSquareOccurrences_add_exceptional
      (fun i => (ts i).compress) d q hq
  let F (τ : Fin k → BipartiteShape) : Prop :=
    ∀ (q : TraceOverlapPattern τ), overlapMoment d q ≠ 0 →
      2 * (earlierRegularSquareOccurrences q).card + (exceptionalSquareOccurrences q).card =
        ∑ i, (τ i).squares
  have hbaseF : F (fun i => (Cactus.encode ((ts i).compress)).toShape) := hbase
  have hshape : (fun i => (Cactus.encode ((ts i).compress)).toShape) =
      (fun i => (ts i).encode.toShape) := by
    funext i
    rw [SquareTree.encode_compress]
  have hbase' : F (fun i => (ts i).encode.toShape) := hshape ▸ hbaseF
  exact hbase' p h

/-- All nonzero witnesses in one exceptional-tag fiber have the same number
of earlier regular square rows. -/
theorem earlierRegularSquareOccurrences_card_eq_tagBudget {k : ℕ}
    (ts : Fin k → SquareTree) (d : ℕ) (E : ExceptionalVertexData ts)
    (P : ExceptionalDataFiber ts d E) :
    (earlierRegularSquareOccurrences P.val.val.1).card = exceptionalTagEarlierBudget ts E := by
  have htag : exceptionalSquareOccurrences P.val.val.1 = E.1.1 :=
    congrArg (fun A : ExceptionalVertexData ts => A.1.1) P.property
  have hsplit := encoded_twice_earlier_add_exceptional ts d P.val.val.1 P.val.property
  rw [htag] at hsplit
  unfold exceptionalTagEarlierBudget
  omega

noncomputable def budgetExceptionalDataFiber {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (E : ExceptionalVertexData ts) (P : ExceptionalDataFiber ts d E) :
    BudgetedExceptionalDataFiber ts d E (exceptionalTagEarlierBudget ts E) :=
  ⟨P, (earlierRegularSquareOccurrences_card_eq_tagBudget ts d E P).le⟩

theorem budgetExceptionalDataFiber_injective {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (E : ExceptionalVertexData ts) :
    Function.Injective (budgetExceptionalDataFiber ts d E) :=
  fun _ _ h => congrArg Subtype.val h

/-- The full actual nonzero overlap/Wick fiber has the sharply budgeted
cardinality. There is no remaining active-row hypothesis in this bound. -/
theorem card_exceptionalDataFiber_le {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) (P : ℕ)
    (hP : 1 ≤ P) (hseed : physicalRootSeedCount ts ≤ P) :
    Nat.card (ExceptionalDataFiber ts d E) ≤
      Nat.card (FourierSlotOccurrence (fun i => (ts i).encode.toShape)) ^
        Nat.card (ExceptionalSquareSlots ts E) *
      (2 ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
        P ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
          2 ^ exceptionalTagEarlierBudget ts E *
            3 ^ (∑ i, ((ts i).cutSlots (exceptionalDataCuts ts E i)).card)) :=
  (Nat.card_le_card_of_injective _ (budgetExceptionalDataFiber_injective ts d E)).trans
    (card_budgetedExceptionalDataFiber_le ts d hindex E (exceptionalTagEarlierBudget ts E) P hP hseed)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `physical_budget` -/

section

/-!
# Physical budgets determined by the stored exceptional partitions

These bounds hold for arbitrary exceptional metadata. No overlap pattern,
nonzero Gaussian moment, or assumed decoder is part of their hypotheses.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

private noncomputable def exceptionalDataCutOccurrenceEquiv {k : ℕ}
    (ts : Fin k → SquareTree) (E : ExceptionalVertexData ts) :
    (Σ i, exceptionalDataCuts ts E i) ≃ E.1.1 ⊕ E.2.1 where
  toFun x := by
    rcases x with ⟨i, v, hv⟩
    cases v with
    | inl a =>
      exact .inl ⟨⟨i, a⟩, (Finset.mem_filter.mp hv).2⟩
    | inr c =>
      exact .inr ⟨⟨i, c⟩, (Finset.mem_filter.mp hv).2⟩
  invFun x := by
    cases x with
    | inl a =>
      exact ⟨a.val.1, ⟨.inl a.val.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩⟩
    | inr c =>
      exact ⟨c.val.1, ⟨.inr c.val.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩⟩⟩
  left_inv x := by
    rcases x with ⟨i, v, hv⟩
    cases v <;> rfl
  right_inv x := by
    cases x with
    | inl a => cases a with | mk a ha => cases a; rfl
    | inr c => cases c with | mk c hc => cases c; rfl

/-- The raw cut metadata counts every removed physical occurrence once. -/
theorem sum_exceptionalDataCuts_card {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) :
    (∑ i, (exceptionalDataCuts ts E i).card) = E.1.1.card + E.2.1.card := by
  simpa only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_coe] using
    Fintype.card_congr (exceptionalDataCutOccurrenceEquiv ts E)

private noncomputable def exceptionalDataSquareSlotsEquiv {k : ℕ}
    (ts : Fin k → SquareTree) (E : ExceptionalVertexData ts) :
    ExceptionalSquareSlots ts E ≃
      Σ a : E.1.1, (ts a.val.1).encode.toShape.RowSlot a.val.2 where
  toFun s := by
    rcases s with ⟨⟨⟨i, b, c⟩, r⟩, hs⟩
    exact ⟨⟨⟨i, b⟩, (Finset.mem_filter.mp hs).2⟩, ⟨c, r⟩⟩
  invFun x := by
    rcases x with ⟨⟨⟨i, b⟩, ha⟩, c, r⟩
    exact ⟨⟨⟨i, b, c⟩, r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  left_inv s := by rcases s with ⟨⟨⟨i, b, c⟩, r⟩, hs⟩; rfl
  right_inv x := by rcases x with ⟨⟨⟨i, b⟩, ha⟩, c, r⟩; rfl

/-- Only four explicit mate entries are stored per exceptional square. -/
theorem exceptionalDataSquareSlots_card {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) :
    Nat.card (ExceptionalSquareSlots ts E) = 4 * E.1.1.card := by
  calc
    _ = ∑ a : E.1.1, Nat.card ((ts a.val.1).encode.toShape.RowSlot a.val.2) := by
      rw [Nat.card_congr (exceptionalDataSquareSlotsEquiv ts E), Nat.card_sigma]
    _ = ∑ _a : E.1.1, 4 := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [RowSlot, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin]
      have h := Cactus.encode_row_sum (ts a.val.1).compress
      rw [SquareTree.encode_compress] at h
      exact h a.val.2
    _ = _ := by simp [Nat.mul_comm]

/-- The number of physical component starting records has a linear cost in
the stored exceptional occurrences, including its trace-length baseline. -/
theorem exceptionalDataPhysicalComponents_card_le {k : ℕ}
    (ts : Fin k → SquareTree) (E : ExceptionalVertexData ts) :
    Nat.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) ≤
      k + 4 * (E.1.1.card + E.2.1.card) := by
  have hc (i : Fin k) :
      Nat.card (PhysicalCut.Component (ts i).encode.toShape (exceptionalDataCuts ts E i)) ≤
        1 + 4 * (exceptionalDataCuts ts E i).card := by
    have hh := encoded_cut_component_card_le_removed (ts i).compress
    rw [SquareTree.encode_compress] at hh
    exact hh _
  calc
    _ = ∑ i, Nat.card (PhysicalCut.Component (ts i).encode.toShape
        (exceptionalDataCuts ts E i)) := Nat.card_sigma
    _ ≤ ∑ i, (1 + 4 * (exceptionalDataCuts ts E i).card) :=
      Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_exceptionalDataCuts_card]
      simp

/-- Every cut slot is charged to one of its stored removed endpoints. -/
theorem exceptionalData_cutSlots_sum_le {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) :
    (∑ i, ((ts i).cutSlots (exceptionalDataCuts ts E i)).card) ≤
      4 * (E.1.1.card + E.2.1.card) := by
  calc
    _ ≤ ∑ i, 4 * (exceptionalDataCuts ts E i).card :=
      Finset.sum_le_sum (fun i _ =>
        SquareTree.cutSlots_card_le_four_removed (ts i) (exceptionalDataCuts ts E i))
    _ = _ := by rw [← Finset.mul_sum, sum_exceptionalDataCuts_card]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
