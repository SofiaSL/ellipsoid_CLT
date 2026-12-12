import graph.finite.exceptional_count
import graph.physical.component_card

/-!
# Budgeted wick compression

This module collects the following parts, each in its own section:

- `budgeted_component_count`: Counting component codes with a fixed active row budget
- `option_component_count`: Optional component fields preserve the active row budget
- `budgeted_wick_compression`: Budgeted actual Wick compression
-/

/-! ## `budgeted_component_count` -/

section

/-!
# Counting component codes with a fixed active row budget

Only earlier components carry transport codes. Summing over their active
subset retains the total active row budget, rather than paying the two-valued
star factor again for the later components. Wick choices are already included
in each component code.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev BudgetedComponentCodes {ι : Type*} (C : ι → Type*) (n : ι → ℕ) (S : ℕ) :=
  Σ s : {s : Finset ι // ∑ i ∈ s, n i ≤ S}, (∀ i : s.val, C i.val)

/-- A fixed source subset contributes two choices per active regular row and
three additional choices per active bad row. The two-valued factor is charged
only to the stated total row budget. -/
theorem card_budgetedComponentCodes_le {ι : Type*} [Fintype ι]
    (C : ι → Type*) [∀ i, Finite (C i)] (n b : ι → ℕ) (S P : ℕ)
    (hP : 1 ≤ P) (hc : ∀ i, Nat.card (C i) ≤ P * 2 ^ n i * 3 ^ b i) :
    Nat.card (BudgetedComponentCodes C n S) ≤
      2 ^ Fintype.card ι * P ^ Fintype.card ι * 2 ^ S * 3 ^ (∑ i, b i) := by
  classical
  let A := {s : Finset ι // ∑ i ∈ s, n i ≤ S}
  let : Fintype A := Fintype.ofFinite _
  have hA : Nat.card A ≤ 2 ^ Fintype.card ι := by
    have hh := Nat.card_le_card_of_injective (f := fun s : A => s.val) Subtype.val_injective
    simpa only [Nat.card_eq_fintype_card, Fintype.card_finset] using hh
  have hfiber (s : A) : Nat.card (∀ i : s.val, C i.val) ≤
      P ^ Fintype.card ι * 2 ^ S * 3 ^ (∑ i, b i) := by
    have hsum (f : ι → ℕ) : (∑ i : s.val, f i.val) = ∑ i ∈ s.val, f i := by
      simpa only [Finset.univ_eq_attach] using s.val.sum_attach f
    have hn : ∑ i : s.val, n i.val ≤ S := by rw [hsum]; exact s.property
    have hb : ∑ i : s.val, b i.val ≤ ∑ i, b i := by
      rw [hsum]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (f := b)
        (show s.val ⊆ Finset.univ from Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))
    have hcard : Fintype.card s.val ≤ Fintype.card ι := by
      simpa using (Finset.card_le_univ s.val)
    calc
      _ = ∏ i : s.val, Nat.card (C i.val) := Nat.card_pi
      _ ≤ ∏ i : s.val, (P * 2 ^ n i.val * 3 ^ b i.val) :=
        Finset.prod_le_prod (fun i _ => hc i.val)
      _ = P ^ Fintype.card s.val * 2 ^ (∑ i : s.val, n i.val) *
          3 ^ (∑ i : s.val, b i.val) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ,
          Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hcard)
          (Nat.pow_le_pow_right (by norm_num) hn))
        (Nat.pow_le_pow_right (by norm_num) hb)
  calc
    _ = ∑ s : A, Nat.card (∀ i : s.val, C i.val) := Nat.card_sigma
    _ ≤ ∑ _s : A, (P ^ Fintype.card ι * 2 ^ S * 3 ^ (∑ i, b i)) :=
      Finset.sum_le_sum (fun s _ => hfiber s)
    _ = Nat.card A * (P ^ Fintype.card ι * 2 ^ S * 3 ^ (∑ i, b i)) := by simp
    _ ≤ 2 ^ Fintype.card ι * (P ^ Fintype.card ι * 2 ^ S * 3 ^ (∑ i, b i)) :=
      Nat.mul_le_mul_right _ hA
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `option_component_count` -/

section

/-!
# Optional component fields preserve the active row budget

An optional family is encoded by its actual active source subset and the
values on that subset. The inactive components contribute no star choices.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def activeComponentSet {ι : Type*} [Fintype ι] {C : ι → Type*}
    (f : ∀ i, Option (C i)) : Finset ι :=
  Finset.univ.filter (fun i => (f i).isSome)

abbrev BudgetedOptionalComponents {ι : Type*} [Fintype ι]
    (C : ι → Type*) (n : ι → ℕ) (S : ℕ) :=
  {f : ∀ i, Option (C i) // ∑ i, (if (f i).isSome then n i else 0) ≤ S}

noncomputable def encodeBudgetedOptionalComponents {ι : Type*} [Fintype ι]
    (C : ι → Type*) (n : ι → ℕ) (S : ℕ)
    (f : BudgetedOptionalComponents C n S) : BudgetedComponentCodes C n S := by
  classical
  refine ⟨⟨activeComponentSet f.val, ?_⟩, ?_⟩
  · simpa only [activeComponentSet, Finset.sum_filter] using f.property
  · intro i
    exact (f.val i.val).get ((Finset.mem_filter.mp i.property).2)

/-- Decode a value only when its source component is active. -/
noncomputable def decodeBudgetedComponentCodes {ι : Type*} [Fintype ι]
    (C : ι → Type*) (n : ι → ℕ) (S : ℕ)
    (z : BudgetedComponentCodes C n S) (i : ι) : Option (C i) :=
  if hi : i ∈ z.1.val then some (z.2 ⟨i, hi⟩) else none

theorem decode_encodeBudgetedOptionalComponents {ι : Type*} [Fintype ι]
    (C : ι → Type*) (n : ι → ℕ) (S : ℕ)
    (f : BudgetedOptionalComponents C n S) :
    decodeBudgetedComponentCodes C n S (encodeBudgetedOptionalComponents C n S f) = f.val := by
  classical
  funext i
  cases hi : f.val i <;>
    simp [decodeBudgetedComponentCodes, encodeBudgetedOptionalComponents, activeComponentSet, hi]

/-- Decoding the active support and its retained values recovers the whole
optional family, including every inactive `none`. -/
theorem encodeBudgetedOptionalComponents_injective {ι : Type*} [Fintype ι]
    (C : ι → Type*) (n : ι → ℕ) (S : ℕ) :
    Function.Injective (encodeBudgetedOptionalComponents C n S) := by
  intro f g h
  apply Subtype.ext
  have hh := congrArg (decodeBudgetedComponentCodes C n S) h
  simpa only [decode_encodeBudgetedOptionalComponents] using hh

/-- Optional component records have exactly the same upper bound as their
active-support representation, with no second regular-row exponent. -/
theorem card_budgetedOptionalComponents_le {ι : Type*} [Fintype ι]
    (C : ι → Type*) [∀ i, Finite (C i)] (n b : ι → ℕ) (S P : ℕ)
    (hP : 1 ≤ P) (hc : ∀ i, Nat.card (C i) ≤ P * 2 ^ n i * 3 ^ b i) :
    Nat.card (BudgetedOptionalComponents C n S) ≤
      2 ^ Fintype.card ι * P ^ Fintype.card ι * 2 ^ S * 3 ^ (∑ i, b i) := by
  apply (Nat.card_le_card_of_injective _
    (encodeBudgetedOptionalComponents_injective C n S)).trans
  exact card_budgetedComponentCodes_le C n b S P hP hc

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `budgeted_wick_compression` -/

section

/-!
# Budgeted actual Wick compression

The actual compression takes values in a component family whose active row
mass is at most the number of earlier regular square classes. Restricting this
mass before counting preserves the factor two once per regular class. The
explicit exceptional-square mate field and root/cut factors remain visible.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance budgetedWickCompressionQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev BudgetedCompressedMateData {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) (S : ℕ) :=
  (ExceptionalSquareSlots ts E → FourierSlotOccurrence (fun i => (ts i).encode.toShape)) ×
    BudgetedOptionalComponents
      (PhysicalComponentDatum ts (exceptionalDataCuts ts E))
      (fun I => Nat.card (PhysicalComponentRows ts (exceptionalDataCuts ts E) I)) S

/-- Reconstitute the unbudgeted record from its raw optional component family. -/
def decodeBudgetedCompressedMateData {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) (S : ℕ) (X : BudgetedCompressedMateData ts E S) :
    CompressedMateData ts E where
  exceptionalMate := X.1
  component i C := X.2.val ⟨i, C⟩

abbrev BudgetedExceptionalDataFiber {k : ℕ} (ts : Fin k → SquareTree) (d : ℕ)
    (E : ExceptionalVertexData ts) (S : ℕ) :=
  {P : ExceptionalDataFiber ts d E //
    (earlierRegularSquareOccurrences P.val.val.1).card ≤ S}

/-- The already constructed actual code satisfies its sharp earlier-row
budget. No later component receives a second copy of the local star bits. -/
noncomputable def encodeBudgetedExceptionalDataFiber {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) (S : ℕ) (P : BudgetedExceptionalDataFiber ts d E S) :
    BudgetedCompressedMateData ts E S := by
  classical
  refine ⟨(encodeExceptionalDataFiber ts d hindex E P.val).exceptionalMate,
    ⟨fun I => (encodeExceptionalDataFiber ts d hindex E P.val).component I.1 I.2, ?_⟩⟩
  have hh := actualActivePhysicalComponents_square_sum_le ts d P.val.val.val.1 hindex
    P.val.val.property P.val.val.val.2 (exceptionalDataCuts ts E)
    (regularDeleted_eq_exceptionalDataCuts ts P.val.val.val.1 E P.val.property)
  have hbudget : (∑ I : PhysicalComponentIndex ts (exceptionalDataCuts ts E),
      if ((encodeExceptionalDataFiber ts d hindex E P.val).component I.1 I.2).isSome
        then Nat.card (PhysicalComponentRows ts (exceptionalDataCuts ts E) I) else 0) ≤
      (earlierRegularSquareOccurrences P.val.val.val.1).card := by
    simp only [actualActivePhysicalComponents, Finset.sum_filter ] at hh
    convert hh using 1
    congr!
  exact hbudget.trans P.property

/-- The budgeted code reconstructs the original concrete physical record. -/
theorem decode_encodeBudgetedExceptionalDataFiber {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) (S : ℕ) (P : BudgetedExceptionalDataFiber ts d E S) :
    decodeBudgetedCompressedMateData ts E S
      (encodeBudgetedExceptionalDataFiber ts d hindex E S P) =
        encodeExceptionalDataFiber ts d hindex E P.val := rfl

/-- The actual overlap and all Wick pairings inject into the sharply budgeted
physical payload, for every fixed exceptional partition tag. -/
theorem encodeBudgetedExceptionalDataFiber_injective {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) (S : ℕ) :
    Function.Injective (encodeBudgetedExceptionalDataFiber ts d hindex E S) := by
  intro P Q hcode
  apply Subtype.ext
  apply encodeExceptionalDataFiber_injective ts d hindex E
  have hh := congrArg (decodeBudgetedCompressedMateData ts E S) hcode
  simpa only [decode_encodeBudgetedExceptionalDataFiber] using hh

/-- Quantitative cardinality of the ambient payload. `P` is a common upper
bound on the single component-root seed count; all other exponents are the
actual component and physical cut budgets. -/
theorem card_budgetedCompressedMateData_le {k : ℕ} (ts : Fin k → SquareTree)
    (E : ExceptionalVertexData ts) (S P : ℕ)
    (hP : 1 ≤ P) (hseed : physicalRootSeedCount ts ≤ P) :
    Nat.card (BudgetedCompressedMateData ts E S) ≤
      Nat.card (FourierSlotOccurrence (fun i => (ts i).encode.toShape)) ^
        Nat.card (ExceptionalSquareSlots ts E) *
      (2 ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
        P ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
          2 ^ S * 3 ^ (∑ i, ((ts i).cutSlots (exceptionalDataCuts ts E i)).card)) := by
  classical
  rw [Nat.card_prod, Nat.card_fun]
  apply Nat.mul_le_mul_left
  have hlocal (I : PhysicalComponentIndex ts (exceptionalDataCuts ts E)) :
      Nat.card (PhysicalComponentDatum ts (exceptionalDataCuts ts E) I) ≤
        P * 2 ^ Nat.card (PhysicalComponentRows ts (exceptionalDataCuts ts E) I) *
          3 ^ Nat.card (PhysicalComponentBadRows ts (exceptionalDataCuts ts E) I) := by
    rw [physicalComponentDatum_card]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hseed)
  have hh := card_budgetedOptionalComponents_le
    (PhysicalComponentDatum ts (exceptionalDataCuts ts E))
    (fun I => Nat.card (PhysicalComponentRows ts (exceptionalDataCuts ts E) I))
    (fun I => Nat.card (PhysicalComponentBadRows ts (exceptionalDataCuts ts E) I))
    S P hP hlocal
  exact hh.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by norm_num)
      (physicalComponentBadRows_sum_le_cutSlots ts (exceptionalDataCuts ts E))))

/-- The same cardinality estimate applies to the actual nonzero overlap/Wick
fiber by the explicit injection, with no finite-decoder assumption. -/
theorem card_budgetedExceptionalDataFiber_le {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (E : ExceptionalVertexData ts) (S P : ℕ)
    (hP : 1 ≤ P) (hseed : physicalRootSeedCount ts ≤ P) :
    Nat.card (BudgetedExceptionalDataFiber ts d E S) ≤
      Nat.card (FourierSlotOccurrence (fun i => (ts i).encode.toShape)) ^
        Nat.card (ExceptionalSquareSlots ts E) *
      (2 ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
        P ^ Fintype.card (PhysicalComponentIndex ts (exceptionalDataCuts ts E)) *
          2 ^ S * 3 ^ (∑ i, ((ts i).cutSlots (exceptionalDataCuts ts E i)).card)) :=
  (Nat.card_le_card_of_injective _
    (encodeBudgetedExceptionalDataFiber_injective ts d hindex E S)).trans
    (card_budgetedCompressedMateData_le ts E S P hP hseed)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
