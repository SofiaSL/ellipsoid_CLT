import graph.compressed.wick

/-!
# Component card

This module collects the following parts, each in its own section:

- `active_budget`: Actual active-component square budget
- `component_card`: Cardinality of the actual ambient component codebooks
-/

/-! ## `active_budget` -/

section

/-!
# Actual active-component square budget

Each earlier component's local star code is charged to its actual source
square rows. Different physical components cannot contain the same source
row. Every active row is an earlier occurrence of a regular square class.
Thus the sum of active component row counts is bounded by the already proved
one-earlier-row-per-class budget, without charging the later components.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance physicalActiveBudgetQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev PhysicalComponentIndex {k : ℕ} (ts : Fin k → SquareTree) (D : PhysicalCuts ts) :=
  Σ i, PhysicalCut.Component (ts i).encode.toShape (D i)

abbrev PhysicalComponentRows {k : ℕ} (ts : Fin k → SquareTree) (D : PhysicalCuts ts)
    (I : PhysicalComponentIndex ts D) :=
  PhysicalCut.Square (ts I.1).encode.toShape (D I.1) I.2

/-- Forgetting a retained row's component is injective: its physical quotient
class is determined by that row and the stored cut. -/
def physicalComponentRowOccurrence {k : ℕ} (ts : Fin k → SquareTree) (D : PhysicalCuts ts) :
    (Σ I : PhysicalComponentIndex ts D, PhysicalComponentRows ts D I) →
      SquareOccurrence (fun i => (ts i).encode.toShape) :=
  fun a => ⟨a.1.1, a.2.val⟩

theorem physicalComponentRowOccurrence_injective {k : ℕ} (ts : Fin k → SquareTree)
    (D : PhysicalCuts ts) : Function.Injective (physicalComponentRowOccurrence ts D) := by
  rintro ⟨⟨i, C⟩, a⟩ ⟨⟨j, B⟩, b⟩ h
  have hij : i = j := congrArg Sigma.fst h
  subst j
  have hab : a.val = b.val := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨ha, haC⟩ :=
    (PhysicalCut.not_mem_componentDeleted_iff (ts i).encode.toShape (D i) C (.inl a.val)).mp a.property
  obtain ⟨hb, hbB⟩ :=
    (PhysicalCut.not_mem_componentDeleted_iff (ts i).encode.toShape (D i) B (.inl b.val)).mp b.property
  have hCB : C = B := by
    calc
      C = Quotient.mk (PhysicalCut.componentSetoid (ts i).encode.toShape (D i)) ⟨.inl a.val, ha⟩ := haC.symm
      _ = Quotient.mk (PhysicalCut.componentSetoid (ts i).encode.toShape (D i)) ⟨.inl b.val, hb⟩ := by
        congr 1
        exact Subtype.ext (congrArg Sum.inl hab)
      _ = B := hbB
  subst B
  have hab' : a = b := Subtype.ext hab
  subst b
  rfl

noncomputable def actualActivePhysicalComponents {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (D : PhysicalCuts ts) (hD : ∀ i, regularDeleted p i = D i) :
    Finset (PhysicalComponentIndex ts D) :=
  Finset.univ.filter (fun I =>
    (actualPhysicalComponentCode ts d p hindex h W D hD I.1 I.2).isSome)

/-- An active component's every square row belongs to the actual earlier
regular occurrence set. The certificate uses the original Wick mates. -/
theorem activePhysicalComponentRow_mem_earlier {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (D : PhysicalCuts ts) (hD : ∀ i, regularDeleted p i = D i)
    (I : actualActivePhysicalComponents ts d p hindex h W D hD)
    (a : PhysicalComponentRows ts D I.val) :
    (⟨I.val.1, a.val⟩ : SquareOccurrence (fun i => (ts i).encode.toShape)) ∈
      earlierRegularSquareOccurrences p := by
  classical
  rcases I with ⟨⟨i, C⟩, hactive⟩
  have hC : PhysicalCut.HasSquare (ts i).encode.toShape (D i) C := ⟨a⟩
  have hf : i < (actualPhysicalComponentData ts d p hindex h W D hD i C hC).1 := by
    by_contra hn
    have hnone : actualPhysicalComponentCode ts d p hindex h W D hD i C = none := by
      rw [actualPhysicalComponentCode, dite_eq_left hC, ite_eq_right hn]
    have hh := (Finset.mem_filter.mp hactive).2
    rw [hnone] at hh
    simp at hh
  let s : (ts i).encode.toShape.RowSlot a.val :=
    ((ts i).rowPairCoordinates a.val).symm (false, false)
  obtain ⟨hret, _⟩ :=
    (PhysicalCut.not_mem_componentDeleted_iff (ts i).encode.toShape (D i) C (.inl a.val)).mp a.property
  have hregular : (⟨i, a.val⟩ : SquareOccurrence (fun i => (ts i).encode.toShape)) ∉
      exceptionalSquareOccurrences p := by
    have hr : Quotient.mk p.square ⟨i, a.val⟩ ∉ exceptionalSquares p :=
      (square_not_mem_regularDeleted p i a.val).mp (by rwa [hD i])
    simpa only [exceptionalSquareOccurrences, exceptionalOccurrences, exceptionalSquares,
      Finset.mem_filter, Finset.mem_univ, true_and] using hr
  have hm := actualPhysicalComponentData_mate ts d p hindex h W D hD i C hC a s
  have hblock := congrArg (fun x => x.1.1) hm
  have hlt : i < (W.mate (rowSlotOccurrence i a.val s)).1.1 := hblock.symm ▸ hf
  exact (W.mem_earlierRegularSquareOccurrences_iff_block_lt_mate
    (rowSlotOccurrence i a.val s) hregular).mpr hlt

/-- The active row budget is no larger than the number of earlier regular
square occurrences. This is the exponent used for the joint star/Wick code. -/
theorem actualActivePhysicalComponents_square_sum_le {k : ℕ} (ts : Fin k → SquareTree)
    (d : ℕ) (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (D : PhysicalCuts ts) (hD : ∀ i, regularDeleted p i = D i) :
    (∑ I ∈ actualActivePhysicalComponents ts d p hindex h W D hD,
      Nat.card (PhysicalComponentRows ts D I)) ≤ (earlierRegularSquareOccurrences p).card := by
  classical
  let A := actualActivePhysicalComponents ts d p hindex h W D hD
  let f : (Σ I : A, PhysicalComponentRows ts D I.val) → earlierRegularSquareOccurrences p :=
    fun a => ⟨⟨a.1.val.1, a.2.val⟩,
      activePhysicalComponentRow_mem_earlier ts d p hindex h W D hD a.1 a.2⟩
  have hf : Function.Injective f := by
    rintro ⟨I, a⟩ ⟨J, b⟩ hab
    have hrow : (⟨I.val, a⟩ : Σ I : PhysicalComponentIndex ts D, PhysicalComponentRows ts D I) =
        ⟨J.val, b⟩ :=
      physicalComponentRowOccurrence_injective ts D (congrArg Subtype.val hab)
    have hI : I = J := Subtype.ext (congrArg Sigma.fst hrow)
    subst J
    have hab' : a = b := eq_of_heq (Sigma.mk.inj hrow).2
    exact congrArg (Sigma.mk I) hab'
  have hh := Nat.card_le_card_of_injective f hf
  have hsum : Nat.card (Σ I : A, PhysicalComponentRows ts D I.val) =
      ∑ I ∈ A, Nat.card (PhysicalComponentRows ts D I) := by
    rw [Nat.card_sigma]
    simpa only [Finset.univ_eq_attach] using
      A.sum_attach (fun I => Nat.card (PhysicalComponentRows ts D I))
  rw [hsum] at hh
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `component_card` -/

section

/-!
# Cardinality of the actual ambient component codebooks

The full Fourier-slot transport code already contains all local Wick choices.
Its local factor is exactly two per square row and an additional three per
root whose owned pair was cut. The latter roots are charged injectively to
the actual physical cut slots, across all retained components.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance physicalComponentCardQuotientFintype
    {ι : Type*} [Finite ι] (r : Setoid ι) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev PhysicalComponentLocalCodes {k : ℕ} (ts : Fin k → SquareTree) (D : PhysicalCuts ts)
    (I : PhysicalComponentIndex ts D) :=
  ∀ a : PhysicalComponentRows ts D I,
    TraceTransport.Transport.Code (physicalGoodOwner ts D I.1 I.2) a

abbrev PhysicalComponentDatum {k : ℕ} (ts : Fin k → SquareTree) (D : PhysicalCuts ts)
    (I : PhysicalComponentIndex ts D) :=
  Σ j : Fin k, TraceTransport.TargetSlot (ts j).encode.toShape ×
    PhysicalComponentLocalCodes ts D I

abbrev PhysicalComponentBadRows {k : ℕ} (ts : Fin k → SquareTree) (D : PhysicalCuts ts)
    (I : PhysicalComponentIndex ts D) :=
  {a : PhysicalComponentRows ts D I // ¬physicalGoodOwner ts D I.1 I.2 a}

noncomputable def physicalRootSeedCount {k : ℕ} (ts : Fin k → SquareTree) : ℕ :=
  ∑ j, Nat.card (TraceTransport.TargetSlot (ts j).encode.toShape)

/-- The normalized full-star code counts Wick permutations only once. -/
theorem physicalComponentLocalCodes_card {k : ℕ} (ts : Fin k → SquareTree)
    (D : PhysicalCuts ts) (I : PhysicalComponentIndex ts D) :
    Nat.card (PhysicalComponentLocalCodes ts D I) =
      2 ^ Nat.card (PhysicalComponentRows ts D I) *
        3 ^ Nat.card (PhysicalComponentBadRows ts D I) := by
  classical
  rw [Nat.card_pi]
  simp only [TraceTransport.Transport.Code, Nat.card_eq_fintype_card, Fintype.card_fin]
  calc
    (∏ a : PhysicalComponentRows ts D I, (if physicalGoodOwner ts D I.1 I.2 a then 2 else 6)) =
        ∏ a : PhysicalComponentRows ts D I,
          (2 * (if physicalGoodOwner ts D I.1 I.2 a then 1 else 3)) := by
      apply Finset.prod_congr rfl
      intro a _
      by_cases ha : physicalGoodOwner ts D I.1 I.2 a <;> simp only [ha, ite_true, ite_false]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
      rw [Fintype.card_subtype]

/-- A single target-root slot is stored for the component, independently of
its number of rows. -/
theorem physicalComponentDatum_card {k : ℕ} (ts : Fin k → SquareTree)
    (D : PhysicalCuts ts) (I : PhysicalComponentIndex ts D) :
    Nat.card (PhysicalComponentDatum ts D I) = physicalRootSeedCount ts *
      2 ^ Nat.card (PhysicalComponentRows ts D I) *
        3 ^ Nat.card (PhysicalComponentBadRows ts D I) := by
  classical
  rw [Nat.card_sigma]
  simp_rw [Nat.card_prod, physicalComponentLocalCodes_card]
  rw [← Finset.sum_mul]
  simp only [physicalRootSeedCount, mul_assoc]

/-- Across all components a bad square root is still a single physical row.
The original owner-charge injection then bounds the total by cut slots. -/
theorem physicalComponentBadRows_sum_le_cutSlots {k : ℕ} (ts : Fin k → SquareTree)
    (D : PhysicalCuts ts) :
    (∑ I : PhysicalComponentIndex ts D, Nat.card (PhysicalComponentBadRows ts D I)) ≤
      ∑ i, ((ts i).cutSlots (D i)).card := by
  classical
  let f : (Σ I : PhysicalComponentIndex ts D, PhysicalComponentBadRows ts D I) →
      Σ i, (ts i).cutOwnerRoots ((ts i).cutSlots (D i)) := fun a =>
    ⟨a.1.1, ⟨a.2.val.val, by
      simpa only [physicalGoodOwner, not_not] using a.2.property⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨I, a⟩ ⟨J, b⟩ hab
    have hoc : physicalComponentRowOccurrence ts D ⟨I, a.val⟩ =
        physicalComponentRowOccurrence ts D ⟨J, b.val⟩ :=
      congrArg (fun y : Σ i, (ts i).cutOwnerRoots ((ts i).cutSlots (D i)) =>
        (⟨y.1, y.2.val⟩ : SquareOccurrence (fun i => (ts i).encode.toShape))) hab
    have hrows := physicalComponentRowOccurrence_injective ts D hoc
    have hI : I = J := congrArg Sigma.fst hrows
    subst J
    have haa : a.val = b.val := eq_of_heq (Sigma.mk.inj hrows).2
    exact congrArg (Sigma.mk I) (Subtype.ext haa)
  have hcard := Nat.card_le_card_of_injective f hf
  have hroots : (∑ I : PhysicalComponentIndex ts D, Nat.card (PhysicalComponentBadRows ts D I)) ≤
      ∑ i, ((ts i).cutOwnerRoots ((ts i).cutSlots (D i))).card := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_coe] using hcard
  exact hroots.trans (Finset.sum_le_sum (fun i _ => (ts i).cutOwnerRoots_card_le _))

/-- The ambient seed count has the expected linear size in total row count. -/
theorem physicalRootSeedCount_eq_four_rows {k : ℕ} (ts : Fin k → SquareTree) :
    physicalRootSeedCount ts = 4 * ∑ i, (ts i).encode.toShape.squares := by
  classical
  unfold physicalRootSeedCount
  have hrow (i : Fin k) (b : Fin (ts i).encode.toShape.squares) :
      (∑ c, (ts i).encode.toShape.index b c) = 4 := by
    have hh := Cactus.encode_row_sum (ts i).compress
    rw [SquareTree.encode_compress] at hh
    exact hh b
  calc
    (∑ i, Nat.card (TraceTransport.TargetSlot (ts i).encode.toShape)) =
        ∑ i, ∑ b : Fin (ts i).encode.toShape.squares, ∑ c, (ts i).encode.toShape.index b c := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [TraceTransport.TargetSlot, BipartiteShape.RowSlot, Nat.card_eq_fintype_card,
        Fintype.card_sigma, Fintype.card_fin]
    _ = ∑ i, ∑ _b : Fin (ts i).encode.toShape.squares, 4 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun b _ => hrow i b)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Finset.sum_mul]
      ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
