import graph.cycle_ownership
import graph.square.endpoint_balance

/-!
# Unmatched receiver budget

This module collects the following parts, each in its own section:

- `row_pair_coordinates`: Fixed Boolean pair coordinates on actual cactus rows
- `unmatched_receiver_budget`: Unmatched receiver cost after actual graph-class pairing
-/

/-! ## `row_pair_coordinates` -/

section

/-!
# Fixed Boolean pair coordinates on actual cactus rows

The parent and descendant slot fibers each have cardinality two. Fixing any
Boolean coordinate within each fiber gives `RowSlot ≃ Bool × Bool`; equality
of first coordinates is exactly equality of actual exterior-side membership.
These coordinates are chosen from the source and target graphs before any
transport or Wick witness is selected.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.FourSlot

/-- Any finite pair has a fixed Boolean coordinate. -/
noncomputable def pairBool {A : Type*} [Fintype A] (h : Fintype.card A = 2) : A ≃ Bool :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_bool] using h)

/-- The first Boolean coordinate distinguishes the two pair fibers. -/
noncomputable def pairCoordinates {A : Type*} [Fintype A] (P : A → Prop)
    (hP : Fintype.card {a // P a} = 2) (hN : Fintype.card {a // ¬P a} = 2) : A ≃ Slot :=
  (Equiv.sumCompl P).symm.trans
    ((Equiv.sumCongr (pairBool hP) (pairBool hN)).trans (Equiv.boolProdEquivSum Bool).symm)

theorem pairCoordinates_fst_of_pos {A : Type*} [Fintype A] (P : A → Prop)
    (hP : Fintype.card {a // P a} = 2) (hN : Fintype.card {a // ¬P a} = 2)
    (a : A) (ha : P a) : (pairCoordinates P hP hN a).1 = false := by
  simp [pairCoordinates, Equiv.sumCompl_symm_apply_of_pos ha, Equiv.boolProdEquivSum]

theorem pairCoordinates_fst_of_neg {A : Type*} [Fintype A] (P : A → Prop)
    (hP : Fintype.card {a // P a} = 2) (hN : Fintype.card {a // ¬P a} = 2)
    (a : A) (ha : ¬P a) : (pairCoordinates P hP hN a).1 = true := by
  simp [pairCoordinates, Equiv.sumCompl_symm_apply_of_neg ha, Equiv.boolProdEquivSum]

/-- Equality of first Boolean coordinates means membership on the same side,
including a possible exchange of the two sides by a later transport. -/
theorem pairCoordinates_fst_eq_iff {A : Type*} [Fintype A] (P : A → Prop)
    (hP : Fintype.card {a // P a} = 2) (hN : Fintype.card {a // ¬P a} = 2) (a b : A) :
    (pairCoordinates P hP hN a).1 = (pairCoordinates P hP hN b).1 ↔ (P a ↔ P b) := by
  by_cases ha : P a <;> by_cases hb : P b
  · simp [pairCoordinates_fst_of_pos P hP hN a ha, pairCoordinates_fst_of_pos P hP hN b hb, ha, hb]
  · simp [pairCoordinates_fst_of_pos P hP hN a ha, pairCoordinates_fst_of_neg P hP hN b hb, ha, hb]
  · simp [pairCoordinates_fst_of_neg P hP hN a ha, pairCoordinates_fst_of_pos P hP hN b hb, ha, hb]
  · simp [pairCoordinates_fst_of_neg P hP hN a ha, pairCoordinates_fst_of_neg P hP hN b hb, ha, hb]

end EllipsoidFitting.Graph.FourSlot

namespace EllipsoidFitting.Graph.SquareTree

/-- Actual source/target row pair coordinates, fixed independently of any
quotient pattern, component map, or Wick pairing. -/
noncomputable def rowPairCoordinates (t : SquareTree) (a : Fin t.encode.toShape.squares) :
    t.encode.toShape.RowSlot a ≃ FourSlot.Slot :=
  FourSlot.pairCoordinates (fun s => t.encode.toShape.ExteriorVertex a (.inr s.1))
    (by convert (encode_rowSlot_partition t a).1 using 1)
    (by convert (encode_rowSlot_partition t a).2 using 1)

theorem rowPairCoordinates_fst_eq_iff (t : SquareTree) (a : Fin t.encode.toShape.squares)
    (s q : t.encode.toShape.RowSlot a) :
    (t.rowPairCoordinates a s).1 = (t.rowPairCoordinates a q).1 ↔
      (t.encode.toShape.ExteriorVertex a (.inr s.1) ↔ t.encode.toShape.ExteriorVertex a (.inr q.1)) := by
  unfold rowPairCoordinates
  exact FourSlot.pairCoordinates_fst_eq_iff _ _ _ s q

/-- Normalize any full actual row-slot bijection in the fixed pair coordinates. -/
noncomputable def normalizeRowEquiv (t u : SquareTree)
    (a : Fin t.encode.toShape.squares) (b : Fin u.encode.toShape.squares)
    (f : t.encode.toShape.RowSlot a ≃ u.encode.toShape.RowSlot b) : FourSlot.Slot ≃ FourSlot.Slot :=
  (t.rowPairCoordinates a).symm.trans (f.trans (u.rowPairCoordinates b))

theorem normalizeRowEquiv_preservesPairs (t u : SquareTree)
    (a : Fin t.encode.toShape.squares) (b : Fin u.encode.toShape.squares)
    (f : t.encode.toShape.RowSlot a ≃ u.encode.toShape.RowSlot b)
    (hf : ∀ s q,
      (u.encode.toShape.ExteriorVertex b (.inr (f s).1) ↔
        u.encode.toShape.ExteriorVertex b (.inr (f q).1)) ↔
      (t.encode.toShape.ExteriorVertex a (.inr s.1) ↔
        t.encode.toShape.ExteriorVertex a (.inr q.1))) :
    FourSlot.PreservesPairs (normalizeRowEquiv t u a b f) := by
  intro x y
  change (u.rowPairCoordinates b (f ((t.rowPairCoordinates a).symm x))).1 =
      (u.rowPairCoordinates b (f ((t.rowPairCoordinates a).symm y))).1 ↔ x.1 = y.1
  calc
    _ ↔ (u.encode.toShape.ExteriorVertex b (.inr (f ((t.rowPairCoordinates a).symm x)).1) ↔
          u.encode.toShape.ExteriorVertex b (.inr (f ((t.rowPairCoordinates a).symm y)).1)) :=
      rowPairCoordinates_fst_eq_iff u b _ _
    _ ↔ (t.encode.toShape.ExteriorVertex a (.inr ((t.rowPairCoordinates a).symm x).1) ↔
          t.encode.toShape.ExteriorVertex a (.inr ((t.rowPairCoordinates a).symm y).1)) := hf _ _
    _ ↔ (t.rowPairCoordinates a ((t.rowPairCoordinates a).symm x)).1 =
          (t.rowPairCoordinates a ((t.rowPairCoordinates a).symm y)).1 :=
      (rowPairCoordinates_fst_eq_iff t a _ _).symm
    _ ↔ _ := by simp only [Equiv.apply_symm_apply]

/-- Decoding a normalized full star returns the actual slot bijection,
including every noncanonical repeated-slot permutation. -/
theorem normalizeRowEquiv_slot (t u : SquareTree)
    (a : Fin t.encode.toShape.squares) (b : Fin u.encode.toShape.squares)
    (f : t.encode.toShape.RowSlot a ≃ u.encode.toShape.RowSlot b) (s : t.encode.toShape.RowSlot a) :
    (u.rowPairCoordinates b).symm (normalizeRowEquiv t u a b f (t.rowPairCoordinates a s)) = f s := by
  simp only [normalizeRowEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

end EllipsoidFitting.Graph.SquareTree

end

/-! ## `unmatched_receiver_budget` -/

section

/-!
# Unmatched receiver cost after actual graph-class pairing

The receiver map is constructed from the actual overlap. Matched F/R costs
cancel exactly; square endpoint balance bounds all remaining R cost by
exceptional F cost plus the S-block square capacity.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def goodFirstPositions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : Finset (Fin k) :=
  firstBlockPositions p \ exceptionalFirstReuseSources ts p

theorem mem_goodFirstPositions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (i : Fin k) :
    i ∈ goodFirstPositions ts p ↔
      FirstBlockStep p i ∧ i ∉ exceptionalFirstReuseSources ts p := by
  classical
  simp [goodFirstPositions, firstBlockPositions]

noncomputable def pairedLastPositions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) : Finset (Fin k) :=
  (goodFirstPositions ts p).image (firstReuseReceiver ts d p h)

noncomputable def unpairedLastPositions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) : Finset (Fin k) :=
  lastBlockPositions p \ pairedLastPositions ts d p h

theorem pairedLastPositions_subset {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    pairedLastPositions ts d p h ⊆ lastBlockPositions p := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hF, hgood⟩ := (mem_goodFirstPositions ts p i).mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood).1⟩

theorem pairedLastPositions_cost_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (∑ j ∈ pairedLastPositions ts d p h, (ts j).cost) =
      ∑ i ∈ goodFirstPositions ts p, (ts i).cost := by
  classical
  unfold pairedLastPositions
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hF, hgood⟩ := (mem_goodFirstPositions ts p i).mp hi
    exact (nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood).2.1.symm
  · intro i hi j hj hij
    obtain ⟨hF, hgood⟩ := (mem_goodFirstPositions ts p i).mp hi
    obtain ⟨hF', hgood'⟩ := (mem_goodFirstPositions ts p j).mp hj
    exact nonexceptional_firstReuseReceiver_injective ts d p h i j hF hF' hgood hgood' hij

theorem unpairedLastPositions_cost_le_exceptional_add_middle {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    (∑ j ∈ unpairedLastPositions ts d p h, (ts j).cost) ≤
      (∑ i ∈ exceptionalFirstReuseSources ts p, (ts i).cost) + T * middleStepCount p := by
  classical
  have hE : exceptionalFirstReuseSources ts p ⊆ firstBlockPositions p := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  have hF : (∑ i ∈ goodFirstPositions ts p, (ts i).cost) +
      (∑ i ∈ exceptionalFirstReuseSources ts p, (ts i).cost) =
        ∑ i ∈ firstBlockPositions p, (ts i).cost :=
    Finset.sum_sdiff hE
  have hR : (∑ j ∈ unpairedLastPositions ts d p h, (ts j).cost) +
      (∑ j ∈ pairedLastPositions ts d p h, (ts j).cost) =
        ∑ j ∈ lastBlockPositions p, (ts j).cost :=
    Finset.sum_sdiff (pairedLastPositions_subset ts d p h)
  have hpair := pairedLastPositions_cost_eq ts d p h
  have hbalance := lastBlock_cost_le_firstBlock_cost_add_middle ts d p h hsize
  omega

/-- Positive encoded cost lets the same weighted budget control the number
of unmatched coefficient positions. -/
theorem unpairedLastPositions_card_le_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (unpairedLastPositions ts d p h).card ≤
      ∑ j ∈ unpairedLastPositions ts d p h, (ts j).cost := by
  calc
    _ = ∑ _j ∈ unpairedLastPositions ts d p h, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun j _ => (ts j).cost_pos)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
