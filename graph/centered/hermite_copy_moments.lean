import graph.seeded_quartic_row_map_count
import graph.wick.copy_partition
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact surviving-Wick representation of centered Hermite copies

Means in this file are the actual Gaussian means of the original factors
at their actual numeric coordinates. The slot color remains the original
Hermite-factor identity throughout restriction, gluing, and cancellation.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.Wick

noncomputable local instance centeredHermiteCopyPairingFintype
    {α ι : Type*} [Fintype α] (color : α → ι) : Fintype (Pairing color) :=
  Fintype.ofFinite _

theorem preservesPartition_prod_iff {α ι Q J : Type*} {color : α → ι}
    (coordinate : α → Q) (part : α → J) (P : Pairing color) :
    PreservesPartition (fun a => (coordinate a,part a)) P ↔
      PreservesPartition coordinate P ∧ PreservesPartition part P := by
  constructor
  · intro h
    exact ⟨fun a => congrArg Prod.fst (h a),fun a => congrArg Prod.snd (h a)⟩
  · rintro ⟨hc,hp⟩ a
    exact Prod.ext (hc a) (hp a)

private theorem selected_copy_piece {α ι C : Type*} [Fintype α] [Fintype ι]
    {d m : ℕ} (color : α → ι) (coordinate : ι → Fin m × Fin d)
    (copy : ι → C) (selected : Finset C) (c : selected) :
    hermiteCopyProduct color coordinate (fun i => selectedCopyPart selected (copy i))
      (Sum.inl c) = hermiteCopyProduct color coordinate copy c.val := by
  classical
  funext v
  unfold hermiteCopyProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [selectedCopyPart_eq_inl]

private theorem remaining_copy_piece {α ι C : Type*} [Fintype α] [Fintype ι]
    [Fintype C] {d m : ℕ} (color : α → ι) (coordinate : ι → Fin m × Fin d)
    (copy : ι → C) (selected : Finset C) :
    hermiteCopyProduct color coordinate (fun i => selectedCopyPart selected (copy i))
      (Sum.inr ()) = fun v =>
        ∏ c ∈ (Finset.univ : Finset C) \ selected,
          hermiteCopyProduct color coordinate copy c v := by
  classical
  funext v
  rw [prod_hermiteCopyProduct]
  unfold hermiteCopyProduct
  apply Finset.prod_congr rfl
  intro i _
  simp only [selectedCopyPart_eq_inr,Finset.mem_sdiff,Finset.mem_univ,true_and]

/-- Exact compatibility of taking selected-copy means with one full original
slot pairing. The remainder uses a single Gaussian sample and each selected
copy uses its own expectation. -/
theorem selected_mean_product_eq_pairings {α ι C : Type*} [Fintype α] [Fintype ι]
    [Fintype C] {d m : ℕ} (color : α → ι)
    (coordinate : ι → Fin m × Fin d) (copy : ι → C) (selected : Finset C) :
    (∏ c ∈ selected, ∫ v : Fin m → Fin d → ℝ,
        hermiteCopyProduct color coordinate copy c v ∂gaussianSample d m) *
      (∫ v : Fin m → Fin d → ℝ,
        ∏ c ∈ (Finset.univ : Finset C) \ selected,
          hermiteCopyProduct color coordinate copy c v ∂gaussianSample d m) =
    ∑ P : Pairing color,
      if PreservesPartition (fun a => coordinate (color a)) P ∧
          SelectedCopiesIsolated (fun a => copy (color a)) P selected
        then (d : ℝ)⁻¹^(Fintype.card α/2) else 0 := by
  classical
  have h := prod_integral_hermiteCopyProduct color coordinate
    (fun i => selectedCopyPart selected (copy i))
  rw [Fintype.prod_sum_type] at h
  simp only [selected_copy_piece,Fintype.prod_unique] at h
  have hp : (∏ x : selected, ∫ v : Fin m → Fin d → ℝ,
      hermiteCopyProduct color coordinate copy x.val v ∂gaussianSample d m) =
      ∏ c ∈ selected,∫ v : Fin m → Fin d → ℝ,
        hermiteCopyProduct color coordinate copy c v ∂gaussianSample d m := by
    convert (Finset.prod_coe_sort selected (fun c => ∫ v : Fin m → Fin d → ℝ,
      hermiteCopyProduct color coordinate copy c v ∂gaussianSample d m)) using 1
  have hr : (∫ v : Fin m → Fin d → ℝ,
      hermiteCopyProduct color coordinate (fun i => selectedCopyPart selected (copy i))
        (Sum.inr ()) v ∂gaussianSample d m) =
      ∫ v : Fin m → Fin d → ℝ,
        ∏ c ∈ (Finset.univ : Finset C) \ selected,
          hermiteCopyProduct color coordinate copy c v ∂gaussianSample d m := by
    exact congrArg (fun F : (Fin m → Fin d → ℝ) → ℝ =>
      ∫ v : Fin m → Fin d → ℝ,F v ∂gaussianSample d m)
        (remaining_copy_piece color coordinate copy selected)
  calc
    _ = (∏ x : selected,∫ v : Fin m → Fin d → ℝ,
        hermiteCopyProduct color coordinate copy x.val v ∂gaussianSample d m) *
        (∫ v : Fin m → Fin d → ℝ,
          hermiteCopyProduct color coordinate (fun i => selectedCopyPart selected (copy i))
            (Sum.inr ()) v ∂gaussianSample d m) :=
      congrArg₂ (fun a b : ℝ => a*b) hp.symm hr.symm
    _ = (Nat.card {P : Pairing color //
        PreservesPartition (fun a =>
          (coordinate (color a),selectedCopyPart selected (copy (color a)))) P} : ℝ) *
          (d : ℝ)⁻¹^(Fintype.card α/2) := h
    _ = _ := by
      simp_rw [preservesPartition_prod_iff,preserves_selectedCopyPart_iff]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
      congr 1
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Actual finite Gaussian inclusion-exclusion for these Hermite copies. -/
theorem integral_centered_hermiteCopyProduct_eq_subsets
    {α ι C : Type*} [Fintype α] [Fintype ι] [Fintype C] {d m : ℕ}
    (color : α → ι) (coordinate : ι → Fin m × Fin d) (copy : ι → C) :
    (∫ v : Fin m → Fin d → ℝ,
      ∏ c : C, (hermiteCopyProduct color coordinate copy c v -
        ∫ w : Fin m → Fin d → ℝ,
          hermiteCopyProduct color coordinate copy c w ∂gaussianSample d m)
      ∂gaussianSample d m) =
    ∑ selected ∈ (Finset.univ : Finset C).powerset,(-1 : ℝ)^selected.card *
      ((∏ c ∈ selected,∫ w : Fin m → Fin d → ℝ,
          hermiteCopyProduct color coordinate copy c w ∂gaussianSample d m) *
        (∫ v : Fin m → Fin d → ℝ,
          ∏ c ∈ (Finset.univ : Finset C) \ selected,
            hermiteCopyProduct color coordinate copy c v ∂gaussianSample d m)) := by
  classical
  simp_rw [Finset.prod_sub]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro selected _
    rw [integral_mul_const,integral_const_mul]
    ring
  · intro selected _
    apply IsPolyFn.integrable
    apply IsPolyFn.mul
    · apply IsPolyFn.smul
      apply IsPolyFn.prod
      intro c _
      exact hermiteCopyProduct_isPolyFn color coordinate copy c
    · exact IsPolyFn.const _

/-- The centered product is the exact sum of genuine coordinate-compatible
colored Wick pairings having no isolated residual copy. In particular there
is no cancellation or merging of original Hermite-factor colors. -/
theorem integral_centered_hermiteCopyProduct_eq_surviving
    {α ι C : Type*} [Fintype α] [Fintype ι] [Fintype C] {d m : ℕ}
    (color : α → ι) (coordinate : ι → Fin m × Fin d) (copy : ι → C) :
    (∫ v : Fin m → Fin d → ℝ,
      ∏ c : C, (hermiteCopyProduct color coordinate copy c v -
        ∫ w : Fin m → Fin d → ℝ,
          hermiteCopyProduct color coordinate copy c w ∂gaussianSample d m)
      ∂gaussianSample d m) =
    ∑ P : Pairing color,
      if PreservesPartition (fun a => coordinate (color a)) P ∧
          isolatedCopies (fun a => copy (color a)) P = ∅
        then (d : ℝ)⁻¹^(Fintype.card α/2) else 0 := by
  rw [integral_centered_hermiteCopyProduct_eq_subsets]
  simp_rw [selected_mean_product_eq_pairings]
  exact sum_selected_pairings_eq_surviving
    (fun a => copy (color a)) (fun a => coordinate (color a))
      (fun _ => (d : ℝ)⁻¹^(Fintype.card α/2))

/-- Each copy of a surviving original-slot pairing has an actual crossing
mate, rather than only a coincident numeric input label. -/
theorem centered_hermite_survivor_crosses
    {α ι C : Type*} [Fintype C] {color : α → ι}
    (copy : ι → C) (P : Pairing color)
    (h : isolatedCopies (fun a => copy (color a)) P = ∅) (c : C) :
    ∃ a, copy (color a) = c ∧ copy (color (P.val a)) ≠ c :=
  crossing_of_no_isolated (fun a => copy (color a)) P h c

end EllipsoidFitting.Graph.Wick
