import graph.centered.hermite_copy_moments

/-!
# Exact Wick cancellation for marked subfactors with an uncentered tail

Only marked Hermite groups are centered. All other original factors remain
inside the same Gaussian integral. This is the literal algebra needed for
a compensated square times a random tail, rather than centering their whole
product and incorrectly treating those operations as interchangeable.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.Wick

noncomputable local instance partialHermitePairingFintype
    {α ι : Type*} [Fintype α] (color : α → ι) : Fintype (Pairing color) :=
  Fintype.ofFinite _

private theorem marked_powerset_filter {C : Type*} (marked I : Finset C) :
    marked.powerset.filter (fun s : Finset C => s ⊆ I) = (marked ∩ I).powerset := by
  classical
  ext s
  simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_inter_iff]

theorem sum_marked_centering_signs {α ι C : Type*} {color : α → ι}
    [Fintype C] (copy : α → C) (P : Pairing color) (marked : Finset C) :
    (∑ selected ∈ marked.powerset,
      if SelectedCopiesIsolated copy P selected then (-1 : ℝ)^selected.card else 0) =
      if Disjoint marked (isolatedCopies copy P) then 1 else 0 := by
  classical
  simp_rw [selectedCopiesIsolated_iff_subset]
  rw [← Finset.sum_filter,marked_powerset_filter]
  by_cases hi : marked ∩ isolatedCopies copy P = ∅
  · have hd : Disjoint marked (isolatedCopies copy P) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hi
    simp [hi,hd]
  · have hd : ¬Disjoint marked (isolatedCopies copy P) :=
      fun h => hi (Finset.disjoint_iff_inter_eq_empty.mp h)
    have hz := Finset.sum_powerset_neg_one_pow_card_of_nonempty
      (Finset.nonempty_iff_ne_empty.mpr hi)
    have hr : (∑ s ∈ (marked ∩ isolatedCopies copy P).powerset,(-1 : ℝ)^s.card) = 0 := by
      exact_mod_cast hz
    simpa only [hd,ite_false] using hr

theorem sum_marked_pairings_eq_surviving {α ι C Q : Type*}
    [Fintype α] [Fintype C] {color : α → ι}
    (copy : α → C) (coordinate : α → Q) (marked : Finset C)
    (weight : Pairing color → ℝ) :
    (∑ selected ∈ marked.powerset,(-1 : ℝ)^selected.card *
      ∑ P : Pairing color,
        if PreservesPartition coordinate P ∧ SelectedCopiesIsolated copy P selected
          then weight P else 0) =
    ∑ P : Pairing color,
      if PreservesPartition coordinate P ∧ Disjoint marked (isolatedCopies copy P)
        then weight P else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hp : PreservesPartition coordinate P
  · simp only [hp,true_and]
    calc
      _ = (∑ selected ∈ marked.powerset,
          if SelectedCopiesIsolated copy P selected then (-1 : ℝ)^selected.card else 0) *
            weight P := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro selected _
          split_ifs <;> simp
      _ = _ := by rw [sum_marked_centering_signs]; split_ifs <;> simp
  · simp [hp]

private theorem marked_prod_sub {C : Type*} [Fintype C]
    (f g : C → ℝ) (marked : Finset C) :
    (∏ c ∈ marked,(f c-g c)) * (∏ c ∈ (Finset.univ : Finset C) \ marked,f c) =
      ∑ selected ∈ marked.powerset,(-1 : ℝ)^selected.card *
        (∏ c ∈ (Finset.univ : Finset C) \ selected,f c) * (∏ c ∈ selected,g c) := by
  classical
  rw [Finset.prod_sub,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro selected hs
  have hsub : selected ⊆ marked := Finset.mem_powerset.mp hs
  have hd : Disjoint (marked \ selected) ((Finset.univ : Finset C) \ marked) := by
    apply Finset.disjoint_left.mpr
    intro c hc hnot
    exact (Finset.mem_sdiff.mp hnot).2 (Finset.mem_sdiff.mp hc).1
  have hu : (marked \ selected) ∪ ((Finset.univ : Finset C) \ marked) =
      (Finset.univ : Finset C) \ selected := by
    ext c
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact fun hc => h (hsub hc)
    · intro hc
      by_cases hm : c ∈ marked
      · exact Or.inl ⟨hm,hc⟩
      · exact Or.inr hm
  have hr : (∏ c ∈ marked \ selected,f c) *
      (∏ c ∈ (Finset.univ : Finset C) \ marked,f c) =
        ∏ c ∈ (Finset.univ : Finset C) \ selected,f c := by
    rw [← Finset.prod_union hd,hu]
  calc
    _ = (-1 : ℝ)^selected.card *
        ((∏ c ∈ marked \ selected,f c) *
          (∏ c ∈ (Finset.univ : Finset C) \ marked,f c)) *
        (∏ c ∈ selected,g c) := by ring
    _ = _ := by rw [hr]

/-- Exact Gaussian inclusion-exclusion leaves all unmarked groups in the
remaining product instead of replacing their random tails by constants. -/
theorem integral_partially_centered_hermiteCopyProduct_eq_subsets
    {α ι C : Type*} [Fintype α] [Fintype ι] [Fintype C] {d m : ℕ}
    (color : α → ι) (coordinate : ι → Fin m × Fin d) (copy : ι → C)
    (marked : Finset C) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ c ∈ marked,(hermiteCopyProduct color coordinate copy c v -
        ∫ w : Fin m → Fin d → ℝ,
          hermiteCopyProduct color coordinate copy c w ∂gaussianSample d m)) *
      (∏ c ∈ (Finset.univ : Finset C) \ marked,
        hermiteCopyProduct color coordinate copy c v) ∂gaussianSample d m) =
    ∑ selected ∈ marked.powerset,(-1 : ℝ)^selected.card *
      ((∏ c ∈ selected,∫ w : Fin m → Fin d → ℝ,
          hermiteCopyProduct color coordinate copy c w ∂gaussianSample d m) *
        (∫ v : Fin m → Fin d → ℝ,
          ∏ c ∈ (Finset.univ : Finset C) \ selected,
            hermiteCopyProduct color coordinate copy c v ∂gaussianSample d m)) := by
  classical
  simp_rw [marked_prod_sub]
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

/-- The exact compensated-subfactor formula: every marked group must have
an actual mate outside itself, while unmarked factors remain arbitrary.
This is valid for a squared Hermite product minus its actual mean times an
uncentered random tail, without assuming a small collision remainder. -/
theorem integral_partially_centered_hermiteCopyProduct_eq_surviving
    {α ι C : Type*} [Fintype α] [Fintype ι] [Fintype C] {d m : ℕ}
    (color : α → ι) (coordinate : ι → Fin m × Fin d) (copy : ι → C)
    (marked : Finset C) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ c ∈ marked,(hermiteCopyProduct color coordinate copy c v -
        ∫ w : Fin m → Fin d → ℝ,
          hermiteCopyProduct color coordinate copy c w ∂gaussianSample d m)) *
      (∏ c ∈ (Finset.univ : Finset C) \ marked,
        hermiteCopyProduct color coordinate copy c v) ∂gaussianSample d m) =
    ∑ P : Pairing color,
      if PreservesPartition (fun a => coordinate (color a)) P ∧
          Disjoint marked (isolatedCopies (fun a => copy (color a)) P)
        then (d : ℝ)⁻¹^(Fintype.card α/2) else 0 := by
  rw [integral_partially_centered_hermiteCopyProduct_eq_subsets]
  simp_rw [selected_mean_product_eq_pairings]
  exact sum_marked_pairings_eq_surviving
    (fun a => copy (color a)) (fun a => coordinate (color a)) marked
      (fun _ => (d : ℝ)⁻¹^(Fintype.card α/2))

end EllipsoidFitting.Graph.Wick
