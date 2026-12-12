import random_matrix.hermite_wick
import graph.overlap.dimension_bound
import Mathlib.Data.Nat.Choose.Sum

/-!
# Copy partition

This module collects the following parts, each in its own section:

- `partition_gluing`: Restriction and gluing of genuine colored Wick involutions
- `copy_partition`: The partition imposed by replacing selected copies by their exact means
-/

/-! ## `partition_gluing` -/

section

/-!
# Restriction and gluing of genuine colored Wick involutions

A pairing preserving a partition is exactly one pairing on each original
slot fiber. Its Gaussian degree weight factors over those fibers, including
the case when a fiber has odd degree and contributes no pairing.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

def PreservesPartition {α ι J : Type*} {color : α → ι}
    (part : α → J) (P : Pairing color) : Prop :=
  ∀ a, part (P.val a) = part a

abbrev PartitionFiber {α J : Type*} (part : α → J) (j : J) := {a : α // part a = j}

def restrictPartition {α ι J : Type*} {color : α → ι}
    (part : α → J) (P : Pairing color) (hP : PreservesPartition part P) (j : J) :
    Pairing (fun a : PartitionFiber part j => color a.val) := by
  let e : Equiv.Perm (PartitionFiber part j) := {
    toFun := fun a => ⟨P.val a.val,(hP a.val).trans a.property⟩
    invFun := fun a => ⟨P.val a.val,(hP a.val).trans a.property⟩
    left_inv := fun a => Subtype.ext (P.property.1 a.val)
    right_inv := fun a => Subtype.ext (P.property.1 a.val) }
  exact ⟨e,(fun a => Subtype.ext (P.property.1 a.val)),fun a => P.property.2 a.val⟩

@[simp] theorem restrictPartition_apply_val {α ι J : Type*} {color : α → ι}
    (part : α → J) (P : Pairing color) (hP : PreservesPartition part P) (j : J)
    (a : PartitionFiber part j) :
    ((restrictPartition part P hP j).val a).val = P.val a.val := rfl

private def partitionSlotEquiv {α J : Type*} (part : α → J) :
    (Σ j : J, PartitionFiber part j) ≃ α := Equiv.sigmaFiberEquiv part

private def gluePartitionPerm {α ι J : Type*} {color : α → ι}
    (part : α → J) (P : ∀ j, Pairing (fun a : PartitionFiber part j => color a.val)) :
    Equiv.Perm α :=
  (partitionSlotEquiv part).symm.trans
    ((Equiv.sigmaCongrRight (fun j => (P j).val)).trans (partitionSlotEquiv part))

private theorem gluePartitionPerm_tagged {α ι J : Type*} {color : α → ι}
    (part : α → J) (P : ∀ j, Pairing (fun a : PartitionFiber part j => color a.val))
    (j : J) (a : PartitionFiber part j) :
    gluePartitionPerm part P (partitionSlotEquiv part ⟨j,a⟩) =
      partitionSlotEquiv part ⟨j,(P j).val a⟩ := by
  change (partitionSlotEquiv part)
    (Equiv.sigmaCongrRight (fun j => (P j).val)
      ((partitionSlotEquiv part).symm (partitionSlotEquiv part ⟨j,a⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def gluePartition {α ι J : Type*} {color : α → ι}
    (part : α → J) (P : ∀ j, Pairing (fun a : PartitionFiber part j => color a.val)) :
    Pairing color := by
  refine ⟨gluePartitionPerm part P,?_,?_⟩
  · intro a
    obtain ⟨⟨j,a⟩,rfl⟩ := (partitionSlotEquiv part).surjective a
    rw [gluePartitionPerm_tagged,gluePartitionPerm_tagged,(P j).property.1 a]
  · intro a
    obtain ⟨⟨j,a⟩,rfl⟩ := (partitionSlotEquiv part).surjective a
    rw [gluePartitionPerm_tagged]
    change color ((P j).val a).val ≠ color a.val
    exact (P j).property.2 a

theorem gluePartition_preserves {α ι J : Type*} {color : α → ι}
    (part : α → J) (P : ∀ j, Pairing (fun a : PartitionFiber part j => color a.val)) :
    PreservesPartition part (gluePartition part P) := by
  intro a
  obtain ⟨⟨j,a⟩,rfl⟩ := (partitionSlotEquiv part).surjective a
  change part (gluePartitionPerm part P (partitionSlotEquiv part ⟨j,a⟩)) = _
  rw [gluePartitionPerm_tagged]
  exact ((P j).val a).property.trans a.property.symm

/-- The partition labels are reconstructed from the original slots, so
restriction and gluing introduce no additional matching choices. -/
def partitionPairingEquiv {α ι J : Type*} (color : α → ι) (part : α → J) :
    {P : Pairing color // PreservesPartition part P} ≃
      ∀ j, Pairing (fun a : PartitionFiber part j => color a.val) where
  toFun P := restrictPartition part P.val P.property
  invFun P := ⟨gluePartition part P,gluePartition_preserves part P⟩
  left_inv P := by
    apply Subtype.ext
    apply Pairing.ext
    intro a
    let b : PartitionFiber part (part a) := ⟨a,rfl⟩
    have h := gluePartitionPerm_tagged part (restrictPartition part P.val P.property) (part a) b
    exact h
  right_inv P := by
    funext j
    apply Pairing.ext
    intro a
    apply Subtype.ext
    exact gluePartitionPerm_tagged part P j a

theorem card_partitionPairing {α ι J : Type*} [Fintype α] [Fintype J]
    (color : α → ι) (part : α → J) :
    Nat.card {P : Pairing color // PreservesPartition part P} =
      ∏ j, Nat.card (Pairing (fun a : PartitionFiber part j => color a.val)) := by
  rw [Nat.card_congr (partitionPairingEquiv color part),Nat.card_pi]

private theorem partitionFiber_card_sum {α J : Type*} [Fintype α] [Fintype J]
    (part : α → J) :
    (∑ j, Fintype.card (PartitionFiber part j)) = Fintype.card α := by
  exact (Fintype.card_sigma (α := PartitionFiber part)).symm.trans
    (Fintype.card_congr (partitionSlotEquiv part))

/-- Gaussian degree weights factor exactly over a partition when legal
pairings exist. If a fiber has no pairing, both complete weighted counts
vanish; no artificial parity hypothesis is imposed. -/
theorem weighted_partitionPairing {α ι J : Type*} [Fintype α] [Fintype J]
    (color : α → ι) (part : α → J) (v : ℝ) :
    (∏ j, (Nat.card (Pairing (fun a : PartitionFiber part j => color a.val)) : ℝ) *
      v^(Fintype.card (PartitionFiber part j)/2)) =
      (Nat.card {P : Pairing color // PreservesPartition part P} : ℝ) *
        v^(Fintype.card α/2) := by
  rw [Finset.prod_mul_distrib,card_partitionPairing, Nat.cast_prod]
  by_cases hz : (∏ j, Nat.card (Pairing (fun a : PartitionFiber part j => color a.val))) = 0
  · have hzr : (∏ j, (Nat.card (Pairing (fun a : PartitionFiber part j => color a.val)) : ℝ)) = 0 := by
      exact_mod_cast hz
    rw [hzr,zero_mul,zero_mul]
  · have heven (j : J) : Even (Fintype.card (PartitionFiber part j)) := by
      have hn : Nat.card (Pairing (fun a : PartitionFiber part j => color a.val)) ≠ 0 :=
        (Finset.prod_ne_zero_iff.mp hz) j (Finset.mem_univ _)
      obtain ⟨P⟩ := (Nat.card_ne_zero.mp hn).1
      exact pairing_card_even P
    have hdouble (j : J) : Fintype.card (PartitionFiber part j) =
        2*(Fintype.card (PartitionFiber part j)/2) := by
      obtain ⟨r,hr⟩ := heven j
      omega
    have htotal : Fintype.card α = 2*(∑ j, Fintype.card (PartitionFiber part j)/2) := by
      calc
        _ = ∑ j, Fintype.card (PartitionFiber part j) := (partitionFiber_card_sum part).symm
        _ = ∑ j, 2*(Fintype.card (PartitionFiber part j)/2) := Finset.sum_congr rfl (fun j _ => hdouble j)
        _ = _ := (Finset.mul_sum _ _ _).symm
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    congr 1
    omega

end EllipsoidFitting.Graph.Wick

end

/-! ## `copy_partition` -/

section

/-!
# The partition imposed by replacing selected copies by their exact means

The selected copies have separate slot fibers; every unselected copy belongs
to one remaining fiber. Preserving this partition is equivalent to isolating
each selected copy in the original colored Wick involution.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

noncomputable local instance wickCopyPartitionPairingFintype
    {α ι : Type*} [Fintype α] (color : α → ι) : Fintype (Pairing color) :=
  Fintype.ofFinite _

noncomputable def selectedCopyPart {C : Type*} (selected : Finset C) (c : C) :
    selected ⊕ Unit :=
  if h : c ∈ selected then Sum.inl ⟨c,h⟩ else Sum.inr ()

@[simp] theorem selectedCopyPart_eq_inl {C : Type*} (selected : Finset C)
    (c : C) (s : selected) :
    selectedCopyPart selected c = Sum.inl s ↔ c = s.val := by
  classical
  by_cases hc : c ∈ selected
  · simp only [selectedCopyPart,dite_eq_left hc,Sum.inl.injEq]
    exact Subtype.ext_iff
  · simp only [selectedCopyPart,dite_eq_right hc,Sum.inr_ne_inl,false_iff]
    exact fun h => hc (h.symm ▸ s.property)

@[simp] theorem selectedCopyPart_eq_inr {C : Type*} (selected : Finset C) (c : C) :
    selectedCopyPart selected c = Sum.inr () ↔ c ∉ selected := by
  classical
  by_cases hc : c ∈ selected <;> simp [selectedCopyPart,hc]

theorem selectedCopyPart_eq_of_not_mem {C : Type*} (selected : Finset C)
    {a b : C} (ha : a ∉ selected) (hb : b ∉ selected) :
    selectedCopyPart selected a = selectedCopyPart selected b := by
  simp [selectedCopyPart,ha,hb]

def CopyIsolated {α ι C : Type*} {color : α → ι}
    (copy : α → C) (P : Pairing color) (c : C) : Prop :=
  ∀ a, copy a = c → copy (P.val a) = c

def SelectedCopiesIsolated {α ι C : Type*} {color : α → ι}
    (copy : α → C) (P : Pairing color) (selected : Finset C) : Prop :=
  ∀ c ∈ selected, CopyIsolated copy P c

theorem preserves_selectedCopyPart_iff {α ι C : Type*} {color : α → ι}
    (copy : α → C) (P : Pairing color) (selected : Finset C) :
    PreservesPartition (fun a => selectedCopyPart selected (copy a)) P ↔
      SelectedCopiesIsolated copy P selected := by
  classical
  constructor
  · intro h c hc a ha
    have hpart := h a
    have hs : selectedCopyPart selected (copy a) = Sum.inl ⟨c,hc⟩ :=
      (selectedCopyPart_eq_inl selected (copy a) ⟨c,hc⟩).2 ha
    exact (selectedCopyPart_eq_inl selected (copy (P.val a)) ⟨c,hc⟩).1
      (hpart.trans hs)
  · intro h a
    by_cases ha : copy a ∈ selected
    · have he := h (copy a) ha a rfl
      exact congrArg (selectedCopyPart selected) he
    · have hp : copy (P.val a) ∉ selected := by
        intro hm
        have hback := h (copy (P.val a)) hm (P.val a) rfl
        rw [P.property.1] at hback
        exact ha (hback.symm ▸ hm)
      exact selectedCopyPart_eq_of_not_mem selected hp ha

noncomputable def isolatedCopies {α ι C : Type*} {color : α → ι}
    [Fintype C] (copy : α → C) (P : Pairing color) : Finset C :=
  Finset.univ.filter (CopyIsolated copy P)

theorem selectedCopiesIsolated_iff_subset {α ι C : Type*} {color : α → ι}
    [Fintype C] (copy : α → C) (P : Pairing color) (selected : Finset C) :
    SelectedCopiesIsolated copy P selected ↔ selected ⊆ isolatedCopies copy P := by
  classical
  constructor
  · intro h c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h c hc⟩
  · intro h c hc
    exact (Finset.mem_filter.mp (h hc)).2

private theorem selected_powerset_filter {C : Type*} [Fintype C] (I : Finset C) :
    Finset.univ.powerset.filter (fun s : Finset C => s ⊆ I) = I.powerset := by
  classical
  ext s
  simp only [Finset.mem_filter,Finset.mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨Finset.subset_univ _,h⟩⟩

theorem sum_centering_signs {α ι C : Type*} {color : α → ι} [Fintype C]
    (copy : α → C) (P : Pairing color) :
    (∑ selected ∈ (Finset.univ : Finset C).powerset,
      if SelectedCopiesIsolated copy P selected then (-1 : ℝ)^selected.card else 0) =
      if isolatedCopies copy P = ∅ then 1 else 0 := by
  classical
  simp_rw [selectedCopiesIsolated_iff_subset]
  rw [← Finset.sum_filter,selected_powerset_filter]
  by_cases hI : isolatedCopies copy P = ∅
  · simp [hI]
  · have hZ := Finset.sum_powerset_neg_one_pow_card_of_nonempty
      (Finset.nonempty_iff_ne_empty.mpr hI)
    have hR : (∑ s ∈ (isolatedCopies copy P).powerset,(-1 : ℝ)^s.card) = 0 := by
      exact_mod_cast hZ
    simpa only [hI,ite_false] using hR

/-- The centering sum cancels every isolated copy even when pairings are
additionally restricted by a numeric-coordinate partition. -/
theorem sum_selected_pairings_eq_surviving {α ι C Q : Type*}
    [Fintype α] [Fintype C] {color : α → ι}
    (copy : α → C) (coordinate : α → Q) (weight : Pairing color → ℝ) :
    (∑ selected ∈ (Finset.univ : Finset C).powerset,(-1 : ℝ)^selected.card *
      ∑ P : Pairing color,
        if PreservesPartition coordinate P ∧ SelectedCopiesIsolated copy P selected
          then weight P else 0) =
    ∑ P : Pairing color,
      if PreservesPartition coordinate P ∧ isolatedCopies copy P = ∅
        then weight P else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hp : PreservesPartition coordinate P
  · simp only [hp,true_and]
    calc
      _ = (∑ selected ∈ (Finset.univ : Finset C).powerset,
          if SelectedCopiesIsolated copy P selected then (-1 : ℝ)^selected.card else 0) *
            weight P := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro selected _
          split_ifs <;> simp
      _ = _ := by rw [sum_centering_signs]; split_ifs <;> simp
  · simp [hp]

theorem crossing_of_no_isolated {α ι C : Type*} [Fintype C] {color : α → ι}
    (copy : α → C) (P : Pairing color) (h : isolatedCopies copy P = ∅) (c : C) :
    ∃ a, copy a = c ∧ copy (P.val a) ≠ c := by
  classical
  by_contra hn
  have hiso : CopyIsolated copy P c := by
    intro a ha
    by_contra hp
    exact hn ⟨a,ha,hp⟩
  have hm : c ∈ isolatedCopies copy P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiso⟩
  simp [h] at hm

end EllipsoidFitting.Graph.Wick

end
