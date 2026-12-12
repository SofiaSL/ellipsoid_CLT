import graph.wick.copy_partition
import graph.trace.overlap
import graph.wick.matching_edge_chart
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Seeded quartic row map count

This module collects the following parts, each in its own section:

- `hermite_partition_moments`: Actual Gaussian moments of original Hermite factors grouped into copies
- `seeded_quartic_row_map_count`: One entering mate leaves two genuine quartic-row maps
-/

/-! ## `hermite_partition_moments` -/

section

/-!
# Actual Gaussian moments of original Hermite factors grouped into copies

Every factor keeps its original color and every slot keeps its original
numeric coordinate. Replacing groups by independent expectations is an
exact partition restriction on the genuine colored involutions.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.Wick

theorem fiberCount_factor_partition {α ι J : Type*} [Fintype α]
    (color : α → ι) (part : ι → J) (j : J) (i : ι) :
    fiberCount (fun a : PartitionFiber (fun a => part (color a)) j => color a.val) i =
      if part i = j then fiberCount color i else 0 := by
  classical
  by_cases hi : part i = j
  · let E : {a : PartitionFiber (fun a => part (color a)) j // color a.val = i} ≃
        {a : α // color a = i} := {
      toFun := fun a => ⟨a.val.val,a.property⟩
      invFun := fun a => ⟨⟨a.val,(congrArg part a.property).trans hi⟩,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    simpa only [fiberCount,hi,ite_true] using Fintype.card_congr E
  · have : IsEmpty {a : PartitionFiber (fun a => part (color a)) j // color a.val = i} :=
      ⟨fun a => hi ((congrArg part a.property).symm.trans a.val.property)⟩
    simp only [fiberCount,Fintype.card_eq_zero,hi,ite_false]

theorem hermiteProduct_factor_partition {α ι J : Type*} [Fintype α] [Fintype ι]
    (d : ℕ) (color : α → ι) (part : ι → J) (j : J) :
    hermiteProduct d (fun a : PartitionFiber (fun a => part (color a)) j => color a.val) =
      ∏ i, if part i = j then sampleHermite d (fiberCount color i) else 1 := by
  classical
  unfold hermiteProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [fiberCount_factor_partition]
  split_ifs <;> simp

/-- A product of the original Hermite factors belonging to one copy, at
their original numeric Gaussian coordinates. -/
noncomputable def hermiteCopyProduct {α ι C : Type*} [Fintype α] [Fintype ι]
    {d m : ℕ} (color : α → ι) (coordinate : ι → Fin m × Fin d)
    (copy : ι → C) (c : C) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ i, if copy i = c then (sampleHermite d (fiberCount color i)).eval
    (v (coordinate i).1 (coordinate i).2) else 1

/-- Coordinate factorization of an actual copy moment, on original slots.
The second partition coordinate records the copy; the first records the
numeric sample coordinate, including all label coincidences. -/
theorem integral_hermiteCopyProduct {α ι C : Type*} [Fintype α] [Fintype ι]
    {d m : ℕ} (color : α → ι) (coordinate : ι → Fin m × Fin d)
    (copy : ι → C) (c : C) :
    (∫ v : Fin m → Fin d → ℝ,hermiteCopyProduct color coordinate copy c v
      ∂gaussianSample d m) =
    ∏ q : Fin m × Fin d, gaussianIntegral (d : ℝ≥0)⁻¹
      (hermiteProduct d
        (fun a : PartitionFiber (fun a => (coordinate (color a),copy (color a)))
          (q,c) => color a.val)) := by
  classical
  calc
    _ = ∏ q : Fin m × Fin d, ∫ x : ℝ,
        ∏ i,if coordinate i = q then
          (if copy i = c then (sampleHermite d (fiberCount color i)).eval x else 1)
          else 1 ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
      simpa only [hermiteCopyProduct,Function.Embedding.refl_apply] using
        (TraceWords.integral_partitioned_product coordinate (Function.Embedding.refl _)
          (fun i x => if copy i = c then
            (sampleHermite d (fiberCount color i)).eval x else 1))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro q _
      calc
        _ = gaussianIntegral (d : ℝ≥0)⁻¹
            (∏ i,if (coordinate i,copy i) = (q,c) then
              sampleHermite d (fiberCount color i) else 1) := by
          unfold gaussianIntegral
          apply integral_congr_ae
          filter_upwards [] with x
          rw [eval_prod]
          apply Finset.prod_congr rfl
          intro i _
          by_cases hq : coordinate i = q <;> by_cases hc : copy i = c <;>
            simp [hq,hc]
        _ = _ := by
          apply congrArg (gaussianIntegral (d : ℝ≥0)⁻¹)
          convert (hermiteProduct_factor_partition d color
            (fun i => (coordinate i,copy i)) (q,c)).symm using 1 <;> congr!

/-- The product of independently taken copy expectations is precisely the
weighted number of full original-slot pairings preserving both numeric
coordinates and copy labels. There is no factorization premise. -/
theorem prod_integral_hermiteCopyProduct {α ι C : Type*} [Fintype α] [Fintype ι]
    [Fintype C] {d m : ℕ} (color : α → ι)
    (coordinate : ι → Fin m × Fin d) (copy : ι → C) :
    (∏ c : C, ∫ v : Fin m → Fin d → ℝ,hermiteCopyProduct color coordinate copy c v
      ∂gaussianSample d m) =
    (Nat.card {P : Pairing color //
      PreservesPartition (fun a => (coordinate (color a),copy (color a))) P} : ℝ) *
        (d : ℝ)⁻¹^(Fintype.card α/2) := by
  classical
  simp_rw [integral_hermiteCopyProduct]
  calc
    _ = ∏ qc : (Fin m × Fin d) × C, gaussianIntegral (d : ℝ≥0)⁻¹
        (hermiteProduct d (fun a : PartitionFiber
          (fun a => (coordinate (color a),copy (color a))) qc => color a.val)) :=
      (Fintype.prod_prod_type_right (fun qc : (Fin m × Fin d) × C =>
        gaussianIntegral (d : ℝ≥0)⁻¹ (hermiteProduct d
          (fun a : PartitionFiber (fun a => (coordinate (color a),copy (color a)))
            qc => color a.val)))).symm
    _ = _ := by
      simp_rw [gaussianIntegral_hermiteProduct]
      convert (weighted_partitionPairing color
        (fun a => (coordinate (color a),copy (color a))) ((d : ℝ)⁻¹)) using 1; congr!

theorem hermiteCopyProduct_isPolyFn {α ι C : Type*} [Fintype α] [Fintype ι]
    {d m : ℕ} (color : α → ι) (coordinate : ι → Fin m × Fin d)
    (copy : ι → C) (c : C) :
    IsPolyFn (hermiteCopyProduct color coordinate copy c) := by
  classical
  unfold hermiteCopyProduct
  apply IsPolyFn.prod
  intro i _
  by_cases hi : copy i = c
  · simp only [hi,ite_true]
    simp_rw [Polynomial.eval_eq_sum_range]
    apply IsPolyFn.sum
    intro n _
    exact ((IsPolyFn.coord (coordinate i).1 (coordinate i).2).pow n).smul _
  · simp only [hi,ite_false]
    exact IsPolyFn.const _

/-- Multiplying copy pieces does not duplicate the factors: each original
Hermite factor is retained exactly when its copy belongs to the selection. -/
theorem prod_hermiteCopyProduct {α ι C : Type*} [Fintype α] [Fintype ι]
    {d m : ℕ} (color : α → ι) (coordinate : ι → Fin m × Fin d)
    (copy : ι → C) (copies : Finset C) (v : Fin m → Fin d → ℝ) :
    (∏ c ∈ copies,hermiteCopyProduct color coordinate copy c v) =
      ∏ i, if copy i ∈ copies then (sampleHermite d (fiberCount color i)).eval
        (v (coordinate i).1 (coordinate i).2) else 1 := by
  classical
  unfold hermiteCopyProduct
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  exact Finset.prod_ite_eq copies (copy i) (fun _ =>
    (sampleHermite d (fiberCount color i)).eval (v (coordinate i).1 (coordinate i).2))

end EllipsoidFitting.Graph.Wick

end

/-! ## `seeded_quartic_row_map_count` -/

section

/-! # One entering mate leaves two genuine quartic-row maps

A row map intertwines its literal two endpoint-pair involutions. Once one
original port image is fixed, the opposite endpoint has exactly one
remaining target endpoint and at most two port orientations. This counts
a row-pair map once; the inverse map is already determined.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges

abbrev QuarticRowPort:=Fin 2×Fin 2

def quarticRowPortFlip (x : QuarticRowPort) : QuarticRowPort:=(x.1,x.2.rev)

@[simp] theorem quarticRowPortFlip_zero (e : Fin 2) : quarticRowPortFlip (e,0)=(e,1):=rfl
@[simp] theorem quarticRowPortFlip_one (e : Fin 2) : quarticRowPortFlip (e,1)=(e,0):=rfl

private theorem rowPort_eq_or_flip_of_fst_eq (x y : QuarticRowPort) (h : x.1=y.1) :
    x=y ∨x=quarticRowPortFlip y:=by
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  change a=b at h
  subst b
  fin_cases u <;> fin_cases v <;> simp [quarticRowPortFlip]

private theorem other_fin_two_eq (a b c : Fin 2) (hb : b≠a) (hc : c≠a) : b=c:=by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

 theorem quarticRowMap_opposite_endpoint_ne (f : Equiv.Perm QuarticRowPort)
    (hf : ∀x,f (quarticRowPortFlip x)=quarticRowPortFlip (f x)) :
    (f (1,0)).1≠(f (0,0)).1:=by
  intro h
  rcases rowPort_eq_or_flip_of_fst_eq (f (1,0)) (f (0,0)) h with he|he
  · have hh:=f.injective he
    exact (by decide : ((1,0) : QuarticRowPort)≠(0,0)) hh
  · have hh : f (1,0)=f (0,1):=he.trans (hf (0,0)).symm
    have hn:=f.injective hh
    exact (by decide : ((1,0) : QuarticRowPort)≠(0,1)) hn

 theorem quarticRowMap_ext_of_seed_bit (f g : Equiv.Perm QuarticRowPort)
    (hf : ∀x,f (quarticRowPortFlip x)=quarticRowPortFlip (f x))
    (hg : ∀x,g (quarticRowPortFlip x)=quarticRowPortFlip (g x))
    (hseed : f (0,0)=g (0,0)) (hbit : (f (1,0)).2=(g (1,0)).2) : f=g:=by
  have hnf:=quarticRowMap_opposite_endpoint_ne f hf
  have hng:=quarticRowMap_opposite_endpoint_ne g hg
  have he : (f (1,0)).1=(g (1,0)).1:=by
    apply other_fin_two_eq (f (0,0)).1 _ _ hnf
    rw [congrArg Prod.fst hseed]
    exact hng
  have hother : f (1,0)=g (1,0):=Prod.ext he hbit
  have hf0:=hf (0,0)
  have hg0:=hg (0,0)
  have hf1:=hf (1,0)
  have hg1:=hg (1,0)
  apply Equiv.ext
  rintro ⟨e,u⟩
  fin_cases e <;> fin_cases u
  · exact hseed
  · exact hf0.trans ((congrArg quarticRowPortFlip hseed).trans hg0.symm)
  · exact hother
  · exact hf1.trans ((congrArg quarticRowPortFlip hother).trans hg1.symm)

def SeededQuarticRowMap (y : QuarticRowPort):=
  {f : Equiv.Perm QuarticRowPort //
    (∀x,f (quarticRowPortFlip x)=quarticRowPortFlip (f x)) ∧f (0,0)=y}

def seededQuarticRowMapBit {y : QuarticRowPort} (f : SeededQuarticRowMap y) : Fin 2:=
  (f.val (1,0)).2

 theorem seededQuarticRowMapBit_injective (y : QuarticRowPort) :
    Function.Injective (seededQuarticRowMapBit (y:=y)):=by
  intro f g h
  apply Subtype.ext
  exact quarticRowMap_ext_of_seed_bit f.val g.val f.property.1 g.property.1
    (f.property.2.trans g.property.2.symm) h

 theorem seededQuarticRowMap_card_le_two (y : QuarticRowPort) :
    Nat.card (SeededQuarticRowMap y)≤2:=by
  have h:=Nat.card_le_card_of_injective (seededQuarticRowMapBit (y:=y))
    (seededQuarticRowMapBit_injective y)
  simpa only [Nat.card_fin] using h

end EllipsoidFitting.Graph.MatchingEdges

end
