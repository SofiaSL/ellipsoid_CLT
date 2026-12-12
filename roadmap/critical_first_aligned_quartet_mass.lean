import roadmap.critical_first_sparse_pair_count
import roadmap.critical_first_dense_copy_extension

/-! # Summing the three tree matchings in a row-sharing quartet

The dense mode matches the two trees within each copy. The sparse mode
matches across copies in either order. Summing any of these perfect
matchings against the four original tree amplitudes gives the same
square of the two-tree mass. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape VerticalTailVariance
open private pair_mass from roadmap.critical_first_dense_copy_extension
open private treeIso from roadmap.critical_first_minimum_orbits
open private normTree from roadmap.critical_first_reciprocal_kernel

/-- Dense and sparse partners together give all three perfect matchings
of the four trees in the two copies. -/
noncomputable def firstAlignedQuartetCapacity (s t : CopyTrees) : ℕ :=
  Fintype.card (treeIso (s 0) (s 1)) * Fintype.card (treeIso (t 0) (t 1)) + firstSparsePairCapacity s t

private theorem perms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {Equiv.refl _, Equiv.swap 0 1} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_pair (by decide),Fintype.card_perm,Fintype.card_fin]
  rfl

theorem first_aligned_quartet_capacity_expansion (s t : CopyTrees) :
    firstAlignedQuartetCapacity s t =
      Fintype.card (treeIso (s 0) (s 1)) * Fintype.card (treeIso (t 0) (t 1)) +
      Fintype.card (treeIso (s 0) (t 0)) * Fintype.card (treeIso (s 1) (t 1)) +
      Fintype.card (treeIso (s 0) (t 1)) * Fintype.card (treeIso (s 1) (t 0)) := by
  unfold firstAlignedQuartetCapacity firstSparsePairCapacity
  rw [perms,Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two,treeIso,Nat.add_assoc,←Nat.card_eq_fintype_card]
  congr! 5 <;> exact Nat.card_eq_fintype_card.symm

private theorem ordered_quartet_sum {α : Type*} [Fintype α] (K : α → α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, (K a b*K c d + K a c*K b d + K a d*K b c)) =
      3*(∑ a : α, ∑ b : α, K a b)^2 := by
  let h := ∑ a : α,∑ b : α,K a b
  have grouped : (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,K a b*K c d) = h^2 := by
    simp_rw [←Finset.mul_sum]
    simp_rw [←Finset.sum_mul]
    exact (sq h).symm
  have crossed : (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, K a c*K b d) = h^2 := by
    convert grouped using 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have reversed : (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, K a d*K b c) = h^2 := by
    convert crossed using 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  rw [grouped,crossed,reversed]
  change h^2+h^2+h^2=3*h^2
  ring

/-- Four supported tree amplitudes summed against the local row-sharing
capacity cost at most three squares of the ordered mass. -/
theorem first_aligned_quartet_mass {f : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    let A := fun x : FirstTreePair f => firstTreeAmplitude γ f x.1.val*firstTreeAmplitude γ f x.2.val
    (∑ x, ∑ y, A x*A y*firstAlignedQuartetCapacity (firstCopyTreesOfPair x) (firstCopyTreesOfPair y)) ≤
      3*(orderedMass γ f)^2 := by
  intro A
  let a (x : f.support) := firstTreeAmplitude γ f x.val
  let K (x y : f.support) := a x*a y * Fintype.card (treeIso x.val y.val)
  have hm : (∑ x, ∑ y, K x y) ≤ orderedMass γ f := pair_mass hγ hf
  have nonneg : 0 ≤ ∑ x, ∑ y, K x y := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    dsimp [K,a,firstTreeAmplitude,normTree]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg hm 2) (by norm_num : (0:ℝ) ≤ 3))
  rw [←ordered_quartet_sum K]
  apply le_of_eq
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [first_aligned_quartet_capacity_expansion,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  dsimp [A,K,a,firstCopyTreesOfPair]
  simp_rw [←Nat.card_eq_fintype_card]
  ring_nf
  congr! 12 <;> exact Nat.card_eq_fintype_card.symm

end EllipsoidFitting.Roadmap.ShortCollision
