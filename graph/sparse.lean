import graph.nonadjacent_peak_gap
import graph.overlap.dimension_bound
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Vector
import graph.core.circle
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Sparse

This module collects the following parts, each in its own section:

- `step_word_count`: Full step words cost one leading bit per block and sparse middle tags
- `fr_word_alphabet`: A common finite full-step alphabet at a fixed actual deficit
- `anchor_count`: Counting literal sparse supports with one reference at each source
-/

/-! ## `step_word_count` -/

section

/-!
# Full step words cost one leading bit per block and sparse middle tags

For a nonzero encoded overlap, F and R are disjoint. A full step word is
therefore recovered from its F bits and its S positions. Padded sorted
middle-position vectors use no independent length record. At deficit delta
this costs at most 2^k times (k+1)^(2delta).
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev BoundedStepSet (k s : ℕ) := {S : Finset (Fin k) // S.card ≤ s}

noncomputable def boundedStepSetCode {k s : ℕ} (S : BoundedStepSet k s) :
    List.Vector (Option (Fin k)) s := by
  refine ⟨(S.val.sort (· ≤ ·)).map some ++ List.replicate (s-S.val.card) none,?_⟩
  simp only [List.length_append,List.length_map,Finset.length_sort,List.length_replicate]
  omega

theorem boundedStepSetCode_decode {k s : ℕ} (S : BoundedStepSet k s) :
    ((boundedStepSetCode S).val.filterMap id).toFinset = S.val := by
  simp [boundedStepSetCode,List.filterMap_append,List.filterMap_map]

theorem boundedStepSetCode_injective (k s : ℕ) :
    Function.Injective (boundedStepSetCode (k := k) (s := s)) := by
  intro S T h
  apply Subtype.ext
  have hh := congrArg (fun v : List.Vector (Option (Fin k)) s =>
    (v.val.filterMap id).toFinset) h
  simpa only [boundedStepSetCode_decode] using hh

theorem card_boundedStepSet_le (k s : ℕ) :
    Nat.card (BoundedStepSet k s) ≤ (k+1)^s := by
  have hc := Nat.card_le_card_of_injective (boundedStepSetCode (k := k) (s := s))
    (boundedStepSetCode_injective k s)
  have hv : Nat.card (List.Vector (Option (Fin k)) s) = (k+1)^s := by
    rw [Nat.card_congr (Equiv.vectorEquivFin (Option (Fin k)) s)]
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  exact hc.trans_eq hv

noncomputable def middleStepPositions {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) := Finset.univ.filter (MiddleBlockStep p)

/-- One F-bit word and the literal sparse S positions determine both step
bits, including across genuinely different tree words. -/
theorem blockFRWord_eq_of_first_and_middle {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (q : TraceOverlapPattern (fun i => (Cactus.encode (us i)).toShape))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hS : middleStepPositions p = middleStepPositions q) : blockFRWord p = blockFRWord q := by
  have hmiddle (i : Fin k) : MiddleBlockStep p i ↔ MiddleBlockStep q i := by
    have hh := Finset.ext_iff.mp hS i
    simpa only [middleStepPositions,Finset.mem_filter,Finset.mem_univ,true_and] using hh
  have hR (i : Fin k) : LastBlockStep p i ↔ LastBlockStep q i := by
    constructor
    · intro hr
      rcases blockStep_trichotomy q i with hf | hr' | hs
      · exact False.elim (encoded_first_last_disjoint ts d p hp i ⟨(hF i).mpr hf,hr⟩)
      · exact hr'
      · exact False.elim (((hmiddle i).mpr hs).2 hr)
    · intro hr
      rcases blockStep_trichotomy p i with hf | hr' | hs
      · exact False.elim (encoded_first_last_disjoint us d q hq i ⟨(hF i).mp hf,hr⟩)
      · exact hr'
      · exact False.elim (((hmiddle i).mp hs).2 hr)
  funext i
  exact Prod.ext (decide_eq_decide.mpr (hF i)) (decide_eq_decide.mpr (hR i))

/-- The full leading word factor is explicit; sparse exceptional positions
are charged only to the dimension deficit. -/
theorem card_step_word_alphabet_le (k δ : ℕ) :
    Nat.card ((Fin k → Bool) × BoundedStepSet k (2*δ)) ≤
      2^k * (k+1)^(2*δ) := by
  rw [Nat.card_prod]
  have hc : Nat.card (Fin k → Bool) = 2^k := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [hc]
  exact Nat.mul_le_mul_left _ (card_boundedStepSet_le k (2*δ))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `fr_word_alphabet` -/

section

/-! # A common finite full-step alphabet at a fixed actual deficit -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def frWordOfFirstMiddle {k : ℕ} (F : Fin k → Bool) (S : Finset (Fin k)) :
    (Fin k → Bool × Bool) := fun i => (F i,!F i && !decide (i ∈ S))

noncomputable def sparseFRWords (k δ : ℕ) : Finset ((Fin k → Bool × Bool)) :=
  Finset.univ.image (fun z : (Fin k → Bool) × BoundedStepSet k (2*δ) =>
    frWordOfFirstMiddle z.1 z.2.val)

theorem sparseFRWords_card_le (k δ : ℕ) :
    (sparseFRWords k δ).card ≤ 2^k*(k+1)^(2*δ) := by
  calc
    _ ≤ Fintype.card ((Fin k → Bool) × BoundedStepSet k (2*δ)) :=
      (Finset.card_image_le).trans_eq (Finset.card_univ)
    _ = Nat.card ((Fin k → Bool) × BoundedStepSet k (2*δ)) :=
      (Nat.card_eq_fintype_card).symm
    _ ≤ _ := card_step_word_alphabet_le k δ

theorem frWordOfFirstMiddle_actual {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (hp : overlapMoment d p ≠ 0) :
    frWordOfFirstMiddle (fun i => decide (FirstBlockStep p i)) (middleStepPositions p) =
      blockFRWord p := by
  funext i
  apply Prod.ext
  · rfl
  by_cases hF : FirstBlockStep p i
  · have hR : ¬LastBlockStep p i := fun h => encoded_first_last_disjoint ts d p hp i ⟨hF,h⟩
    simp [frWordOfFirstMiddle,blockFRWord,hF,hR]
  · by_cases hR : LastBlockStep p i
    · have hS : i ∉ middleStepPositions p := by
        simp [middleStepPositions,MiddleBlockStep,hR]
      simp [frWordOfFirstMiddle,blockFRWord,hF,hR,hS]
    · have hS : i ∈ middleStepPositions p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hF,hR⟩⟩
      simp [frWordOfFirstMiddle,blockFRWord,hF,hR,hS]

theorem blockFRWord_mem_sparseFRWords {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (hp : overlapMoment d p ≠ 0) :
    blockFRWord p ∈ sparseFRWords k (dimensionDeficit ts p).toNat := by
  have hc : (middleStepPositions p).card ≤ 2*(dimensionDeficit ts p).toNat := by
    have hs := middleStepCount_le_twice_deficit ts d p hp
    have hnonneg := dimensionDeficit_nonneg ts d p hp
    have hcast := Int.toNat_of_nonneg hnonneg
    change ((middleStepPositions p).card : ℤ) ≤ 2*dimensionDeficit ts p at hs
    omega
  exact Finset.mem_image.mpr
    ⟨((fun i => decide (FirstBlockStep p i)),⟨middleStepPositions p,hc⟩),Finset.mem_univ _,
      frWordOfFirstMiddle_actual ts d p hp⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `anchor_count` -/

section

/-!
# Counting literal sparse supports with one reference at each source

A support of at most `r` physical nodes and one ambient reference per
support node is polynomial-size data. Its alphabet is bounded by
`(r+1) * max(1,N)^(2*r)`, where `N` is the ambient node count.
This counts the support and its references together; no Boolean relation
row over all ambient nodes is stored.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev ExactAnchorRecord (α : Type*) (j : ℕ) :=
  Σ s : {s : Finset α // s.card = j}, (s.val → α)

abbrev SparseAnchorRecord (α : Type*) (r : ℕ) :=
  Σ s : {s : Finset α // s.card ≤ r}, (s.val → α)

theorem exactAnchorRecord_card (α : Type*) [Fintype α] (j : ℕ) :
    Fintype.card (ExactAnchorRecord α j) =
      (Fintype.card α).choose j * (Fintype.card α) ^ j := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _s : {s : Finset α // s.card = j}, (Fintype.card α) ^ j := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [Fintype.card_fun, Fintype.card_coe, s.property]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_finset_len, smul_eq_mul]

/-- Splitting by the support size adds only `r+1` strata. -/
noncomputable def sparseAnchorRecordEquiv (α : Type*) (r : ℕ) :
    SparseAnchorRecord α r ≃ Σ j : Fin (r + 1), ExactAnchorRecord α j.val where
  toFun x := ⟨⟨x.1.val.card, by have h := x.1.property; omega⟩,
    ⟨⟨x.1.val, rfl⟩, x.2⟩⟩
  invFun x := ⟨⟨x.2.1.val, by
    have h := x.1.isLt
    rw [x.2.1.property]
    omega⟩, x.2.2⟩
  left_inv := by rintro ⟨⟨s, hs⟩, f⟩; rfl
  right_inv := by
    rintro ⟨⟨j, hj⟩, ⟨⟨s, hs⟩, f⟩⟩
    dsimp at hs
    subst j
    rfl

theorem sparseAnchorRecord_card (α : Type*) [Fintype α] (r : ℕ) :
    Fintype.card (SparseAnchorRecord α r) =
      ∑ j : Fin (r + 1), (Fintype.card α).choose j.val * (Fintype.card α) ^ j.val := by
  rw [Fintype.card_congr (sparseAnchorRecordEquiv α r), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact exactAnchorRecord_card α j.val

/-- This bound remains valid for the empty ambient type, including `r=0`. -/
theorem sparseAnchorRecord_card_le (α : Type*) [Fintype α] (r : ℕ) :
    Fintype.card (SparseAnchorRecord α r) ≤
      (r + 1) * (max 1 (Fintype.card α)) ^ (2 * r) := by
  rw [sparseAnchorRecord_card]
  let B := max 1 (Fintype.card α)
  have hB : 1 ≤ B := le_max_left _ _
  have hN : Fintype.card α ≤ B := le_max_right _ _
  calc
    _ ≤ ∑ _j : Fin (r + 1), B ^ (2 * r) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : j.val ≤ r := by have h := j.isLt; omega
      calc
        _ ≤ (Fintype.card α) ^ j.val * (Fintype.card α) ^ j.val :=
          Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
        _ = (Fintype.card α) ^ (2 * j.val) := by rw [two_mul, pow_add]
        _ ≤ B ^ (2 * j.val) := Nat.pow_le_pow_left hN _
        _ ≤ B ^ (2 * r) := Nat.pow_le_pow_right hB (Nat.mul_le_mul_left 2 hj)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, B]

/-- The same bound through `Nat.card`, so specializing a large physical
alphabet does not require comparing concrete enumeration instances. -/
theorem sparseAnchorRecord_natCard_le (α : Type*) [Fintype α] (r : ℕ) :
    Nat.card (SparseAnchorRecord α r) ≤
      (r + 1) * (max 1 (Nat.card α)) ^ (2 * r) := by
  simpa only [Nat.card_eq_fintype_card] using sparseAnchorRecord_card_le α r

namespace CorePhysical

/-- Literal expanded-circle-cut metadata has a deficit-sized support. -/
theorem greedy_core_expandedCircleCuts_card_le_thirty_deficit_add_six {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    ((expandedCircleCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W).card : ℤ) ≤
      30 * dimensionDeficit ts p + 6 := by
  have hc := greedy_core_cuts_card_le_ten_deficit_add_two ts d p h
  have he := expandedCircleCuts_card_le_three_cuts
    (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W
  have heInt : ((expandedCircleCuts
      (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W).card : ℤ) ≤
      3 * ((cuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
        (greedyActualPeakCore d k ts p h).pattern).card : ℤ) := by exact_mod_cast he
  omega

theorem greedy_core_expandedCircleCuts_card_le_thirty_six_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hδ : 0 < dimensionDeficit ts p)
    (W : OverlapWickWitness (greedyActualPeakCore d k ts p h).pattern) :
    (expandedCircleCuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i)) W).card ≤
      36 * (dimensionDeficit ts p).toNat := by
  have he := greedy_core_expandedCircleCuts_card_le_thirty_deficit_add_six ts d p h W
  have hδnat : ((dimensionDeficit ts p).toNat : ℤ) = dimensionDeficit ts p :=
    Int.toNat_of_nonneg (by omega)
  omega

end CorePhysical
end EllipsoidFitting.Graph.OriginalEstimatesProof

end
