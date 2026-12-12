import graph.exceptional.zero
import graph.coefficient_contraction
import graph.ideal.dyck_count
import graph.small_coefficient_word_budget

/-!
# Partial matching contraction

This module collects the following parts, each in its own section:

- `partner_propagation`: Actual partner propagation along nonexceptional coordinate edges
- `partial_matching_contraction`: Exact coefficient contraction for arbitrary partial matchings
-/

/-! ## `partner_propagation` -/

section

/-!
# Actual partner propagation along nonexceptional coordinate edges

A nonzero scalar overlap repeats every active coordinate in a second block.
If both endpoint classes have only two block appearances, this common second
block is their unique partner. Thus their appearance-block sets coincide.
No partner map or decoder consistency is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance partner_propagationFintype0 {ι : Type*} [Finite ι] (r : Setoid ι) :
    Fintype (Quotient r) := Fintype.ofFinite _

private theorem finset_eq_pair_of_card_two {α : Type*} [DecidableEq α]
    {S : Finset α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hcard : S.card = 2) : S = {a, b} := by
  have hsub : ({a, b} : Finset α) ⊆ S := by
    intro c hc
    rcases Finset.mem_insert.mp hc with h | h
    · exact h.symm ▸ ha
    · exact (Finset.mem_singleton.mp h).symm ▸ hb
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hab])).symm

/-- Membership in the actual appearance set is witnessed by an occurrence
of that quotient class in the specified block. -/
theorem mem_appearanceBlocks_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (r : Setoid ι) (block : ι → Fin k) (C : Quotient r) (i : Fin k) :
    i ∈ appearanceBlocks r block C ↔ ∃ a, block a = i ∧ Quotient.mk r a = C := by
  classical
  simp only [appearanceBlocks, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Actual Gaussian support supplies a common second block. When both
endpoint classes have two appearances, that block exhausts both sets. -/
theorem active_coordinate_common_partner {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hpos : 0 < (τ i).index b e)
    (hsq : (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩)).card = 2)
    (hci : (appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩)).card = 2) :
    ∃ j, j ≠ i ∧
      ActiveCoordinateAt p (Quotient.mk p.square ⟨i, b⟩)
        (Quotient.mk p.circle ⟨i, e⟩) j ∧
      appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) = {i, j} ∧
      appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩) = {i, j} := by
  classical
  obtain ⟨j, hji, hactive⟩ := active_coordinate_repeats d p hindex h i b e hpos
  obtain ⟨b', e', hp, hs, hc⟩ := hactive
  have hsi : i ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨i, b⟩, rfl, rfl⟩
  have hsj : j ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨j, b'⟩, rfl, hs⟩
  have hci' : i ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨i, e⟩, rfl, rfl⟩
  have hcj : j ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨j, e'⟩, rfl, hc⟩
  exact ⟨j, hji, ⟨b', e', hp, hs, hc⟩,
    finset_eq_pair_of_card_two hsi hsj hji.symm hsq,
    finset_eq_pair_of_card_two hci' hcj hji.symm hci⟩

/-- The unique partner of a square is the unique partner of every adjacent
nonexceptional circle, for the actual overlap pattern. -/
theorem active_coordinate_appearanceBlocks_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hpos : 0 < (τ i).index b e)
    (hsq : (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩)).card = 2)
    (hci : (appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩)).card = 2) :
    appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) =
      appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩) := by
  obtain ⟨j, _, _, hs, hc⟩ := active_coordinate_common_partner d p hindex h i b e hpos hsq hci
  exact hs.trans hc.symm

/-- An active edge with endpoints outside the exceptional class sets has
exactly two appearances at each endpoint; this follows from Gaussian support. -/
theorem active_coordinate_card_two_of_nonexceptional
    {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hpos : 0 < (τ i).index b e)
    (hsq : Quotient.mk p.square ⟨i, b⟩ ∉ exceptionalSquares p)
    (hci : Quotient.mk p.circle ⟨i, e⟩ ∉ exceptionalCircles p) :
    (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩)).card = 2 ∧
    (appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩)).card = 2 := by
  classical
  obtain ⟨j, hji, b', e', _, hs, hc⟩ := active_coordinate_repeats d p hindex h i b e hpos
  have hsi : i ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨i, b⟩, rfl, rfl⟩
  have hsj : j ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨j, b'⟩, rfl, hs⟩
  have hci' : i ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨i, e⟩, rfl, rfl⟩
  have hcj : j ∈ appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨j, e'⟩, rfl, hc⟩
  have hsqLo := two_le_card_of_mem_ne hsi hsj hji.symm
  have hciLo := two_le_card_of_mem_ne hci' hcj hji.symm
  have hsqHi : ¬3 ≤ (appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨i, b⟩)).card := by
    intro hn
    exact hsq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have hciHi : ¬3 ≤ (appearanceBlocks p.circle Sigma.fst
      (Quotient.mk p.circle ⟨i, e⟩)).card := by
    intro hn
    exact hci (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  omega

/-- Complete nonexceptional-edge propagation with no assumed partner map. -/
theorem active_coordinate_nonexceptional_appearanceBlocks_eq
    {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ)
    (hindex : ∀ t b e, (τ t).index b e ≤ 2) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (hpos : 0 < (τ i).index b e)
    (hsq : Quotient.mk p.square ⟨i, b⟩ ∉ exceptionalSquares p)
    (hci : Quotient.mk p.circle ⟨i, e⟩ ∉ exceptionalCircles p) :
    appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) =
      appearanceBlocks p.circle Sigma.fst (Quotient.mk p.circle ⟨i, e⟩) := by
  obtain ⟨hs, hc⟩ := active_coordinate_card_two_of_nonexceptional d p hindex h i b e hpos hsq hci
  exact active_coordinate_appearanceBlocks_eq d p hindex h i b e hpos hs hc

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `partial_matching_contraction` -/

section

/-!
# Exact coefficient contraction for arbitrary partial matchings

A fixed disjoint partition into pairs and unpaired positions contracts each
actual covariance kernel to one variance factor. Unpaired positions retain
exactly their own coefficient powers. No lower bound of one on the variance
is used. This is coefficient algebra; it does not factor a general nonideal
overlap weight or assume a high-moment decoder.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

/-- A word split into its paired entries and its remaining entries. -/
def partialMatchingWordEquiv {I P U : Type*}
    (e : (P × Fin 2) ⊕ U ≃ I) (T : Type*) :
    (I → T) ≃ (P → T × T) × (U → T) :=
  (Equiv.arrowCongr e.symm (Equiv.refl T)).trans
    ((Equiv.sumArrowEquivProdArrow (P × Fin 2) U T).trans
      (Equiv.prodCongr
        ((Equiv.curry P (Fin 2) T).trans
          (Equiv.arrowCongr (Equiv.refl P) (finTwoArrowEquiv T)))
        (Equiv.refl (U → T))))

@[simp] theorem partialMatchingWordEquiv_zero {I P U T : Type*}
    (e : (P × Fin 2) ⊕ U ≃ I) (ts : I → T) (p : P) :
    ((partialMatchingWordEquiv e T ts).1 p).1 = ts (e (.inl (p, 0))) := rfl

@[simp] theorem partialMatchingWordEquiv_one {I P U T : Type*}
    (e : (P × Fin 2) ⊕ U ≃ I) (ts : I → T) (p : P) :
    ((partialMatchingWordEquiv e T ts).1 p).2 = ts (e (.inl (p, 1))) := rfl

@[simp] theorem partialMatchingWordEquiv_unpaired {I P U T : Type*}
    (e : (P × Fin 2) ⊕ U ≃ I) (ts : I → T) (u : U) :
    (partialMatchingWordEquiv e T ts).2 u = ts (e (.inr u)) := rfl

theorem coefficient_prod_partialMatching {I P U T : Type*}
    [Fintype I] [Fintype P] [Fintype U]
    (e : (P × Fin 2) ⊕ U ≃ I) (c : T → ℝ) (ts : I → T) :
    (∏ i, c (ts i)) =
      (∏ p, c (ts (e (.inl (p, 0)))) * c (ts (e (.inl (p, 1))))) *
        ∏ u, c (ts (e (.inr u))) := by
  have hh := e.prod_comp (fun i => c (ts i))
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type] at hh
  simp only [Fin.prod_univ_two] at hh
  exact hh.symm

private theorem partialMatching_sum_function_prod {J T : Type*}
    [Fintype J] [Fintype T] (w : T → ℝ) :
    (∑ ts : J → T, ∏ j, w (ts j)) = (∑ t, w t) ^ Fintype.card J := by
  classical
  calc
    _ = ∏ _j : J, ∑ t : T, w t := (Fintype.prod_sum (fun _j : J => w)).symm
    _ = _ := by simp

/-- Exact arbitrary partial-matching contraction. In particular the powers
of the pair mass are not increased when that mass is below one. -/
theorem sum_coefficient_partial_matching_contraction {I P U T : Type*}
    [Fintype I] [Fintype P] [Fintype U] [Fintype T]
    (e : (P × Fin 2) ⊕ U ≃ I) (c : T → ℝ) (K : T → T → ℝ) :
    (∑ ts : I → T, (∏ i, c (ts i)) *
      ∏ p, K (ts (e (.inl (p, 0)))) (ts (e (.inl (p, 1))))) =
      (∑ a : T, ∑ b : T, c a * c b * K a b) ^ Fintype.card P *
        (∑ a : T, c a) ^ Fintype.card U := by
  classical
  calc
    _ = ∑ w : (P → T × T) × (U → T),
        (∏ p, c (w.1 p).1 * c (w.1 p).2 * K (w.1 p).1 (w.1 p).2) *
          ∏ u, c (w.2 u) := by
      apply Fintype.sum_equiv (partialMatchingWordEquiv e T)
      intro ts
      rw [coefficient_prod_partialMatching e c ts]
      simp only [partialMatchingWordEquiv_zero, partialMatchingWordEquiv_one,
        partialMatchingWordEquiv_unpaired, Finset.prod_mul_distrib]
      ring
    _ = (∑ w : P → T × T,
        ∏ p, c (w p).1 * c (w p).2 * K (w p).1 (w p).2) *
          ∑ w : U → T, ∏ u, c (w u) := by
      rw [Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun w : P → T × T =>
          ∏ p, c (w p).1 * c (w p).2 * K (w p).1 (w p).2)
        (fun w : U → T => ∏ u, c (w u))).symm
    _ = _ := by
      rw [partialMatching_sum_function_prod
        (J := P) (fun x : T × T => c x.1 * c x.2 * K x.1 x.2),
        partialMatching_sum_function_prod (J := U) c]
      simp only [Fintype.sum_prod_type]

/-- The kernel here is the actual Hermite/graph covariance weight, with all
boundary-preserving isomorphism multiplicities already included. -/
theorem sum_coefficient_partial_matching_variance {I P U T : Type*}
    [Fintype I] [Fintype P] [Fintype U] [Fintype T]
    (e : (P × Fin 2) ⊕ U ≃ I) (γ : ℝ) (tree : T → DerivationTree) (c : T → ℝ) :
    (∑ ts : I → T, (∏ i, c (ts i)) *
      ∏ p, Cactus.leadingCovariance γ
        (tree (ts (e (.inl (p, 0))))) (tree (ts (e (.inl (p, 1)))))) =
      familyLeadingVariance γ tree c ^ Fintype.card P *
        (∑ a : T, c a) ^ Fintype.card U := by
  simpa only [familyLeadingVariance] using sum_coefficient_partial_matching_contraction
    e c (fun a b => Cactus.leadingCovariance γ (tree a) (tree b))

private theorem partialMatching_abs_support_variance (γ : ℝ)
    (f : DerivationTree →₀ ℝ) (hf : NonnegativeMoments.Separated f) :
    familyLeadingVariance γ (fun t : f.support => t.val) (fun t => |f t.val|) =
      leadingVariance γ f := by
  classical
  unfold familyLeadingVariance
  calc
    _ = ∑ t : f.support, ∑ u ∈ f.support,
        |f t.val| * |f u| * Cactus.leadingCovariance γ t.val u := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_coe_sort f.support
        (fun u => |f t.val| * |f u| * Cactus.leadingCovariance γ t.val u)
    _ = ∑ t ∈ f.support, ∑ u ∈ f.support,
        |f t| * |f u| * Cactus.leadingCovariance γ t u :=
      Finset.sum_coe_sort f.support
        (fun t => ∑ u ∈ f.support, |f t| * |f u| * Cactus.leadingCovariance γ t u)
    _ = leadingVariance γ (NonnegativeMoments.absolute f) := by
      simp only [leadingVariance, NonnegativeMoments.absolute_support,
        NonnegativeMoments.absolute_apply]
    _ = leadingVariance γ f := NonnegativeMoments.absolute_variance hf γ

/-- After graph-class collection, absolute coefficients contract to the
original signed variance. Unpaired positions contribute exactly their L1
power. Neither normalization nor a comparison of variance with one is used. -/
theorem sum_abs_coefficient_partial_matching_variance {I P U : Type*}
    [Fintype I] [Fintype P] [Fintype U]
    (e : (P × Fin 2) ⊕ U ≃ I) (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (hf : NonnegativeMoments.Separated f) :
    (∑ ts : I → f.support, (∏ i, |f (ts i).val|) *
      ∏ p, Cactus.leadingCovariance γ
        (ts (e (.inl (p, 0)))).val (ts (e (.inl (p, 1)))).val) =
      leadingVariance γ f ^ Fintype.card P *
        finiteCoefficientL1 f ^ Fintype.card U := by
  have hL : (∑ a : f.support, |f a.val|) = finiteCoefficientL1 f := by
    exact Finset.sum_coe_sort f.support (fun t => |f t|)
  rw [sum_coefficient_partial_matching_variance e γ
    (fun t : f.support => t.val) (fun t => |f t.val|),
    partialMatching_abs_support_variance γ f hf, hL]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
