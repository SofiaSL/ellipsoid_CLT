import graph.tree.completeness

/-!
# Universal squared coefficient mass and omitted size tail

Every finite collection of nonzero universal coefficients embeds into one
finite-height tree family. Consequently the uniform finite-height branching
bounds control the squared mass of all omitted derivations, not only the
first-exit boundary: the omitted mass is summable and bounded by any uniform
finite-height tail bound. Every finite selection has squared mass at most one
below criticality; in particular so does the retained expansion
(`retained_squared_mass_le_one`).
-/

open Filter Topology Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative

namespace BoundedTree

/-- The entire bounded tree family has probability mass at most one. -/
theorem sum_weight_le_one {D L : ℕ} (p : OffspringLaw D) {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    (∑ u : BoundedTree D L n, weight p γ u) ≤ 1 := by
  have he := congrArg (fun f : ℝ[X] => f.eval 1) (sum_massMonomial (L := L) p γ n)
  simp only [eval_finsetSum, massMonomial_eval_one] at he
  rw [he, OffspringLaw.decoratedProgenyPolynomial, eval_comp]
  apply p.totalProgeny_eval_le
    ((geometricCost_nonnegative hγ hγ1 L).eval_nonneg zero_le_one) zero_le_one
  simp only [OffspringLaw.pgf_one, mul_one, geometricCost_eval_one]
  exact sub_le_self _ (pow_nonneg hγ _)

end BoundedTree
namespace ProperRecursion

/-- Any finite family of coefficients is dominated by the corresponding
bounded-tree weights, with any chosen predicate on the derivations. -/
theorem finite_full_squared_mass_le_weight (b : ℕ → ℝ) (L D : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ 1 - γ)
    (s : Finset DerivationTree) (P : DerivationTree → Prop)
    (hs : ∀ t ∈ s, P t) :
    (∑ t ∈ s, γ ^ t.cost * (fullCoefficient b L D t) ^ 2) ≤
      ∑ u ∈ Finset.univ.filter (fun u : BoundedTree D L (s.sup DerivationTree.cost + 1) =>
        P u.derivation),
        BoundedTree.weight (OffspringLaw.ofSquaredCoefficients (fun j => b j.val) hA) γ u := by
  classical
  let s' := s.filter (fun t => fullCoefficient b L D t ≠ 0)
  let U := Finset.univ.filter (fun u : BoundedTree D L (s.sup DerivationTree.cost + 1) =>
    P u.derivation)
  have hsub : s' ⊆ U.image BoundedTree.derivation := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u, hu⟩ := BoundedTree.exists_of_admissible_cost_lt
      (s.sup DerivationTree.cost + 1) t
      (fullCoefficient_nonzero_admissible b L D t ht'.2)
      (Nat.lt_succ_of_le (Finset.le_sup ht'.1))
    exact Finset.mem_image.mpr ⟨u,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hs t ht'.1⟩, hu⟩
  calc
    _ = ∑ t ∈ s', γ ^ t.cost * (fullCoefficient b L D t) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro t ht hnt
      have hz : fullCoefficient b L D t = 0 := by
        by_contra hn
        exact hnt (Finset.mem_filter.mpr ⟨ht, hn⟩)
      simp [hz]
    _ ≤ ∑ t ∈ U.image BoundedTree.derivation,
        γ ^ t.cost * (fullCoefficient b L D t) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun t _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))
    _ = ∑ u ∈ U, γ ^ u.cost * BoundedTree.amplitude (fun j => b j.val) u ^ 2 := by
      rw [Finset.sum_image (fun u hu v hv huv => BoundedTree.derivation_injective _ huv)]
      simp only [BoundedTree.derivation_cost, BoundedTree.fullCoefficient_derivation]
    _ ≤ _ := Finset.sum_le_sum (fun u _ =>
      BoundedTree.squared_amplitude_le_weight (fun j => b j.val) hA hγ hcrit u)

/-- Uniform unit mass for every finite selection of actual coefficients.

Paper: Quantitative-sharpening note §6: branching mass. -/
theorem finite_full_squared_mass_le_one (b : ℕ → ℝ) (L D : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ 1 - γ)
    (s : Finset DerivationTree) :
    (∑ t ∈ s, γ ^ t.cost * (fullCoefficient b L D t) ^ 2) ≤ 1 := by
  have hγ1 : γ ≤ 1 := by nlinarith [mul_nonneg hγ hA.le]
  have h := finite_full_squared_mass_le_weight b L D hA hγ hcrit s (fun _ => True)
    (fun _ _ => trivial)
  simp only [Finset.filter_true] at h
  exact h.trans (BoundedTree.sum_weight_le_one _ hγ hγ1 _)

/-- In particular the retained coefficients, which are the full coefficients on
their support, have ordered squared mass at most one at every subcritical
calibration. This includes sample-size rounding below the critical aspect ratio.

Paper: Quantitative-sharpening note §6: branching mass. -/
theorem retained_squared_mass_le_one (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ : ℝ}
    (hγ : 0 ≤ γ) (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ 1 - γ) :
    (∑ t ∈ (retained b L D S).support, γ ^ t.cost * (retained b L D S t) ^ 2) ≤ 1 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun t ht => ?_)
    (finite_full_squared_mass_le_one b L D hA hγ hcrit (retained b L D S).support)
  rw [show retained b L D S t = fullCoefficient b L D t from
    ite_eq_left (retained_support_cost b L D S t ht)]

/-- Restricting the full expansion to omitted derivations preserves summability. -/
theorem omitted_full_squared_mass_summable (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ 1 - γ) :
    Summable (fun t : DerivationTree => if S < t.cost then
      γ ^ t.cost * (fullCoefficient b L D t) ^ 2 else 0) := by
  apply summable_of_sum_le (c := 1)
  · intro t
    change 0 ≤ if S < t.cost then γ ^ t.cost * (fullCoefficient b L D t) ^ 2 else 0
    split_ifs <;> positivity
  · intro s
    rw [← Finset.sum_filter]
    exact finite_full_squared_mass_le_one b L D hA hγ hcrit _

/-- A finite family of omitted graph derivations is bounded by the universal
omitted mass; this is the form used for finite graph-matrix combinations. -/
theorem finite_squared_mass_le_omitted_tsum (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ 1 - γ)
    (s : Finset DerivationTree) (hs : ∀ t ∈ s, S < t.cost) :
    (∑ t ∈ s, γ ^ t.cost * (fullCoefficient b L D t) ^ 2) ≤
      ∑' t : DerivationTree, if S < t.cost then
        γ ^ t.cost * (fullCoefficient b L D t) ^ 2 else 0 := by
  calc
    _ = ∑ t ∈ s, if S < t.cost then
        γ ^ t.cost * (fullCoefficient b L D t) ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (ite_eq_left (hs t ht)).symm
    _ ≤ _ := (omitted_full_squared_mass_summable b L D S hA hγ hcrit).sum_le_tsum s
      (fun t _ => by split_ifs <;> positivity)

/-- A uniform finite-height tail bound applies to the sum over all omitted
universal derivations. No height cutoff or first-exit restriction remains.

Paper: Quantitative-sharpening note §6: branching mass. -/
theorem omitted_full_squared_mass_le (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ B : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ 1 - γ)
    (htail : ∀ n : ℕ,
      (∑ u ∈ Finset.univ.filter (fun u : BoundedTree D L n => S < u.cost),
        BoundedTree.weight (OffspringLaw.ofSquaredCoefficients (fun j => b j.val) hA) γ u) ≤ B) :
    (∑' t : DerivationTree, if S < t.cost then
      γ ^ t.cost * (fullCoefficient b L D t) ^ 2 else 0) ≤ B := by
  apply Real.tsum_le_of_sum_le
  · intro t
    change 0 ≤ if S < t.cost then γ ^ t.cost * (fullCoefficient b L D t) ^ 2 else 0
    split_ifs <;> positivity
  · intro s
    rw [← Finset.sum_filter]
    have h := finite_full_squared_mass_le_weight b L D hA hγ hcrit
      (s.filter (fun t => S < t.cost)) (fun t => S < t.cost)
      (fun t ht => (Finset.mem_filter.mp ht).2)
    simp only [BoundedTree.derivation_cost] at h
    exact h.trans (htail _)

end ProperRecursion
end EllipsoidFitting.Graph
