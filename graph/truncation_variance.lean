import graph.uniform_cutoff
import graph.tree.completeness
import quantitative.calibration
import graph.orbit_count
import graph.coefficient_bounds

/-!
# Truncation variance

This module collects the following parts, each in its own section:

- `rounding_mass`: Retained mass after integer sample-size rounding
- `truncation_variance`: Leading variance of proper cactus combinations
-/

/-! ## `rounding_mass` -/

section

/-!
# Retained mass after integer sample-size rounding

The critical real aspect ratio gives exact scalar normalization. Rounding the
sample size down changes each size-S monomial by at most S times the relative
rounding loss. This keeps the retained mass close to one at integer sample sizes.
-/

open Filter Topology Asymptotics
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

theorem pow_lower_of_relative_loss {γ γ₀ δ : ℝ} {n S : ℕ}
    (hγ₀ : 0 ≤ γ₀) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hγ : (1 - δ) * γ₀ ≤ γ) (hn : n ≤ S) :
    (1 - (S : ℝ) * δ) * γ₀ ^ n ≤ γ ^ n := by
  have hBern := one_add_mul_sub_le_pow (a := 1 - δ) (by linarith) n
  have hns : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hlin : 1 - (S : ℝ) * δ ≤ (1 - δ) ^ n := by
    nlinarith [mul_le_mul_of_nonneg_right hns hδ]
  calc
    _ ≤ (1 - δ) ^ n * γ₀ ^ n :=
      mul_le_mul_of_nonneg_right hlin (pow_nonneg hγ₀ _)
    _ = ((1 - δ) * γ₀) ^ n := (mul_pow _ _ _).symm
    _ ≤ γ ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hγ₀) hγ _

theorem finite_mass_lower_of_relative_loss (f : DerivationTree →₀ ℝ) {S : ℕ}
    (hsize : ∀ t ∈ f.support, t.cost ≤ S) {γ γ₀ δ : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hγ : (1 - δ) * γ₀ ≤ γ) :
    (1 - (S : ℝ) * δ) * (∑ t ∈ f.support, γ₀ ^ t.cost * (f t) ^ 2) ≤
      ∑ t ∈ f.support, γ ^ t.cost * (f t) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_lower_of_relative_loss hγ₀ hδ hδ1 hγ (hsize t ht)) (sq_nonneg _)

theorem calibratedSampleSize_relative_loss {A : ℝ} (hA : 0 ≤ A)
    {d : ℕ} (hd : 0 < d) :
    (1 - 2 * (1 + A) / (d : ℝ) ^ 2) * (1 / (1 + A)) ≤
      aspect d (calibratedSampleSize A d) := by
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hA1 : 0 < 1 + A := by positivity
  have hf := (Nat.sub_one_lt_floor ((d : ℝ) ^ 2 / (2 * (1 + A)))).le
  change _ ≤ (calibratedSampleSize A d : ℝ) at hf
  have hmul := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ 2 / (d : ℝ) ^ 2 by positivity)
  have he : (2 / (d : ℝ) ^ 2) * ((d : ℝ) ^ 2 / (2 * (1 + A)) - 1) =
      (1 - 2 * (1 + A) / (d : ℝ) ^ 2) * (1 / (1 + A)) := by
    field_simp
  rw [he] at hmul
  simpa only [aspect, div_mul_eq_mul_div, mul_comm] using hmul

/-- A finite retained expansion loses at most its maximum size times the
relative rounding loss, independently of its height and number of terms. -/
theorem retained_mass_rounding_lower (b : ℕ → ℝ) (L D S : ℕ)
    {A : ℝ} (hA : 0 ≤ A) {d : ℕ} (hd : 0 < d)
    (hround : 2 * (1 + A) ≤ (d : ℝ) ^ 2) :
    (1 - (S : ℝ) * (2 * (1 + A) / (d : ℝ) ^ 2)) *
        (∑ t ∈ (retained b L D S).support,
          (1 / (1 + A)) ^ t.cost * (retained b L D S t) ^ 2) ≤
      ∑ t ∈ (retained b L D S).support,
        aspect d (calibratedSampleSize A d) ^ t.cost * (retained b L D S t) ^ 2 := by
  apply finite_mass_lower_of_relative_loss _ (retained_support_cost b L D S)
    (by positivity) (by positivity)
    ((div_le_one (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)).mpr hround)
  exact calibratedSampleSize_relative_loss hA hd

theorem primal_retained_mass_critical (K L S : ℕ) :
    let A := activationMass (fun x => (positiveLocalizedActivation K).eval x)
    (∑ t ∈ (retained (primalActivationCoefficients K) L (12 * K + 2) S).support,
      (1 / (1 + A)) ^ t.cost *
        (retained (primalActivationCoefficients K) L (12 * K + 2) S t) ^ 2) =
      ((positiveLocalizedOffspringLaw K).retainedSizePolynomial
        (geometricCost (1 / (1 + A)) L) S).eval 1 := by
  dsimp only
  rw [retained_squared_mass _ _ _ _ (primalActivationCoefficients_mass_pos K),
    primalActivationCoefficients_law]
  rw [primalActivationCoefficients_mass]
  have hA := positiveLocalizedActivation_gap_nonneg K
  have hn : 1 + activationMass (fun x => (positiveLocalizedActivation K).eval x) ≠ 0 := by
    linarith
  field_simp [hn]
  ring

/-- Integer calibration preserves near-unit retained mass. The explicit
rounding term is linear in the retained size, not in derivation height.

Paper: Quantitative-sharpening note §6: leading variance and normalization; Quantitative-sharpening note §8: calibration and rounding. -/
theorem primal_retained_mass_rounding_defect (K L S : ℕ) {d : ℕ} (hd : 0 < d)
    (hround : 2 * (1 + activationMass (fun x =>
      (positiveLocalizedActivation K).eval x)) ≤ (d : ℝ) ^ 2) :
    let A := activationMass (fun x => (positiveLocalizedActivation K).eval x)
    1 - (∑ t ∈ (retained (primalActivationCoefficients K) L (12 * K + 2) S).support,
      aspect d (calibratedSampleSize A d) ^ t.cost *
        (retained (primalActivationCoefficients K) L (12 * K + 2) S t) ^ 2) ≤
      1 - ((positiveLocalizedOffspringLaw K).retainedSizePolynomial
        (geometricCost (1 / (1 + A)) L) S).eval 1 +
          (S : ℝ) * (2 * (1 + A) / (d : ℝ) ^ 2) := by
  dsimp only
  let A := activationMass (fun x => (positiveLocalizedActivation K).eval x)
  have hA : 1 ≤ A := by
    have := positiveLocalizedActivation_gap_nonneg K
    dsimp [A]
    linarith
  have hγ : 0 ≤ 1 / (1 + A) := by positivity
  have hγ1 : 1 / (1 + A) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hm := (positiveLocalizedOffspringLaw K).retainedSize_mass_le_one
    (geometricCost (1 / (1 + A)) L) (geometricCost_nonnegative hγ hγ1 L)
    (by rw [geometricCost_eval_one]; exact sub_le_self _ (pow_nonneg hγ _)) S
  have h := retained_mass_rounding_lower (primalActivationCoefficients K) L (12 * K + 2)
    S (show 0 ≤ A by linarith) hd hround
  rw [primal_retained_mass_critical] at h
  have he : 0 ≤ (S : ℝ) * (2 * (1 + A) / (d : ℝ) ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hm he]

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `truncation_variance` -/

section

/-!
# Leading variance of proper cactus combinations

When the linear coefficient vanishes, the retained and first-exit coefficient
vectors are supported on proper derivations (`retained_support_proper`,
`residual_support_proper`). For proper combinations the concrete orientation
count `proper_finset_iso_row_bound` bounds every row of the leading covariance
kernel `leadingCovariance`. A nonnegative symmetric kernel is bounded by its
row sums (`sum_mul_kernel_le`), so the leading paired-label variance
`leadingVariance` is at most the ordered squared coefficient mass
(`leadingVariance_le`). Coefficients need not be constant on
graph-isomorphism classes.
-/

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph
open Quantitative

/-- A nonnegative symmetric kernel is bounded by its row sums. -/
theorem sum_mul_kernel_le {α : Type*} (s : Finset α) (c : α → ℝ) (k : α → α → ℝ)
    (hk : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ k a b)
    (hs : ∀ a ∈ s, ∀ b ∈ s, k a b = k b a) :
    (∑ a ∈ s, ∑ b ∈ s, c a * c b * k a b) ≤
      ∑ a ∈ s, c a ^ 2 * ∑ b ∈ s, k a b := by
  have hpoint : ∀ a ∈ s, ∀ b ∈ s,
      c a * c b * k a b ≤ (c a ^ 2 * k a b + c b ^ 2 * k a b) / 2 := by
    intro a ha b hb
    have hp := mul_nonneg (sq_nonneg (c a - c b)) (hk a ha b hb)
    nlinarith
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, (c a ^ 2 * k a b + c b ^ 2 * k a b) / 2 :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpoint a ha b hb
    _ = ((∑ a ∈ s, ∑ b ∈ s, c a ^ 2 * k a b) +
        (∑ b ∈ s, ∑ a ∈ s, c b ^ 2 * k a b)) / 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun a b => c b ^ 2 * k a b)]
    _ = _ := by
      have he : (∑ b ∈ s, ∑ a ∈ s, c b ^ 2 * k a b) =
          ∑ b ∈ s, ∑ a ∈ s, c b ^ 2 * k b a := by
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro a ha
        rw [hs a ha b hb]
      rw [he]
      simp only [← Finset.mul_sum]
      ring

namespace Cactus

/-- Leading covariance of two encoded derivations: the number of
boundary-preserving graph isomorphisms, times the leaf factor `2^leafCount`
and the cost weight `(γ/2)^cost`.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
noncomputable def leadingCovariance (γ : ℝ) (t u : DerivationTree) : ℝ :=
  (Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) : ℝ) *
    (2 : ℝ) ^ t.leafCount * (γ / 2) ^ t.cost

theorem leadingCovariance_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (t u : DerivationTree) :
    0 ≤ leadingCovariance γ t u := by unfold leadingCovariance; positivity

theorem leadingCovariance_symm (γ : ℝ) (t u : DerivationTree) :
    leadingCovariance γ t u = leadingCovariance γ u t := by
  by_cases he : Nonempty (BipartiteShape.Iso (encode t).toShape (encode u).toShape)
  · obtain ⟨e⟩ := he
    have hc : t.cost = u.cost := by
      simpa only [Fintype.card_fin, FramedShape.toShape_squares, encode_squares] using
        Fintype.card_congr e.square
    have hl : t.leafCount = u.leafCount := by
      rw [← encode_indexTwoCount t, ← encode_indexTwoCount u]
      exact Fintype.sum_equiv e.square _ _ fun a =>
        Fintype.sum_equiv e.circle _ _ fun c => by rw [e.edge]
    unfold leadingCovariance
    rw [BipartiteShape.Iso.card_comm, hc, hl]
  · have hz : Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun e => he ⟨e⟩⟩
    have hz' : Fintype.card (BipartiteShape.Iso (encode u).toShape (encode t).toShape) = 0 :=
      (BipartiteShape.Iso.card_comm _ _).trans hz
    simp [leadingCovariance, hz, hz']

/-- A covariance row sum factors through the integer orientation count. -/
theorem sum_leadingCovariance (γ : ℝ) (t : DerivationTree) (s : Finset DerivationTree) :
    (∑ u ∈ s, leadingCovariance γ t u) =
      ((∑ u ∈ s, Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) *
        2 ^ t.leafCount : ℕ) : ℝ) * (γ / 2) ^ t.cost := by
  push_cast
  simp only [leadingCovariance, Finset.sum_mul]

theorem leadingCovariance_row_le {γ : ℝ} (hγ : 0 ≤ γ)
    (t : DerivationTree) (s : Finset DerivationTree) (hs : ∀ u ∈ s, Proper u) :
    (∑ u ∈ s, leadingCovariance γ t u) ≤ γ ^ t.cost := by
  rw [sum_leadingCovariance]
  calc
    _ ≤ ((2 ^ t.cost : ℕ) : ℝ) * (γ / 2) ^ t.cost :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast proper_finset_iso_row_bound t s hs)
        (pow_nonneg (by positivity) _)
    _ = _ := by push_cast; rw [← mul_pow]; congr 1; ring

end Cactus

namespace ProperRecursion

/-- The zero linear coefficient makes every actual retained graph proper.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
theorem retained_support_proper (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1 = 0)
    (t : DerivationTree) (ht : t ∈ (retained b L D S).support) : Cactus.Proper t := by
  apply fullCoefficient_nonzero_proper b L D hb t
  have hne : retainedCoefficient b L D S t ≠ 0 := Finsupp.mem_support_iff.mp ht
  simpa only [retainedCoefficient, ite_eq_left (retained_support_cost b L D S t ht)] using hne

/-- The first-exit residual is supported on proper graphs when the linear
coefficient vanishes.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
theorem residual_support_proper (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1 = 0)
    (t : DerivationTree) (ht : t ∈ (residual b L D S).support) : Cactus.Proper t := by
  apply fullCoefficient_nonzero_proper b L D hb t
  rw [← residual_apply_of_firstExit b L D S t (residual_support_firstExit b L D S t ht)]
  exact Finsupp.mem_support_iff.mp ht

/-- Leading paired-label variance of the actual finite signed combination.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
noncomputable def leadingVariance (γ : ℝ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ t ∈ f.support, ∑ u ∈ f.support, f t * f u * Cactus.leadingCovariance γ t u

/-- The graph-isomorphism multiplicities introduce no extra coefficient factor.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
theorem leadingVariance_le (f : DerivationTree →₀ ℝ)
    (hp : ∀ t ∈ f.support, Cactus.Proper t) {γ : ℝ} (hγ : 0 ≤ γ) :
    leadingVariance γ f ≤ ∑ t ∈ f.support, γ ^ t.cost * (f t) ^ 2 := by
  apply (sum_mul_kernel_le f.support f (Cactus.leadingCovariance γ)
    (fun t _ u _ => Cactus.leadingCovariance_nonneg hγ t u)
    (fun t _ u _ => Cactus.leadingCovariance_symm γ t u)).trans
  apply Finset.sum_le_sum
  intro t ht
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (Cactus.leadingCovariance_row_le hγ t f.support hp) (sq_nonneg (f t))

end ProperRecursion
end EllipsoidFitting.Graph

end
