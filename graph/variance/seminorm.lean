import graph.unpaired
import graph.labeling_isomorphism
import graph.horizontal.scaling
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Seminorm

This module collects the following parts, each in its own section:

- `cost_coefficients`: Cost-sensitive coefficient bounds without variance normalization
- `seminorm`
-/

/-! ## `cost_coefficients` -/

section

/-!
# Cost-sensitive coefficient bounds without variance normalization

The actual separated variance pays a supported coefficient square with an
eight-to-its-cost factor. Products retain the exact variance power, including
when variance is zero or below one. The canonical unmatched-position bounds
then control the remaining cost exponent. Summing decoder fibers and fitting
the final numerical high-moment envelope remain separate obligations.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VarianceCostCoefficients

open Quantitative ProperRecursion NonnegativeMoments OriginalEstimatesProof

private theorem varianceCost_self_lower {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (t : DerivationTree) :
    (1 / 8 : ℝ) ^ t.cost ≤ Cactus.leadingCovariance γ t t := by
  have hcard : 1 ≤ (Fintype.card
      (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) : ℝ) := by
    have hc : 0 < Fintype.card
        (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) :=
      Fintype.card_pos_iff.mpr ⟨BipartiteShape.Iso.refl _⟩
    exact_mod_cast Nat.succ_le_of_lt hc
  have hleaf : (1 : ℝ) ≤ 2 ^ t.leafCount := one_le_pow₀ (by norm_num)
  have hmult : (1 : ℝ) ≤ (Fintype.card
      (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape) : ℝ) *
      2 ^ t.leafCount := by
    simpa only [one_mul] using mul_le_mul hcard hleaf (by norm_num : (0 : ℝ) ≤ 1)
      (zero_le_one.trans hcard)
  unfold Cactus.leadingCovariance
  calc
    (1 / 8 : ℝ) ^ t.cost ≤ (γ / 2) ^ t.cost :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmult
        (pow_nonneg (by linarith : (0 : ℝ) ≤ γ / 2) t.cost)

/-- No normalization or positivity of the variance is assumed. -/
theorem coefficient_sq_le_cost_mul_variance {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    {t : DerivationTree} (ht : t ∈ f.support) :
    (f t) ^ 2 ≤ (8 : ℝ) ^ t.cost * leadingVariance γ f := by
  have hγ0 : 0 ≤ γ := by linarith
  have hmass : (f t) ^ 2 * Cactus.leadingCovariance γ t t ≤ leadingVariance γ f := by
    have hsingle := Finset.single_le_sum (s := f.support)
      (f := fun u => (f u) ^ 2 * Cactus.leadingCovariance γ u u)
      (fun u _ => mul_nonneg (sq_nonneg _) (Cactus.leadingCovariance_nonneg hγ0 u u)) ht
    rw [← variance_diagonal hf γ] at hsingle
    exact hsingle
  have hsmall : (f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost ≤ leadingVariance γ f :=
    (mul_le_mul_of_nonneg_left (varianceCost_self_lower hγ t) (sq_nonneg _)).trans hmass
  have hinv : (1 / 8 : ℝ) ^ t.cost * (8 : ℝ) ^ t.cost = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (f t) ^ 2 = ((f t) ^ 2 * (1 / 8 : ℝ) ^ t.cost) * (8 : ℝ) ^ t.cost := by
      rw [mul_assoc, hinv, mul_one]
    _ ≤ leadingVariance γ f * (8 : ℝ) ^ t.cost :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := mul_comm _ _

/-- The squared coefficient product retains one variance factor per actual
coefficient position; the exponential factor uses total cost, not count times
the maximum cost. -/
theorem coefficient_sq_prod_le_cost_mul_variance_power {I : Type*}
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (ts : I → DerivationTree) (S : Finset I)
    (hsupport : ∀ i ∈ S, ts i ∈ f.support) :
    (∏ i ∈ S, (f (ts i)) ^ 2) ≤
      (8 : ℝ) ^ (∑ i ∈ S, (ts i).cost) * leadingVariance γ f ^ S.card := by
  classical
  calc
    _ ≤ ∏ i ∈ S, (8 : ℝ) ^ (ts i).cost * leadingVariance γ f :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i hi =>
        coefficient_sq_le_cost_mul_variance hf hγ (hsupport i hi))
    _ = (∏ i ∈ S, (8 : ℝ) ^ (ts i).cost) *
        ∏ _i ∈ S, leadingVariance γ f := Finset.prod_mul_distrib
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp

theorem coefficient_abs_prod_sq_le_cost_mul_variance_power {I : Type*}
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (ts : I → DerivationTree) (S : Finset I)
    (hsupport : ∀ i ∈ S, ts i ∈ f.support) :
    (∏ i ∈ S, |f (ts i)|) ^ 2 ≤
      (8 : ℝ) ^ (∑ i ∈ S, (ts i).cost) * leadingVariance γ f ^ S.card := by
  calc
    _ = ∏ i ∈ S, |f (ts i)| ^ 2 := (Finset.prod_pow S 2 (fun i => |f (ts i)|)).symm
    _ = ∏ i ∈ S, (f (ts i)) ^ 2 := by simp only [sq_abs]
    _ ≤ _ := coefficient_sq_prod_le_cost_mul_variance_power f hf hγ ts S hsupport

/-- Specialization to the ACTUAL canonical unmatched positions, using their
weighted receiving-square budget. The variance exponent is never enlarged. -/
theorem canonical_unpaired_abs_prod_sq_le_square_deficit {k T : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T)
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hsupport : ∀ i ∈ unpairedCoefficientPositions ts d p h, ts i ∈ f.support) :
    (∏ i ∈ unpairedCoefficientPositions ts d p h, |f (ts i)|) ^ 2 ≤
      (8 : ℝ) ^ (24 * T * (dimensionDeficit ts p).toNat) *
        leadingVariance γ f ^ (unpairedCoefficientPositions ts d p h).card := by
  have hcostNat : (∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost) ≤
      24 * T * (dimensionDeficit ts p).toNat := by
    have hc := unpairedCoefficientPositions_cost_le_twentyfour_deficit ts d p h hsize
    rw [← Int.toNat_of_nonneg (dimensionDeficit_nonneg ts d p h)] at hc
    exact_mod_cast hc
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  exact (coefficient_abs_prod_sq_le_cost_mul_variance_power f hf hγ ts
    (unpairedCoefficientPositions ts d p h) hsupport).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hcostNat)
      (pow_nonneg hV _))

/-- The same actual unmatched product with the original vertex budget.
The remaining exponential factor has no trace-order exponent. -/
theorem canonical_unpaired_abs_prod_sq_le_vertex_deficit {k T Dv : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T)
    (hbudget : 3 * T + 1 ≤ Dv)
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 1 / 4 ≤ γ)
    (hsupport : ∀ i ∈ unpairedCoefficientPositions ts d p h, ts i ∈ f.support) :
    (∏ i ∈ unpairedCoefficientPositions ts d p h, |f (ts i)|) ^ 2 ≤
      (8 : ℝ) ^ (8 * Dv * (dimensionDeficit ts p).toNat) *
        leadingVariance γ f ^ (unpairedCoefficientPositions ts d p h).card := by
  have hcostNat : (∑ i ∈ unpairedCoefficientPositions ts d p h, (ts i).cost) ≤
      8 * Dv * (dimensionDeficit ts p).toNat := by
    have hc := unpairedCoefficientPositions_cost_le_eight_vertex_deficit ts d p h hsize hbudget
    rw [← Int.toNat_of_nonneg (dimensionDeficit_nonneg ts d p h)] at hc
    exact_mod_cast hc
  have hV : 0 ≤ leadingVariance γ f := leadingVariance_nonneg (by linarith) f
  exact (coefficient_abs_prod_sq_le_cost_mul_variance_power f hf hγ ts
    (unpairedCoefficientPositions ts d p h) hsupport).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hcostNat)
      (pow_nonneg hV _))

end EllipsoidFitting.Graph.VarianceCostCoefficients

end

/-! ## `seminorm` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VarianceSeminorm
open Quantitative ProperRecursion IsomorphismReduction

noncomputable def weightedVector {α : Type*} (s : Finset α) (w : α → ℝ)
    (f : α →₀ ℝ) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 (fun a=>Real.sqrt (w a.val)*f a.val)

theorem weightedVector_norm_sq {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀a,0≤ w a) (f : α →₀ ℝ) (hf : f.support⊆s) :
    ‖weightedVector s w f‖^2=f.sum (fun a x=>w a*x^2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [weightedVector,WithLp.ofLp_toLp,mul_pow,Real.sq_sqrt (hw _)]
  exact (Finset.sum_coe_sort s (fun a=>w a*f a^2)).trans
    (Finsupp.sum_of_support_subset f hf (fun a x=>w a*x^2) (by simp)).symm

theorem weightedVector_add {α : Type*} (s : Finset α) (w : α → ℝ)
    (f g : α →₀ ℝ) :
    weightedVector s w (f+g)=weightedVector s w f+weightedVector s w g := by
  ext a
  simp only [weightedVector,WithLp.ofLp_toLp,Finsupp.add_apply]
  exact mul_add _ _ _

theorem leadingVariance_sqrt_add_le {γ : ℝ} (hγ : 0≤γ)
    (f g : DerivationTree →₀ ℝ) :
    Real.sqrt (leadingVariance γ (f+g))≤
      Real.sqrt (leadingVariance γ f)+Real.sqrt (leadingVariance γ g) := by
  let F:=Finsupp.mapDomain Cactus.graphClass f
  let G:=Finsupp.mapDomain Cactus.graphClass g
  let S:=F.support∪G.support
  let w:=Cactus.classWeight γ
  have hw : ∀a,0≤ w a := Cactus.classWeight_nonneg hγ
  have hF : F.support⊆S := Finset.subset_union_left
  have hG : G.support⊆S := Finset.subset_union_right
  have hFG : (F+G).support⊆S := Finsupp.support_add
  have hv (u : Cactus.GraphClass →₀ ℝ) (hu : u.support⊆S) :
      Real.sqrt (u.sum (fun a x=>w a*x^2))=‖weightedVector S w u‖ := by
    rw [←weightedVector_norm_sq S w hw u hu,Real.sqrt_sq (norm_nonneg _)]
  rw [leadingVariance_eq_classSum,leadingVariance_eq_classSum,leadingVariance_eq_classSum,
    Finsupp.mapDomain_add]
  change Real.sqrt ((F+G).sum (fun a x=>w a*x^2))≤
    Real.sqrt (F.sum (fun a x=>w a*x^2))+Real.sqrt (G.sum (fun a x=>w a*x^2))
  rw [hv (F+G) hFG,hv F hF,hv G hG,weightedVector_add]
  exact norm_add_le _ _

theorem leadingVariance_sqrt_smul (γ c : ℝ) (f : DerivationTree →₀ ℝ) :
    Real.sqrt (leadingVariance γ (c • f))=|c| * Real.sqrt (leadingVariance γ f) := by
  rw [leadingVariance_smul,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs]

theorem leadingVariance_sqrt_sum_le {ι : Type*} (s : Finset ι) {γ : ℝ} (hγ : 0≤γ)
    (f : ι → DerivationTree →₀ ℝ) :
    Real.sqrt (leadingVariance γ (∑i∈s,f i))≤∑i∈s,Real.sqrt (leadingVariance γ (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [leadingVariance]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (leadingVariance_sqrt_add_le hγ _ _).trans (add_le_add le_rfl ih)

theorem leadingVariance_sqrt_weighted_sum_le {ι : Type*} (s : Finset ι) {γ : ℝ} (hγ : 0≤γ)
    (c : ι → ℝ) (f : ι → DerivationTree →₀ ℝ) :
    Real.sqrt (leadingVariance γ (∑i∈s,c i • f i))≤
      ∑i∈s,|c i| * Real.sqrt (leadingVariance γ (f i)) := by
  simpa only [leadingVariance_sqrt_smul] using leadingVariance_sqrt_sum_le s hγ (fun i=>c i • f i)

end EllipsoidFitting.Graph.VarianceSeminorm

end
