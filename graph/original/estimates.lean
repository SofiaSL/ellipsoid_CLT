import graph.horizontal.scaling
import graph.horizontal.source_small_failure
import graph.vertical.raw_evaluation
import graph.proper.correction
import graph.product_gaussian_polynomial_ibp

/-!
# Applying the original graph estimates

The original probabilistic graph estimates are the hypothesis record `OriginalGraphEstimates` of
`definitions.lean`: uniform per-input estimates whose inputs are arbitrary finite proper
expansions and arbitrary finite linear combinations of complete horizontal operations. No field
mentions a hereditary cutoff, retained expansion, or first exit.

This file proves their deterministic consequences: the actual horizontal tuple assembly lies in
`horizontalSpace`, the normalized semicircle estimate at arbitrary variance, the horizon error of
the constructed activation, and a polynomial bound on the norm of the horizontal input.
-/

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative VerticalRawEvaluation

theorem properHorizontalChain_mem_horizontalSpace (f : DerivationTree →₀ ℝ) (j : ℕ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hj : 2 ≤ j) :
    properHorizontalChain f j ∈ horizontalSpace :=
  Submodule.subset_span ⟨f, j, hf, hj, rfl⟩

/-- Actual tuple assembly discharges the original horizontal-input condition. -/
theorem properHorizontalPolynomial_mem_horizontalSpace (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    properHorizontalPolynomial b D f ∈ horizontalSpace := by
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _
    (properHorizontalChain_mem_horizontalSpace f j.val hf (Finset.mem_filter.mp hj).2)

/-- The exact normalized expansion has the same support and at most twice
the coefficient mass once its variance is at least one half. -/
theorem normalized_finiteCoefficientL1_le (f : DerivationTree →₀ ℝ) {σ A : ℝ}
    (hσ : 1 / 2 ≤ σ) (hA : finiteCoefficientL1 f ≤ A) :
    finiteCoefficientL1 ((Real.sqrt σ)⁻¹ • f) ≤ 2 * A := by
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.mpr (by linarith)
  have hslo : 1 / 2 ≤ Real.sqrt σ := by
    have hs2 := Real.sq_sqrt (show 0 ≤ σ by linarith)
    nlinarith
  have hi : |(Real.sqrt σ)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hs), inv_eq_one_div, div_le_iff₀ hs]
    linarith
  rw [finiteCoefficientL1_smul]
  exact mul_le_mul hi hA (finiteCoefficientL1_nonneg _) (by norm_num)

/-- Apply the original unit-variance SC estimate to the actual normalized
coefficient vector. No estimate about a size-truncated object is assumed. -/
theorem _root_.EllipsoidFitting.OriginalGraphEstimates.variance_semicircle_failure
    {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (f : DerivationTree →₀ ℝ) (Dv : ℕ) (A : ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hA : finiteCoefficientL1 f ≤ A)
    (hσ0 : 1 / 2 ≤ leadingVariance γ f) (hσ1 : leadingVariance γ f ≤ 1)
    (j : ℕ) (hj : 0 < j) :
    gaussianSample d m {v | ¬ QFBound
      (aeval (evaluate v f) (varianceChebyshev (leadingVariance γ f) j) -
        evaluateFramed v (properHorizontalChain f j))
      ((2 : ℝ) ^ j * I.nonideal Dv (2 * A))} ≤ I.semicircleFailure j := by
  let σ := leadingVariance γ f
  have hσ : 0 < σ := by dsimp [σ]; linarith
  let f' := (Real.sqrt σ)⁻¹ • f
  have hp : ∀ t ∈ f'.support, Cactus.Proper t := proper_support_smul _ f hf
  have hs : ∀ t ∈ f'.support, (Cactus.encode t).toShape.vertexCount ≤ Dv := by
    intro t ht
    exact hsize t (Finsupp.support_smul ht)
  have hc : finiteCoefficientL1 f' ≤ 2 * A := normalized_finiteCoefficientL1_le f hσ0 hA
  have hv : leadingVariance γ f' = 1 := leadingVariance_normalize γ f hσ
  apply (measure_mono (fun v hvbad => ?_)).trans (I.semicircle f' Dv (2 * A) hp hs hc hv j hj)
  intro hvGood
  apply hvbad
  exact variance_horizontal_bound v f σ hσ hσ1 j
    (mul_nonneg (by positivity) (I.nonideal_nonneg _ _)) hvGood

/-- Restore the linear term to the coefficient vector whose unary entry was
removed for the proper recursion. -/
noncomputable def variancePolynomial (b : ℕ → ℝ) (D : ℕ) (σ : ℝ) : ℝ[X] :=
  X + ∑ j : Fin (D + 1), C (b j.val) * varianceChebyshev σ j.val

theorem variancePolynomial_eval (b : ℕ → ℝ) (D : ℕ) (σ x : ℝ) :
    (variancePolynomial b D σ).eval x =
      x + ∑ j ∈ Finset.range (D + 1), b j * (varianceChebyshev σ j).eval x := by
  simp only [variancePolynomial, eval_add, eval_X, eval_finsetSum, eval_mul, eval_C]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j => b j * (varianceChebyshev σ j).eval x) (D + 1)

theorem variancePolynomial_eq (b : ℕ → ℝ) (hb : b 1 = 0) (D : ℕ) (σ : ℝ) :
    variancePolynomial b D σ = X + C (b 0) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val),
        C (b j.val) * varianceChebyshev σ j.val := by
  have hsplit (j : Fin (D + 1)) : C (b j.val) * varianceChebyshev σ j.val =
      (if j = 0 then C (b 0) else 0) +
      (if 2 ≤ j.val then C (b j.val) * varianceChebyshev σ j.val else 0) := by
    by_cases hj0 : j = 0
    · subst j
      simp
    · by_cases hj1 : j.val = 1
      · simp [hj0, hj1, hb]
      · have hj2 : 2 ≤ j.val := by
          have hval : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          omega
        simp [hj0, hj2]
  unfold variancePolynomial
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  simp only [Finset.sum_filter]
  simp
  abel

/-- Exact horizontal error decomposition at arbitrary variance. -/
theorem horizonErr_variancePolynomial {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (hb : b 1 = 0) (D : ℕ) (σ : ℝ) (f : DerivationTree →₀ ℝ) :
    horizonErr (b 0) (variancePolynomial b D σ) (evaluate v f)
        (evaluateFramed v (properHorizontalPolynomial b D f)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val),
        b j.val • (aeval (evaluate v f) (varianceChebyshev σ j.val) -
          evaluateFramed v (properHorizontalChain f j.val)) := by
  rw [horizonErr, variancePolynomial_eq b hb, evaluate_properHorizontalPolynomial]
  simp only [map_add, aeval_X, aeval_C, map_sum, map_mul,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub,
    Finset.sum_sub_distrib]
  abel

/-- Scalar variance comparison transferred to the actual symmetric matrix. -/
theorem variancePolynomial_difference_bound {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (D : ℕ) (σ : ℝ) (f : DerivationTree →₀ ℝ) {B ε : ℝ}
    (hB : 0 ≤ B) (hb : ∀ j ≤ D, |b j| ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hσ : 1 - ε ≤ σ) (hσ1 : σ ≤ 1)
    (hQ : QFBound (evaluate v f) (2 + ε)) (hscale : (D : ℝ) ^ 2 * ε ≤ 1) :
    QFBound (aeval (evaluate v f) (variancePolynomial b D 1) -
      aeval (evaluate v f) (variancePolynomial b D σ))
      (Real.exp 6 * B * |1 - σ| * (D + 1) ^ 4) := by
  rw [← map_sub]
  have hself : IsSelfAdjoint (evaluate v f) :=
    (Matrix.isHermitian_iff_isSymm.mpr hQ.1).isSelfAdjoint
  rw [← cfc_polynomial _ _ hself]
  apply QFBound_cfc hQ.1
  intro x hx
  have hxx : |x| ≤ 2 + ε := abs_le.mpr (spectrum_subset_Icc_of_QFBound hQ hx)
  simp only [eval_sub, variancePolynomial_eval]
  rw [show (x + ∑ j ∈ Finset.range (D + 1), b j * (varianceChebyshev 1 j).eval x) -
      (x + ∑ j ∈ Finset.range (D + 1), b j * (varianceChebyshev σ j).eval x) =
      (∑ j ∈ Finset.range (D + 1), b j * (varianceChebyshev 1 j).eval x) -
      (∑ j ∈ Finset.range (D + 1), b j * (varianceChebyshev σ j).eval x) by ring,
    abs_sub_comm]
  exact abs_sum_varianceChebyshev_sub_le b D σ hB hb hε hε1 hσ hσ1 hxx hscale

/-- Horizon radius from the original normalized SC errors and the proved
variance perturbation. This deterministic theorem has no truncation premise. -/
theorem horizon_bound_of_variance_SC {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (hb1 : b 1 = 0) (D : ℕ) (σ : ℝ) (f : DerivationTree →₀ ℝ)
    {B ε : ℝ} (E : ℕ → ℝ)
    (hB : 0 ≤ B) (hb : ∀ j ≤ D, |b j| ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hσ : 1 - ε ≤ σ) (hσ1 : σ ≤ 1)
    (hQ : QFBound (evaluate v f) (2 + ε)) (hscale : (D : ℝ) ^ 2 * ε ≤ 1)
    (hSC : ∀ j : Fin (D + 1), 2 ≤ j.val →
      QFBound (aeval (evaluate v f) (varianceChebyshev σ j.val) -
        evaluateFramed v (properHorizontalChain f j.val)) (E j.val)) :
    QFBound (horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
      (evaluateFramed v (properHorizontalPolynomial b D f)))
      (Real.exp 6 * B * |1 - σ| * (D + 1) ^ 4 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val), |b j.val| * E j.val) := by
  have hvar := variancePolynomial_difference_bound v b D σ f hB hb hε hε1 hσ hσ1 hQ hscale
  have hsum := QFBound.sum (Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val))
    (fun j hj => (hSC j (Finset.mem_filter.mp hj).2).smul (b j.val))
  have heq : horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
        (evaluateFramed v (properHorizontalPolynomial b D f)) =
      (aeval (evaluate v f) (variancePolynomial b D 1) -
        aeval (evaluate v f) (variancePolynomial b D σ)) +
      horizonErr (b 0) (variancePolynomial b D σ) (evaluate v f)
        (evaluateFramed v (properHorizontalPolynomial b D f)) := by
    unfold horizonErr
    abel
  rw [heq, horizonErr_variancePolynomial v b hb1]
  exact hvar.add hsum

/-- Explicit horizon radius produced by the original SC estimate. -/
noncomputable def semicircleHorizonRadius {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (b : ℕ → ℝ) (D Dv : ℕ) (A B σ : ℝ) : ℝ :=
  Real.exp 6 * B * |1 - σ| * (D + 1) ^ 4 +
    ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val),
      |b j.val| * ((2 : ℝ) ^ j.val * I.nonideal Dv (2 * A))

/-- The original per-input SC failures and one spectral failure control the
actual horizon error. The only union is over the finitely many arities. -/
theorem _root_.EllipsoidFitting.OriginalGraphEstimates.horizon_failure {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (f : DerivationTree →₀ ℝ)
    (b : ℕ → ℝ) (hb1 : b 1 = 0) (D Dv : ℕ) (A B : ℝ) {ε : ℝ}
    (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hA : finiteCoefficientL1 f ≤ A) (hB : 0 ≤ B) (hb : ∀ j ≤ D, |b j| ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8)
    (hσ : 1 - ε ≤ leadingVariance γ f) (hσ1 : leadingVariance γ f ≤ 1)
    (hscale : (D : ℝ) ^ 2 * ε ≤ 1) :
    gaussianSample d m {v | ¬ QFBound
      (horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
        (evaluateFramed v (properHorizontalPolynomial b D f)))
      (semicircleHorizonRadius I b D Dv A B (leadingVariance γ f))} ≤
      gaussianSample d m {v | ¬ QFBound (evaluate v f) (2 + ε)} +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val), I.semicircleFailure j.val := by
  let J := Finset.univ.filter (fun j : Fin (D + 1) => 2 ≤ j.val)
  let badSC (j : Fin (D + 1)) : Set (Fin m → Fin d → ℝ) := {v | ¬ QFBound
    (aeval (evaluate v f) (varianceChebyshev (leadingVariance γ f) j.val) -
      evaluateFramed v (properHorizontalChain f j.val))
    ((2 : ℝ) ^ j.val * I.nonideal Dv (2 * A))}
  let badQ : Set (Fin m → Fin d → ℝ) := {v | ¬ QFBound (evaluate v f) (2 + ε)}
  have hsub : {v | ¬ QFBound
      (horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
        (evaluateFramed v (properHorizontalPolynomial b D f)))
      (semicircleHorizonRadius I b D Dv A B (leadingVariance γ f))} ⊆
      badQ ∪ ⋃ j ∈ J, badSC j := by
    intro v hv
    by_contra hn
    have hQ : QFBound (evaluate v f) (2 + ε) := by
      by_contra hh
      exact hn (Or.inl hh)
    have hSC (j : Fin (D + 1)) (hj : 2 ≤ j.val) :
        QFBound (aeval (evaluate v f) (varianceChebyshev (leadingVariance γ f) j.val) -
          evaluateFramed v (properHorizontalChain f j.val))
          ((2 : ℝ) ^ j.val * I.nonideal Dv (2 * A)) := by
      by_contra hh
      exact hn (Or.inr (Set.mem_iUnion.mpr ⟨j,
        Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hh⟩⟩))
    exact hv (horizon_bound_of_variance_SC v b hb1 D (leadingVariance γ f) f
      (fun j => (2 : ℝ) ^ j * I.nonideal Dv (2 * A)) hB hb hε hε1 hσ hσ1 hQ hscale hSC)
  calc
    _ ≤ gaussianSample d m (badQ ∪ ⋃ j ∈ J, badSC j) := measure_mono hsub
    _ ≤ gaussianSample d m badQ + gaussianSample d m (⋃ j ∈ J, badSC j) := measure_union_le _ _
    _ ≤ gaussianSample d m badQ + ∑ j ∈ J, gaussianSample d m (badSC j) :=
      add_le_add le_rfl (measure_biUnion_finset_le J badSC)
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j hj
      exact I.variance_semicircle_failure f Dv A hf hsize hA
        (by linarith) hσ1 j.val (by have := (Finset.mem_filter.mp hj).2; omega)

/-- The constructed activation is exactly the polynomial used by the
semicircle transfer, with its linear coefficient restored. -/
theorem positiveLocalizedActivation_eq_variancePolynomial (K : ℕ) :
    positiveLocalizedActivation K = variancePolynomial (activationCoefficients K) (12 * K + 2) 1 := by
  apply Polynomial.funext
  intro x
  have hp := congrFun (polynomial_eq_chebProjection (positiveLocalizedActivation K) (12 * K + 2)
    (positiveLocalizedActivation_natDegree_le K)) x
  simp only [chebProjection] at hp
  rw [variancePolynomial_eval]
  have hsplit (j : ℕ) :
      chebCoeff (fun y => (positiveLocalizedActivation K).eval y) j *
        (Chebyshev.U ℝ j).eval (x / 2) =
      activationCoefficients K j * (varianceChebyshev 1 j).eval x +
        (if j = 1 then x else 0) := by
    by_cases hj : j = 1
    · subst j
      rw [positiveLocalizedActivation_chebCoeff_one]
      simp only [activationCoefficients_one, zero_mul, ite_true, one_mul,
        zero_add, Nat.cast_one, Chebyshev.U_one, eval_mul, eval_ofNat, eval_X]
      ring
    · simp only [activationCoefficients, ite_eq_right hj, add_zero]
      rw [varianceChebyshev_eval 1 (by norm_num)]
      simp
  rw [hp, Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  have hmem : 1 ∈ Finset.range (12 * K + 2 + 1) := Finset.mem_range.mpr (by omega)
  simp only [Finset.sum_ite_eq', hmem, ite_true]
  ring

/-- The constructed positive activation and any proper retained recursion
meet every algebraic, shape, and coefficient premise of the SC transfer.

Paper: Quantitative-sharpening note §8: application of the original estimates. -/
theorem _root_.EllipsoidFitting.OriginalGraphEstimates.activation_horizon_failure
    {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (K L S : ℕ) (c : ℕ → ℝ)
    (hc1 : c 1 = 0) (hc : ∀ j, |c j| ≤ 5) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8)
    (hσ : 1 - ε ≤ leadingVariance γ (retained c L (12 * K + 2) S))
    (hσ1 : leadingVariance γ (retained c L (12 * K + 2) S) ≤ 1)
    (hscale : ((12 * K + 2 : ℕ) : ℝ) ^ 2 * ε ≤ 1) :
    gaussianSample d m {v | ¬ QFBound
      (horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
        (evaluate v (retained c L (12 * K + 2) S))
        (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12 * K + 2)
          (retained c L (12 * K + 2) S))))
      (semicircleHorizonRadius I (activationCoefficients K) (12 * K + 2) (3 * S + 1)
        (Real.exp (85 * (S + 1 : ℝ))) 5
        (leadingVariance γ (retained c L (12 * K + 2) S)))} ≤
      gaussianSample d m {v | ¬ QFBound (evaluate v (retained c L (12 * K + 2) S)) (2 + ε)} +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (12 * K + 2 + 1) => 2 ≤ j.val),
          I.semicircleFailure j.val := by
  rw [positiveLocalizedActivation_eq_variancePolynomial]
  apply I.horizon_failure _ _ (activationCoefficients_one K) _ _ _ _
    (retained_support_proper c L (12 * K + 2) S hc1)
  · intro t ht
    exact Cactus.retained_vertexCount_le (retained_support_cost c L (12 * K + 2) S t ht)
  · exact (le_max_right _ _).trans (retained_l1_le_exp c L (12 * K + 2) S hc)
  · norm_num
  · intro j hj
    exact activationCoefficients_abs_le K j
  · exact hε
  · exact hε1
  · exact hσ
  · exact hσ1
  · exact hscale

/-- The original SC contribution has only the original exponential-in-arity
factor, besides a linear coefficient count. -/
theorem semicircleHorizonRadius_le {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (b : ℕ → ℝ) (D Dv : ℕ) (A B σ : ℝ)
    (hB : 0 ≤ B) (hb : ∀ j ≤ D, |b j| ≤ B) :
    semicircleHorizonRadius I b D Dv A B σ ≤
      Real.exp 6 * B * |1 - σ| * (D + 1) ^ 4 +
        (D + 1 : ℝ) * B * (2 : ℝ) ^ D * I.nonideal Dv (2 * A) := by
  unfold semicircleHorizonRadius
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ j : Fin (D + 1), |b j.val| * ((2 : ℝ) ^ j.val * I.nonideal Dv (2 * A)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j hj hnot
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (I.nonideal_nonneg _ _))
    _ ≤ ∑ _j : Fin (D + 1), B * ((2 : ℝ) ^ D * I.nonideal Dv (2 * A)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjD : j.val ≤ D := Nat.le_of_lt_succ j.isLt
      exact mul_le_mul (hb j.val hjD)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjD)
          (I.nonideal_nonneg _ _))
        (mul_nonneg (by positivity) (I.nonideal_nonneg _ _)) hB
    _ = _ := by simp; ring

private theorem variancePolynomial_one_abs_le (b : ℕ → ℝ) (D : ℕ) {B ε x : ℝ}
    (hB : 0 ≤ B) (hb : ∀ j ≤ D, |b j| ≤ B) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hx : |x| ≤ 2 + ε) (hscale : (D : ℝ) ^ 2 * ε ≤ 1) :
    |(variancePolynomial b D 1).eval x| ≤ 2 + ε + B * (D + 1) ^ 2 * Real.exp 2 := by
  have hD : (D : ℝ) * Real.sqrt ε ≤ 1 := by
    have hsq : ((D : ℝ) * Real.sqrt ε) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hε]
      exact hscale
    nlinarith [mul_nonneg (Nat.cast_nonneg D) (Real.sqrt_nonneg ε)]
  have hR : 1 ≤ 1 + ε / 2 := by linarith
  have hpow : chebRatio (1 + ε / 2) ^ D ≤ Real.exp 2 :=
    (chebRatio_edge_pow_le_exp hε hε1 D).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  rw [variancePolynomial_eval]
  calc
    _ ≤ |x| + |∑ j ∈ Finset.range (D + 1), b j * (varianceChebyshev 1 j).eval x| := abs_add_le _ _
    _ ≤ 2 + ε + ∑ j ∈ Finset.range (D + 1), |b j * (varianceChebyshev 1 j).eval x| :=
      add_le_add hx (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ 2 + ε + ∑ _j ∈ Finset.range (D + 1), B * ((D + 1) * Real.exp 2) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j hj
      have hjD : j ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hU : |(varianceChebyshev 1 j).eval x| ≤ (j + 1) * chebRatio (1 + ε / 2) ^ j := by
        simpa only [Real.sqrt_one, one_mul] using
          abs_varianceChebyshev_eval_le 1 (by norm_num) j hR
            (show |x| ≤ 2 * Real.sqrt 1 * (1 + ε / 2) by rw [Real.sqrt_one]; nlinarith)
      have hp : chebRatio (1 + ε / 2) ^ j ≤ Real.exp 2 :=
        (pow_le_pow_right₀ (one_le_chebRatio hR) hjD).trans hpow
      rw [abs_mul]
      apply mul_le_mul (hb j hjD) _ (abs_nonneg _) hB
      apply hU.trans
      apply mul_le_mul (by exact_mod_cast Nat.add_le_add_right hjD 1) hp
        (pow_nonneg (zero_le_one.trans (one_le_chebRatio hR)) _) (by positivity)
    _ = _ := by simp; ring

/-- A polynomial bound on the spectral norm of the actual horizontal input.
This is the norm that multiplies the original MP inverse truncation tail. -/
noncomputable def horizontalNormRadius (D : ℕ) (B eH : ℝ) : ℝ :=
  6 + B * (Real.exp 2 * (D + 1) ^ 2 + 1) + eH

theorem horizontalNorm_bound {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) {B ε eH : ℝ}
    (hB : 0 ≤ B) (hb : ∀ j ≤ D, |b j| ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hscale : (D : ℝ) ^ 2 * ε ≤ 1)
    (hQ : QFBound (evaluate v f) (2 + ε))
    (hH : QFBound (horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
      (evaluateFramed v (properHorizontalPolynomial b D f))) eH) :
    QFBound (evaluateFramed v (properHorizontalPolynomial b D f)) (horizontalNormRadius D B eH) := by
  have hp : QFBound (aeval (evaluate v f) (variancePolynomial b D 1))
      (2 + ε + B * (D + 1) ^ 2 * Real.exp 2) := by
    have hself : IsSelfAdjoint (evaluate v f) :=
      (Matrix.isHermitian_iff_isSymm.mpr hQ.1).isSelfAdjoint
    rw [← cfc_polynomial _ _ hself]
    exact QFBound_cfc hQ.1 (fun x hx => variancePolynomial_one_abs_le b D hB hb hε
      (by linarith) (abs_le.mpr (spectrum_subset_Icc_of_QFBound hQ hx)) hscale)
  have hi : QFBound (1 : Mat d) 1 := by
    refine ⟨Matrix.isSymm_one, fun x => ?_⟩
    have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    simp [abs_of_nonneg hx]
  have h := ((hp.sub (hi.smul (b 0))).sub hQ).sub hH
  have heq : (aeval (evaluate v f) (variancePolynomial b D 1) - b 0 • (1 : Mat d) - evaluate v f) -
      horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
        (evaluateFramed v (properHorizontalPolynomial b D f)) =
      evaluateFramed v (properHorizontalPolynomial b D f) := by
    unfold horizonErr
    abel
  rw [heq] at h
  apply h.mono
  unfold horizontalNormRadius
  have hb0 := hb 0 (Nat.zero_le _)
  nlinarith

/-- A spectral failure and the already-controlled horizon failure are the
only additional bad events needed for the original norm-conditioned vertical estimate. -/
theorem horizontalNorm_failure_le {d m : ℕ} (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ)
    {B ε eH : ℝ} (hB : 0 ≤ B) (hb : ∀ j ≤ D, |b j| ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hscale : (D : ℝ) ^ 2 * ε ≤ 1) :
    gaussianSample d m {v | ¬ QFBound (evaluateFramed v (properHorizontalPolynomial b D f))
      (horizontalNormRadius D B eH)} ≤
      gaussianSample d m {v | ¬ QFBound (evaluate v f) (2 + ε)} +
      gaussianSample d m {v | ¬ QFBound
        (horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
          (evaluateFramed v (properHorizontalPolynomial b D f))) eH} := by
  apply le_trans (measure_mono (t := {v | ¬ QFBound (evaluate v f) (2 + ε)} ∪
      {v | ¬ QFBound (horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
        (evaluateFramed v (properHorizontalPolynomial b D f))) eH}) ?_) (measure_union_le _ _)
  intro v hv
  by_contra hn
  have hq : QFBound (evaluate v f) (2 + ε) := by
    by_contra hh
    exact hn (Or.inl hh)
  have hh : QFBound (horizonErr (b 0) (variancePolynomial b D 1) (evaluate v f)
      (evaluateFramed v (properHorizontalPolynomial b D f))) eH := by
    by_contra hh
    exact hn (Or.inr hh)
  exact hv (horizontalNorm_bound v b D f hB hb hε hε1 hscale hq hh)

end EllipsoidFitting.Graph.ProperRecursion
