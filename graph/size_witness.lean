import graph.exact_covariance
import graph.variance.classes
import graph.product_gaussian_polynomial_ibp
import graph.first.exit
import linalg.duality

/-!
# Size witness

This module collects the following parts, each in its own section:

- `second_moment`: Exact second moments and leading variance of signed graph expansions
- `size_witness`: The primal and dual witnesses at a total-size cutoff
-/

/-! ## `second_moment` -/

section

/-!
# Exact second moments and leading variance of signed graph expansions

Grouping by the actual graph isomorphism classes preserves cancellation in
signed coefficient vectors. On each class the finite labeling factor is at
most its leading value, hence the actual normalized second moment is bounded
by `leadingVariance`, rather than only by ordered squared coefficient mass.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative

namespace Cactus

private theorem covarianceKernel_self_congr {t u : DerivationTree}
    (h : graphSetoid.r t u) (d m : ℕ) :
    covarianceKernel (encode t).toShape (encode t).toShape d m =
      covarianceKernel (encode u).toShape (encode u).toShape d m := by
  obtain ⟨e⟩ := h
  simp only [covarianceKernel, e.matrix_eq]

/-- Exact normalized Gaussian covariance weight of a graph class. -/
noncomputable def exactClassWeight (d m : ℕ) : GraphClass → ℝ :=
  Quotient.lift
    (fun t => covarianceKernel (encode t).toShape (encode t).toShape d m)
    (fun _ _ h => covarianceKernel_self_congr h d m)

@[simp] theorem exactClassWeight_graphClass (d m : ℕ) (t : DerivationTree) :
    exactClassWeight d m (graphClass t) =
      covarianceKernel (encode t).toShape (encode t).toShape d m := rfl

/-- Exact covariance is constant within a graph class and zero across classes. -/
theorem covarianceKernel_encode_eq_classWeight (t u : DerivationTree) (d m : ℕ) :
    covarianceKernel (encode t).toShape (encode u).toShape d m =
      if graphClass t = graphClass u then exactClassWeight d m (graphClass t) else 0 := by
  by_cases h : graphClass t = graphClass u
  · rw [ite_eq_left h, exactClassWeight_graphClass]
    obtain ⟨e⟩ := (graphClass_eq_iff t u).mp h
    simp only [covarianceKernel, e.matrix_eq]
  · rw [ite_eq_right h, covarianceKernel_encode_eq]
    have hz : Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun e => h ((graphClass_eq_iff t u).mpr ⟨e⟩)⟩
    simp [hz]

theorem exactClassWeight_le {d m : ℕ} (hd : 0 < d) {γ : ℝ}
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2) (C : GraphClass) :
    exactClassWeight d m C ≤ classWeight γ C := by
  induction C using Quotient.inductionOn with
  | h t => exact covarianceKernel_encode_le_aspect t t d m hd hratio

end Cactus

namespace ProperRecursion

/-- Exact second moment after collecting all signed coefficients of each
isomorphism class. -/
theorem evaluate_second_moment_eq_sum_class_squares (f : DerivationTree →₀ ℝ) (d m : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m) / d =
      ∑ C ∈ f.support.image Cactus.graphClass, Cactus.exactClassWeight d m C *
        (∑ t ∈ f.support with Cactus.graphClass t = C, f t) ^ 2 := by
  rw [evaluate_second_moment]
  simp_rw [Cactus.covarianceKernel_encode_eq_classWeight]
  exact sum_class_kernel_eq f.support f Cactus.graphClass (Cactus.exactClassWeight d m)

/-- Actual Gaussian second moment is bounded by the leading variance for
arbitrary signed coefficients, including cancellations between encodings. -/
theorem evaluate_second_moment_le_leadingVariance (f : DerivationTree →₀ ℝ)
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m) / d ≤
      leadingVariance γ f := by
  rw [evaluate_second_moment_eq_sum_class_squares, leadingVariance_eq_sum_class_squares]
  exact Finset.sum_le_sum fun C _ =>
    mul_le_mul_of_nonneg_right (Cactus.exactClassWeight_le hd hratio C) (sq_nonneg _)

private theorem trace_evaluate_sq (f : DerivationTree →₀ ℝ) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    (evaluate v f ^ 2).trace = ∑ i : Fin d, ∑ j : Fin d, (evaluate v f i j) ^ 2 := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [(evaluate_isSymm f v).apply j i]

/-- The second trace moment satisfies the moment-field inequality with no
nonideal loss, at the actual aspect ratio or any larger nonnegative one. -/
theorem evaluate_second_trace_moment_le (f : DerivationTree →₀ ℝ)
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2) :
    (∫ v, (evaluate v f ^ 2).trace ∂gaussianSample d m) ≤ d * leadingVariance γ f := by
  have heq : (∫ v, (evaluate v f ^ 2).trace ∂gaussianSample d m) =
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m := by
    simp_rw [trace_evaluate_sq]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      exact integral_finsetSum _ fun j hj => ((evaluate_isPolyFn f i j).pow 2).integrable
    · intro i hi
      exact integrable_finsetSum _ fun j hj => ((evaluate_isPolyFn f i j).pow 2).integrable
  rw [heq]
  have h := evaluate_second_moment_le_leadingVariance f d m hd hratio
  exact (div_le_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mp h |>.trans_eq (mul_comm _ _)

end ProperRecursion
end EllipsoidFitting.Graph

end

/-! ## `size_witness` -/

section

/-!
# The primal and dual witnesses at a total-size cutoff

The witnesses `primalWitness` and `dualWitness` are used with the retained
expansion `evaluate v (retained b L D S)` as their matrix.
`primalWitness_split` and `dualWitness_split` write each witness error
as the horizon error, the proper-step error (`primalStepError`, `dualStepError`)
and the single first-exit residual. `graph/proper_correction.lean` expresses the
step errors through the seed and vertical errors. On the dual side the projection
gap `projPerp v 1` remains an explicit hypothesis of `dualWitness_posSemidef`.
-/

open Matrix Polynomial

namespace EllipsoidFitting.Graph.ProperRecursion

/-! ### Primal witness -/

/-- The actual correction error of the proper graph recursion. This definition
does not assert that the error is small. -/
noncomputable def primalStepError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ C : ℝ) (A : Mat d) (b : ℕ → ℝ) (L D S : ℕ) : Mat d :=
  evaluate v (step b L D S) + C • calR v - corrPrimal v γ A

/-- With the retained expansion as its matrix, the primal witness error has
three terms and no factor depending on derivation height: horizontal error,
proper-step error, and the first-exit boundary.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem primalWitness_split {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ C : ℝ) (p : ℝ[X]) (A : Mat d) (b : ℕ → ℝ) (L D S : ℕ) :
    primalWitness v γ C p (evaluate v (retained b L D S)) A =
      C⁻¹ • (aeval (evaluate v (retained b L D S)) p -
        (horizonErr C p (evaluate v (retained b L D S)) A +
          primalStepError v γ C A b L D S - evaluate v (residual b L D S))) := by
  rw [primalWitness, ← evaluate_residual]
  unfold primalStepError
  congr 1
  abel

/-- The deterministic PSD conclusion for the size cutoff, using a single
first-exit correction instead of an accumulated height error.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem primalWitness_fits {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) {γ C κ r eH eStep eBoundary : ℝ}
    (hγ : γ ≠ 1) (hC : 0 < C) (p : ℝ[X]) (A : Mat d)
    (b : ℕ → ℝ) (L D S : ℕ)
    (hQ : QFBound (evaluate v (retained b L D S)) r)
    (hp : ∀ x ∈ Set.Icc (-r) r, κ ≤ p.eval x)
    (hH : QFBound (horizonErr C p (evaluate v (retained b L D S)) A) eH)
    (hStep : QFBound (primalStepError v γ C A b L D S) eStep)
    (hBoundary : QFBound (evaluate v (residual b L D S)) eBoundary)
    (hbudget : eH + eStep + eBoundary ≤ κ) :
    IsFittingEllipsoid (primalWitness v γ C p (evaluate v (retained b L D S)) A) v := by
  refine ⟨?_, fun i => ?_⟩
  · rw [primalWitness_split]
    have hE := (hH.add hStep).sub hBoundary
    exact (((loewnerLB_aeval hQ p hp).sub_QFBound hE).smul
      (inv_nonneg.mpr hC.le)).posSemidef
        (mul_nonneg (inv_nonneg.mpr hC.le) (by linarith))
  · exact congrFun (constraintMap_primalWitness v hM hγ hC.ne' p _ A) i

/-! ### Dual witness -/

/-- The actual correction error of the proper graph recursion on the dual side.
This definition does not assert that the error is small. -/
noncomputable def dualStepError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ C c : ℝ) (A : Mat d) (b : ℕ → ℝ) (L D S : ℕ) : Mat d :=
  evaluate v (step b L D S) - (C * c) • calR v - corrDual v γ A

/-- The dual error has the same three terms as the primal one, plus the
projection gap.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem dualWitness_split {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ C c : ℝ) (p : ℝ[X]) (A : Mat d) (b : ℕ → ℝ) (L D S : ℕ) :
    dualWitness v γ C c p (evaluate v (retained b L D S)) A =
      C⁻¹ • (aeval (evaluate v (retained b L D S)) p -
        (horizonErr C p (evaluate v (retained b L D S)) A +
          dualStepError v γ C c A b L D S - evaluate v (residual b L D S))) -
        projPerp v 1 := by
  rw [dualWitness, ← evaluate_residual]
  unfold dualStepError
  congr 2
  abel

/-- Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem dualWitness_posSemidef {d m : ℕ} (v : Fin m → Fin d → ℝ)
    {γ C c κ r eH eStep eBoundary eG : ℝ} (hC : 0 < C)
    (p : ℝ[X]) (A : Mat d) (b : ℕ → ℝ) (L D S : ℕ)
    (hW : QFBound (evaluate v (retained b L D S)) r)
    (hp : ∀ x ∈ Set.Icc (-r) r, κ ≤ p.eval x)
    (hH : QFBound (horizonErr C p (evaluate v (retained b L D S)) A) eH)
    (hStep : QFBound (dualStepError v γ C c A b L D S) eStep)
    (hBoundary : QFBound (evaluate v (residual b L D S)) eBoundary)
    (hG : QFBound (projPerp v 1) eG)
    (hbudget : eH + eStep + eBoundary + C * eG ≤ κ) :
    (dualWitness v γ C c p (evaluate v (retained b L D S)) A).PosSemidef := by
  rw [dualWitness_split]
  have hE := (hH.add hStep).sub hBoundary
  have hL := (((loewnerLB_aeval hW p hp).sub_QFBound hE).smul
    (inv_nonneg.mpr hC.le)).sub_QFBound hG
  apply hL.posSemidef
  rw [sub_nonneg, ← div_eq_inv_mul, le_div_iff₀ hC]
  linarith

end EllipsoidFitting.Graph.ProperRecursion

end
