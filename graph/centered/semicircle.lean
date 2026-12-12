import graph.semicircle.recurrence
import Mathlib.Algebra.BigOperators.Ring.Finset
import random_matrix.gaussian
import graph.labeling_isomorphism

/-!
# Semicircle

This module collects the following parts, each in its own section:

- `semicircle_entry_expansion`: Exact centering expansion for actual semicircle residual entries
- `semicircle_polynomial`: Concrete polynomials for the compensated semicircle residual
- `semicircle_iso_reduction`: Isomorphism collection preserves the complete centered semicircle error
-/

/-! ## `semicircle_entry_expansion` -/

section

/-!
# Exact centering expansion for actual semicircle residual entries

Fix one pair of matrix indices for each ordered residual copy. Products of
those scalar entries admit the ordinary finite inclusion-exclusion formula.
Every term is an actual polynomial statistic, so Gaussian integration passes
through the finite sum. Matrix factors are not commuted in this argument.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

/-- A product of entries from the actual uncentered semicircle residuals. -/
noncomputable def semicircleEntryProduct {d m : ℕ} {C : Type*}
    (f : DerivationTree →₀ ℝ) (order : C → ℕ) (left right : C → Fin d)
    (copies : Finset C) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ c ∈ copies, semicircleError f (order c) v (left c) (right c)

/-- The corresponding product of actual Gaussian means. -/
noncomputable def semicircleEntryMeanProduct {d m : ℕ} {C : Type*}
    (f : DerivationTree →₀ ℝ) (order : C → ℕ) (left right : C → Fin d)
    (copies : Finset C) : ℝ :=
  ∏ c ∈ copies, semicircleBias d m f (order c) (left c) (right c)

/-- A product of entries from the actual centered residual copies. -/
noncomputable def centeredSemicircleEntryProduct {d m : ℕ} {C : Type*}
    (f : DerivationTree →₀ ℝ) (order : C → ℕ) (left right : C → Fin d)
    (copies : Finset C) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ c ∈ copies, centeredSemicircleError f (order c) v (left c) (right c)

theorem semicircleEntryProduct_isPolyFn {d m : ℕ} {C : Type*}
    (f : DerivationTree →₀ ℝ) (order : C → ℕ) (left right : C → Fin d)
    (copies : Finset C) : IsPolyFn (semicircleEntryProduct (m := m) f order left right copies) := by
  apply IsPolyFn.prod
  intro c _
  exact semicircleError_isPolyFn f (order c) (left c) (right c)

theorem centeredSemicircleEntryProduct_isPolyFn {d m : ℕ} {C : Type*}
    (f : DerivationTree →₀ ℝ) (order : C → ℕ) (left right : C → Fin d)
    (copies : Finset C) :
    IsPolyFn (centeredSemicircleEntryProduct (m := m) f order left right copies) := by
  apply IsPolyFn.prod
  intro c _
  exact centeredSemicircleError_isPolyFn f (order c) (left c) (right c)

/-- Exact pointwise inclusion-exclusion keeps the actual uncentered residual
on unselected copies and its actual mean on selected copies. -/
theorem centeredSemicircleEntryProduct_eq_subsets {d m : ℕ} {C : Type*}
    (f : DerivationTree →₀ ℝ) (order : C → ℕ) (left right : C → Fin d)
    (copies : Finset C) (v : Fin m → Fin d → ℝ) :
    centeredSemicircleEntryProduct f order left right copies v =
      ∑ selected ∈ copies.powerset, (-1 : ℝ) ^ selected.card *
        semicircleEntryProduct f order left right (copies \ selected) v *
        semicircleEntryMeanProduct (m := m) f order left right selected := by
  classical
  simpa only [centeredSemicircleEntryProduct, centeredSemicircleError, Matrix.sub_apply,
    semicircleEntryProduct, semicircleEntryMeanProduct] using
      (Finset.prod_sub
        (fun c => semicircleError f (order c) v (left c) (right c))
        (fun c => semicircleBias d m f (order c) (left c) (right c)) copies)

/-- Every mean-selection term is integrable under the actual Gaussian sample
law. The assertion uses the established polynomiality of the residual. -/
theorem semicircleEntrySelection_integrable {d m : ℕ} {C : Type*}
    (f : DerivationTree →₀ ℝ) (order : C → ℕ) (left right : C → Fin d)
    (copies selected : Finset C) :
    Integrable (fun v : Fin m → Fin d → ℝ => (-1 : ℝ) ^ selected.card *
      semicircleEntryProduct f order left right (copies \ selected) v *
      semicircleEntryMeanProduct (m := m) f order left right selected)
      (gaussianSample d m) := by
  classical
  exact (((semicircleEntryProduct_isPolyFn f order left right (copies \ selected)).smul
    ((-1 : ℝ) ^ selected.card)).mul
      (IsPolyFn.const (semicircleEntryMeanProduct (m := m) f order left right selected))).integrable

/-- Exact Gaussian inclusion-exclusion for the actual centered matrix-entry
products, with no assumed Wick expansion, independence or dimension bound. -/
theorem integral_centeredSemicircleEntryProduct_eq_subsets {d m : ℕ} {C : Type*}
    (f : DerivationTree →₀ ℝ) (order : C → ℕ) (left right : C → Fin d)
    (copies : Finset C) :
    (∫ v : Fin m → Fin d → ℝ, centeredSemicircleEntryProduct f order left right copies v
      ∂gaussianSample d m) =
      ∑ selected ∈ copies.powerset, (-1 : ℝ) ^ selected.card *
        semicircleEntryMeanProduct (m := m) f order left right selected *
        (∫ v : Fin m → Fin d → ℝ,
          semicircleEntryProduct f order left right (copies \ selected) v
          ∂gaussianSample d m) := by
  classical
  simp_rw [centeredSemicircleEntryProduct_eq_subsets]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro selected _
    rw [integral_mul_const, integral_const_mul]
    ring
  · intro selected _
    exact semicircleEntrySelection_integrable f order left right copies selected

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `semicircle_polynomial` -/

section

/-!
# Concrete polynomials for the compensated semicircle residual

The polynomial retains the Chebyshev term, the horizontal-chain term, and
the constant mean subtraction before taking a trace power. This is an exact
representation of the centered statistic, without a moment-bound input.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

/-- Polynomial entries of an arbitrary framed graph combination. -/
noncomputable def framedPolynomial (d m : ℕ) (H : FramedCombination) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  Finsupp.linearCombination ℝ (fun t => t.toShape.matrixPolynomial d m) H

theorem framedPolynomial_eval {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (i l : Fin d) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      (framedPolynomial d m H i l) = evaluateFramed v H i l := by
  classical
  simp only [framedPolynomial, evaluateFramed, Finsupp.linearCombination_apply,
    Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    MvPolynomial.smul_eval, BipartiteShape.matrixPolynomial_eval]

/-- The whole signed residual, before subtracting its Gaussian expectation. -/
noncomputable def semicircleResidualPolynomial (d m : ℕ)
    (f : DerivationTree →₀ ℝ) (j : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  aeval (evaluatePolynomial d m f) (varianceChebyshev 1 j) -
    framedPolynomial d m (properHorizontalChain f j)

theorem semicircleResidualPolynomial_eval {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) (i l : Fin d) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      (semicircleResidualPolynomial d m f j i l) = semicircleError f j v i l := by
  classical
  simp only [semicircleResidualPolynomial, semicircleError, Matrix.sub_apply, map_sub,
    framedPolynomial_eval, Polynomial.aeval_eq_sum_range, Matrix.sum_apply,
    Matrix.smul_apply, map_sum, MvPolynomial.smul_eval, smul_eq_mul,
    evaluatePolynomial_pow_eval]

/-- Mean compensation is performed inside the actual entry polynomials. -/
noncomputable def centeredSemicirclePolynomial (d m : ℕ)
    (f : DerivationTree →₀ ℝ) (j : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  semicircleResidualPolynomial d m f j -
    Matrix.of (fun i l => (MvPolynomial.C (semicircleBias d m f j i l) :
      MvPolynomial (Fin m × Fin d) ℝ))

theorem centeredSemicirclePolynomial_eval {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) (i l : Fin d) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      (centeredSemicirclePolynomial d m f j i l) =
        centeredSemicircleError f j v i l := by
  simp only [centeredSemicirclePolynomial, centeredSemicircleError,
    Matrix.sub_apply, Matrix.of_apply, map_sub, MvPolynomial.eval_C,
    semicircleResidualPolynomial_eval]

/-- Compensation removes the exact Gaussian constant component entry by entry. -/
theorem integral_centeredSemicircleError_entry {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (i l : Fin d) :
    (∫ v, centeredSemicircleError f j v i l ∂gaussianSample d m) = 0 := by
  change (∫ v, semicircleError f j v i l - semicircleBias d m f j i l
    ∂gaussianSample d m) = 0
  rw [integral_sub (semicircleError_isPolyFn f j i l).integrable (integrable_const _)]
  simp [semicircleBias]

theorem centeredSemicirclePolynomial_expectation_zero {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (i l : Fin d) :
    gaussianPolynomialExpectation d m (centeredSemicirclePolynomial d m f j i l) = 0 := by
  rw [← integral_sample_polynomial]
  simpa only [centeredSemicirclePolynomial_eval] using
    integral_centeredSemicircleError_entry f j i l

theorem centeredSemicirclePolynomial_pow_eval {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j k : ℕ) (v : Fin m → Fin d → ℝ) (i l : Fin d) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      ((centeredSemicirclePolynomial d m f j ^ k) i l) =
        (centeredSemicircleError f j v ^ k) i l := by
  induction k generalizing i l with
  | zero =>
    by_cases hil : i = l <;> simp [pow_zero, hil]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, map_sum, map_mul, ih,
      centeredSemicirclePolynomial_eval]

/-- This signed polynomial retains compensation separately in every ordered copy. -/
noncomputable def centeredSemicircleTracePolynomial (d m : ℕ)
    (f : DerivationTree →₀ ℝ) (j k : ℕ) : MvPolynomial (Fin m × Fin d) ℝ :=
  (centeredSemicirclePolynomial d m f j ^ k).trace

theorem centeredSemicircleTracePolynomial_eval {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j k : ℕ) (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      (centeredSemicircleTracePolynomial d m f j k) =
        (centeredSemicircleError f j v ^ k).trace := by
  simp only [centeredSemicircleTracePolynomial, Matrix.trace, Matrix.diag,
    map_sum, centeredSemicirclePolynomial_pow_eval]

/-- All centered trace moments have this explicit finite Gaussian expansion.
Bounding its surviving compensated diagrams is a separate obligation. -/
theorem integral_centeredSemicircle_trace_pow {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j k : ℕ) :
    (∫ v, (centeredSemicircleError f j v ^ k).trace ∂gaussianSample d m) =
      gaussianPolynomialExpectation d m (centeredSemicircleTracePolynomial d m f j k) := by
  simpa only [centeredSemicircleTracePolynomial_eval] using
    (integral_sample_polynomial (centeredSemicircleTracePolynomial d m f j k))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `semicircle_iso_reduction` -/

section

/-!
# Isomorphism collection preserves the complete centered semicircle error

Collection precedes absolute values. It preserves the horizontal operation
as well as the evaluated matrix, so the actual residual, mean, and centered
trace moments are unchanged for arbitrary signed coefficient vectors.
-/

open MeasureTheory
open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

theorem semicircleError_collect {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) :
    semicircleError (IsomorphismReduction.collect f) j v = semicircleError f j v := by
  unfold semicircleError
  rw [IsomorphismReduction.collect_evaluate f d m v,
    IsomorphismReduction.collect_horizontal f d m v j]

theorem semicircleBias_collect (d m : ℕ) (f : DerivationTree →₀ ℝ) (j : ℕ) :
    semicircleBias d m (IsomorphismReduction.collect f) j = semicircleBias d m f j := by
  ext i l
  unfold semicircleBias
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v =>
    congrArg (fun A : Mat d => A i l) (semicircleError_collect f j v)

theorem centeredSemicircleError_collect {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) :
    centeredSemicircleError (IsomorphismReduction.collect f) j v =
      centeredSemicircleError f j v := by
  simp only [centeredSemicircleError,semicircleError_collect,semicircleBias_collect]

theorem integral_centeredSemicircle_trace_collect (d m : ℕ)
    (f : DerivationTree →₀ ℝ) (j k : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      (centeredSemicircleError (IsomorphismReduction.collect f) j v^k).trace
      ∂gaussianSample d m) =
    (∫ v : Fin m → Fin d → ℝ, (centeredSemicircleError f j v^k).trace
      ∂gaussianSample d m) := by
  simp only [centeredSemicircleError_collect]

theorem centeredSemicircleTracePolynomial_expectation_collect (d m : ℕ)
    (f : DerivationTree →₀ ℝ) (j k : ℕ) :
    gaussianPolynomialExpectation d m
        (centeredSemicircleTracePolynomial d m (IsomorphismReduction.collect f) j k) =
      gaussianPolynomialExpectation d m (centeredSemicircleTracePolynomial d m f j k) := by
  rw [← integral_centeredSemicircle_trace_pow,← integral_centeredSemicircle_trace_pow]
  exact integral_centeredSemicircle_trace_collect d m f j k

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
