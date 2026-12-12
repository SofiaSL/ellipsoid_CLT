import graph.semicircle.bias
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import graph.weighted.offdiag_measurement_response
import graph.semicircle.recurrence

/-!
# Coarse moment transfer

This module collects the following parts, each in its own section:

- `catalan_moments`: Exact Catalan moments of the actual semicircle density
- `coarse_moment_transfer`: Coarse two-term transfer for the actual semicircle residual
-/

/-! ## `catalan_moments` -/

section

/-!
# Exact Catalan moments of the actual semicircle density

The cosine integration recurrence gives the central-binomial even powers on
`[0,π]`. After the existing semicircle substitution, the extra sine square
subtracts the next even cosine integral and produces the Catalan number. Odd
moments vanish by symmetry. No graph-moment hypothesis enters this identity.
-/

open MeasureTheory Polynomial Real
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private noncomputable def evenCosineIntegral (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * n)

private theorem evenCosineIntegral_recurrence (n : ℕ) :
    ((2 : ℝ) * n + 2) * evenCosineIntegral (n + 1) =
      ((2 : ℝ) * n + 1) * evenCosineIntegral n := by
  have h := integral_cos_pow_aux (2 * n) (a := (0 : ℝ)) (b := π)
  simp only [sin_pi, sin_zero, mul_zero, sub_self, zero_add] at h
  rw [show 2 * n + 2 = 2 * (n + 1) by omega] at h
  change evenCosineIntegral (n + 1) =
    (((2 * n : ℕ) : ℝ) + 1) * evenCosineIntegral n -
      (((2 * n : ℕ) : ℝ) + 1) * evenCosineIntegral (n + 1) at h
  push_cast at h
  nlinarith

private theorem evenCosineIntegral_centralBinom (n : ℕ) :
    (4 : ℝ) ^ n * evenCosineIntegral n = π * (Nat.centralBinom n : ℝ) := by
  induction n with
  | zero => simp [evenCosineIntegral]
  | succ n ih =>
    have hrec := evenCosineIntegral_recurrence n
    have hcb : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    calc
      ((n : ℝ) + 1) * ((4 : ℝ) ^ (n + 1) * evenCosineIntegral (n + 1)) =
          2 * (2 * n + 1) * ((4 : ℝ) ^ n * evenCosineIntegral n) := by
        rw [pow_succ]
        have hh := congrArg (fun x : ℝ => 2 * (4 : ℝ) ^ n * x) hrec
        nlinarith [hh]
      _ = 2 * (2 * n + 1) * (π * (Nat.centralBinom n : ℝ)) := by rw [ih]
      _ = ((n : ℝ) + 1) * (π * (Nat.centralBinom (n + 1) : ℝ)) := by
        have hh := congrArg (fun x : ℝ => π * x) hcb
        nlinarith [hh]

/-- The exact even moment of the actual semicircle density. -/
theorem unitSemicircleMoment_even (n : ℕ) :
    unitSemicircleMoment (2 * n) = (catalan n : ℝ) := by
  have hmoment : unitSemicircleMoment (2 * n) =
      (2 / π) * ((4 : ℝ) ^ n *
        (evenCosineIntegral n - evenCosineIntegral (n + 1))) := by
    unfold unitSemicircleMoment
    rw [integral_mul_semicircleDensity_eq_integral_cos
      (g := fun x : ℝ => x ^ (2 * n)) (by fun_prop)]
    have hpoint (θ : ℝ) : (2 * cos θ) ^ (2 * n) * sin θ ^ 2 =
        (4 : ℝ) ^ n * (cos θ ^ (2 * n) - cos θ ^ (2 * (n + 1))) := by
      rw [mul_pow, show (2 : ℝ) ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num,
        show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, Real.sin_sq]
      ring
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rfl
  have hcurrent := evenCosineIntegral_centralBinom n
  have hnext := evenCosineIntegral_centralBinom (n + 1)
  rw [pow_succ] at hnext
  have hreference : unitSemicircleMoment (2 * n) =
      2 * (Nat.centralBinom n : ℝ) - (Nat.centralBinom (n + 1) : ℝ) / 2 := by
    rw [hmoment]
    apply mul_left_cancel₀ Real.pi_ne_zero
    field_simp
    nlinarith [hcurrent, hnext]
  rw [hreference]
  have hcb : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hcat : ((n : ℝ) + 1) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
  nlinarith [hcb, hcat]

/-- Odd reference moments vanish by the symmetry of the actual density. -/
theorem unitSemicircleMoment_odd {k : ℕ} (hk : Odd k) : unitSemicircleMoment k = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x ^ k * semicircleDensity x) volume
  simp only [hk.neg_pow, semicircleDensity_neg, neg_mul, integral_neg] at h
  change -unitSemicircleMoment k = unitSemicircleMoment k at h
  linarith

/-- The Catalan reference sequence is exactly the actual law, in every order. -/
theorem unitSemicircleMoment_eq_catalan (k : ℕ) :
    unitSemicircleMoment k = catalanSemicircleMoment k := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · have heven : Even (2 * n) := ⟨n, by omega⟩
    rw [unitSemicircleMoment_even, catalanSemicircleMoment, ite_eq_left heven,
      show 2 * n / 2 = n by omega]
  · have hodd : Odd (2 * n + 1) := ⟨n, by omega⟩
    rw [unitSemicircleMoment_odd hodd, catalanSemicircleMoment,
      ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]

/-- A finite uniform error against the Catalan moments transfers directly to
the entire actual bias, with no separate reference-law premise. -/
theorem semicircleBias_QFBound_of_catalan_errors {d m : ℕ}
    (f : Quantitative.DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) {ε : ℝ} (hε : 0 ≤ ε)
    (herror : ∀ k ≤ j,
      |expectedNormalizedTraceMoment d m f k - catalanSemicircleMoment k| ≤ ε) :
    QFBound (semicircleBias d m f j) ((2 : ℝ) ^ j * ε) := by
  apply semicircleBias_QFBound_of_uniform_catalan_error f hj hε
  · intro k _
    exact unitSemicircleMoment_eq_catalan k
  · exact herror

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `coarse_moment_transfer` -/

section

/-! # Coarse two-term transfer for the actual semicircle residual -/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion

/-- The coarse polynomial and injective chain retain their own actual
moments until the final two-term weighted triangle inequality. -/
theorem semicircleError_norm_moment_of_polynomial_chain {d m q j : ℕ}
    (f : DerivationTree →₀ ℝ) (hq : 0 < q) {R : ℝ} (hR : 0 < R)
    (hP : (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 j)‖^(2*q) ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*R^(2*q))
    (hH : (∫ v, ‖evaluateFramed v (properHorizontalChain f j)‖^(2*q) ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*R^(2*q)) :
    (∫ v, ‖semicircleError f j v‖^(2*q) ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*(2*R)^(2*q) := by
  let A : Fin 2 → (Fin m → Fin d → ℝ) → Mat d :=
    ![fun v => aeval (evaluate v f) (varianceChebyshev 1 j),
      fun v => -evaluateFramed v (properHorizontalChain f j)]
  have hI (i : Fin 2) : Integrable (fun v => ‖A i v‖^(2*q)) (gaussianSample d m) := by
    fin_cases i
    · exact integrable_polynomial_matrix_norm_pow _
        (matrix_aeval_isPolyFn (evaluate_isPolyFn f) _) _
    · have hh := integrable_polynomial_matrix_norm_pow
        (fun v : Fin m → Fin d → ℝ => evaluateFramed v (properHorizontalChain f j))
        (evaluateFramed_isPolyFn _) (2*q)
      simpa [A] using hh
  have hM (i : Fin 2) : (∫ v, ‖A i v‖^(2*q) ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*R^(2*q) := by
    fin_cases i
    · simpa [A] using hP
    · simpa [A] using hH
  have hb := integral_norm_sum_pow_le_of_radii (Finset.univ : Finset (Fin 2)) A
    (fun _ => R) (show 0 < 2*q by omega) (fun _ _ => hR) (fun i _ => hI i) (fun i _ => hM i)
  simpa [Fin.sum_univ_two,A,semicircleError,sub_eq_add_neg,two_mul] using hb

/-- One dimension allowance is absorbed by the prescribed trace order. -/
theorem semicircleError_trace_moment_of_norm_radius {d m q j : ℕ}
    (f : DerivationTree →₀ ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hdim : (d : ℝ)+1 ≤ (2 : ℝ)^(2*q))
    (hN : (∫ v, ‖semicircleError f j v‖^(2*q) ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*R^(2*q)) :
    (∫ v, (semicircleError f j v^(2*q)).trace ∂gaussianSample d m) ≤
      (d : ℝ)*(2*R)^(2*q) := by
  have hi : Integrable (fun v : Fin m → Fin d → ℝ => ‖semicircleError f j v‖^(2*q))
      (gaussianSample d m) :=
    integrable_polynomial_matrix_norm_pow (semicircleError f j) (semicircleError_isPolyFn f j) _
  calc
    _ ≤ ∫ v, (d : ℝ)*‖semicircleError f j v‖^(2*q) ∂gaussianSample d m :=
      integral_mono ((IsPolyFn.trace_pow (semicircleError_isPolyFn f j) _).integrable)
        (hi.const_mul _) (fun v => symmetric_trace_even_le_norm (semicircleError_isSymm f j v) q)
    _ = (d : ℝ)*(∫ v, ‖semicircleError f j v‖^(2*q) ∂gaussianSample d m) := integral_const_mul _ _
    _ ≤ (d : ℝ)*(((d : ℝ)+1)*R^(2*q)) :=
      mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg d)
    _ ≤ (d : ℝ)*((2 : ℝ)^(2*q)*R^(2*q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdim (pow_nonneg hR _)) (Nat.cast_nonneg d)
    _ = _ := by rw [mul_pow]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
