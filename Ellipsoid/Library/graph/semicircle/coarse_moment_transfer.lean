import Mathlib
import Ellipsoid.Library.graph.offdiag.lift
import Ellipsoid.Library.graph.semicircle.bias

/-! # Coarse moment transfer -/

section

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

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

section

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open ProperRecursion

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
