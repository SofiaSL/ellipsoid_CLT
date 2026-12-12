import Mathlib
import Ellipsoid.Library.model.invariance

/-! # Gaussian -/

section

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting.Graph

theorem gaussian_pow_integrable (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  have hk : MemLp id (k : ℝ≥0∞) (gaussianReal 0 v) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := v) (k : ℝ≥0)
  refine hk.integrable_norm_pow'.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

private theorem gaussian_mgf_deriv (v : ℝ) :
    deriv (fun t => Real.exp (v * t ^ 2 / 2)) =
      fun t => v * t * Real.exp (v * t ^ 2 / 2) := by
  ext t
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
    DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
    Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  ring

private theorem gaussian_mgf_deriv_two (v : ℝ) :
    deriv (fun t => v * t * Real.exp (v * t ^ 2 / 2)) =
      fun t => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2) := by
  ext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), gaussian_mgf_deriv]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
  simp only [deriv_const', zero_mul, deriv_id'', mul_one, zero_add]
  ring

private theorem gaussian_mgf_deriv_three (v : ℝ) :
    deriv (fun t => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2)) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2) := by
  ext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), gaussian_mgf_deriv]
  simp only [deriv_const_add, deriv_const_mul_field, deriv_pow_field, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  ring

theorem gaussian_moment_two (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    sub_zero] using (variance_fun_id_gaussianReal (μ := 0) (v := v))

theorem gaussian_moment_four (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 4
  simp only [Pi.pow_apply] at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, show 4 = 3 + 1 from rfl, iteratedDeriv_succ',
    show 3 = 2 + 1 from rfl, show 2 = 1 + 1 from rfl, iteratedDeriv_zero,
    gaussian_mgf_deriv, gaussian_mgf_deriv_two, gaussian_mgf_deriv_three]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  simp [deriv_const_mul_id]

end EllipsoidFitting.Graph

end

section

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- Uncurrying `(Fin m → Fin d → ℝ) ≃ (Fin m × Fin d → ℝ)` identifies `gaussianSample d m` with
the i.i.d. product of `m d` copies of `𝒩(0, 1/d)`. -/
theorem gaussianSample_eq_map_curry (d m : ℕ) :
    (Measure.pi fun _ : Fin m × Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹).map
      (MeasurableEquiv.curry (Fin m) (Fin d) ℝ) = gaussianSample d m := by
  have := Measure.infinitePi_map_curry
    (fun (_ : Fin m) (_ : Fin d) => gaussianReal 0 (d : ℝ≥0)⁻¹)
  simp only [Measure.infinitePi_eq_pi] at this
  exact this

namespace IsPolyFn

end IsPolyFn

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- The centered Gaussian moments, evaluated by the exact two-step recurrence. -/
noncomputable def centeredGaussianMoment (variance : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => variance * (n + 1 : ℕ) * centeredGaussianMoment variance n

/-- Even centered Gaussian moments have the usual odd-factor product. -/
theorem centeredGaussianMoment_even (variance : ℝ) (n : ℕ) :
    centeredGaussianMoment variance (2 * n) =
      (∏ i ∈ Finset.range n, (2 * i + 1 : ℝ)) * variance ^ n := by
  induction n with
  | zero => simp [centeredGaussianMoment]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, centeredGaussianMoment,
      ih, Finset.prod_range_succ, pow_succ]
    push_cast
    ring

private theorem centeredGaussianMGF_deriv (variance : ℝ) :
    deriv (fun t => Real.exp (variance * t ^ 2 / 2)) =
      fun t => variance * (t * Real.exp (variance * t ^ 2 / 2)) := by
  ext t
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
    DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
    Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  ring

/-- The exact recurrence for all scalar centered Gaussian moments. -/
theorem integral_gaussian_pow_add_two (variance : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) ∂gaussianReal 0 variance) =
      (variance : ℝ) * (n + 1 : ℕ) *
        ∫ x : ℝ, x ^ n ∂gaussianReal 0 variance := by
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
    (μ := gaussianReal 0 variance) (by simp) (n + 2)
  have hn := iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
    (μ := gaussianReal 0 variance) (by simp) n
  simp only [Pi.pow_apply] at hm hn
  rw [← hm, ← hn]
  simp only [mgf_fun_id_gaussianReal, zero_mul, zero_add]
  rw [show n + 2 = (n + 1) + 1 from rfl, iteratedDeriv_succ',
    centeredGaussianMGF_deriv, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero, Nat.choose_one_right, mul_assoc]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- Scalar Gaussian integration is computed by the explicit moment recurrence. -/
theorem integral_gaussian_pow_eq_moment (variance : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂gaussianReal 0 variance) =
      centeredGaussianMoment variance n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [centeredGaussianMoment]
  | one => simp [centeredGaussianMoment, integral_id_gaussianReal]
  | more n ih _ =>
    rw [centeredGaussianMoment, integral_gaussian_pow_add_two, ih]

namespace IsPolyFn

end IsPolyFn

namespace Graph.BipartiteShape

end Graph.BipartiteShape


end EllipsoidFitting

end
