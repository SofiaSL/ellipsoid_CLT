import Mathlib
import tighter.chi_square_norm

/-!
# Even moments of the standard Gaussian and of `h² - 1`

For `h ∼ N(0, 1)`:

* `iteratedDeriv_one_sub_two_mul_rpow`: the `m`-th derivative of `(1 - 2t)^a` on `t < 1/2`;
* `integral_sq_pow_gaussian`: `E (h²)^m = ∏_{j<m} (1 + 2j)` (via the mgf `(1 - 2t)^{-1/2}` of `h²`);
* `integral_sqsub_*`: `E(h² - 1) = 0`, `E(h² - 1)² = 2`, `E(h² - 1)⁴ = 60`;
* `integrable_sqsub_pow`: every power of `h² - 1` is integrable.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Finset

namespace EllipsoidFitting.TighterWindow

/-- `m`-th derivative of `(1 - 2t)^a` for `t < 1/2`. -/
theorem iteratedDeriv_one_sub_two_mul_rpow (a : ℝ) (m : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    iteratedDeriv m (fun t : ℝ => (1 - 2 * t) ^ a) t =
      (∏ j ∈ range m, (-2 * (a - j))) * (1 - 2 * t) ^ (a - m) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℝ => (1 - 2 * t) ^ a) =ᶠ[𝓝 t]
        fun s => (∏ j ∈ range m, (-2 * (a - j))) * (1 - 2 * s) ^ (a - m) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => ih hs
    rw [hev.deriv_eq, ((hasDerivAt_one_sub_two_mul_rpow (a - m) ht).const_mul _).deriv,
      prod_range_succ]
    push_cast
    rw [show a - m - 1 = a - (m + 1 : ℝ) by ring]
    ring

theorem integrable_exp_mul_sq_gauss {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => exp (t * (fun x : ℝ => x ^ 2) x)) (gaussianReal 0 1) :=
  integrable_exp_mul_sq_std ht

theorem zero_mem_interior_integrableExpSet_sq :
    (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x ^ 2) (gaussianReal 0 1)) := by
  have hsub : Set.Iio (1 / 2 : ℝ) ⊆ integrableExpSet (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    fun t ht => integrable_exp_mul_sq_std ht
  exact interior_mono hsub (by rw [interior_Iio]; norm_num)

theorem mgf_sq_gaussian {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun x : ℝ => x ^ 2) (gaussianReal 0 1) t = (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
  unfold mgf
  rw [integral_exp_mul_sq_std ht, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]

/-- `E (h²)^m = ∏_{j<m} (1 + 2j)` for `h ∼ N(0,1)`. -/
theorem integral_sq_pow_gaussian (m : ℕ) :
    ∫ x, (x ^ 2) ^ m ∂gaussianReal 0 1 = ∏ j ∈ range m, (1 + 2 * (j : ℝ)) := by
  have h := iteratedDeriv_mgf_zero zero_mem_interior_integrableExpSet_sq m
  have hev : mgf (fun x : ℝ => x ^ 2) (gaussianReal 0 1) =ᶠ[𝓝 0]
      fun t => (1 - 2 * t) ^ (-(1 / 2 : ℝ)) :=
    Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      fun _ ht => mgf_sq_gaussian ht
  rw [hev.iteratedDeriv_eq, iteratedDeriv_one_sub_two_mul_rpow _ _ (by norm_num : (0:ℝ) < 1/2)]
    at h
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one] at h
  have e : (fun ω => ((fun x : ℝ => x ^ 2) ^ m) ω) = fun x : ℝ => (x ^ 2) ^ m := by
    funext x; simp
  rw [e] at h
  rw [← h]
  apply prod_congr rfl; intro j _; ring

theorem integrable_sq_pow_gaussian (m : ℕ) :
    Integrable (fun x : ℝ => (x ^ 2) ^ m) (gaussianReal 0 1) := by
  have := integrable_pow_of_mem_interior_integrableExpSet zero_mem_interior_integrableExpSet_sq m
  simpa using this

/-- Every power of `h² - 1` is integrable. -/
theorem integrable_sqsub_pow (k : ℕ) :
    Integrable (fun x : ℝ => (x ^ 2 - 1) ^ k) (gaussianReal 0 1) := by
  have : (fun x : ℝ => (x ^ 2 - 1) ^ k) =
      fun x => ∑ j ∈ range (k + 1), (x ^ 2) ^ j * (-1 : ℝ) ^ (k - j) * (k.choose j) := by
    funext x; rw [sub_eq_add_neg, add_pow]
  rw [this]
  exact integrable_finsetSum _ fun j _ => ((integrable_sq_pow_gaussian j).mul_const _).mul_const _

/-- Expectation of a polynomial in `h²` from the moments. -/
theorem integral_sqsub_pow (k : ℕ) :
    ∫ x, (x ^ 2 - 1) ^ k ∂gaussianReal 0 1 =
      ∑ j ∈ range (k + 1), (∏ i ∈ range j, (1 + 2 * (i : ℝ))) * (-1 : ℝ) ^ (k - j) * (k.choose j) := by
  have : (fun x : ℝ => (x ^ 2 - 1) ^ k) =
      fun x => ∑ j ∈ range (k + 1), (x ^ 2) ^ j * (-1 : ℝ) ^ (k - j) * (k.choose j) := by
    funext x; rw [sub_eq_add_neg, add_pow]
  rw [this, integral_finsetSum _ fun j _ => ((integrable_sq_pow_gaussian j).mul_const _).mul_const _]
  apply sum_congr rfl; intro j _
  rw [integral_mul_const, integral_mul_const, integral_sq_pow_gaussian]

theorem integral_sqsub_one : ∫ x, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  have := integral_sqsub_pow 1
  simp [sum_range_succ] at this
  simpa using this

theorem integral_sqsub_two : ∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  rw [integral_sqsub_pow 2]
  simp [sum_range_succ, prod_range_succ]
  norm_num

theorem integral_sqsub_four : ∫ x, (x ^ 2 - 1) ^ 4 ∂gaussianReal 0 1 = 60 := by
  rw [integral_sqsub_pow 4]
  simp [sum_range_succ, prod_range_succ, Nat.choose]
  norm_num

end EllipsoidFitting.TighterWindow
