import Mathlib
import Ellipsoid.Library.tighter.chi_square

/-! # Chi-square moments and Gaussian norm bounds (worker A05) -/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace EllipsoidFitting.TighterWindow

theorem zero_mem_interior_integrableExpSet_chiSq (k : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (chiSq k) (stdGaussianPi k)) := by
  have hsub : Set.Iio (1 / 2 : ℝ) ⊆ integrableExpSet (chiSq k) (stdGaussianPi k) :=
    fun t ht => integrable_exp_mul_chiSq k ht
  exact interior_mono hsub (by rw [interior_Iio]; norm_num)

theorem integrable_chiSq_pow (k n : ℕ) :
    Integrable (fun g => chiSq k g ^ n) (stdGaussianPi k) :=
  integrable_pow_of_mem_interior_integrableExpSet (zero_mem_interior_integrableExpSet_chiSq k) n

theorem mgf_chiSq_eventuallyEq (k : ℕ) :
    mgf (chiSq k) (stdGaussianPi k) =ᶠ[𝓝 0] fun t => (1 - 2 * t) ^ (-((k : ℝ) / 2)) :=
  Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) fun _ ht => mgf_chiSq k ht

theorem hasDerivAt_one_sub_two_mul_rpow (a : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (fun t : ℝ => (1 - 2 * t) ^ a) (-2 * a * (1 - 2 * t) ^ (a - 1)) t := by
  have h : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  convert h.rpow_const (p := a) (Or.inl (by linarith)) using 1

theorem deriv_one_sub_two_mul_rpow_eventuallyEq (a : ℝ) :
    deriv (fun t : ℝ => (1 - 2 * t) ^ a) =ᶠ[𝓝 0] fun t => -2 * a * (1 - 2 * t) ^ (a - 1) :=
  Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) fun _ ht =>
    (hasDerivAt_one_sub_two_mul_rpow a ht).deriv

/-- `E X = k`. -/
theorem integral_chiSq (k : ℕ) : ∫ g, chiSq k g ∂stdGaussianPi k = k := by
  have h := iteratedDeriv_mgf_zero (zero_mem_interior_integrableExpSet_chiSq k) 1
  rw [(mgf_chiSq_eventuallyEq k).iteratedDeriv_eq, iteratedDeriv_one,
    (hasDerivAt_one_sub_two_mul_rpow _ (by norm_num : (0 : ℝ) < 1 / 2)).deriv] at h
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one, pow_one] at h
  rw [← h]
  ring

/-- `E X² = k (k + 2)`. -/
theorem integral_chiSq_sq (k : ℕ) :
    ∫ g, chiSq k g ^ 2 ∂stdGaussianPi k = (k : ℝ) * (k + 2) := by
  have h := iteratedDeriv_mgf_zero (zero_mem_interior_integrableExpSet_chiSq k) 2
  rw [(mgf_chiSq_eventuallyEq k).iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one,
    (deriv_one_sub_two_mul_rpow_eventuallyEq _).deriv_eq,
    (((hasDerivAt_one_sub_two_mul_rpow (-((k : ℝ) / 2) - 1)
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (-2 * -((k : ℝ) / 2)))).deriv] at h
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one] at h
  have e : (fun ω => (chiSq k ^ 2) ω) = fun g => chiSq k g ^ 2 := by
    funext g; simp
  rw [e] at h
  rw [← h]
  ring

/-- The Euclidean norm `‖g‖ = √(∑ᵢ gᵢ²)` (on `Fin k → ℝ`, whose `Norm` is the sup norm). -/
noncomputable def gNorm (k : ℕ) (g : Fin k → ℝ) : ℝ := √(chiSq k g)

/-- `P(‖g‖ ≥ √k + t) ≤ exp (-t²/2)` for `t ≥ 0`. -/
theorem gNorm_upper_tail (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianPi k).real {g | √(k : ℝ) + t ≤ gNorm k g} ≤ exp (-(t ^ 2 / 2)) := by
  refine le_trans (measureReal_mono ?_) (chiSq_upper_tail k (x := t ^ 2 / 2) (by positivity))
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg ⊢
  unfold gNorm at hg
  have hu0 : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
  have huu : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (by positivity)
  have hX : (√(k : ℝ) + t) ^ 2 ≤ chiSq k g := by
    have := pow_le_pow_left₀ (by positivity) hg 2
    rwa [Real.sq_sqrt (chiSq_nonneg g)] at this
  have hs : √((k : ℝ) * (t ^ 2 / 2)) ≤ √(k : ℝ) * t := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, huu]
    nlinarith [sq_nonneg t]
  nlinarith

end EllipsoidFitting.TighterWindow
