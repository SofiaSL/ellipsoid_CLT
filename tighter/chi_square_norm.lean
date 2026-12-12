import tighter.chi_square

/-!
# Chi-square moments and Gaussian norm bounds (worker A05)

For `g ~ stdGaussianPi k` and `X = chiSq k g = ∑ᵢ gᵢ²`:

* `integral_chiSq`: `E X = k`; `integral_chiSq_sq`: `E X² = k(k+2)` (derivatives of the mgf
  `(1-2t)^(-k/2)` at `0`);
* `gNorm k g = √X`: `integral_gNorm_ge`: `E ‖g‖ ≥ k/√(k+2)`; `integral_gNorm_ge_sqrt`:
  `E ‖g‖ ≥ √(k-2)`; `integral_gNorm_pred_ge`: `E ‖g_{n-1}‖ ≥ √(n-3)` (the form used by GAP_G
  in `tighter/gaussian_scalars.lean`);
* `gNorm_upper_tail`: `P(‖g‖ ≥ √k + t) ≤ exp (-t²/2)` for `t ≥ 0`;
* `gNorm_lower_tail`: `P(‖g‖ ≤ √k - t) ≤ exp (-t²/4)` for `0 ≤ t ≤ √k`, `k ≥ 1`.

The bound `E ‖g‖ ≥ √(k-1)` (sharp form, via Gamma-function ratios or Gaussian Poincaré) is NOT
proved here; `√(k-2)` is what the polynomial/moment method gives.
-/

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

/-! ## The Gaussian norm -/

/-- The Euclidean norm `‖g‖ = √(∑ᵢ gᵢ²)` (on `Fin k → ℝ`, whose `Norm` is the sup norm). -/
noncomputable def gNorm (k : ℕ) (g : Fin k → ℝ) : ℝ := √(chiSq k g)

theorem integrable_gNorm (k : ℕ) : Integrable (gNorm k) (stdGaussianPi k) := by
  refine Integrable.mono' ((integrable_const 1).add (integrable_chiSq_pow k 1))
    ((measurable_chiSq k).sqrt.aestronglyMeasurable) (ae_of_all _ fun g => ?_)
  have h0 := chiSq_nonneg g
  unfold gNorm
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Pi.add_apply, pow_one]
  have := Real.sqrt_le_sqrt (show chiSq k g ≤ (1 + chiSq k g) ^ 2 by nlinarith)
  rw [Real.sqrt_sq (by linarith)] at this
  exact this

/-- Pointwise: `√x ≥ 3x/(2b) - x²/(2b³)` for `x ≥ 0`, `b > 0`. -/
theorem sqrt_ge_poly {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    3 / (2 * b) * x - 1 / (2 * b ^ 3) * x ^ 2 ≤ √x := by
  set r := √x with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg x
  have hrr : r ^ 2 = x := Real.sq_sqrt hx
  rw [← hrr]
  have key : 0 ≤ r * (r - b) ^ 2 * (r + 2 * b) := by positivity
  rw [show 3 / (2 * b) * (r ^ 2) - 1 / (2 * b ^ 3) * (r ^ 2) ^ 2 =
    r - r * (r - b) ^ 2 * (r + 2 * b) / (2 * b ^ 3) by field_simp; ring]
  have : 0 ≤ r * (r - b) ^ 2 * (r + 2 * b) / (2 * b ^ 3) := by positivity
  linarith

/-- `E ‖g‖ ≥ k / √(k+2)`. -/
theorem integral_gNorm_ge (k : ℕ) :
    (k : ℝ) / √((k : ℝ) + 2) ≤ ∫ g, gNorm k g ∂stdGaussianPi k := by
  set b := √((k : ℝ) + 2) with hb
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hbb : b ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by positivity)
  have hint : Integrable (fun g => 3 / (2 * b) * chiSq k g - 1 / (2 * b ^ 3) * chiSq k g ^ 2)
      (stdGaussianPi k) := by
    have h1 := (integrable_chiSq_pow k 1).const_mul (3 / (2 * b))
    have h2 := (integrable_chiSq_pow k 2).const_mul (1 / (2 * b ^ 3))
    simp only [pow_one] at h1
    exact h1.sub h2
  have hmono := integral_mono hint (integrable_gNorm k)
    (fun g => sqrt_ge_poly (chiSq_nonneg g) hb0)
  have i1 : Integrable (fun g => 3 / (2 * b) * chiSq k g) (stdGaussianPi k) := by
    simpa using (integrable_chiSq_pow k 1).const_mul (3 / (2 * b))
  rw [integral_sub i1 ((integrable_chiSq_pow k 2).const_mul _),
    integral_const_mul, integral_const_mul, integral_chiSq, integral_chiSq_sq] at hmono
  refine le_trans (le_of_eq ?_) hmono
  have hb3 : b ^ 3 = b * ((k : ℝ) + 2) := by rw [← hbb]; ring
  rw [hb3]
  field_simp
  ring

/-- `E ‖g‖ ≥ √(k-2)`. -/
theorem integral_gNorm_ge_sqrt (k : ℕ) :
    √((k : ℝ) - 2) ≤ ∫ g, gNorm k g ∂stdGaussianPi k := by
  refine le_trans ?_ (integral_gNorm_ge k)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hb0 : 0 < √((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sqrt_le_left (by positivity)]
  rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

/-- The GAP_G form: `E ‖g_{n-1}‖ ≥ √(n-3)` for `n ≥ 1`. -/
theorem integral_gNorm_pred_ge {n : ℕ} (hn : 1 ≤ n) :
    √((n : ℝ) - 3) ≤ ∫ g, gNorm (n - 1) g ∂stdGaussianPi (n - 1) := by
  have h := integral_gNorm_ge_sqrt (n - 1)
  have e : ((n - 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 3 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rwa [e] at h

/-! ## Norm deviation tails -/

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

/-- `P(‖g‖ ≤ √k - t) ≤ exp (-t²/4)` for `0 ≤ t ≤ √k`, `k ≥ 1`. -/
theorem gNorm_lower_tail {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) (htk : t ≤ √(k : ℝ)) :
    (stdGaussianPi k).real {g | gNorm k g ≤ √(k : ℝ) - t} ≤ exp (-(t ^ 2 / 4)) := by
  refine le_trans (measureReal_mono ?_) (chiSq_lower_tail hk (x := t ^ 2 / 4) (by positivity))
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg ⊢
  unfold gNorm at hg
  have hu0 : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
  have huu : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (by positivity)
  have hX : chiSq k g ≤ (√(k : ℝ) - t) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg 2
    rwa [Real.sq_sqrt (chiSq_nonneg g)] at this
  have hs : √((k : ℝ) * (t ^ 2 / 4)) = √(k : ℝ) * (t / 2) := by
    rw [show (k : ℝ) * (t ^ 2 / 4) = (√(k : ℝ) * (t / 2)) ^ 2 by rw [mul_pow, huu]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hs]
  nlinarith [mul_le_mul_of_nonneg_left htk ht]

end EllipsoidFitting.TighterWindow
