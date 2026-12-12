import quantitative.activation

/-!
# An explicit positive polynomial activation

A sixth power of a centered Dirichlet polynomial gives a nonnegative, even
algebraic kernel. Integrating its normalized cumulative distribution twice
constructs the activation explicitly. The linear coefficient is exactly one, the
derivative lies in `[0, 2]` on `[-2, 2]`, and the error against `2x₊` is the even
function `x ↦ p(-|x|) ≥ 0`. Explicit peak and tail estimates bound both squared
error and negative-half-line leakage by constants times `(2K+1)⁻³`, the optimal
exponent by §3 of the note.
-/

open MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

/-- A polynomial primitive with its value at `a` subtracted. -/
noncomputable def polynomialPrimitive (p : ℝ[X]) (a : ℝ) : ℝ[X] :=
  ∑ n ∈ p.support, C (p.coeff n / (n + 1)) * (X ^ (n + 1) - C (a ^ (n + 1)))

theorem polynomialPrimitive_eval (p : ℝ[X]) (a x : ℝ) :
    (polynomialPrimitive p a).eval x = ∫ t in a..x, p.eval t := by
  conv_rhs => enter [1, t]; rw [eval_eq_sum, Polynomial.sum]
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [polynomialPrimitive, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_pow,
    eval_X, intervalIntegral.integral_const_mul, integral_pow]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem polynomialPrimitive_natDegree_le (p : ℝ[X]) (a : ℝ) :
    (polynomialPrimitive p a).natDegree ≤ p.natDegree + 1 := by
  apply natDegree_sum_le_of_forall_le
  intro n hn
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp only [natDegree_X_pow]
    exact Nat.add_le_add_right (le_natDegree_of_mem_supp n hn) 1
  · simp

/-- The Dirichlet polynomial centered at the kink rather than at an endpoint. -/
noncomputable def centeredDirichlet (K : ℕ) : ℝ[X] :=
  1 + C 2 * ∑ j ∈ Finset.range K,
    C ((-1 : ℝ) ^ (j + 1)) * (Chebyshev.T ℝ (2 * (j + 1))).comp (C (1 / 2) * X)

theorem centeredDirichlet_eval (K : ℕ) (x : ℝ) :
    (centeredDirichlet K).eval x = 1 + 2 * ∑ j ∈ Finset.range K,
      (-1 : ℝ) ^ (j + 1) * (Chebyshev.T ℝ (2 * (j + 1))).eval (x / 2) := by
  simp only [centeredDirichlet, eval_add, eval_one, eval_mul, eval_C, eval_finsetSum,
    eval_comp, eval_X]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  ring

theorem centeredDirichlet_even (K : ℕ) (x : ℝ) :
    (centeredDirichlet K).eval (-x) = (centeredDirichlet K).eval x := by
  simp only [centeredDirichlet_eval, neg_div, Chebyshev.T_eval_neg,
    Int.negOnePow_two_mul, Units.val_one, Int.cast_one, one_mul]

theorem centeredDirichlet_zero (K : ℕ) :
    (centeredDirichlet K).eval 0 = 2 * (K : ℝ) + 1 := by
  rw [centeredDirichlet_eval]
  have hs (j : ℕ) : (-1 : ℝ) ^ (j + 1) *
      (Chebyshev.T ℝ (2 * (j + 1))).eval (0 / 2) = 1 := by
    rw [zero_div, Chebyshev.T_eval_two_mul_zero]
    norm_cast
    rw [Int.coe_negOnePow_natCast]
    rw [← mul_pow]
    norm_num
  simp only [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring

theorem centeredDirichlet_natDegree_le (K : ℕ) :
    (centeredDirichlet K).natDegree ≤ 2 * K := by
  apply (natDegree_add_le _ _).trans
  refine max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_)
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [Chebyshev.natDegree_T, natDegree_C_mul_X (1 / 2 : ℝ) (by norm_num)]
  simp only [mul_one]
  have hj' := Finset.mem_range.mp hj
  norm_cast
  omega

/-- Fixed even power gives a nonnegative kernel of degree at most `12K`.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
noncomputable def localizedKernel (K : ℕ) : ℝ[X] := centeredDirichlet K ^ 6

theorem localizedKernel_nonneg (K : ℕ) (x : ℝ) : 0 ≤ (localizedKernel K).eval x := by
  simp only [localizedKernel, eval_pow]
  positivity

theorem localizedKernel_even (K : ℕ) (x : ℝ) :
    (localizedKernel K).eval (-x) = (localizedKernel K).eval x := by
  simp only [localizedKernel, eval_pow, centeredDirichlet_even]

theorem localizedKernel_zero (K : ℕ) :
    (localizedKernel K).eval 0 = (2 * (K : ℝ) + 1) ^ 6 := by
  simp only [localizedKernel, eval_pow, centeredDirichlet_zero]

theorem localizedKernel_natDegree_le (K : ℕ) :
    (localizedKernel K).natDegree ≤ 12 * K := by
  calc
    _ ≤ 6 * (centeredDirichlet K).natDegree := natDegree_pow_le
    _ ≤ 6 * (2 * K) := Nat.mul_le_mul_left 6 (centeredDirichlet_natDegree_le K)
    _ = _ := by omega

/-- The normalization is an actual positive integral of the explicit kernel. -/
noncomputable def localizedKernelMass (K : ℕ) : ℝ :=
  ∫ x in (-2 : ℝ)..2, (localizedKernel K).eval x

theorem localizedKernelMass_pos (K : ℕ) : 0 < localizedKernelMass K := by
  apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
    (fun x _ => localizedKernel_nonneg K x)
  exact ⟨0, by norm_num, by rw [localizedKernel_zero]; positivity⟩

/-- The normalized cumulative kernel is the derivative of the activation. -/
noncomputable def localizedSlope (K : ℕ) : ℝ[X] :=
  C (2 / localizedKernelMass K) * polynomialPrimitive (localizedKernel K) (-2)

/-- Explicit polynomial activation; its additive constant makes its value at `-2` zero.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
noncomputable def localizedActivation (K : ℕ) : ℝ[X] :=
  polynomialPrimitive (localizedSlope K) (-2)

theorem localizedSlope_eval (K : ℕ) (x : ℝ) :
    (localizedSlope K).eval x = (2 / localizedKernelMass K) *
      ∫ t in (-2 : ℝ)..x, (localizedKernel K).eval t := by
  simp only [localizedSlope, eval_mul, eval_C, polynomialPrimitive_eval]

theorem localizedActivation_eval (K : ℕ) (x : ℝ) :
    (localizedActivation K).eval x = ∫ t in (-2 : ℝ)..x, (localizedSlope K).eval t :=
  polynomialPrimitive_eval _ _ _

/-- The algebraic construction has the prescribed bounded derivative. -/
theorem localizedActivation_hasDerivAt (K : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (localizedActivation K).eval t) ((localizedSlope K).eval x) x := by
  have hc : Continuous (fun t => (localizedSlope K).eval t) := by fun_prop
  have he : (fun t => (localizedActivation K).eval t) =
      (fun t => ∫ u in (-2 : ℝ)..t, (localizedSlope K).eval u) :=
    funext (localizedActivation_eval K)
  rw [he]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem localizedActivation_natDegree_le (K : ℕ) :
    (localizedActivation K).natDegree ≤ 12 * K + 2 := by
  refine (polynomialPrimitive_natDegree_le _ _).trans ?_
  have h := (natDegree_C_mul_le (2 / localizedKernelMass K)
    (polynomialPrimitive (localizedKernel K) (-2))).trans
    (polynomialPrimitive_natDegree_le _ _)
  have hk := localizedKernel_natDegree_le K
  change (localizedSlope K).natDegree ≤ _ at h
  omega

/-- Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem localizedSlope_nonneg (K : ℕ) {x : ℝ} (hx : -2 ≤ x) :
    0 ≤ (localizedSlope K).eval x := by
  rw [localizedSlope_eval]
  exact mul_nonneg (div_nonneg (by norm_num) (localizedKernelMass_pos K).le)
    (intervalIntegral.integral_nonneg_of_forall hx (localizedKernel_nonneg K))

theorem localizedActivation_nonneg (K : ℕ) {x : ℝ} (hx : -2 ≤ x) :
    0 ≤ (localizedActivation K).eval x := by
  rw [localizedActivation_eval]
  exact intervalIntegral.integral_nonneg hx (fun t ht => localizedSlope_nonneg K ht.1)

theorem localizedActivation_left_endpoint (K : ℕ) :
    (localizedActivation K).eval (-2) = 0 := by
  simp [localizedActivation_eval]

theorem localizedSlope_reflect (K : ℕ) (x : ℝ) :
    (localizedSlope K).eval x + (localizedSlope K).eval (-x) = 2 := by
  have hc : Continuous (fun t => (localizedKernel K).eval t) := by fun_prop
  have hr := intervalIntegral.integral_comp_neg (a := -2) (b := -x)
    (fun t => (localizedKernel K).eval t)
  simp only [localizedKernel_even, neg_neg] at hr
  rw [localizedSlope_eval, localizedSlope_eval, hr, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  change 2 / localizedKernelMass K * localizedKernelMass K = 2
  exact div_mul_cancel₀ _ (localizedKernelMass_pos K).ne'

/-- Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem localizedSlope_le_two (K : ℕ) {x : ℝ} (hx : x ≤ 2) :
    (localizedSlope K).eval x ≤ 2 := by
  have hn := localizedSlope_nonneg K (x := -x) (by linarith)
  linarith [localizedSlope_reflect K x]

/-- The odd part is exactly `x`, as required by equation (8) of the note. -/
theorem localizedActivation_odd_part (K : ℕ) (x : ℝ) :
    (localizedActivation K).eval x - (localizedActivation K).eval (-x) = 2 * x := by
  have hc : Continuous (fun t => (localizedSlope K).eval t) := by fun_prop
  rw [localizedActivation_eval, localizedActivation_eval,
    intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hr := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    (fun t => (localizedSlope K).eval t)
  simp only [neg_zero] at hr
  have hnc : Continuous (fun t => (localizedSlope K).eval (-t)) := by fun_prop
  rw [← hr, ← intervalIntegral.integral_add
    (hnc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have he (t : ℝ) : (localizedSlope K).eval (-t) + (localizedSlope K).eval t = 2 := by
    linarith [localizedSlope_reflect K t]
  simp only [he, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Exact normalization of the first semicircle coefficient, with no rescaling loss.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem localizedActivation_chebCoeff_one (K : ℕ) :
    chebCoeff (fun x => (localizedActivation K).eval x) 1 = 1 := by
  rw [chebCoeff_one_eq]
  have h := integral_neg_eq_self
    (fun x => (localizedActivation K).eval x * x * semicircleDensity x) volume
  simp only [semicircleDensity_neg] at h
  have hp (x : ℝ) : (localizedActivation K).eval (-x) * (-x) * semicircleDensity x =
      2 * (x ^ 2 * semicircleDensity x) -
        (localizedActivation K).eval x * x * semicircleDensity x := by
    have ho : (localizedActivation K).eval (-x) =
        (localizedActivation K).eval x - 2 * x := by
      linarith [localizedActivation_odd_part K x]
    rw [ho]
    ring
  simp_rw [hp] at h
  rw [integral_sub
    ((integrable_mul_semicircleDensity (g := fun x => x ^ 2) (by fun_prop)).const_mul 2)
    (integrable_mul_semicircleDensity
      (g := fun x => (localizedActivation K).eval x * x) (by fun_prop)),
    integral_const_mul, integral_sq_mul_semicircleDensity] at h
  linarith

/-- Trigonometric representation about the kink. -/
theorem centeredDirichlet_eval_sin (K : ℕ) (θ : ℝ) :
    (centeredDirichlet K).eval (2 * sin θ) =
      1 + 2 * ∑ j ∈ Finset.range K, cos (2 * ((j : ℝ) + 1) * θ) := by
  rw [centeredDirichlet_eval]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2 * sin θ / 2 = sin θ by ring, ← cos_pi_div_two_sub,
    Chebyshev.T_real_cos]
  push_cast
  rw [show 2 * ((j : ℝ) + 1) * (π / 2 - θ) =
      ((j + 1 : ℕ) : ℝ) * π - 2 * ((j : ℝ) + 1) * θ by push_cast; ring,
    cos_sub, cos_nat_mul_pi, sin_nat_mul_pi]
  simp only [zero_mul, add_zero]
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- The Dirichlet identity remains valid at zero without division by `sin θ`. -/
theorem centeredDirichlet_sin_mul (K : ℕ) (θ : ℝ) :
    sin θ * (centeredDirichlet K).eval (2 * sin θ) =
      sin ((2 * (K : ℝ) + 1) * θ) := by
  rw [centeredDirichlet_eval_sin]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have ha := sin_add (2 * ((K : ℝ) + 1) * θ) θ
    have hb := sin_sub (2 * ((K : ℝ) + 1) * θ) θ
    rw [show 2 * ((K : ℝ) + 1) * θ - θ = (2 * (K : ℝ) + 1) * θ by ring] at hb
    rw [show (2 * ((K : ℝ) + 1) + 1) * θ =
      2 * ((K : ℝ) + 1) * θ + θ by ring]
    nlinarith

/-- The sharp off-center envelope, before dividing by distance to the kink. -/
theorem centeredDirichlet_mul_abs_le_two (K : ℕ) {x : ℝ} (hx : |x| ≤ 2) :
    |(centeredDirichlet K).eval x| * |x| ≤ 2 := by
  have hx' : -(1 : ℝ) ≤ x / 2 ∧ x / 2 ≤ 1 := by
    have h := abs_le.mp hx
    constructor <;> linarith
  have h := centeredDirichlet_sin_mul K (arcsin (x / 2))
  rw [sin_arcsin hx'.1 hx'.2, show 2 * (x / 2) = x by ring] at h
  have ha : |x / 2 * (centeredDirichlet K).eval x| ≤ 1 := by
    rw [h]
    exact abs_sin_le_one _
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  nlinarith

/-- Sixth-power tail estimate for the actual polynomial kernel. -/
theorem localizedKernel_mul_pow_le (K : ℕ) {x : ℝ} (hx : |x| ≤ 2) :
    (localizedKernel K).eval x * |x| ^ 6 ≤ 64 := by
  have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (centeredDirichlet_mul_abs_le_two K hx) 6
  rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity)] at h
  norm_num only [show (2 : ℝ) ^ 6 = 64 by norm_num] at h
  simpa only [localizedKernel, eval_pow] using h

private theorem arcsin_half_le_self {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    arcsin (x / 2) ≤ x := by
  have hh : -(1 : ℝ) ≤ x / 2 ∧ x / 2 ≤ 1 := by constructor <;> linarith
  have h := mul_le_sin (arcsin_nonneg.mpr (by positivity : 0 ≤ x / 2))
    (arcsin_le_pi_div_two (x / 2))
  rw [sin_arcsin hh.1 hh.2] at h
  have h' : 2 * arcsin (x / 2) ≤ (x / 2) * π := by
    apply (div_le_iff₀ pi_pos).mp
    convert h using 1
    ring
  nlinarith [mul_le_mul_of_nonneg_left pi_le_four hx]

/-- The kernel retains a peak of order `K` on an interval of width `1/K`. -/
theorem centeredDirichlet_lower_near_zero (K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / (2 * (2 * (K : ℝ) + 1)))) :
    (2 * (K : ℝ) + 1) / 2 ≤ (centeredDirichlet K).eval x := by
  have hN : 0 < 2 * (2 * (K : ℝ) + 1) := by positivity
  have hm : x * (2 * (2 * (K : ℝ) + 1)) ≤ 1 := (le_div_iff₀ hN).mp hx.2
  have hx2 : x ≤ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hθ := arcsin_half_le_self hx.1 hx2
  have hθ0 : 0 ≤ arcsin (x / 2) := arcsin_nonneg.mpr (div_nonneg hx.1 (by norm_num))
  have hh : -(1 : ℝ) ≤ x / 2 ∧ x / 2 ≤ 1 := by constructor <;> linarith
  have he := centeredDirichlet_eval_sin K (arcsin (x / 2))
  rw [sin_arcsin hh.1 hh.2, show 2 * (x / 2) = x by ring] at he
  rw [he]
  have hs : (K : ℝ) / 2 ≤ ∑ j ∈ Finset.range K,
      cos (2 * ((j : ℝ) + 1) * arcsin (x / 2)) := by
    calc
      _ = ∑ _j ∈ Finset.range K, (1 / 2 : ℝ) := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : (j : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.mp hj
        have ha0 : 0 ≤ 2 * ((j : ℝ) + 1) * arcsin (x / 2) := by positivity
        have ha1 : 2 * ((j : ℝ) + 1) * arcsin (x / 2) ≤ 1 := by
          have hp := mul_le_mul_of_nonneg_right hj' hx.1
          have hq := mul_le_mul_of_nonneg_left hθ
            (show 0 ≤ 2 * ((j : ℝ) + 1) by positivity)
          nlinarith [mul_nonneg hx.1 (Nat.cast_nonneg (α := ℝ) K)]
        have hp := sq_le_sq₀ ha0 (by norm_num : (0 : ℝ) ≤ 1) |>.mpr ha1
        nlinarith [one_sub_sq_div_two_le_cos (x := 2 * ((j : ℝ) + 1) * arcsin (x / 2))]
  linarith

/-- Quantitative normalization: the actual kernel mass grows at least as `K^5`. -/
theorem localizedKernelMass_lower (K : ℕ) :
    (2 * (K : ℝ) + 1) ^ 5 / 128 ≤ localizedKernelMass K := by
  let N : ℝ := 2 * (K : ℝ) + 1
  let r : ℝ := 1 / (2 * N)
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : r ≤ 2 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < 2 * N)).mpr
    linarith
  have hK : Continuous (fun x => (localizedKernel K).eval x) := by fun_prop
  have hsmall : r * (N / 2) ^ 6 ≤ ∫ x in (0 : ℝ)..r, (localizedKernel K).eval x := by
    have hl := intervalIntegral.integral_mono_on (μ := volume) hr0
      (f := fun _ => (N / 2) ^ 6)
      (continuous_const.intervalIntegrable _ _) (hK.intervalIntegrable _ _)
      (fun x hx => ?_)
    · simpa using hl
    · simp only [localizedKernel, eval_pow]
      exact pow_le_pow_left₀ (by positivity)
        (centeredDirichlet_lower_near_zero K hx) _
  have hlarge : (∫ x in (0 : ℝ)..r, (localizedKernel K).eval x) ≤ localizedKernelMass K := by
    exact intervalIntegral.integral_mono_interval (by norm_num : (-2 : ℝ) ≤ 0) hr0 hr2
      (ae_of_all _ (localizedKernel_nonneg K)) (hK.intervalIntegrable _ _)
  calc
    (2 * (K : ℝ) + 1) ^ 5 / 128 = r * (N / 2) ^ 6 := by
      change N ^ 5 / 128 = _
      dsimp [r]
      field_simp
      ring
    _ ≤ _ := hsmall.trans hlarge

private theorem intervalIntegrable_inv_pow (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => 1 / x ^ n) volume a b := by
  have hc : ContinuousOn (fun x : ℝ => 1 / x ^ n) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow n)
      (fun x hx => pow_ne_zero _ (ne_of_gt (ha.trans_le hx.1)))
  exact hc.intervalIntegrable_of_Icc hab

/-- Elementary power-tail bound, with the finite upper endpoint discarded. -/
private theorem integral_inv_pow_le (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, 1 / x ^ (n + 2)) ≤ 1 / ((n + 1 : ℝ) * a ^ (n + 1)) := by
  have hz : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro h
    exact (not_le_of_gt ha) h.1
  have h := integral_zpow (a := a) (b := b) (n := -((n + 2 : ℕ) : ℤ))
    (Or.inr ⟨by omega, hz⟩)
  have he : -((n + 2 : ℕ) : ℤ) + 1 = -((n + 1 : ℕ) : ℤ) := by omega
  rw [he] at h
  simp only [zpow_neg, zpow_natCast, ← one_div] at h
  push_cast at h
  rw [show -((n : ℝ) + 2) + 1 = -((n : ℝ) + 1) by ring] at h
  have hb : 0 < b := ha.trans_le hab
  calc
    (∫ x in a..b, 1 / x ^ (n + 2)) =
        (1 / a ^ (n + 1) - 1 / b ^ (n + 1)) / (n + 1 : ℝ) := by
      rw [h]
      field_simp [ha.ne', hb.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
      ring
    _ ≤ (1 / a ^ (n + 1)) / (n + 1 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hh : 0 ≤ 1 / b ^ (n + 1) := by positivity
      linarith
    _ = _ := by field_simp

private theorem localizedSlope_neg_eval (K : ℕ) (x : ℝ) :
    (localizedSlope K).eval (-x) = (2 / localizedKernelMass K) *
      ∫ t in x..(2 : ℝ), (localizedKernel K).eval t := by
  rw [localizedSlope_eval]
  have h := intervalIntegral.integral_comp_neg (a := x) (b := 2)
    (fun t => (localizedKernel K).eval t)
  simpa only [localizedKernel_even] using congrArg (fun u => (2 / localizedKernelMass K) * u) h.symm

private theorem localizedActivation_neg_eval (K : ℕ) (x : ℝ) :
    (localizedActivation K).eval (-x) = ∫ t in x..(2 : ℝ), (localizedSlope K).eval (-t) := by
  rw [localizedActivation_eval]
  exact (intervalIntegral.integral_comp_neg (a := x) (b := 2)
    (fun t => (localizedSlope K).eval t)).symm

/-- The integrated sixth-power tail gives fifth-power localization of the slope. -/
theorem localizedSlope_neg_le (K : ℕ) {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    (localizedSlope K).eval (-x) ≤ 128 / (localizedKernelMass K * x ^ 5) := by
  have hZ := localizedKernelMass_pos K
  have hc : Continuous (fun t => (localizedKernel K).eval t) := by fun_prop
  have hI : (∫ t in x..(2 : ℝ), (localizedKernel K).eval t) ≤
      64 * ∫ t in x..(2 : ℝ), 1 / t ^ 6 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ := volume) hx2 (hc.intervalIntegrable _ _)
      ((intervalIntegrable_inv_pow 6 hx hx2).const_mul 64)
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht.1
    have hh := localizedKernel_mul_pow_le K (x := t) (by rw [abs_of_pos ht0]; exact ht.2)
    rw [abs_of_pos ht0] at hh
    rw [show (64 : ℝ) * (1 / t ^ 6) = 64 / t ^ 6 by ring]
    exact (le_div_iff₀ (by positivity : 0 < t ^ 6)).mpr hh
  have htail := integral_inv_pow_le 4 hx hx2
  have hI' : (∫ t in x..(2 : ℝ), (localizedKernel K).eval t) ≤ 64 / x ^ 5 := by
    have hd : 1 / ((4 + 1 : ℝ) * x ^ (4 + 1)) ≤ 1 / x ^ 5 := by
      apply one_div_le_one_div_of_le (by positivity : 0 < x ^ 5)
      norm_num
      nlinarith [pow_nonneg hx.le 5]
    have hh := htail.trans hd
    calc
      _ ≤ 64 * ∫ t in x..(2 : ℝ), 1 / t ^ 6 := hI
      _ ≤ 64 * (1 / x ^ 5) := mul_le_mul_of_nonneg_left (by simpa using hh) (by norm_num)
      _ = _ := by ring
  rw [localizedSlope_neg_eval]
  calc
    _ ≤ (2 / localizedKernelMass K) * (64 / x ^ 5) := by gcongr
    _ = _ := by ring

/-- The activation's error is localized with fourth-power decay away from zero. -/
theorem localizedActivation_neg_le (K : ℕ) {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    (localizedActivation K).eval (-x) ≤ 128 / (localizedKernelMass K * x ^ 4) := by
  have hZ := localizedKernelMass_pos K
  have hc : Continuous (fun t => (localizedSlope K).eval (-t)) := by fun_prop
  have hI : (∫ t in x..(2 : ℝ), (localizedSlope K).eval (-t)) ≤
      (128 / localizedKernelMass K) * ∫ t in x..(2 : ℝ), 1 / t ^ 5 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ := volume) hx2 (hc.intervalIntegrable _ _)
      ((intervalIntegrable_inv_pow 5 hx hx2).const_mul _)
    intro t ht
    convert localizedSlope_neg_le K (hx.trans_le ht.1) ht.2 using 1
    ring
  have htail := integral_inv_pow_le 3 hx hx2
  have hd : 1 / ((3 + 1 : ℝ) * x ^ (3 + 1)) ≤ 1 / x ^ 4 := by
    apply one_div_le_one_div_of_le (by positivity : 0 < x ^ 4)
    norm_num
    nlinarith [pow_nonneg hx.le 4]
  rw [localizedActivation_neg_eval]
  calc
    _ ≤ (128 / localizedKernelMass K) * ∫ t in x..(2 : ℝ), 1 / t ^ 5 := hI
    _ ≤ (128 / localizedKernelMass K) * (1 / x ^ 4) := by
      gcongr
      exact htail.trans hd
    _ = _ := by ring

/-- Combining peak normalization with the integrated tail gives the sharp spatial scaling. -/
theorem localizedActivation_neg_le_scaled (K : ℕ) {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    (localizedActivation K).eval (-x) ≤ 16384 / ((2 * (K : ℝ) + 1) ^ 5 * x ^ 4) := by
  have h := localizedActivation_neg_le K hx hx2
  refine h.trans ?_
  have hmass := localizedKernelMass_lower K
  have hZ := localizedKernelMass_pos K
  apply (div_le_div_iff₀ (by positivity : 0 < localizedKernelMass K * x ^ 4)
    (by positivity : 0 < (2 * (K : ℝ) + 1) ^ 5 * x ^ 4)).mpr
  have hm := mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ x ^ 4)
  nlinarith

theorem localizedActivation_mono (K : ℕ) {x y : ℝ} (hx : -2 ≤ x) (hxy : x ≤ y) :
    (localizedActivation K).eval x ≤ (localizedActivation K).eval y := by
  have hc : Continuous (fun t => (localizedSlope K).eval t) := by fun_prop
  have he : (localizedActivation K).eval y - (localizedActivation K).eval x =
      ∫ t in x..y, (localizedSlope K).eval t := by
    rw [localizedActivation_eval, localizedActivation_eval,
      intervalIntegral.integral_interval_sub_left
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hi := intervalIntegral.integral_nonneg (μ := volume) hxy
    (fun t (ht : t ∈ Set.Icc x y) => localizedSlope_nonneg K (hx.trans ht.1))
  linarith

theorem localizedActivation_increment_le (K : ℕ) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 2) :
    (localizedActivation K).eval y - (localizedActivation K).eval x ≤ 2 * (y - x) := by
  have hc : Continuous (fun t => (localizedSlope K).eval t) := by fun_prop
  rw [localizedActivation_eval, localizedActivation_eval,
    intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h := intervalIntegral.integral_mono_on (μ := volume) hxy (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (g := fun _ => (2 : ℝ))
    (fun t ht => localizedSlope_le_two K (ht.2.trans hy))
  simpa [mul_comm] using h

/-- Uniform `1/K` error follows by joining the bounded slope to the localized tail. -/
theorem localizedActivation_zero_le (K : ℕ) :
    (localizedActivation K).eval 0 ≤ 16386 / (2 * (K : ℝ) + 1) := by
  let N : ℝ := 2 * (K : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hd : 0 < 1 / N := by positivity
  have hd2 : 1 / N ≤ 2 := by apply (div_le_iff₀ hN).mpr; linarith
  have ht := localizedActivation_neg_le_scaled K hd hd2
  have hi := localizedActivation_increment_le K (x := -(1 / N)) (y := 0)
    (by linarith) (by norm_num)
  have he : 16384 / ((2 * (K : ℝ) + 1) ^ 5 * (1 / N) ^ 4) = 16384 / N := by
    change 16384 / (N ^ 5 * (1 / N) ^ 4) = _
    field_simp
  rw [he] at ht
  change (localizedActivation K).eval 0 ≤ 16386 / N
  rw [show 16386 / N = 16384 / N + 2 * (0 - -(1 / N)) by ring]
  linarith

/-- The even error is precisely the activation evaluated at the negative distance to zero. -/
theorem localizedActivation_error_eq (K : ℕ) (x : ℝ) :
    (localizedActivation K).eval x - outerF x = (localizedActivation K).eval (-|x|) := by
  rcases le_total x 0 with hn | hp
  · rw [abs_of_nonpos hn, neg_neg, outerF, max_eq_right (by linarith : 2 * x ≤ 0)]
    ring
  · rw [abs_of_nonneg hp, outerF, max_eq_left (by linarith : 0 ≤ 2 * x)]
    linarith [localizedActivation_odd_part K x]

/-- Both unweighted error integrals have the sharp inverse-cube scale. -/
theorem localizedActivation_unweighted_bounds (K : ℕ) :
    (∫ x in (0 : ℝ)..2, (localizedActivation K).eval (-x) ^ 2) ≤
      2 * 16386 ^ 2 / (2 * (K : ℝ) + 1) ^ 3 ∧
    (∫ x in (0 : ℝ)..2, x * (localizedActivation K).eval (-x)) ≤
      2 * 16386 / (2 * (K : ℝ) + 1) ^ 3 := by
  let N : ℝ := 2 * (K : ℝ) + 1
  let d : ℝ := 1 / N
  let f : ℝ → ℝ := fun x => (localizedActivation K).eval (-x)
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d ≤ 2 := by
    dsimp [d]
    apply (div_le_iff₀ hN).mpr
    linarith
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hn (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 2) : 0 ≤ f x :=
    localizedActivation_nonneg K (by linarith [hx.2])
  have hu (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 2) : f x ≤ 16386 / N :=
    (localizedActivation_mono K (x := -x) (y := 0) (by linarith [hx.2])
      (by linarith [hx.1])).trans (localizedActivation_zero_le K)
  have ht (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 2) : f x ≤ 16386 / (N ^ 5 * x ^ 4) := by
    have hh := localizedActivation_neg_le_scaled K hx hx2
    exact hh.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hf2 : Continuous (fun x => f x ^ 2) := by fun_prop
  have hxf : Continuous (fun x => x * f x) := by fun_prop
  have hs : (∫ x in (0 : ℝ)..d, f x ^ 2) ≤ 16386 ^ 2 / N ^ 3 := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hd.le (hf2.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (g := fun _ => (16386 / N) ^ 2)
      (fun x hx => pow_le_pow_left₀ (hn x ⟨hx.1, hx.2.trans hd2⟩)
        (hu x ⟨hx.1, hx.2.trans hd2⟩) 2)
    have he : (∫ _x in (0 : ℝ)..d, (16386 / N) ^ 2) = 16386 ^ 2 / N ^ 3 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp [d]
      field_simp
    rwa [he] at hh
  have hl : (∫ x in d..(2 : ℝ), f x ^ 2) ≤ 16386 ^ 2 / N ^ 3 := by
    have hh : (∫ x in d..(2 : ℝ), f x ^ 2) ≤
        (16386 ^ 2 / N ^ 10) * ∫ x in d..(2 : ℝ), 1 / x ^ 8 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (μ := volume) hd2 (hf2.intervalIntegrable _ _)
        ((intervalIntegrable_inv_pow 8 hd hd2).const_mul _)
      intro x hx
      have hx0 := hd.trans_le hx.1
      have hh := pow_le_pow_left₀ (hn x ⟨hx0.le, hx.2⟩) (ht x hx0 hx.2) 2
      convert hh using 1
      field_simp
    have hp := integral_inv_pow_le 6 hd hd2
    have hp' : (∫ x in d..(2 : ℝ), 1 / x ^ 8) ≤ 1 / d ^ 7 := by
      refine hp.trans ?_
      apply one_div_le_one_div_of_le (by positivity : 0 < d ^ 7)
      norm_num
      nlinarith [pow_nonneg hd.le 7]
    calc
      _ ≤ (16386 ^ 2 / N ^ 10) * ∫ x in d..(2 : ℝ), 1 / x ^ 8 := hh
      _ ≤ (16386 ^ 2 / N ^ 10) * (1 / d ^ 7) := by gcongr
      _ = _ := by dsimp [d]; field_simp
  have hws : (∫ x in (0 : ℝ)..d, x * f x) ≤ 16386 / N ^ 3 := by
    have hh : (∫ x in (0 : ℝ)..d, x * f x) ≤
        (16386 / N) * ∫ x in (0 : ℝ)..d, x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (μ := volume) hd.le (hxf.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x hx
      have hh := mul_le_mul_of_nonneg_left (hu x ⟨hx.1, hx.2.trans hd2⟩) hx.1
      nlinarith
    have he : (16386 / N) * ∫ x in (0 : ℝ)..d, x = 8193 / N ^ 3 := by
      rw [integral_id]
      dsimp [d]
      field_simp
      ring
    rw [he] at hh
    exact hh.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hwl : (∫ x in d..(2 : ℝ), x * f x) ≤ 16386 / N ^ 3 := by
    have hh : (∫ x in d..(2 : ℝ), x * f x) ≤
        (16386 / N ^ 5) * ∫ x in d..(2 : ℝ), 1 / x ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (μ := volume) hd2 (hxf.intervalIntegrable _ _)
        ((intervalIntegrable_inv_pow 3 hd hd2).const_mul _)
      intro x hx
      have hx0 := hd.trans_le hx.1
      have hh := mul_le_mul_of_nonneg_left (ht x hx0 hx.2) hx0.le
      convert hh using 1
      field_simp
    have hp := integral_inv_pow_le 1 hd hd2
    have hp' : (∫ x in d..(2 : ℝ), 1 / x ^ 3) ≤ 1 / d ^ 2 := by
      refine hp.trans ?_
      apply one_div_le_one_div_of_le (by positivity : 0 < d ^ 2)
      norm_num
      nlinarith [pow_nonneg hd.le 2]
    calc
      _ ≤ (16386 / N ^ 5) * ∫ x in d..(2 : ℝ), 1 / x ^ 3 := hh
      _ ≤ (16386 / N ^ 5) * (1 / d ^ 2) := by gcongr
      _ = _ := by dsimp [d]; field_simp
  constructor
  · change (∫ x in (0 : ℝ)..2, f x ^ 2) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := d)
      (hf2.intervalIntegrable _ _) (hf2.intervalIntegrable _ _)]
    change _ ≤ 2 * 16386 ^ 2 / N ^ 3
    convert add_le_add hs hl using 1
    ring
  · change (∫ x in (0 : ℝ)..2, x * f x) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := d)
      (hxf.intervalIntegrable _ _) (hxf.intervalIntegrable _ _)]
    change _ ≤ 2 * 16386 / N ^ 3
    convert add_le_add hws hwl using 1
    ring

private theorem semicircleDensity_le_one (x : ℝ) : semicircleDensity x ≤ 1 := by
  have hs : sqrt (4 - x ^ 2) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg x]⟩
  unfold semicircleDensity
  apply (div_le_iff₀ (by positivity : 0 < 2 * π)).mpr
  nlinarith [two_le_pi]

private theorem weighted_integral_even (g : ℝ → ℝ) (hg : Continuous g)
    (he : ∀ x, g (-x) = g x) :
    (∫ x, g x * semicircleDensity x) = 2 * ∫ x in (0 : ℝ)..2, g x * semicircleDensity x := by
  rw [integral_mul_semicircleDensity_eq_intervalIntegral]
  have hc : Continuous (fun x => g x * semicircleDensity x) := hg.mul continuous_semicircleDensity
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hr := intervalIntegral.integral_comp_neg (a := 0) (b := 2)
    (fun x => g x * semicircleDensity x)
  simp only [he, semicircleDensity_neg, neg_zero] at hr
  rw [← hr]
  ring

/-- The squared semicircle error has the optimal inverse-cube exponent.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem localizedActivation_squaredError_le (K : ℕ) :
    activationSquaredError (fun x => (localizedActivation K).eval x) ≤
      4 * 16386 ^ 2 / (2 * (K : ℝ) + 1) ^ 3 := by
  unfold activationSquaredError
  have hc : Continuous (fun x => ((localizedActivation K).eval x - outerF x) ^ 2) := by
    have := continuous_outerF
    fun_prop
  rw [weighted_integral_even _ hc (fun x => by simp only [localizedActivation_error_eq, abs_neg])]
  have he : (∫ x in (0 : ℝ)..2,
      ((localizedActivation K).eval x - outerF x) ^ 2 * semicircleDensity x) =
      ∫ x in (0 : ℝ)..2, (localizedActivation K).eval (-x) ^ 2 * semicircleDensity x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [localizedActivation_error_eq, abs_of_nonneg hx.1]
  rw [he]
  have hm : (∫ x in (0 : ℝ)..2, (localizedActivation K).eval (-x) ^ 2 * semicircleDensity x) ≤
      ∫ x in (0 : ℝ)..2, (localizedActivation K).eval (-x) ^ 2 := by
    apply intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      (Continuous.intervalIntegrable (by have := continuous_semicircleDensity; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x _
    exact mul_le_of_le_one_right (sq_nonneg _) (semicircleDensity_le_one x)
  have hu := (localizedActivation_unweighted_bounds K).1
  convert mul_le_mul_of_nonneg_left (hm.trans hu) (by norm_num : (0 : ℝ) ≤ 2) using 1
  ring

private theorem localizedActivation_leakage_eq (K : ℕ) :
    activationLeakage (fun x => (localizedActivation K).eval x) =
      ∫ x in (0 : ℝ)..2, x * (localizedActivation K).eval (-x) * semicircleDensity x := by
  unfold activationLeakage
  rw [integral_mul_semicircleDensity_eq_intervalIntegral]
  let f : ℝ → ℝ := fun x => max (-x) 0 * (localizedActivation K).eval x * semicircleDensity x
  have hc : Continuous f := by dsimp [f]; have := continuous_semicircleDensity; fun_prop
  change (∫ x in (-2 : ℝ)..2, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hp : (∫ x in (0 : ℝ)..2, f x) = 0 := by
    calc
      (∫ x in (0 : ℝ)..2, f x) = ∫ _x in (0 : ℝ)..2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        simp [f, max_eq_right (by linarith [hx.1] : -x ≤ 0)]
      _ = 0 := by simp
  rw [hp, add_zero]
  have hr := intervalIntegral.integral_comp_neg (a := 0) (b := 2) f
  simp only [neg_zero] at hr
  rw [← hr]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  simp only [f, neg_neg, max_eq_left hx.1, semicircleDensity_neg]

/-- Negative-half-line leakage is controlled separately, as required by the exact gap identity.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem localizedActivation_leakage_le (K : ℕ) :
    activationLeakage (fun x => (localizedActivation K).eval x) ≤
      2 * 16386 / (2 * (K : ℝ) + 1) ^ 3 := by
  rw [localizedActivation_leakage_eq]
  have hm : (∫ x in (0 : ℝ)..2, x * (localizedActivation K).eval (-x) * semicircleDensity x) ≤
      ∫ x in (0 : ℝ)..2, x * (localizedActivation K).eval (-x) := by
    apply intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      (Continuous.intervalIntegrable (by have := continuous_semicircleDensity; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    exact mul_le_of_le_one_right
      (mul_nonneg hx.1 (localizedActivation_nonneg K (by linarith [hx.2])))
      (semicircleDensity_le_one x)
  exact hm.trans (localizedActivation_unweighted_bounds K).2

/-- An actual positive polynomial construction attains the inverse-cube activation gap.
The numerical constant is deliberately conservative; the degree and exponent are explicit.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem localizedActivation_gap_le (K : ℕ) :
    activationMass (fun x => (localizedActivation K).eval x) - 1 ≤
      (4 * 16386 ^ 2 + 8 * 16386) / (2 * (K : ℝ) + 1) ^ 3 := by
  rw [activation_gap_identity (by fun_prop) (localizedActivation_chebCoeff_one K)]
  have he := localizedActivation_squaredError_le K
  have hl := localizedActivation_leakage_le K
  convert add_le_add he (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 4)) using 1
  ring

end EllipsoidFitting.Quantitative
