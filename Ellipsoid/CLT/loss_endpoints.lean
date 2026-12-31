import Ellipsoid.CLT.loss_frequency

/-! # The initial cone and the two test frequencies

The initial cone has deterministic dimension within one of the uncapped
dimension. At every subsequent cone the same Gaussian approximation controls
the imaginary part and the relation between frequencies one and two.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
variable {d n : ℕ}

/-! ## Initial value -/

private lemma testCF_zero (t : ℝ) (v : Sample d n) :
    testCF t 0 v =
      Complex.exp (↑(-t * (offset 0 (0 : Sample d n) / d)) * Complex.I) *
      (Complex.exp (↑(t * ((0 - haarCenter d) / d)) * Complex.I) * initialChar d t) := by
  have hp : price 0 v = 0 := by simp [price, bracket, CenteredLoss.total]
  have he : prefixCone v 0 = prefixCone (0 : Sample d n) 0 := by
    apply SetLike.ext
    intro x
    simp [mem_prefixCone, InSectionCone]
  rw [testCF_eq, hp, he, energyChar_zero, ← mul_assoc, ← Complex.exp_add, offset]
  congr 2
  push_cast
  ring

private lemma initial_offset_small (m : ℕ → ℕ) :
    Tendsto (fun d => offset 0 (0 : Sample d (m d)) / d) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [prefixCone_initial_bound] with d hd
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  exact div_le_div_of_nonneg_right (by simpa [offset] using hd (0 : Sample d (m d)))
    (Nat.cast_nonneg _)

/-- The initial value records the variance of the PSD energy. The initial cap
changes its phase by a vanishing amount.
Paper: Lemma 3.3 and Companion Proposition 8.3. -/
theorem testCF_initial (m : ℕ → ℕ) (t : ℝ) :
    Tendsto (fun d => ∫ v, (testCF t 0 v).re ∂pilotLawMeasure d (m d)) atTop
      (𝓝 (Real.exp (-t^2 * ((sigmaSq + 1/2)/2)))) := by
  have h := ((((initial_offset_small m).const_mul (-t)).ofReal.mul_const Complex.I).cexp).mul
    (initialEnergyCLT t)
  have hg : charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) t =
      (Real.exp (-t^2 * ((sigmaSq + 1/2)/2)) : ℂ) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (by linarith [sigmaSq_pos]),
      Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hg, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h
  simpa only [testCF_zero, integral_const, probReal_univ, one_smul, Complex.ofReal_re,
    Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp h

/-! ## Two test frequencies -/

private lemma rescale_error {t y : ℝ} (l : ℕ) (v : Sample d n) :
    ‖testCF t l v - ↑(Real.exp (-t^2 * price l v) * y)‖ ≤
      ‖probeChar (prefixCone v l) t - (y : ℂ)‖ := by
  rw [testCF, Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (price_nonneg _ _)))

private lemma two_frequencies (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} (v : Sample d n) (l : ℕ),
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ‖testCF 1 l v - (a : ℂ)‖ ≤ ε ∧
        ‖testCF 2 l v - ((a^4 : ℝ) : ℂ)‖ ≤ ε := by
  filter_upwards [probe_gaussian ε hε] with d hd
  intro n v l
  obtain ⟨a,ha,hb,h1,h2⟩ := hd (prefixCone v l)
  refine ⟨Real.exp (-1^2 * price l v) * a, mul_nonneg (Real.exp_pos _).le ha,
    (mul_le_of_le_one_left ha (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (price_nonneg _ _)))).trans hb,
    (rescale_error l v).trans h1, ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul,
    show ((4:ℕ):ℝ) * (-1^2 * price l v) = -2^2 * price l v by norm_num]
  exact (rescale_error l v).trans h2

/-- Both weighted test functions have uniformly vanishing imaginary parts.
Paper: Companion Proposition 8.3 (alternative estimate). -/
theorem testCF_im (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} (v : Sample d n) (l : ℕ) (t : ℝ),
      t = 1 ∨ t = 2 → |(testCF t l v).im| ≤ ε := by
  filter_upwards [two_frequencies ε hε] with d hd
  intro n v l t ht
  obtain ⟨a, _, _, h1, h2⟩ := hd v l
  rcases ht with rfl | rfl
  · simpa using (Complex.abs_im_le_norm _).trans h1
  · simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using (Complex.abs_im_le_norm _).trans h2

private lemma sq_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x^2 - y^2| ≤ 2 * |x-y| := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    ((add_le_add hx hy).trans (by norm_num))) (abs_nonneg _)

/-- The second real test function is uniformly approximated by the fourth
power of the first. This allows two stopped expectation estimates to give
concentration of the variance.
Paper: Companion Proposition 8.3 (alternative estimate). -/
theorem testCF_fourth (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} (v : Sample d n) (l : ℕ),
      |(testCF 2 l v).re - (testCF 1 l v).re ^ 4| ≤ ε := by
  filter_upwards [two_frequencies (ε / 5) (by positivity)] with d hd
  intro n v l
  obtain ⟨a,ha,hb,h1,h2⟩ := hd v l
  let x := (testCF 1 l v).re
  have hx : |x| ≤ 1 := (Complex.abs_re_le_norm _).trans (testCF_bound _ _ _)
  have hy : |a| ≤ 1 := by rwa [abs_of_nonneg ha]
  have hx2 : |x^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  have hy2 : |a^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
  have h1' : |x - a| ≤ ε / 5 := by simpa [x] using (Complex.abs_re_le_norm _).trans h1
  have h2' : |(testCF 2 l v).re - a^4| ≤ ε / 5 := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans h2
  refine (abs_sub_le _ (a^4) _).trans (add_le_add h2' ?_ |>.trans
    (show ε/5 + 2*(2*(ε/5)) ≤ ε by linarith))
  rw [abs_sub_comm]
  change |x^(2*2) - a^(2*2)| ≤ _
  rw [pow_mul, pow_mul]
  exact (sq_lip hx2 hy2).trans (mul_le_mul_of_nonneg_left
    ((sq_lip hx hy).trans (mul_le_mul_of_nonneg_left h1' (by norm_num))) (by norm_num))

end EllipsoidFitting.CriticalCLT.PilotWidth
