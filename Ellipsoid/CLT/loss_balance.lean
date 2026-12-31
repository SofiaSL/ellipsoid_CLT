import Ellipsoid.CLT.centered_losses

/-! # A telescoping variance estimate for one fresh row

The one-step characteristic function comparison also controls the conditional
variance. Subtracting the changes in two bounded potentials pays for the
correlation between a centered loss and a change in the probe law.
-/

noncomputable section
open MeasureTheory Complex
namespace EllipsoidFitting.CriticalCLT.CenteredLoss

open private cubic quadratic from Ellipsoid.CLT.centered_losses

namespace Balance

variable {δ s t x : ℝ} {Y Z : ℂ}

/-! ## Linearization of the two potentials -/

/-- Differential at Y of the signed real part minus the two potentials
δ⁻¹(im Y)² and 3δ‖Y‖². Its error on a finite difference is exactly the
negative sum of those same quadratic forms on the difference. -/
private def slope (δ s : ℝ) (Y : ℂ) : ℂ →L[ℝ] ℝ :=
  s • reCLM - (2 / δ * Y.im) • imCLM - (6 * δ) • (Y.re • reCLM + Y.im • imCLM)

private lemma slope_apply (δ s : ℝ) (Y D : ℂ) :
    slope δ s Y D = s * D.re - 2 / δ * Y.im * D.im -
      6 * δ * (Y.re * D.re + Y.im * D.im) := rfl

private lemma difference (δ s : ℝ) (Y Z : ℂ) :
    s * (Z.re - Y.re) - 1 / δ * (Z.im^2 - Y.im^2) - 3 * δ * (‖Z‖^2 - ‖Y‖^2) =
      slope δ s Y (Z-Y) - 1 / δ * (Z-Y).im^2 - 3 * δ * ‖Z-Y‖^2 := by
  simp only [slope_apply, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im]
  ring

private lemma slope_error (hY : ‖Y‖ ≤ 1) (hi : |Y.im| ≤ δ^2) (hd : 0 < δ)
    (hs : |s| ≤ 1) (D : ℂ) : |slope δ s Y D| ≤ |D.re| + 8 * δ * ‖D‖ := by
  have hd₁ : |2 / δ * Y.im| ≤ 2 * δ := by
    rw [abs_mul, abs_of_pos (show 0 < 2 / δ by positivity)]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 / δ)).trans_eq
      (by field_simp)
  have hd₂ : |Y.re * D.re + Y.im * D.im| ≤ ‖D‖ := by
    have ha := abs_re_le_norm ((starRingEnd ℂ) Y * D)
    rw [norm_mul, norm_conj, mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add] at ha
    exact ha.trans (mul_le_of_le_one_left (norm_nonneg _) hY)
  rw [slope_apply]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul s, abs_mul (2 / δ * Y.im), abs_mul (6 * δ), abs_of_pos (by positivity : 0 < 6 * δ)]
  have h₁ := mul_le_of_le_one_left (abs_nonneg D.re) hs
  have h₂ := mul_le_mul hd₁ (abs_im_le_norm D) (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ 6 * δ)
  linarith

private lemma slope_bound (hY : ‖Y‖ ≤ 1) (hi : |Y.im| ≤ δ^2) (hd : 0 < δ)
    (hd' : δ ≤ 1 / 10) (hs : |s| ≤ 1) (D : ℂ) : |slope δ s Y D| ≤ 2 * ‖D‖ := by
  refine (slope_error hY hi hd hs D).trans ?_
  linarith [abs_re_le_norm D,
    mul_le_of_le_one_left (norm_nonneg D) (by linarith : 8 * δ ≤ 1)]

/-! ## Terms involving both the loss and the change of the probe law -/

private lemma first_cross (hY : ‖Y‖ ≤ 1) (hi : |Y.im| ≤ δ^2) (hd : 0 < δ)
    (hs : |s| ≤ 1) (ht : |t| ≤ 2) (x : ℝ) (D : ℂ) :
    -(t*x) * slope δ s Y (I * D) ≤
      33 * δ * x^2 + 1 / δ * D.im^2 + 2 * δ * ‖D‖^2 := by
  have hp := slope_error hY hi hd hs (I * D)
  rw [I_mul_re, abs_neg, norm_mul, norm_I, one_mul] at hp
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg, abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right ht (abs_nonneg x)) hp
    (abs_nonneg _) (by positivity)).trans ?_
  have h₁ : 2 * |x| * |D.im| ≤ δ * x^2 + 1 / δ * D.im^2 := by
    rw [← sq_abs x, ← sq_abs D.im]
    field_simp
    linarith only [sq_nonneg (δ * |x| - |D.im|)]
  have h₂ : 16 * |x| * ‖D‖ ≤ 32 * x^2 + 2 * ‖D‖^2 := by
    rw [← sq_abs x]
    linarith only [sq_nonneg (4 * |x| - ‖D‖)]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hd.le]

private lemma second_cross (hY : ‖Y‖ ≤ 1) (hi : |Y.im| ≤ δ^2) (hd : 0 < δ)
    (hd' : δ ≤ 1 / 10) (hs : |s| ≤ 1) (ht : |t| ≤ 2) (x : ℝ) {D : ℂ} (hD : ‖D‖ ≤ 2) :
    t^2/2 * x^2 * slope δ s Y D ≤
      4 * δ * x^2 + δ * ‖D‖^2 + 8 / δ * |x|^3 := by
  have ht₂ : t^2 / 2 ≤ 2 := by
    rw [← sq_abs t]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) ht 2]
  have hp := (le_abs_self _).trans (slope_bound hY hi hd hd' hs D)
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ t^2/2 * x^2)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht₂ (sq_nonneg x)) (by positivity : 0 ≤ 2*‖D‖)).trans ?_
  by_cases hx : |x| ≤ δ
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← sq_abs x]
    linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ |x| * ‖D‖),
      mul_nonneg hd.le (sq_nonneg (2*|x| - ‖D‖))]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← sq_abs x]
    field_simp
    have ha := mul_le_mul (le_of_not_ge hx) hD (norm_nonneg _) (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg |x|)]

private lemma wave_remainder (ht : |t| ≤ 2) (x : ℝ) (hZ : ‖Z‖ ≤ 1) :
    ‖exp (↑(t*x)*I)*Z - Z - (t*x) • (I*Z) + (t^2/2*x^2) • Z‖ ≤ 32 * |x|^3 := by
  let z : ℂ := ↑(t*x) * I
  have he : exp (↑(t*x)*I)*Z - Z - (t*x) • (I*Z) + (t^2/2*x^2) • Z =
      (exp z - (1 + z + z^2 / 2)) * Z := by
    have hh : z^2 = -((t*x:ℝ) : ℂ)^2 := by
      unfold z
      rw [mul_pow, I_sq]
      ring
    rw [hh, real_smul, real_smul]
    unfold z
    push_cast
    ring
  rw [he, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hZ).trans
    ((cubic z (by rw [show ‖exp z‖ = 1 from norm_exp_ofReal_mul_I _])).trans ?_)
  have hz : ‖z‖ ≤ 2*|x| := by
    unfold z
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  linarith only [pow_le_pow_left₀ (norm_nonneg z) hz 3]

private lemma compare (hZ : ‖Z‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hi : |Y.im| ≤ δ^2)
    (hd : 0 < δ) (hd' : δ ≤ 1/10) (hs : |s| ≤ 1) (ht : |t| ≤ 2) (x : ℝ) :
    s * (Z.re - Y.re) - 1 / δ * (Z.im^2 - Y.im^2) - 3 * δ * (‖Z‖^2 - ‖Y‖^2) ≤
      slope δ s Y (exp (↑(t*x)*I)*Z) - slope δ s Y Y -
        t * slope δ s Y (I * Y) * x + (t^2/2 * slope δ s Y Y + 37 * δ) * x^2 +
        (64 + 8 / δ) * |x|^3 := by
  have hdif : ‖Z-Y‖ ≤ 2 := (norm_sub_le Z Y).trans (by linarith)
  have hr := (neg_le_abs _).trans ((slope_bound hY hi hd hd' hs _).trans
    (mul_le_mul_of_nonneg_left (wave_remainder ht x hZ) (by norm_num)))
  have h₁ := first_cross hY hi hd hs ht x (Z-Y)
  have h₂ := second_cross hY hi hd hd' hs ht x hdif
  rw [difference]
  rw [mul_sub, map_sub] at h₁
  rw [map_sub] at h₂
  rw [map_add, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hr
  rw [map_sub]
  linarith only [hr, h₁, h₂]

/-! ## Integrating over one fresh row -/

variable {v e : ℝ}

private lemma multiplier (hY : ‖Y‖ ≤ 1) (hi : |Y.im| ≤ δ^2) (hd : 0 < δ)
    (hd' : δ ≤ 1/10) (hs : |s| ≤ 1) (ht : |t| ≤ 2) (hv : 0 ≤ v) {W : ℂ}
    (he : ‖W - exp (↑(-(t^2/2*v) : ℝ)) * Y‖ ≤ e) :
    slope δ s Y W - slope δ s Y Y + t^2/2 * slope δ s Y Y * v ≤
      2 * e + 24 * v^2 := by
  let b := t^2/2 * v
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 2 * v := by
    have h₂ : t^2/2 ≤ 2 := by
      rw [← sq_abs t]
      linarith only [pow_le_pow_left₀ (abs_nonneg _) ht 2]
    exact mul_le_mul_of_nonneg_right h₂ hv
  have hr := quadratic (↑(-b : ℝ)) (by rw [norm_exp, ofReal_re, Real.exp_le_one_iff]; exact neg_nonpos.mpr hb)
  rw [norm_real, Real.norm_eq_abs, abs_neg, sq_abs] at hr
  have ha : ‖W - Y + b • Y‖ ≤ e + 12 * v^2 := by
    have hsplit : W - Y + b • Y = (W - exp (↑(-b : ℝ)) * Y) +
        (exp (↑(-b : ℝ)) - (1 + ↑(-b : ℝ))) * Y := by
      rw [real_smul, ofReal_neg]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add he ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hY).trans (hr.trans ?_)
    linarith only [pow_le_pow_left₀ hb hb' 2]
  have h := (le_abs_self _).trans ((slope_bound hY hi hd hd' hs _).trans
    (mul_le_mul_of_nonneg_left ha (by norm_num)))
  rw [map_add, map_sub, map_smul, smul_eq_mul] at h
  unfold b at h
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrate {X : Ω → ℝ} {Z : Ω → ℂ} (hx : MemLp X 3 μ) (hz : Measurable Z)
    (hZ : ∀ w, ‖Z w‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hi : |Y.im| ≤ δ^2)
    (hd : 0 < δ) (hd' : δ ≤ 1/10) (hs : |s| ≤ 1) (ht : |t| ≤ 2)
    (hm : (∫ w, X w ∂μ) = 0) (hv : (∫ w, X w ^ 2 ∂μ) = v) :
    s * ((∫ w, (Z w).re ∂μ) - Y.re) -
      1 / δ * ((∫ w, (Z w).im^2 ∂μ) - Y.im^2) - 3 * δ * ((∫ w, ‖Z w‖^2 ∂μ) - ‖Y‖^2) ≤
      slope δ s Y (∫ w, exp (↑(t*X w)*I)*Z w ∂μ) - slope δ s Y Y +
        (t^2/2 * slope δ s Y Y + 37 * δ) * v +
        (64 + 8 / δ) * (∫ w, |X w|^3 ∂μ) := by
  let W := fun w => exp (↑(t*X w)*I)*Z w
  have hw : Integrable W μ := by
    have hm := hx.aemeasurable
    refine Integrable.of_bound ?_ 1 (.of_forall fun w => ?_)
    · unfold W
      fun_prop
    unfold W
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact hZ w
  have hx₁ : Integrable X μ := hx.integrable (by norm_num)
  have hx₂ : Integrable (fun w => X w ^ 2) μ :=
    (hx.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).integrable_sq
  have hx₃ : Integrable (fun w => |X w|^3) μ := by
    simpa only [Real.norm_eq_abs] using
      (hx.integrable_norm_pow (p := 3) (by decide))
  have hr : Integrable (fun w => (Z w).re) μ :=
    reCLM.integrable_comp (Integrable.of_bound hz.aestronglyMeasurable 1 (.of_forall hZ))
  have him : Integrable (fun w => (Z w).im^2) μ := by
    have h : MemLp (fun w => (Z w).im) 2 μ :=
      MemLp.of_bound (imCLM.continuous.measurable.comp hz).aestronglyMeasurable 1
        (.of_forall fun w => (Real.norm_eq_abs _).le.trans ((abs_im_le_norm _).trans (hZ w)))
    exact h.integrable_sq
  have hn : Integrable (fun w => ‖Z w‖^2) μ :=
    (MemLp.of_bound hz.aestronglyMeasurable 1 (.of_forall hZ) :
      MemLp Z 2 μ).norm.integrable_sq
  have h₁ := (hr.sub' (integrable_const Y.re)).const_mul s
  have h₂ := (him.sub' (integrable_const (Y.im^2))).const_mul (1 / δ)
  have h₃ := (hn.sub' (integrable_const (‖Y‖^2))).const_mul (3 * δ)
  have h₄ := ((slope δ s Y).integrable_comp hw).sub' (integrable_const (slope δ s Y Y))
  have h₅ := hx₁.const_mul (t * slope δ s Y (I * Y))
  have h₆ := hx₂.const_mul (t^2/2 * slope δ s Y Y + 37 * δ)
  have h₇ := hx₃.const_mul (64 + 8 / δ)
  have hh := integral_mono ((h₁.sub' h₂).sub' h₃) (((h₄.sub' h₅).add h₆).add h₇)
    (fun w => compare (hZ w) hY hi hd hd' hs ht (X w))
  rw [integral_sub (h₁.sub' h₂) h₃, integral_sub h₁ h₂, integral_add' ((h₄.sub' h₅).add h₆) h₇] at hh
  rw [integral_add' (h₄.sub' h₅) h₆, integral_sub h₄ h₅] at hh
  simp only [integral_const_mul, integral_sub hr (integrable_const _),
    integral_sub him (integrable_const _), integral_sub hn (integrable_const _),
    integral_sub ((slope δ s Y).integrable_comp hw) (integrable_const _),
    (slope δ s Y).integral_comp_comm hw, integral_const, probReal_univ, one_smul,
    hm, hv, mul_zero, sub_zero] at hh
  exact hh

end Balance

open Balance

/-- One step of the variance calculation at a fixed frequency. The two
potential differences telescope. The remaining error from the variance
is arbitrarily small compared to the total predictable variance.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem balance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {Z : Ω → ℂ} {Y : ℂ} {δ v t e : ℝ} (hx : MemLp X 3 μ) (hz : Measurable Z)
    (hZ : ∀ w, ‖Z w‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hi : |Y.im| ≤ δ^2)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 10) (ht : |t| ≤ 2)
    (hm : (∫ w, X w ∂μ) = 0) (hv : (∫ w, X w ^ 2 ∂μ) = v)
    (he : ‖(∫ w, exp (↑(t * X w) * I) * Z w ∂μ) - exp (↑(-(t^2/2 * v) : ℝ)) * Y‖ ≤ e) :
    |(∫ w, (Z w).re ∂μ) - Y.re| ≤
      100 / δ * (e + (∫ w, |X w|^3 ∂μ) + v^2) + 100 * δ * v +
        (1/δ) * ((∫ w, (Z w).im^2 ∂μ) - Y.im^2) +
          3 * δ * ((∫ w, ‖Z w‖^2 ∂μ) - ‖Y‖^2) := by
  have hv₀ : 0 ≤ v := hv ▸ integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ (∫ w, |X w|^3 ∂μ) := integral_nonneg fun _ => by positivity
  have hu : 64 + 8 / δ ≤ 100 / δ := by field_simp; linarith
  have hq : 24 ≤ 100 / δ := by field_simp; linarith
  have hh (s : ℝ) (hs : |s| ≤ 1) :
      s * ((∫ w, (Z w).re ∂μ) - Y.re) ≤
        100 / δ * (e + (∫ w, |X w|^3 ∂μ) + v^2) + 100 * δ * v +
          (1/δ) * ((∫ w, (Z w).im^2 ∂μ) - Y.im^2) +
            3 * δ * ((∫ w, ‖Z w‖^2 ∂μ) - ‖Y‖^2) := by
    have h₁ := integrate hx hz hZ hY hi hd hd' hs ht hm hv
    have h₂ := multiplier hY hi hd hd' hs ht hv₀ he
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hu h₃,
      mul_le_mul_of_nonneg_right hq (sq_nonneg v),
      mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 100 / δ) ((norm_nonneg _).trans he),
      mul_nonneg hd.le hv₀]
  exact abs_le.mpr ⟨by linarith only [hh (-1) (by norm_num)], by simpa using hh 1 (by simp)⟩

end EllipsoidFitting.CriticalCLT.CenteredLoss
