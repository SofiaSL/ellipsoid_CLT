import Mathlib

/-! # The polynomial contribution on the original ray

For the quadratic approximation of a cut, only one of the two ray
orientations can have positive speed. Integrating its product with the
model energy change gives a polynomial in the two normalized statistics.
A separate Cauchy–Schwarz estimate controls the replacement error on a
bounded time interval.
-/

noncomputable section
open MeasureTheory Set Real
namespace EllipsoidFitting.CriticalCLT.CovarianceCut

/-! ## The two signs and the cutoff -/

/-- Descending speed of the quadratic approximation on the ray with sign σ.
Paper: Companion Lemma 8.2, equation (8.5). -/
def modelSpeed (p x σ t : ℝ) := max (σ * p * x - t * p^2) 0

/-- Old energy minus shifted energy in the quadratic approximation.
Paper: Companion Lemma 8.2, equation (8.5). -/
def modelChange (p b y σ t : ℝ) := 2*σ*t*p*b*y - t^2*p^2*b^2

def modelProduct (p b x y σ t : ℝ) := modelSpeed p x σ t * modelChange p b y σ t

private lemma model_pos {p x t : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    (ht : t ∈ Ioc 0 (x/p)) (b y : ℝ) :
    modelProduct p b x y 1 t + modelProduct p b x y (-1) t =
      (p*x - t*p^2) * (2*t*p*b*y - t^2*p^2*b^2) := by
  have hl : 0 ≤ p*x - t*p^2 := by
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp ht.2) hp.le]
  have hr : -(p*x) - t*p^2 ≤ 0 :=
    sub_nonpos.mpr ((neg_nonpos.mpr (mul_nonneg hp.le hx)).trans
      (mul_nonneg ht.1.le (sq_nonneg p)))
  simp only [modelProduct, modelSpeed, modelChange, one_mul, neg_mul, mul_one,
    max_eq_left hl, max_eq_right hr, zero_mul, add_zero]

private lemma integrate_polynomial {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (b y : ℝ) :
    2 * (∫ t in Ioc 0 (x/p), (p*x - t*p^2) * (2*t*p*b*y - t^2*p^2*b^2)) =
      2*b/3 * (x^3*y) - b^2/6 * x^4 := by
  let F (t : ℝ) := (p^2*x*b*y)*t^2 - (p^3*x*b^2 + 2*p^3*b*y)/3*t^3 + (p^4*b^2/4)*t^4
  have hd (t : ℝ) : HasDerivAt F
      ((p*x - t*p^2) * (2*t*p*b*y - t^2*p^2*b^2)) t := by
    convert! ((((hasDerivAt_id' t).pow 2).const_mul (p^2*x*b*y)).sub
      (((hasDerivAt_id' t).pow 3).const_mul ((p^3*x*b^2 + 2*p^3*b*y)/3))).add
        (((hasDerivAt_id' t).pow 4).const_mul (p^4*b^2/4)) using 1
    ring
  rw [← intervalIntegral.integral_of_le (div_nonneg hx hp.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  field_simp
  ring

private lemma model_integral_pos {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (b y : ℝ) :
    2 * (∫ t in Ioc 0 (x/p), modelProduct p b x y 1 t + modelProduct p b x y (-1) t) =
      2*b/3 * (x^3*y) - b^2/6 * x^4 := by
  refine Eq.trans (congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioc ?_))
    (integrate_polynomial hp hx b y)
  exact fun _ ht => model_pos hp hx ht b y

private lemma reverse_sign (p b x y σ t : ℝ) :
    modelProduct p b (-x) (-y) σ t = modelProduct p b x y (-σ) t := by
  unfold modelProduct modelSpeed modelChange
  rw [show σ*p*(-x) = -σ*p*x by ring]
  ring

/-- Integrating the original-ray term yields a mixed cubic and a quartic.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem model_integral {p : ℝ} (hp : 0 < p) (b x y : ℝ) :
    2 * (∫ t in Ioc 0 (|x|/p), modelProduct p b x y 1 t + modelProduct p b x y (-1) t) =
      2*b/3 * (x^3*y) - b^2/6 * x^4 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact model_integral_pos hp hx b y
  rw [abs_of_nonpos hx]
  have h := model_integral_pos hp (neg_nonneg.mpr hx) b (-y)
  simp only [reverse_sign, neg_neg, add_comm (modelProduct p b x y (-1) _)] at h
  exact h.trans (by ring)

lemma modelProduct_zero {p x t : ℝ} (hp : 0 < p) (ht : |x|/p ≤ t) (b y : ℝ)
    {σ : ℝ} (hσ : |σ| ≤ 1) : modelProduct p b x y σ t = 0 := by
  have hs : σ*x ≤ |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ
  have h : σ*p*x - t*p^2 ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left (hs.trans ((div_le_iff₀ hp).mp ht)) hp.le]
  rw [modelProduct, modelSpeed, max_eq_right h, zero_mul]

/-- Any cutoff past the minimum gives the full model contribution.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem model_integral_cutoff {p : ℝ} (hp : 0 < p) (b x y : ℝ)
    {T : ℝ} (hT : |x|/p ≤ T) :
    2 * (∫ t in Ioc 0 T, modelProduct p b x y 1 t + modelProduct p b x y (-1) t) =
      2*b/3 * (x^3*y) - b^2/6 * x^4 := by
  rw [← model_integral hp b x y]
  refine congrArg (2 * ·) (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioc (Ioc_subset_Ioc_right hT) ?_)
  rintro t ⟨ht,hn⟩
  have h : |x| / p ≤ t := le_of_not_ge fun h => hn ⟨ht.1,h⟩
  rw [modelProduct_zero hp h b y (σ := 1) (by simp),
    modelProduct_zero hp h b y (σ := -1) (by simp), add_zero]

/-! ## Product errors on a fixed time interval -/

open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma real_inner_integral {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ w, f w * g w ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w hw hw'
  rw [hw, hw', Real.inner_apply]

private lemma integral_product_bound {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ w, f w * g w ∂μ| ≤ √(∫ w, f w ^ 2 ∂μ) * √(∫ w, g w ^ 2 ∂μ) := by
  simp only [sq]
  rw [← real_inner_integral hf hg, ← real_inner_integral hf hf,
    ← real_inner_integral hg hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

/-- Replace the two factors one at a time in a product integral.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem integral_product_error {F G f g : Ω → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |(∫ w, F w * G w ∂μ) - ∫ w, f w * g w ∂μ| ≤
      √(∫ w, (F w - f w)^2 ∂μ) * √(∫ w, G w ^ 2 ∂μ) +
      √(∫ w, f w ^ 2 ∂μ) * √(∫ w, (G w - g w)^2 ∂μ) := by
  have h₁ := integral_product_bound (hF.sub hf) hG
  have h₂ := integral_product_bound hf (hG.sub hg)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
  congr 1
  have hi (A B : Ω → ℝ) (ha : MemLp A 2 μ) (hb : MemLp B 2 μ) :
      Integrable (fun w => A w * B w) μ := ha.integrable_mul hb
  rw [← integral_sub (hi _ _ hF hG) (hi _ _ hf hg),
    ← integral_add (hi _ _ (hF.sub hf) hG) (hi _ _ hf (hG.sub hg))]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [Pi.sub_apply]
  ring

/-- Error on a bounded interval from the four integrated squared norms.
Here F and f are the actual and model speeds, G and g the energy changes.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem bounded_product_error [SFinite μ] {R : ℝ} {F G f g : Ω × ℝ → ℝ} {e₁ e₂ u v : ℝ}
    (hF : MemLp F 2 (μ.prod (volume.restrict (Ioc 0 R))))
    (hG : MemLp G 2 (μ.prod (volume.restrict (Ioc 0 R))))
    (hf : MemLp f 2 (μ.prod (volume.restrict (Ioc 0 R))))
    (hg : MemLp g 2 (μ.prod (volume.restrict (Ioc 0 R))))
    (h₁ : (∫ w, ∫ t in Ioc 0 R, (F (w,t) - f (w,t))^2 ∂volume ∂μ) ≤ e₁)
    (h₂ : (∫ w, ∫ t in Ioc 0 R, (G (w,t) - g (w,t))^2 ∂volume ∂μ) ≤ e₂)
    (hu : (∫ w, ∫ t in Ioc 0 R, f (w,t)^2 ∂volume ∂μ) ≤ u)
    (hv : (∫ w, ∫ t in Ioc 0 R, G (w,t)^2 ∂volume ∂μ) ≤ v) :
    |(∫ w, ∫ t in Ioc 0 R, F (w,t) * G (w,t) ∂volume ∂μ) -
        ∫ w, ∫ t in Ioc 0 R, f (w,t) * g (w,t) ∂volume ∂μ| ≤
      √e₁ * √v + √u * √e₂ := by
  have h := integral_product_error hF hG hf hg
  have hFG : Integrable (fun w => F w * G w) (μ.prod (volume.restrict (Ioc 0 R))) :=
    hF.integrable_mul hG
  have hfg : Integrable (fun w => f w * g w) (μ.prod (volume.restrict (Ioc 0 R))) :=
    hf.integrable_mul hg
  erw [integral_prod _ hFG, integral_prod _ hfg, integral_prod _ (hF.sub hf).integrable_sq,
    integral_prod _ hG.integrable_sq, integral_prod _ hf.integrable_sq,
    integral_prod _ (hG.sub hg).integrable_sq] at h
  simp only [Pi.sub_apply] at h
  exact h.trans (add_le_add (mul_le_mul (sqrt_le_sqrt h₁) (sqrt_le_sqrt hv)
      (sqrt_nonneg _) (sqrt_nonneg _))
    (mul_le_mul (sqrt_le_sqrt hu) (sqrt_le_sqrt h₂) (sqrt_nonneg _) (sqrt_nonneg _)))

/-! ## Removing the finite cutoff -/

/-- Twice the time integral of the two model products at cutoff R.
Paper: Companion Lemma 8.2, equation (8.5). -/
def modelAt (p b x y R : ℝ) :=
  2 * (∫ t in Ioc 0 R, modelProduct p b x y 1 t + modelProduct p b x y (-1) t)

private lemma modelProduct_le {p x y t σ u : ℝ} (b : ℝ) (hp : 0 < p)
    (ht : 0 ≤ t) (ht' : t*p ≤ u) (hx : |x| ≤ u) (hy : |y| ≤ u) (hσ : |σ| = 1) :
    |modelProduct p b x y σ t| ≤ p*(2*|b| + b^2)*u^3 := by
  have hu := (abs_nonneg x).trans hx
  have hv : |modelSpeed p x σ t| ≤ p*u := by
    rw [modelSpeed, abs_of_nonneg (le_max_right _ _)]
    refine max_le ((sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_))
      (by positivity)
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hx hp.le
  have hc : |modelChange p b y σ t| ≤ (2*|b| + b^2)*u^2 := by
    rw [modelChange, show 2*σ*t*p*b*y = 2*σ*(t*p)*b*y by ring, ← mul_pow]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, hσ, abs_of_pos hp, abs_of_nonneg ht,
      abs_of_nonneg (sq_nonneg (t*p)), abs_of_nonneg (sq_nonneg b), abs_of_pos (by norm_num : (0:ℝ) < 2), mul_one]
    calc
      _ ≤ 2*u*|b| * u + u^2*b^2 := by gcongr
      _ = _ := by ring
  rw [modelProduct, abs_mul]
  exact (mul_le_mul hv hc (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma model_tail_raw {p R : ℝ} (hp : 0 < p) (hR : 0 < R) (b x y : ℝ)
    (h : R ≤ |x|/p) :
    |modelAt p b x y R - (2*b/3 * (x^3*y) - b^2/6 * x^4)| ≤
      4 * (2*|b| + b^2) * (max |x| |y|)^4 := by
  let f (t : ℝ) := modelProduct p b x y 1 t + modelProduct p b x y (-1) t
  let u := max |x| |y|
  have hx : |x| ≤ u := le_max_left _ _
  have hy : |y| ≤ u := le_max_right _ _
  have hu := (abs_nonneg x).trans hx
  have hc : Continuous f := by unfold f modelProduct modelSpeed modelChange; fun_prop
  have he : (∫ t in Ioc 0 (|x|/p), f t) =
      (∫ t in Ioc 0 R, f t) + ∫ t in Ioc R (|x|/p), f t := by
    rw [← Ioc_union_Ioc_eq_Ioc hR.le h, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hc.integrableOn_Ioc hc.integrableOn_Ioc]
  have hb (t : ℝ) (ht : t ∈ Ioc R (|x|/p)) : ‖f t‖ ≤ 2*(p*(2*|b| + b^2)*u^3) := by
    have ht' := ((le_div_iff₀ hp).mp ht.2).trans hx
    have hm {σ : ℝ} := modelProduct_le (σ := σ) b hp (hR.le.trans ht.1.le) ht' hx hy
    unfold f
    rw [Real.norm_eq_abs, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hm (σ := 1) (by simp)) (hm (σ := -1) (by simp)))
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hb
  rw [volume_real_Ioc, max_eq_left (sub_nonneg.mpr h), Real.norm_eq_abs] at hi
  rw [← model_integral hp b x y]
  change |2 * (∫ t in Ioc 0 R, f t) - 2 * (∫ t in Ioc 0 (|x|/p), f t)| ≤ _
  rw [he, mul_add, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * (2*(p*(2*|b| + b^2)*u^3) * (u/p)) := by
      exact mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left
        ((sub_le_self _ hR.le).trans (div_le_div_of_nonneg_right hx hp.le)) (by positivity)))
        (by norm_num)
    _ = _ := by change _ = 4 * (2*|b| + b^2) * u^4; field_simp; ring

/-- The missing part of the ray is supported on large x. The sixth powers
pay for it with a factor (pR)⁻².
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem model_tail_pointwise {p R : ℝ} (hp : 0 < p) (hR : 0 < R) (b x y : ℝ) :
    |modelAt p b x y R - (2*b/3 * (x^3*y) - b^2/6 * x^4)| ≤
      4 * (2*|b| + b^2) * (|x|^6 + |y|^6) / (p*R)^2 := by
  rcases le_total (|x|/p) R with h|h
  · rw [modelAt, model_integral_cutoff hp b x y h, sub_self, abs_zero]
    positivity
  let u := max |x| |y|
  have hu : p*R ≤ u := by rw [mul_comm]; exact ((le_div_iff₀ hp).mp h).trans (le_max_left _ _)
  have hu' : u^6 ≤ |x|^6 + |y|^6 := by
    rcases le_total |x| |y| with hxy|hyx
    · rw [show u = |y| from max_eq_right hxy]
      exact le_add_of_nonneg_left (by positivity)
    · rw [show u = |x| from max_eq_left hyx]
      exact le_add_of_nonneg_right (by positivity)
  refine (model_tail_raw hp hR b x y h).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity : 0 ≤ u^4)).trans (by rw [← pow_add]; exact hu')

private lemma measurable_modelAt (p b R : ℝ) :
    Measurable (fun z : ℝ × ℝ => modelAt p b z.1 z.2 R) := by
  let f (z : (ℝ × ℝ) × ℝ) :=
    modelProduct p b z.1.1 z.1.2 1 z.2 + modelProduct p b z.1.1 z.1.2 (-1) z.2
  have hm : Continuous f := by unfold f modelProduct modelSpeed modelChange; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 R))).measurable.const_mul _

/-- The error after averaging the finite model integral is controlled by
the two sixth moments, uniformly for dependent statistics.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem model_tail [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {p R : ℝ}
    (hp : 0 < p) (hR : 0 < R) (b : ℝ) (hx : MemLp X 6 μ) (hy : MemLp Y 6 μ) :
    Integrable (fun w => modelAt p b (X w) (Y w) R) μ ∧
    |(∫ w, modelAt p b (X w) (Y w) R ∂μ) -
      (2*b/3 * (∫ w, X w ^ 3 * Y w ∂μ) - b^2/6 * ∫ w, X w ^ 4 ∂μ)| ≤
      4 * (2*|b| + b^2) * ((∫ w, |X w|^6 ∂μ) + ∫ w, |Y w|^6 ∂μ) / (p*R)^2 := by
  have hx6 : Integrable (fun w => |X w|^6) μ := by
    simpa only [Real.norm_eq_abs] using hx.integrable_norm_pow (p := 6) (by decide)
  have hy6 : Integrable (fun w => |Y w|^6) μ := by
    simpa only [Real.norm_eq_abs] using hy.integrable_norm_pow (p := 6) (by decide)
  have hx3 : MemLp (fun w => X w^3) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hx.aestronglyMeasurable.pow 3)).mpr ?_
    simpa only [Pi.pow_apply, ← pow_mul, show 3*2 = (6:ℕ) by decide,
      Even.pow_abs (by decide : Even 6)] using hx6
  have hxy : Integrable (fun w => X w^3 * Y w) μ :=
    hx3.integrable_mul (hy.mono_exponent (show (2:ENNReal) ≤ 6 by norm_num))
  have hx4 : Integrable (fun w => X w ^ 4) μ := by
    have hx' : MemLp X 4 μ := hx.mono_exponent (by norm_num)
    simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using
      hx'.integrable_norm_pow (p := 4) (by decide)
  let M (w : Ω) := modelAt p b (X w) (Y w) R
  let P (w : Ω) := 2*b/3 * (X w ^ 3 * Y w) - b^2/6 * X w ^ 4
  let B (w : Ω) := 4 * (2*|b| + b^2) * (|X w|^6 + |Y w|^6) / (p*R)^2
  have hP : Integrable P μ := (hxy.const_mul _).sub' (hx4.const_mul _)
  have hB : Integrable B μ := ((hx6.fun_add hy6).const_mul _).div_const _
  have hm : AEStronglyMeasurable M μ := ((measurable_modelAt p b R).comp_aemeasurable
    (hx.aemeasurable.prodMk hy.aemeasurable)).aestronglyMeasurable
  have h : ∀ᵐ w ∂μ, ‖M w - P w‖ ≤ B w := .of_forall fun w => by
    rw [Real.norm_eq_abs]
    exact model_tail_pointwise hp hR b (X w) (Y w)
  have hD : Integrable (fun w => M w - P w) μ :=
    hB.mono' (hm.sub hP.aestronglyMeasurable) h
  have hM : Integrable M μ := (hD.fun_add hP).congr (.of_forall fun _ => sub_add_cancel _ _)
  refine ⟨hM, ?_⟩
  have he := norm_integral_le_of_norm_le hB h
  rw [Real.norm_eq_abs, integral_sub hM hP] at he
  unfold M P B at he
  rw [integral_sub (hxy.const_mul _) (hx4.const_mul _), integral_const_mul, integral_const_mul,
    integral_div, integral_const_mul, integral_add hx6 hy6] at he
  exact he

end EllipsoidFitting.CriticalCLT.CovarianceCut
