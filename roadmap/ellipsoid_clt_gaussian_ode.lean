import roadmap.ellipsoid_clt_gaussian_covariance

/-!
# Solving the approximate Gaussian characteristic-function equation

On the segment between zero and u we multiply the characteristic function
by exp(v(t²−u²)/2). This integrating factor has modulus at most one. A
mixed-moment error bounded by |t| ε therefore costs at most u² ε at u.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.GaussianPath

/-! ## Differentiation under the integral -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : E → ℝ} {G : E → E}

private def cf (F : E → ℝ) (u : ℝ) := ∫ x, wave u (F x) ∂stdGaussian E

private theorem wave_arg (x t : ℝ) :
    HasDerivAt (fun s => wave s x) (Complex.I * (x * wave t x)) t := by
  have h := ((((hasDerivAt_id' t).mul_const x).ofReal_comp).mul_const Complex.I).cexp
  convert h using 1 <;> unfold wave <;> push_cast <;> ring

private theorem cf_deriv (h : Energy F G) (t : ℝ) :
    HasDerivAt (cf F) (Complex.I * mixed F t) t := by
  have hc := h.continuous
  have hi : Integrable (fun x => wave t (F x)) (stdGaussian E) :=
    Integrable.of_bound (by unfold wave; fun_prop) 1 (.of_forall fun x => (wave_norm _ _).le)
  unfold mixed
  rw [← integral_const_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => wave s (F x))
    (F' := fun s x => Complex.I * (F x * wave s (F x))) (x₀ := t) (s := Set.univ) univ_mem
    (.of_forall fun _ => by unfold wave; fun_prop) hi (by unfold wave; fun_prop)
    (.of_forall fun x s _ => by simp) h.integrable.norm
    (.of_forall fun x s _ => wave_arg (F x) s)).2

private theorem cf_eq (h : Energy F G) (u : ℝ) :
    cf F u = charFun ((stdGaussian E).map F) u := by
  rw [charFun_apply_real, integral_map h.continuous.measurable.aemeasurable (by fun_prop)]
  simp [cf, wave]

/-! ## A bounded integrating factor -/

private def factor (v u t : ℝ) : ℂ := Complex.exp (↑(v * (t^2-u^2)/2 : ℝ))

private theorem factor_deriv (v u t : ℝ) :
    HasDerivAt (factor v u) (factor v u t * (v*t)) t := by
  have h := (((((hasDerivAt_id' t).pow 2).sub_const (u^2)).const_mul v).div_const 2)
  have h' := h.ofReal_comp.cexp
  convert h' using 1 <;> unfold factor <;> simp only [Pi.pow_apply]; push_cast; ring

private theorem factor_norm {v u t : ℝ} (hv : 0 ≤ v) (ht : |t| ≤ |u|) :
    ‖factor v u t‖ ≤ 1 := by
  rw [factor, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
  have h : t^2 ≤ u^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr h))
    (by norm_num)

private theorem ode_deriv (h : Energy F G) (v u t : ℝ) :
    HasDerivAt (fun s => factor v u s * cf F s)
      (factor v u t * Complex.I * (mixed F t - t * Complex.I * (v * cf F t))) t := by
  convert (factor_deriv v u t).mul (cf_deriv h t) using 1
  linear_combination -factor v u t * t * v * cf F t * Complex.I_sq

/-- Uniform control of the error from the mixed derivative, for each
frequency separately. No bound on the dimension enters the result. -/
theorem Energy.char_bound (h : Energy F G) {v ε : ℝ} (hv : 0 ≤ v)
    (herr : ∀ t : ℝ, ‖mixed F t - t * Complex.I * ((v : ℂ) *
      (∫ x, wave t (F x) ∂stdGaussian E))‖ ≤ |t| * ε) (u : ℝ) :
    ‖charFun ((stdGaussian E).map F) u - charFun (gaussianReal 0 v.toNNReal) u‖ ≤
      |u| * ε * |u| := by
  have he : 0 ≤ ε := by simpa using (norm_nonneg _).trans (herr 1)
  have hb (t : ℝ) (ht : t ∈ Icc (-|u|) |u|) :
      ‖factor v u t * Complex.I * (mixed F t - t * Complex.I * (v * cf F t))‖ ≤
        |u| * ε := by
    have htu := abs_le.mpr ht
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (factor_norm hv htu)).trans
      ((herr t).trans (mul_le_mul_of_nonneg_right htu he))
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (ode_deriv h v u t).hasDerivWithinAt) hb (convex_Icc _ _)
    (show (0:ℝ) ∈ Icc (-|u|) |u| from ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩)
    (show u ∈ Icc (-|u|) |u| from abs_le.mp le_rfl)
  have h0 : cf F 0 = 1 := by simp [cf, wave]
  have hf : factor v u 0 = charFun (gaussianReal 0 v.toNNReal) u := by
    rw [factor, charFun_gaussianReal, Real.coe_toNNReal _ hv]
    congr 1
    push_cast
    ring
  rw [h0, hf, mul_one, cf_eq h u, show factor v u u = 1 by simp [factor],
    one_mul, sub_zero, Real.norm_eq_abs] at hl
  exact hl

/-! ## Passing to a sequence of ambient spaces -/

theorem char_limit {E : ℕ → Type*} [∀ d, NormedAddCommGroup (E d)]
    [∀ d, InnerProductSpace ℝ (E d)] [∀ d, FiniteDimensional ℝ (E d)]
    [∀ d, MeasurableSpace (E d)] [∀ d, BorelSpace (E d)]
    {F : ∀ d, E d → ℝ} {G : ∀ d, E d → E d} {v : ℝ} {ε : ℕ → ℝ}
    (h : ∀ᶠ d in atTop, Energy (F d) (G d)) (hv : 0 ≤ v)
    (he : Tendsto ε atTop (𝓝 0))
    (herr : ∀ᶠ d in atTop, ∀ u : ℝ,
      ‖mixed (F d) u - u * Complex.I * ((v : ℂ) *
        (∫ x, wave u (F d x) ∂stdGaussian (E d)))‖ ≤ |u| * ε d)
    (u : ℝ) :
    Tendsto (fun d => charFun ((stdGaussian (E d)).map (F d)) u) atTop
      (𝓝 (charFun (gaussianReal 0 v.toNNReal) u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (show ∀ᶠ d in atTop, _ ≤ |u| * ε d * |u| from ?_) ?_
  · filter_upwards [h,herr] with d hd hd'
    exact hd.char_bound hv hd' u
  · simpa only [mul_zero, zero_mul] using (he.const_mul |u|).mul_const |u|

end EllipsoidFitting.CriticalCLT.GaussianPath
