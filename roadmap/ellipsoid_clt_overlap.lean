import roadmap.ellipsoid_clt_gaussian_covariance

/-!
# Characteristic-function error from the gradient overlap

A deterministic limit for the overlap of the gradients on correlated
Gaussian inputs gives the normal characteristic-function equation. Its
integrated error bound holds at every real frequency simultaneously.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.GaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : E → ℝ} {G : E → E}

def discrepancy (G : E → E) (K : ℝ → ℝ) (t : ℝ) :=
  ∫ p, |overlap G t p - K t| ∂pairLaw E

def total (G : E → E) (K : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..Real.pi/2, discrepancy G K t

def mass (K : ℝ → ℝ) := ∫ t in (0:ℝ)..Real.pi/2, Real.sin t * K t

theorem Energy.discrepancy_integrable (h : Energy F G) (K : ℝ → ℝ) (t : ℝ) :
    Integrable (fun p => |overlap G t p - K t|) (pairLaw E) := by
  obtain ⟨B,hb⟩ := h.overlap_bound
  have hg := h.grad
  exact (((((radius_pow 2).const_mul B).mono' (f := overlap G t)
    (by unfold overlap pos; fun_prop) (.of_forall fun p => hb t p))).sub (integrable_const _)).abs

theorem Energy.discrepancy_bound (h : Energy F G) (K : ℝ → ℝ) (t : ℝ) :
    ‖discrepancy G K t‖ ≤ 2 + |K t| := by
  let A (x : E) := ‖G x‖^2
  have hi : Integrable A (stdGaussian E) := h.grad_integrable
  have hp := pos_preserving (E := E) t
  have hq : MeasurePreserving Prod.fst (pairLaw E) (stdGaussian E) := measurePreserving_fst
  have huv : ∀ p : E × E, ‖|overlap G t p - K t|‖ ≤
      (A (pos t p) + A p.1) / 2 + |K t| := by
    intro p
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_sub _ _).trans
    apply add_le_add_left
    unfold overlap A
    rw [← Real.norm_eq_abs]
    apply (norm_inner_le_norm _ _).trans
    nlinarith [sq_nonneg (‖G (pos t p)‖ - ‖G p.1‖)]
  have hi1 : Integrable (fun p => A (pos t p)) (pairLaw E) :=
    (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hi2 : Integrable (fun p : E × E => A p.1) (pairLaw E) :=
    (hq.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hb := (hi1.add hi2).div_const 2
  unfold discrepancy
  apply (norm_integral_le_of_norm_le (hb.add (integrable_const |K t|)) (.of_forall huv)).trans
  have hp' : (∫ p, A (pos t p) ∂pairLaw E) = ∫ x, A x ∂stdGaussian E := by
    rw [← integral_map hp.measurable.aemeasurable
        (by rw [hp.map_eq]; exact hi.aestronglyMeasurable), hp.map_eq]
  simp only [Pi.add_apply] at hb ⊢
  rw [integral_add hb (integrable_const _), integral_div, integral_add hi1 hi2, hp',
    integral_fun_fst A, integral_const, probReal_univ, probReal_univ, one_smul, one_smul]
  have h2 : (∫ x, A x ∂stdGaussian E) ≤ 2 := h.grad_bound
  linarith [h.grad_bound]

theorem Energy.discrepancy_continuous (h : Energy F G) {K : ℝ → ℝ} (hk : Continuous K) :
    Continuous (discrepancy G K) := by
  obtain ⟨B,hb⟩ := h.overlap_bound
  have hg := h.grad
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold discrepancy
  refine continuousAt_of_dominated (bound := fun p => B * radius p^2 + (|K t| + 1))
    (.of_forall fun _ => by unfold overlap pos; fun_prop) ?_
    (((radius_pow 2).const_mul B).add (integrable_const _))
    (.of_forall fun p => by unfold overlap pos; fun_prop)
  filter_upwards [(hk.abs.tendsto t).eventually_le_const
    (show |K t| < |K t| + 1 by linarith)] with s hs
  refine .of_forall fun p => ?_
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (add_le_add (by simpa using hb s p) hs)

theorem Energy.flux_error (h : Energy F G) (K : ℝ → ℝ) (t u : ℝ) :
    ‖(∫ p, flux F G u t p ∂pairLaw E) -
      (K t : ℂ)*(∫ x, wave u (F x) ∂stdGaussian E)‖ ≤ discrepancy G K t := by
  have hf := h.continuous
  have hw : Integrable (fun p : E × E => wave u (F p.1)) (pairLaw E) :=
    Integrable.of_bound (by unfold wave; fun_prop) 1 (.of_forall fun _ => (wave_norm _ _).le)
  have he : (∫ x, wave u (F x) ∂stdGaussian E) =
      (∫ p : E × E, wave u (F p.1) ∂pairLaw E) := by
    rw [integral_fun_fst (fun x => wave u (F x)), probReal_univ, one_smul]
  rw [he, ← integral_const_mul, ← integral_sub (h.flux_integrable u t) (hw.const_mul _)]
  apply norm_integral_le_of_norm_le (h.discrepancy_integrable K t)
  refine .of_forall fun p => ?_
  rw [flux, ← sub_mul, norm_mul, wave_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

theorem Energy.mixed_error (h : Energy F G) {K : ℝ → ℝ} (hk : Continuous K) (u : ℝ) :
    ‖mixed F u - u * Complex.I *
      ((mass K : ℂ) * (∫ x, wave u (F x) ∂stdGaussian E))‖ ≤ |u| * total G K := by
  let W := ∫ x, wave u (F x) ∂stdGaussian E
  have hc₁ : Continuous (fun t => (Real.sin t : ℂ) * ∫ p, flux F G u t p ∂pairLaw E) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).mul (h.continuous_flux u)
  have hc₂ : Continuous (fun t => ((Real.sin t * K t : ℝ) : ℂ) * W) := by fun_prop
  rw [h.covariance, ← mul_sub, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mass, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)]
  refine intervalIntegral.norm_integral_le_of_norm_le (by positivity)
    (.of_forall fun t _ => ?_) ((h.discrepancy_continuous hk).intervalIntegrable _ _)
  rw [Complex.ofReal_mul, mul_assoc _ (K t : ℂ), ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans
    (h.flux_error K t u)

theorem total_tendsto {E : ℕ → Type*} [∀ d, NormedAddCommGroup (E d)]
    [∀ d, InnerProductSpace ℝ (E d)] [∀ d, FiniteDimensional ℝ (E d)]
    [∀ d, MeasurableSpace (E d)] [∀ d, BorelSpace (E d)]
    {F : ∀ d, E d → ℝ} {G : ∀ d, E d → E d} {K : ℝ → ℝ}
    (h : ∀ᶠ d in atTop, Energy (F d) (G d)) (hk : Continuous K)
    (he : ∀ t, Tendsto (fun d => discrepancy (G d) K t) atTop (𝓝 0)) :
    Tendsto (fun d => total (G d) K) atTop (𝓝 0) := by
  have hi := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun d => discrepancy (G d) K) (f := fun _ => (0:ℝ))
    (fun t => 2+|K t|) (h.mono fun d hd => (hd.discrepancy_continuous hk).aestronglyMeasurable)
    (h.mono fun d hd => .of_forall fun t _ => hd.discrepancy_bound K t)
    ((continuous_const.add hk.abs).intervalIntegrable (μ := volume) 0 (Real.pi/2))
    (.of_forall fun t _ => he t)
  simpa only [total, intervalIntegral.integral_zero] using hi

end EllipsoidFitting.CriticalCLT.GaussianPath
