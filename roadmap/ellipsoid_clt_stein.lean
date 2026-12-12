import roadmap.ellipsoid_clt_gaussian_path

/-!
# Directional Gaussian integration by parts

Differentiate the rotation of two independent Gaussians. The term containing
two projections of the independent velocity integrates to the inner product.
The scalar function can be complex-valued, with a linearly growing gradient.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.GaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def radius (p : E × E) : ℝ := 1 + 2*‖p‖

theorem radius_pow (n : ℕ) : Integrable (fun p : E × E => radius p ^ n) (pairLaw E) := by
  by_cases hn : n = 0
  · simp [hn]
  have h : MemLp (radius (E := E)) n (pairLaw E) :=
    (memLp_const 1).add ((IsGaussian.memLp_id _ n (by simp)).norm.const_mul 2)
  have he (p : E × E) : ‖radius p‖ = radius p :=
    Real.norm_of_nonneg (by unfold radius; positivity)
  simpa only [he] using h.integrable_norm_pow hn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem radius_bounds (t : ℝ) (p : E × E) :
    1 + ‖pos t p‖ ≤ radius p ∧ 1 + ‖vel t p‖ ≤ radius p := by
  have h (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      1 + ‖a • p.1 + b • p.2‖ ≤ radius p := by
    have h1 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h2 : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have he := norm_add_le (a • p.1) (b • p.2)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at he
    unfold radius
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg p.1),
      mul_le_mul_of_nonneg_right hb (norm_nonneg p.2)]
  exact ⟨h _ _ (Real.abs_cos_le_one _) (Real.abs_sin_le_one _),
    h _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one _) (Real.abs_cos_le_one _)⟩

theorem integral_spin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E × E → F) (hG : Continuous G) (t : ℝ) :
    (∫ p, G (spin t p) ∂pairLaw E) = ∫ p, G p ∂pairLaw E := by
  have hp := spin_preserving (E := E) t
  rw [← integral_map hp.measurable.aemeasurable hG.aestronglyMeasurable, hp.map_eq]

theorem std_inner (u v : E) :
    (∫ z, ⟪u,z⟫ * ⟪v,z⟫ ∂stdGaussian E) = ⟪u,v⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id u v
  rw [covarianceBilin_stdGaussian] at h
  simpa [integral_id_stdGaussian] using! h.symm

/-- Gradient represented by a real vector times a complex coefficient. -/
structure Phase (f : E → ℂ) (D : E → E) (c : E → ℂ) (B : ℝ) : Prop where
  continuous : Continuous f
  grad : Continuous D
  factor : Continuous c
  nonneg : 0 ≤ B
  unit : ∀ x, ‖f x‖ ≤ 1
  growth : ∀ x, ‖D x‖ ≤ B*(1+‖x‖)
  bound : ∀ x, ‖c x‖ ≤ B
  chain : ∀ {γ : ℝ → E} {w : E} {s : ℝ}, HasDerivAt γ w s →
    HasDerivAt (fun t => f (γ t)) (c (γ s) * (⟪D (γ s), w⟫ : ℂ)) s

variable {f : E → ℂ} {D : E → E} {c : E → ℂ} {B : ℝ}

private def kernel (f : E → ℂ) (u : E) (p : E × E) := f p.1 * (⟪u,p.2⟫ : ℂ)

private def first (D : E → E) (c : E → ℂ) (u : E) (p : E × E) :=
  c p.1 * (⟪D p.1,p.2⟫ : ℂ) * (⟪u,p.2⟫ : ℂ)

private def second (f : E → ℂ) (u : E) (p : E × E) := f p.1 * (⟪u,p.1⟫ : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem integrand_deriv (h : Phase f D c B) (u : E) (p : E × E) (t : ℝ) :
    HasDerivAt (fun t => kernel f u (spin t p))
      (first D c u (spin t p) - second f u (spin t p)) t := by
  have hd := (h.chain (pos_deriv t p)).mul
    (HasDerivAt.inner ℝ (hasDerivAt_const t u) (vel_deriv t p)).ofReal_comp
  simpa only [kernel, spin, first, second, inner_neg_right, inner_zero_left, add_zero,
    Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using! hd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bounds (h : Phase f D c B) (u : E) (p : E × E) (t : ℝ) :
    ‖first D c u (spin t p)‖ ≤ B^2*‖u‖ * radius p^3 ∧
    ‖second f u (spin t p)‖ ≤ ‖u‖ * radius p^1 ∧
    ‖kernel f u (spin t p)‖ ≤ ‖u‖ * radius p^1 := by
  obtain ⟨ha,hb⟩ := radius_bounds t p
  have h1 : ‖pos t p‖ ≤ radius p := by linarith
  have h2 : ‖vel t p‖ ≤ radius p := by linarith
  simp only [spin, first, second, kernel, norm_mul, Complex.norm_real, pow_one]
  have hb0 := h.nonneg
  have hr0 : 0 ≤ radius p := (norm_nonneg _).trans h1
  have hg := (h.growth _).trans (mul_le_mul_of_nonneg_left ha hb0)
  have hin (w z : E) (hz : ‖z‖ ≤ radius p) :
      ‖⟪w,z⟫‖ ≤ ‖w‖ * radius p :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ B * (B * radius p * radius p) * (‖u‖ * radius p) :=
        mul_le_mul (mul_le_mul (h.bound _) ((hin _ _ h2).trans
          (mul_le_mul_of_nonneg_right hg hr0)) (norm_nonneg _) hb0)
          (hin _ _ h2) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · exact (mul_le_of_le_one_left (norm_nonneg _) (h.unit _)).trans (hin _ _ h1)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (h.unit _)).trans (hin _ _ h2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem spin_zero (p : E × E) : spin 0 p = p := by simp [spin, pos, vel]

theorem stein (h : Phase f D c B) (u : E) :
    (∫ y, f y * (⟪u,y⟫ : ℂ) ∂stdGaussian E) =
      ∫ y, c y * (⟪D y,u⟫ : ℂ) ∂stdGaussian E := by
  have hf := h.continuous
  have hc := h.factor
  have hg := h.grad
  have h1 : Integrable (first D c u) (pairLaw E) := by
    refine ((radius_pow 3).const_mul (B^2*‖u‖)).mono' (by unfold first; fun_prop) ?_
    exact .of_forall fun p => by simpa only [spin_zero] using (bounds h u p 0).1
  have h2 : Integrable (second f u) (pairLaw E) := by
    refine ((radius_pow 1).const_mul ‖u‖).mono' (by unfold second; fun_prop) ?_
    exact .of_forall fun p => by simpa only [spin_zero] using (bounds h u p 0).2.1
  have hd : HasDerivAt (fun t => ∫ p, kernel f u (spin t p) ∂pairLaw E)
      (∫ p, first D c u p - second f u p ∂pairLaw E) 0 := by
    have hi : Integrable (fun p => kernel f u (spin 0 p)) (pairLaw E) := by
      refine ((radius_pow 1).const_mul ‖u‖).mono'
        (by unfold kernel spin pos vel; fun_prop) (.of_forall fun p => (bounds h u p 0).2.2)
    have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t p => kernel f u (spin t p))
      (F' := fun t p => first D c u (spin t p) - second f u (spin t p))
      (x₀ := 0) (μ := pairLaw E) (s := Set.univ) univ_mem
      (.of_forall fun _ => by unfold kernel spin pos vel; fun_prop) hi
      (by unfold first second spin pos vel; fun_prop)
      (.of_forall fun p t _ => (norm_sub_le _ _).trans
        (add_le_add (bounds h u p t).1 (bounds h u p t).2.1))
      (((radius_pow 3).const_mul (B^2*‖u‖)).add ((radius_pow 1).const_mul ‖u‖))
      (.of_forall fun p t _ => integrand_deriv h u p t)
    simpa only [spin_zero] using he.2
  simp_rw [integral_spin (kernel f u) (by unfold kernel; fun_prop)] at hd
  have he := hd.unique (hasDerivAt_const _ _)
  rw [integral_sub h1 h2, sub_eq_zero, integral_prod _ h1, integral_prod _ h2] at he
  have ha (x : E) :
      (∫ z, first D c u (x,z) ∂stdGaussian E) = c x * (⟪D x,u⟫ : ℂ) := by
    simp only [first, mul_assoc, ← Complex.ofReal_mul, integral_const_mul,
      integral_complex_ofReal, std_inner]
  simp_rw [ha] at he
  simpa [second] using he.symm

/-- The derivative, growth and normalization data used by Gaussian interpolation. -/
structure Energy (F : E → ℝ) (G : E → E) : Prop where
  continuous : Continuous F
  grad : Continuous G
  chain : ∀ {γ : ℝ → E} {w : E} {s : ℝ}, HasDerivAt γ w s →
    HasDerivAt (fun t => F (γ t)) ⟪G (γ s), w⟫ s
  growth : ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖G x‖ ≤ B*(1+‖x‖)) ∧ ∀ x, |F x| ≤ B*(1+‖x‖)^2
  integrable : Integrable F (stdGaussian E)
  mean : (∫ x, F x ∂stdGaussian E) = 0
  grad_integrable : Integrable (fun x => ‖G x‖ ^ 2) (stdGaussian E)
  grad_bound : (∫ x, ‖G x‖ ^ 2 ∂stdGaussian E) ≤ 2

end EllipsoidFitting.CriticalCLT.GaussianPath
