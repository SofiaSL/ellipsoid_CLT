import Ellipsoid.CLT.loss_probe
import Ellipsoid.CLT.level_free_base
import Ellipsoid.CLT.gaussian_section

/-! # Energy variance for nested cones

A Gaussian interpolation bounds the variance of a centered energy by the
expected squared norm of its gradient. For the difference of two nested
projection energies, the variational inequality controls that integral by
four times the difference of statistical dimensions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT

namespace GaussianPath

/-! ## Gaussian Poincaré inequality by interpolation -/

open private mixed_deriv from Ellipsoid.CLT.loss_probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {G : E → E}

private theorem Energy.flux_norm_le (h : Energy F G) (t u : ℝ) :
    ‖∫ p, flux F G u t p ∂pairLaw E‖ ≤ ∫ x, ‖G x‖ ^ 2 ∂stdGaussian E := by
  let A (x : E) := ‖G x‖ ^ 2
  have hi : Integrable A (stdGaussian E) := h.grad_integrable
  have hp := pos_preserving (E := E) t
  have hq : MeasurePreserving Prod.fst (pairLaw E) (stdGaussian E) := measurePreserving_fst
  have hi1 : Integrable (fun p => A (pos t p)) (pairLaw E) :=
    hp.integrable_comp_of_integrable hi
  have hi2 : Integrable (fun p : E × E => A p.1) (pairLaw E) :=
    hq.integrable_comp_of_integrable hi
  refine (norm_integral_le_of_norm_le ((hi1.fun_add hi2).div_const 2)
    (.of_forall fun p => ?_)).trans_eq ?_
  · rw [flux, norm_mul, wave_norm, mul_one, Complex.norm_real, overlap]
    refine (norm_inner_le_norm _ _).trans ?_
    unfold A
    nlinarith only [sq_nonneg (‖G (pos t p)‖ - ‖G p.1‖)]
  have he : (∫ p, A (pos t p) ∂pairLaw E) = ∫ x, A x ∂stdGaussian E := by
    rw [← integral_map hp.measurable.aemeasurable
        (by rw [hp.map_eq]; exact hi.aestronglyMeasurable), hp.map_eq]
  rw [integral_div, integral_add hi1 hi2, he, integral_fun_fst A, probReal_univ, one_smul,
    add_self_div_two]

private theorem Energy.mixed_norm_le (h : Energy F G) (u : ℝ) :
    ‖mixed F u‖ ≤ |u| * ∫ x, ‖G x‖ ^ 2 ∂stdGaussian E := by
  let B := ∫ x, ‖G x‖ ^ 2 ∂stdGaussian E
  rw [h.covariance, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hb : (∫ t in (0:ℝ)..Real.pi/2, Real.sin t * B) = B := by
    rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_zero, Real.cos_pi_div_two]
    ring
  refine le_trans ?_ hb.le
  apply intervalIntegral.norm_integral_le_of_norm_le (by positivity)
    (.of_forall fun t ht => ?_) ((Real.continuous_sin.mul continuous_const).intervalIntegrable _ _)
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans (by linarith [Real.pi_pos]))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin]
  exact mul_le_mul_of_nonneg_left (h.flux_norm_le t u) hsin

/-- Sharp Gaussian Poincaré inequality for a centered differentiable energy.
The derivative at frequency zero extracts its second moment.
Paper: Proposition A.1. -/
theorem Energy.poincare (h : Energy F G)
    (hi : Integrable (fun x => F x ^ 2) (stdGaussian E)) :
    (∫ x, F x ^ 2 ∂stdGaussian E) ≤ ∫ x, ‖G x‖ ^ 2 ∂stdGaussian E := by
  have he : ‖deriv (mixed F) 0‖ ≤ ∫ x, ‖G x‖ ^ 2 ∂stdGaussian E := by
    apply norm_deriv_le_of_lip' (integral_nonneg fun _ => sq_nonneg _)
    refine .of_forall fun t => ?_
    have h0 : mixed F 0 = 0 := by simp [mixed, wave, integral_complex_ofReal, h.mean]
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, mul_comm]
    exact h.mixed_norm_le _
  rw [(mixed_deriv h hi).deriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at he
  exact he

end GaussianPath

namespace SectionCone

open TighterWindow Level.Free
open private energy_memLp from Ellipsoid.CLT.gaussian_section

variable {d : ℕ} (K M : SectionCone (MatE d))

/-! ## The Poincaré inequality for two projection energies -/

-- The factor 4(d+1) puts the mean-square gradient below the bound in
-- GaussianPath.Energy, including in dimension zero.
private def centerGap (g : MatE d) :=
  ((K.energy g - M.energy g) - (K.dimension - M.dimension)) / (4 * (d + 1 : ℝ))

private def gradGap (g : MatE d) :=
  (2 * ((d:ℝ) + 1))⁻¹ • (K.proj g - M.proj g)

private lemma proj_diff_bound (g : MatE d) : ‖K.proj g - M.proj g‖ ≤ 2 * ‖g‖ :=
  (norm_sub_le _ _).trans ((add_le_add (K.proj_norm_le g) (M.proj_norm_le g)).trans_eq
    (two_mul _).symm)

theorem proj_diff_integrable :
    Integrable (fun g => ‖K.proj g - M.proj g‖^2) (stdGaussian (MatE d)) := by
  refine (integrable_norm_sq_matE.const_mul (2 ^ 2 : ℝ)).mono_nonneg
    ((K.continuous_proj.sub M.continuous_proj).norm.pow 2).aestronglyMeasurable
    (.of_forall fun g => sq_nonneg _) (.of_forall fun g => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (K.proj_diff_bound M g) _

private lemma gradGap_sq (g : MatE d) :
    ‖K.gradGap M g‖^2 = ‖K.proj g - M.proj g‖^2 / (2 * ((d:ℝ) + 1))^2 := by
  rw [gradGap, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), inv_pow,
    div_eq_mul_inv, mul_comm]

private lemma centerGap_energy : GaussianPath.Energy (K.centerGap M) (K.gradGap M) := by
  have hD : 1 ≤ (d:ℝ)+1 := by simp
  have hg := (K.proj_diff_integrable M).div_const ((2 * ((d:ℝ) + 1))^2)
  refine ⟨((K.continuous_energy.sub M.continuous_energy).sub continuous_const).div_const _,
    (K.continuous_proj.sub M.continuous_proj).const_smul (2 * ((d:ℝ) + 1))⁻¹, ?_, ?_,
    (((base_int K).sub' (base_int M)).sub' (integrable_const _)).div_const _, ?_, ?_, ?_⟩
  · intro γ w s h
    have hk := (K.energy_hasFDeriv _).comp_hasDerivAt s h
    have hm := (M.energy_hasFDeriv _).comp_hasDerivAt s h
    rw [gradGap, real_inner_smul_left, inner_sub_left]
    convert ((hk.sub hm).sub_const (K.dimension - M.dimension)).div_const (4 * ((d:ℝ)+1)) using 1
    · rfl
    change _ = (2 * ⟪K.proj (γ s), w⟫ - 2 * ⟪M.proj (γ s), w⟫) / (4 * ((d:ℝ)+1))
    field_simp
    ring
  · refine ⟨2 + |K.dimension - M.dimension|, by positivity, fun g => ?_, fun g => ?_⟩
    · rw [gradGap, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by linarith))).trans ((K.proj_diff_bound M g).trans ?_)
      exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) (by linarith) (norm_nonneg _)
        (by positivity)
    · rw [centerGap, abs_div, abs_of_pos (by positivity : 0 < 4 * ((d:ℝ) + 1))]
      refine (div_le_self (abs_nonneg _) (by linarith)).trans ((abs_sub _ _).trans ?_)
      rw [add_mul]
      refine add_le_add ((abs_sub _ _).trans ?_) (le_mul_of_one_le_right (abs_nonneg _)
        (one_le_pow₀ (by simp)))
      rw [abs_of_nonneg (K.energy_nonneg _), abs_of_nonneg (M.energy_nonneg _)]
      nlinarith only [K.energy_le g, M.energy_le g, norm_nonneg g]
  · unfold centerGap
    rw [integral_div, integral_sub ((base_int K).sub' (base_int M)) (integrable_const _),
      integral_sub (base_int K) (base_int M), integral_const, probReal_univ, one_smul,
      dimension, dimension, sub_self, zero_div]
  · simp_rw [gradGap_sq]
    exact hg
  · simp_rw [gradGap_sq]
    rw [integral_div]
    have hb : (∫ g, ‖K.proj g - M.proj g‖^2 ∂stdGaussian (MatE d)) ≤
        2^2 * (d:ℝ)^2 := by
      have hu := integral_mono (K.proj_diff_integrable M)
        (integrable_norm_sq_matE.const_mul (2^2:ℝ)) fun g => by
          dsimp only
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (K.proj_diff_bound M g) _
      rwa [integral_const_mul, integral_norm_sq_matE] at hu
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (d:ℝ)]

/-- The gradient of the difference of energies is twice the projection gap.
The normalization in `centerGap` cancels from the Poincaré inequality. -/
theorem energy_diff_variance_le :
    Var[fun g => K.energy g - M.energy g; stdGaussian (MatE d)] ≤
      4 * ∫ g, ‖K.proj g - M.proj g‖^2 ∂stdGaussian (MatE d) := by
  have hi : Integrable (fun g => K.centerGap M g ^ 2) (stdGaussian (MatE d)) := by
    simp_rw [centerGap, div_pow]
    exact (((energy_memLp K).sub (energy_memLp M)).sub
      (memLp_const (K.dimension - M.dimension))).integrable_sq.div_const _
  have h := (K.centerGap_energy M).poincare hi
  simp_rw [centerGap, div_pow, gradGap_sq, integral_div] at h
  rw [variance_eq_integral (X := fun g => K.energy g - M.energy g)
    (K.continuous_energy.sub M.continuous_energy).measurable.aemeasurable,
    integral_sub (base_int K) (base_int M)]
  unfold dimension at h
  field_simp at h
  linarith only [h]

/-- For nested sections, the variance of the energy gap costs at most
four times their dimension gap.
Paper: Companion Proposition 8.3. -/
theorem nested_variance (h : M.carrier ⊆ K.carrier) :
    Var[fun g => K.energy g - M.energy g; stdGaussian (MatE d)] ≤
      4 * (K.dimension - M.dimension) := by
  refine (K.energy_diff_variance_le M).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hu := integral_mono (K.proj_diff_integrable M) ((base_int K).sub' (base_int M))
    (projection_gap (K := K) (C := M) (fun _ hx => h hx))
  rw [integral_sub (base_int K) (base_int M)] at hu
  exact hu

/-- The diagonal estimate follows by comparison with the zero cone.
Paper: Corollary A.2. -/
theorem energy_variance_le : Var[K.energy; stdGaussian (MatE d)] ≤ 4 * K.dimension := by
  let Z : SectionCone (MatE d) :=
    ⟨{0}, rfl, isClosed_singleton, convex_singleton _, by rintro _ rfl t _; exact smul_zero t⟩
  have hp (g : MatE d) : Z.proj g = 0 := Z.proj_mem g
  have he (g : MatE d) : Z.energy g = 0 := by rw [Z.energy_eq, hp, norm_zero]; norm_num
  have hz : Z.dimension = 0 := by simp [dimension, he]
  have hu := K.nested_variance Z (by rintro _ rfl; exact K.zero_mem)
  simpa only [he, hz, sub_zero] using hu

theorem probe_variance_le :
    PilotWidth.probeVariance K ≤ 4 * K.dimension / (d:ℝ)^2 := by
  have hu := K.energy_variance_le
  rw [variance_eq_integral K.continuous_energy.measurable.aemeasurable] at hu
  exact div_le_div_of_nonneg_right hu (sq_nonneg _)

/-- A subquadratic loss in dimension has subquadratic energy variance.
Paper: Companion Proposition 8.3. -/
theorem nested_variance_limit (K M : ∀ d, SectionCone (MatE d))
    (h : ∀ d, (M d).carrier ⊆ (K d).carrier)
    (hs : Tendsto (fun d => ((K d).dimension - (M d).dimension) / (d:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun d => Var[fun g => (K d).energy g - (M d).energy g;
      stdGaussian (MatE d)] / (d:ℝ)^2) atTop (𝓝 0) := by
  have ht := hs.const_mul 4
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => div_nonneg (variance_nonneg _ _) (sq_nonneg _)) (fun d => ?_) ht
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((K d).nested_variance (M d) (h d)) (sq_nonneg _)

end SectionCone

end EllipsoidFitting.CriticalCLT
