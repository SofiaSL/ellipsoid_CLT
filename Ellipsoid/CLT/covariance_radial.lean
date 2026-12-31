import Ellipsoid.CLT.covariance_cut
import Ellipsoid.CLT.row_radial_moment

/-! # Radial regression for two Gaussian probes

An orthogonal reflection interchanges the probes while fixing the fresh
row. The conditional expectation of the centered squared symmetric radius picks up
the square of the correlation. A rotation of two independent probes then
evaluates the resulting radial moment by differentiating the cone energy.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open PilotWidth.Radial (sym noise)
open private first_preserving from Ellipsoid.CLT.covariance_cut

variable {d : ℕ} {c : ℝ}

/-! ## Exchangeability of the two probes -/

section Exchange

private def reflect (c : ℝ) (z : Probe d) : Probe d :=
  (mix c z, Real.sqrt (1-c^2) • z.1 + (-c) • z.2)

private lemma coeff_sq (hc : c ∈ Icc (0:ℝ) 1) :
    Real.sqrt (1-c^2) ^ 2 = 1-c^2 :=
  Real.sq_sqrt (by nlinarith [hc.1, hc.2])

private lemma reflect_involutive (hc : c ∈ Icc (0:ℝ) 1) :
    Function.Involutive (reflect (d := d) c) := by
  intro z
  have he : c^2 + Real.sqrt (1-c^2)^2 = 1 := by rw [coeff_sq hc]; ring
  ext1 <;> simp only [reflect, mix, smul_add, smul_smul]
  · linear_combination (norm := module) he • z.1
  · linear_combination (norm := module) he • z.2

private lemma reflect_preserving (hc : c ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (reflect c) (probes d) (probes d) := by
  have he : Real.sqrt (1-c^2)^2 + (-c)^2 = 1 := by rw [coeff_sq hc]; ring
  have hp := Measure.measurePreserving_swap.comp
    (GaussianPath.rotate_preserving (E := MatE d) _ _ he)
  simpa only [neg_neg, Function.comp_def, Prod.swap] using! hp

private def reflectEquiv (hc : c ∈ Icc (0:ℝ) 1) : Probe d ≃ᵐ Probe d where
  toFun := reflect c
  invFun := reflect c
  left_inv := reflect_involutive hc
  right_inv := reflect_involutive hc
  measurable_toFun := (reflect_preserving hc).measurable
  measurable_invFun := (reflect_preserving hc).measurable

/-- Exchange the two correlated probes, including at correlation one. -/
lemma integral_swap_mix (hc : c ∈ Icc (0:ℝ) 1) (F : MatE d → MatE d → ℝ) :
    (∫ z, F z.1 (mix c z) ∂probes d) = ∫ z, F (mix c z) z.1 ∂probes d := by
  have hp : MeasurePreserving (reflectEquiv hc) (probes d) (probes d) := reflect_preserving hc
  refine (hp.integral_comp' (fun z => F z.1 (mix c z))).symm.trans ?_
  exact integral_congr_ae (.of_forall fun z => congrArg (F (mix c z))
    (congrArg Prod.fst (reflect_involutive hc z)))

lemma integral_swap_joint (hc : c ∈ Icc (0:ℝ) 1) (F : (Fin d → ℝ) → MatE d → MatE d → ℝ) :
    (∫ p, F p.1 p.2.1 (mix c p.2) ∂jointLaw d) =
      ∫ p, F p.1 (mix c p.2) p.2.1 ∂jointLaw d := by
  let e := (MeasurableEquiv.refl (Fin d → ℝ)).prodCongr (reflectEquiv (d := d) hc)
  have hp : MeasurePreserving e (jointLaw d) (jointLaw d) :=
    (MeasurePreserving.id (standardPointLaw d)).prod (reflect_preserving hc)
  refine (hp.integral_comp' (fun p => F p.1 p.2.1 (mix c p.2))).symm.trans ?_
  exact integral_congr_ae (.of_forall fun p => congrArg (F p.1 (mix c p.2))
    (congrArg Prod.fst (reflect_involutive hc p.2)))

theorem overlap_comm (hc : c ∈ Icc (0:ℝ) 1) (K M : SectionCone (MatE d)) :
    overlap c K M = overlap c M K := by
  rw [overlap, overlap, mul_comm K.dimension,
    integral_swap_mix hc (fun x y => ⟪K.proj x, M.proj y⟫)]
  simp_rw [real_inner_comm (K.proj _) (M.proj _)]

/-- Swapping the probes lets the same estimate handle both mixed terms.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem mixedRight_eq_mixedLeft (hc : c ∈ Icc (0:ℝ) 1) (b : ℝ)
    (K M : SectionCone (MatE d)) :
    mixedRight c b K M = mixedLeft c b M K := by
  rw [mixedRight_eq hc, mixedLeft_eq hc]
  exact integral_swap_joint hc (fun g x y =>
    (M.energy y - (M.cut (Level.rowVector b g)).energy y) * (K.energy x - K.dimension))

end Exchange

/-! ## Radial homogeneity of projection energy -/

lemma noise_lp (hd : 0 < d) : MemLp noise 2 (stdGaussian (MatE d)) :=
  (memLp_two_iff_integrable_sq (by unfold noise; fun_prop)).mpr
    (PilotWidth.Radial.noise_sq hd).1

private lemma sym_sq (x : MatE d) : ⟪sym d x, x⟫ = ‖sym d x‖^2 :=
  (PilotWidth.Radial.sym_norm x).trans (norm_sq_ofMat _).symm

private lemma sym_le (x : MatE d) : ‖sym d x‖ ≤ ‖x‖ := by
  have hh := real_inner_le_norm (sym d x) x
  rw [sym_sq] at hh
  nlinarith [sq_nonneg (‖sym d x‖-‖x‖), norm_nonneg x]

private lemma sym_sq_int :
    Integrable (fun x => ‖sym d x‖^2) (stdGaussian (MatE d)) :=
  integrable_norm_sq_matE.mono_nonneg (by fun_prop) (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (sym_le x) _)

private lemma sym_sq_mean (hd : 0 < d) :
    (∫ x, ‖sym d x‖^2 ∂stdGaussian (MatE d)) = PilotWidth.Radial.center d := by
  simpa only [Offset.quadMean, sym_sq] using PilotWidth.Radial.sym_mean hd

private lemma noise_mean (hd : 0 < d) :
    (∫ x, noise x ∂stdGaussian (MatE d)) = 0 := by
  simp only [noise, sym_sq]
  rw [integral_sub sym_sq_int (integrable_const _), sym_sq_mean hd, integral_const,
    probReal_univ, one_smul, sub_self]

section Radial

open GaussianPath (spin pos vel spin_zero pairLaw radius_bounds radius_pow)
variable (M : SectionCone (MatE d))

private def radialKernel (z : Probe d) := ⟪sym d z.1, z.2⟫ * M.energy z.1

private def radialDerivative (z : Probe d) :=
  (‖sym d z.2‖^2 - ‖sym d z.1‖^2) * M.energy z.1 + 2 * (⟪sym d z.1, z.2⟫ * ⟪M.proj z.1, z.2⟫)

private lemma radial_deriv (z : Probe d) (t : ℝ) :
    HasDerivAt (fun s => radialKernel M (spin s z)) (radialDerivative M (spin t z)) t := by
  have ht := GaussianPath.pos_deriv t z
  have hu := HasDerivAt.inner ℝ (Offset.clm_path (sym d) ht) (GaussianPath.vel_deriv t z)
  have hq : HasDerivAt (fun s => M.energy (pos s z)) (2 * ⟪M.proj (pos t z), vel t z⟫) t :=
    (M.energy_hasFDeriv _).comp_hasDerivAt t ht
  convert hu.mul hq using 1
  · rfl
  dsimp only [radialDerivative, spin]
  rw [inner_neg_right, sym_sq, sym_sq]
  ring

private lemma radial_bounds (z : Probe d) (t : ℝ) :
    ‖radialKernel M (spin t z)‖ ≤ GaussianPath.radius z ^ 4 ∧
    ‖radialDerivative M (spin t z)‖ ≤ 4 * GaussianPath.radius z ^ 4 := by
  let R := GaussianPath.radius z
  obtain ⟨ha, hb⟩ := radius_bounds t z
  have hx : ‖pos t z‖ ≤ R := by unfold R; linarith
  have hy : ‖vel t z‖ ≤ R := by unfold R; linarith
  have hn : 0 ≤ R := (norm_nonneg _).trans hx
  have hi (u : MatE d) (hu : ‖u‖ ≤ R) : ‖⟪u,vel t z⟫‖ ≤ R^2 :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul hu hy (norm_nonneg _) hn).trans_eq (sq R).symm)
  have hl := hi _ ((sym_le _).trans hx)
  have hr := hi _ ((M.proj_norm_le _).trans hx)
  have hq : ‖M.energy (pos t z)‖ ≤ R^2 := by
    rw [Real.norm_of_nonneg (M.energy_nonneg _)]
    exact (M.energy_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
  have hs : ‖‖sym d (vel t z)‖^2 - ‖sym d (pos t z)‖^2‖ ≤ R^2 + R^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((sym_le _).trans hy) _)
      (pow_le_pow_left₀ (norm_nonneg _) ((sym_le _).trans hx) _)
  simp only [radialKernel, radialDerivative, spin]
  constructor
  · rw [norm_mul]
    exact (mul_le_mul hl hq (norm_nonneg _) (sq_nonneg _)).trans_eq (by unfold R; ring)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (add_le_add (mul_le_mul hs hq (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul hl hr (norm_nonneg _) (sq_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  unfold R
  ring

private lemma radial_deriv_integral :
    Integrable (radialDerivative M) (probes d) ∧
    (∫ z, radialDerivative M z ∂probes d) = 0 := by
  have hq := M.continuous_energy
  have hp := M.continuous_proj
  have hd : Integrable (radialDerivative M) (probes d) := by
    refine ((radius_pow 4).const_mul (4:ℝ)).mono' (by unfold radialDerivative; fun_prop)
      (.of_forall fun z => ?_)
    simpa only [spin_zero] using (radial_bounds M z 0).2
  refine ⟨hd, ?_⟩
  have hi : Integrable (fun z => radialKernel M (spin 0 z)) (probes d) :=
    (radius_pow 4).mono' (by unfold radialKernel spin pos vel; fun_prop)
      (.of_forall fun z => (radial_bounds M z 0).1)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => radialKernel M (spin t z))
    (F' := fun t z => radialDerivative M (spin t z))
    (x₀ := 0) (μ := probes d) (s := Set.univ) univ_mem
    (.of_forall fun _ => by unfold radialKernel spin pos vel; fun_prop) hi
    (by unfold radialDerivative spin pos vel; fun_prop)
    (.of_forall fun z t _ => (radial_bounds M z t).2)
    ((radius_pow 4).const_mul (4:ℝ))
    (.of_forall fun z t _ => radial_deriv M z t)
  have h := he.2
  simp only [spin_zero, probes, GaussianPath.integral_spin (radialKernel M)
    (by unfold radialKernel; fun_prop)] at h
  exact h.unique (hasDerivAt_const _ _)

private lemma radial_fiber (hd : 0 < d) (hM : ∀ X ∈ M, (toMat X).IsHermitian) (x : MatE d) :
    (∫ y, radialDerivative M (x,y) ∂stdGaussian (MatE d)) =
      2 * M.energy x - noise x * M.energy x := by
  have hi := IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))
  have hj : Integrable (fun y => ⟪sym d x,y⟫ * ⟪M.proj x,y⟫) (stdGaussian (MatE d)) :=
    (hi.const_inner (𝕜 := ℝ) (sym d x)).integrable_mul (hi.const_inner (M.proj x))
  simp only [radialDerivative]
  rw [integral_add ((sym_sq_int.sub' (integrable_const _)).mul_const _)
      (hj.const_mul 2), integral_const_mul, GaussianPath.std_inner,
    PilotWidth.Radial.sym_pair x _ (hM _ (M.proj_mem x)).isSymm, M.inner_proj,
    ← M.energy_eq, integral_mul_const, integral_sub sym_sq_int (integrable_const _),
    sym_sq_mean hd, integral_const, probReal_univ, one_smul, noise, sym_sq]
  ring

/-- Integration by parts in the symmetric radial direction. Only symmetric
coordinates contribute when the cone consists of symmetric matrices.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem radial_energy (hd : 0 < d) (hM : ∀ X ∈ M, (toMat X).IsHermitian) :
    (∫ x, noise x * M.energy x ∂stdGaussian (MatE d)) = 2 * M.dimension := by
  obtain ⟨hi, he⟩ := radial_deriv_integral M
  rw [integral_prod _ hi] at he
  simp_rw [radial_fiber M hd hM] at he
  have hq := energy_lp M
  have hj : Integrable (fun x => noise x * M.energy x) (stdGaussian (MatE d)) :=
    (noise_lp hd).integrable_mul hq
  rw [integral_sub ((hq.integrable one_le_two).const_mul 2) hj, integral_const_mul,
    sub_eq_zero] at he
  exact he.symm

end Radial

/-! ## Conditioning the squared symmetric radius -/

lemma mix_radius_mean (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1) (x : MatE d) :
    (∫ y, noise (mix c (x,y)) ∂stdGaussian (MatE d)) = c^2 * noise x := by
  have hi : Integrable (fun y : MatE d => y) (stdGaussian (MatE d)) :=
    IsGaussian.integrable_id
  have hj : Integrable (fun y => sym d y) (stdGaussian (MatE d)) :=
    (sym d).integrable_comp hi
  have hx := (((hj.const_inner (𝕜 := ℝ) (sym d x)).const_mul c).const_mul
    (Real.sqrt (1-c^2))).const_mul 2
  have hy := sym_sq_int (d := d) |>.const_mul (1-c^2)
  have ha := (integrable_const (c^2 * ‖sym d x‖^2)).fun_add hx
  simp only [noise, sym_sq]
  simp only [mix, map_add, map_smul, norm_add_sq_real, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, coeff_sq hc, real_inner_smul_left, real_inner_smul_right]
  rw [integral_sub (ha.fun_add hy) (integrable_const _), integral_add ha hy,
    integral_add (integrable_const _) hx]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, sym_sq_mean hd,
    integral_inner hj, (sym d).integral_comp_comm hi, integral_id_stdGaussian, map_zero,
    inner_zero_right]
  ring

/-- Regression of the centered symmetric squared norm against any
square-integrable function of the correlated probe. -/
theorem radial_regression_of_memLp (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1) {F : MatE d → ℝ}
    (hf : MemLp F 2 (stdGaussian (MatE d))) :
    (∫ z, noise z.1 * F (mix c z) ∂probes d) =
      c^2 * ∫ x, noise x * F x ∂stdGaussian (MatE d) := by
  have hp := mix_preserving (d := d) hc
  have hq : MemLp (fun z => noise (mix c z)) 2 (probes d) :=
    (noise_lp hd).comp_measurePreserving hp
  have hi : Integrable (fun z => noise (mix c z) * F z.1) (probes d) :=
    hq.integrable_mul (hf.comp_measurePreserving first_preserving)
  rw [integral_swap_mix hc (fun x y => noise x * F y), integral_prod _ hi]
  simp only [integral_mul_const, mix_radius_mean hd hc, mul_assoc, integral_const_mul]

/-- The radial term of the translated ray paired with the old energy.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem radial_regression (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1) (M : SectionCone (MatE d))
    (hM : ∀ X ∈ M, (toMat X).IsHermitian) :
    (∫ z, noise z.1 * M.energy (mix c z) ∂probes d) =
      2 * c^2 * M.dimension := by
  rw [radial_regression_of_memLp hd hc (energy_lp M), radial_energy M hd hM]
  ring

/-- Centering the old energy leaves the radial contribution unchanged.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem radial_regression_centered (hd : 0 < d) (hc : c ∈ Icc (0:ℝ) 1)
    (M : SectionCone (MatE d)) (hM : ∀ X ∈ M, (toMat X).IsHermitian) :
    (∫ z, noise z.1 * (M.energy (mix c z) - M.dimension) ∂probes d) =
      2 * c^2 * M.dimension := by
  have hf : MemLp (fun x => M.energy x - M.dimension) 2 (stdGaussian (MatE d)) :=
    (energy_lp M).sub (memLp_const M.dimension)
  have hi : Integrable (fun x => noise x * M.energy x) (stdGaussian (MatE d)) :=
    (noise_lp hd).integrable_mul (energy_lp M)
  rw [radial_regression_of_memLp hd hc hf]
  simp_rw [mul_sub]
  rw [integral_sub hi ((PilotWidth.Radial.noise_integrable hd).mul_const _),
    radial_energy M hd hM, integral_mul_const, noise_mean hd]
  ring

end EllipsoidFitting.CriticalCLT.CovarianceCut
