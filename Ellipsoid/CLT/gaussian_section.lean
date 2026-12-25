import Ellipsoid.CLT.section_characteristic

/-! # An exact Gaussian cut

The Laplace transform of the projection energy gives the loss of statistical
dimension and the change in total variance for a Gaussian hyperplane section.
The same calculation applies to any finite-dimensional real Hilbert space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.SectionCone
open GaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (K : SectionCone E)

/-- The polar atom must be removed before multiplying by the Gaussian factor.
Paper: Section 4.1 (conic Crofton formula). -/
theorem gaussian_cut_laplace {t : ℝ} (ht : 0 ≤ t) :
    (∫ a, (K.cut a).laplace t ∂stdGaussian E) - K.zeroMass =
      √(1 + 2*t) * (K.laplace t - K.zeroMass) := by
  have hs : 1 ≤ √(1 + 2*t) := one_le_sqrt.mpr (by linarith)
  have hp : 0 < √(1 + 2*t) := zero_lt_one.trans_le hs
  have h := K.laplace_step (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hs)
  dsimp only at h
  rw [inv_inv, sq_sqrt (by positivity), show (1 + 2*t - 1)/2 = t by ring] at h
  rw [h, zeroMass]
  field_simp
  ring

/-! ## The first two derivatives -/

section Moments

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}

/-- Bounding an energy by a Gaussian squared norm gives exponential moments near zero. -/
private lemma exponential_moment (hm : Measurable X) (hn : ∀ x, 0 ≤ X x)
    {R : Ω → ℝ} (hr : ∀ x, X x ≤ R x) {c : ℝ} (hc : 0 < c)
    (hi : Integrable (fun x => exp (c * R x)) μ) :
    0 ∈ interior (integrableExpSet X μ) := by
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (gt_mem_nhds hc) ?_)
  intro t ht
  refine hi.mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (le_of_lt ht) (hn x)).trans
    (mul_le_mul_of_nonneg_left (hr x) hc.le)

/-- Only negative arguments are needed to identify both derivatives at zero. -/
private lemma eq_of_left {f g : ℝ → ℝ} {x a b : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (he : f =ᶠ[𝓝[≤] x] g) : a = b := by
  rw [← hf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x),
    ← hg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)]
  exact he.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl)

private lemma sqrt_deriv {t : ℝ} (ht : t ≤ 0) :
    HasDerivAt (fun s : ℝ => √(1 - 2*s)) (-(√(1 - 2*t))⁻¹) t := by
  have hp : 0 < 1 - 2*t := by linarith
  refine (((hasDerivAt_id' t).const_mul 2).const_sub 1).sqrt hp.ne' |>.congr_deriv ?_
  field_simp

private lemma moments_of_step [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : ℝ}
    (hx : 0 ∈ interior (integrableExpSet X μ)) (hy : 0 ∈ interior (integrableExpSet Y ν))
    (h : ∀ t : ℝ, t ≤ 0 → mgf Y ν t = √(1 - 2*t) * (mgf X μ t - p) + p) :
    (∫ y, Y y ∂ν) = (∫ x, X x ∂μ) - 1 + p ∧
    (∫ y, Y y ^ 2 ∂ν) = (∫ x, X x ^ 2 ∂μ) - 2 * (∫ x, X x ∂μ) - (1 - p) := by
  have h₁ (t : ℝ) (ht : t ≤ 0) (hx' : t ∈ interior (integrableExpSet X μ))
      (hy' : t ∈ interior (integrableExpSet Y ν)) :
      deriv (mgf Y ν) t =
        -(√(1 - 2*t))⁻¹ * (mgf X μ t - p) + √(1 - 2*t) * deriv (mgf X μ) t := by
    refine eq_of_left (differentiableAt_mgf hy').hasDerivAt
      (((sqrt_deriv ht).mul ((differentiableAt_mgf hx').hasDerivAt.sub_const p)).add_const p) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using h s (le_trans hs ht)
  constructor
  · have e := h₁ 0 le_rfl hx hy
    simp [deriv_mgf_zero hx, deriv_mgf_zero hy] at e
    linarith
  have hxx := hasDerivAt_iteratedDeriv_mgf hx 1
  have hyy := hasDerivAt_iteratedDeriv_mgf hy 1
  simp only [iteratedDeriv_one, zero_mul, exp_zero, mul_one] at hxx hyy
  have hs := sqrt_deriv (le_refl (0 : ℝ))
  have hd := (differentiableAt_mgf hx).hasDerivAt
  have h₂ := ((hs.inv (by simp)).neg.mul (hd.sub_const p)).add (hs.mul hxx)
  have he := eq_of_left hyy h₂ (by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx),
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hy)] with t ht htx hty
    exact h₁ t ht htx hty)
  simp [deriv_mgf_zero hx] at he
  linarith

end Moments

/-! ## Mean and total variance after a cut -/

section Cut

open private cut_laplace from Ellipsoid.CLT.section_characteristic

private lemma energy_mgf_domain :
    0 ∈ interior (integrableExpSet K.energy (stdGaussian E)) := by
  obtain ⟨c, hc, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  exact exponential_moment K.continuous_energy.measurable K.energy_nonneg K.energy_le hc hi

private lemma cut_mgf_domain :
    0 ∈ interior (integrableExpSet K.cutEnergy (pairLaw E)) := by
  obtain ⟨c, hc, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  exact exponential_moment K.measurable_cutEnergy K.cutEnergy_nonneg
    (R := fun z : E × E => ‖z.2‖^2) (fun z => (K.cut z.1).energy_le z.2) hc
    (hi.comp_snd (stdGaussian E))

private lemma energy_memLp : MemLp K.energy 2 (stdGaussian E) := by
  simpa using memLp_of_mem_interior_integrableExpSet K.energy_mgf_domain 2

private lemma cut_memLp : MemLp K.cutEnergy 2 (pairLaw E) := by
  simpa using memLp_of_mem_interior_integrableExpSet K.cut_mgf_domain 2

private lemma gaussian_cut_moments :
    (∫ z, K.cutEnergy z ∂pairLaw E) = (∫ g, K.energy g ∂stdGaussian E) - 1 + K.zeroMass ∧
    (∫ z, K.cutEnergy z ^ 2 ∂pairLaw E) =
      (∫ g, K.energy g ^ 2 ∂stdGaussian E) - 2 * (∫ g, K.energy g ∂stdGaussian E) -
        (1 - K.zeroMass) := by
  refine moments_of_step K.energy_mgf_domain K.cut_mgf_domain ?_
  intro t ht
  obtain ht | rfl := ht.lt_or_eq
  · have h := K.gaussian_cut_laplace (neg_nonneg.mpr ht.le)
    rw [mul_neg, ← sub_eq_add_neg] at h
    rw [cut_laplace K t ht, ← sub_eq_iff_eq_add]
    simpa only [mgf, laplace, neg_neg] using h
  simp

/-- The expected loss of statistical dimension is one minus the polar solid angle.
Paper: Section 4.1 (conic Crofton formula). -/
theorem gaussian_cut_mean :
    (∫ a, ∫ g, (K.cut a).energy g ∂stdGaussian E ∂stdGaussian E) =
      (∫ g, K.energy g ∂stdGaussian E) - 1 + K.zeroMass := by
  have h := K.gaussian_cut_moments.1
  rw [integral_prod _ (K.cut_memLp.integrable (by norm_num))] at h
  exact h

/-- The second moment of the projection energy after a Gaussian cut.
Paper: Section 4.1 (conic Crofton formula). -/
theorem gaussian_cut_second :
    (∫ a, ∫ g, (K.cut a).energy g ^ 2 ∂stdGaussian E ∂stdGaussian E) =
      (∫ g, K.energy g ^ 2 ∂stdGaussian E) - 2 * (∫ g, K.energy g ∂stdGaussian E) -
        (1 - K.zeroMass) := by
  have h := K.gaussian_cut_moments.2
  rw [integral_prod _ K.cut_memLp.integrable_sq] at h
  exact h

private lemma mean_cut_memLp :
    MemLp (fun a => ∫ g, (K.cut a).energy g ∂stdGaussian E) 2 (stdGaussian E) := by
  have hi := (K.cut_memLp.integrable (by norm_num)).integral_prod_left
  refine MemLp.of_bound hi.aestronglyMeasurable (∫ g : E, ‖g‖^2 ∂stdGaussian E)
    (.of_forall fun a => ?_)
  rw [norm_of_nonneg (integral_nonneg (K.cut a).energy_nonneg)]
  exact integral_mono ((K.cut a).energy_memLp.integrable (by norm_num))
    IsGaussian.memLp_two_id.norm.integrable_sq (K.cut a).energy_le

/-- The total variance after a Gaussian cut separates into fluctuations of the probe
at fixed cut and fluctuations of the statistical dimension over cuts.
Paper: Section 4.1 (conic Crofton formula). -/
theorem gaussian_cut_variance :
    (∫ a, variance (K.cut a).energy (stdGaussian E) ∂stdGaussian E) +
      variance (fun a => ∫ g, (K.cut a).energy g ∂stdGaussian E) (stdGaussian E) =
      variance K.energy (stdGaussian E) - 2 * (∫ g, K.energy g ∂stdGaussian E) * K.zeroMass -
        (1 - K.zeroMass) * (2 - K.zeroMass) := by
  simp_rw [fun a => variance_eq_sub (K.cut a).energy_memLp, Pi.pow_apply]
  have hi : Integrable (fun a => ∫ g, (K.cut a).energy g ^ 2 ∂stdGaussian E) (stdGaussian E) :=
    K.cut_memLp.integrable_sq.integral_prod_left
  rw [integral_sub hi K.mean_cut_memLp.integrable_sq,
    variance_eq_sub K.mean_cut_memLp, variance_eq_sub K.energy_memLp]
  simp only [Pi.pow_apply, K.gaussian_cut_second, K.gaussian_cut_mean]
  ring

end Cut

end EllipsoidFitting.CriticalCLT.SectionCone
