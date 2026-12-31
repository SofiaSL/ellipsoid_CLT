import Ellipsoid.CLT.level_scalar
import Ellipsoid.CLT.gaussian_path

/-! # Covariance transfer under a common cut

Averaging the conditional covariance of the new energies and restoring the
covariance of the two dimension losses gives the unconditional covariance
of the new energies. Subtraction of the old covariance then leaves three
terms. This identity works for any joint law of the probes independent of
the fresh row. We specialize it to correlated Gaussian probes and arbitrary
rank-one levels.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

/-! ## Conditional covariance under fresh sampling -/

section Product

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F G : A × B → ℝ}

def average (ν : Measure B) (F : A × B → ℝ) (a : A) := ∫ b, F (a,b) ∂ν

private lemma fiber_lp (hf : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ a ∂μ, MemLp (fun b => F (a,b)) 2 ν := by
  filter_upwards [(hf.integrable one_le_two).prod_right_ae, hf.integrable_sq.prod_right_ae]
    with a ha ha'
  exact (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha'

lemma average_lp (hf : MemLp F 2 (μ.prod ν)) : MemLp (average ν F) 2 μ := by
  have h : Integrable (average ν F) μ := (hf.integrable one_le_two).integral_prod_left
  refine (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    (hf.integrable_sq.integral_prod_left.mono_nonneg (h.aestronglyMeasurable.pow 2)
      (.of_forall fun _ => sq_nonneg _) ?_)
  filter_upwards [fiber_lp hf] with a ha
  exact sub_nonneg.mp ((variance_eq_sub ha) ▸ variance_nonneg (fun b => F (a,b)) ν)

lemma fiber_covariance (hf : MemLp F 2 (μ.prod ν)) (hg : MemLp G 2 (μ.prod ν)) :
    Integrable (fun a => covariance (fun b => F (a,b)) (fun b => G (a,b)) ν) μ := by
  refine ((hf.integrable_mul hg).integral_prod_left.sub
    ((average_lp hf).integrable_mul (average_lp hg))).congr ?_
  filter_upwards [fiber_lp hf, fiber_lp hg] with a ha hb
  exact (covariance_eq_sub ha hb).symm

/-- Law of total covariance on a product space with the first coordinate
observed and the second integrated out.
Paper: Companion Proposition 8.3. -/
theorem total_covariance (hf : MemLp F 2 (μ.prod ν)) (hg : MemLp G 2 (μ.prod ν)) :
    (∫ a, covariance (fun b => F (a,b)) (fun b => G (a,b)) ν ∂μ) +
      covariance (average ν F) (average ν G) μ = covariance F G (μ.prod ν) := by
  have hi := hf.integrable_mul hg
  have hj := (average_lp hf).integrable_mul (average_lp hg)
  have h : (∫ a, covariance (fun b => F (a,b)) (fun b => G (a,b)) ν ∂μ) =
      ∫ a, average ν (F*G) a - (average ν F * average ν G) a ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [fiber_lp hf, fiber_lp hg] with a hfa hga
    exact covariance_eq_sub hfa hga
  have hk : Integrable (average ν (F*G)) μ := hi.integral_prod_left
  rw [h, integral_sub hk hj, covariance_eq_sub (average_lp hf) (average_lp hg),
    covariance_eq_sub hf hg, integral_prod (F*G) hi, integral_prod F (hf.integrable one_le_two),
    integral_prod G (hg.integrable one_le_two)]
  unfold average
  ring

private lemma covariance_lift (μ : Measure A) [IsProbabilityMeasure μ] (X Y : B → ℝ) :
    covariance (fun p : A × B => X p.2) (fun p => Y p.2) (μ.prod ν) =
      covariance X Y ν := by
  simp [covariance, integral_fun_snd]
  rw [integral_fun_snd (fun b => (X b - ∫ z, X z ∂ν) * (Y b - ∫ z, Y z ∂ν)),
    probReal_univ, one_smul]

/-- Exact three-term change in the conditional covariance plus the
predictable covariance. The old energies X and Y depend only on the
probe, the new energies F and G also depend on the new row.
Paper: Companion Proposition 8.3. -/
theorem change {X Y : B → ℝ} (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν)
    (hf : MemLp F 2 (μ.prod ν)) (hg : MemLp G 2 (μ.prod ν)) :
    let x := fun p : A × B => X p.2
    let y := fun p : A × B => Y p.2
    (∫ a, covariance (fun b => F (a,b)) (fun b => G (a,b)) ν ∂μ) - covariance X Y ν +
      covariance (fun a => (∫ b, X b ∂ν) - average ν F a)
        (fun a => (∫ b, Y b ∂ν) - average ν G a) μ =
      covariance (x - F) (y - G) (μ.prod ν) - covariance (x - F) y (μ.prod ν) -
        covariance x (y - G) (μ.prod ν) := by
  intro x y
  have hX : MemLp x 2 (μ.prod ν) := hx.comp_snd μ
  have hY : MemLp y 2 (μ.prod ν) := hy.comp_snd μ
  have hc : covariance x y (μ.prod ν) = covariance X Y ν := covariance_lift μ X Y
  rw [covariance_const_sub_left ((average_lp hf).integrable one_le_two),
    covariance_const_sub_right ((average_lp hg).integrable one_le_two), neg_neg,
    covariance_sub_sub hX hf hY hg, covariance_sub_left hX hf hY,
    covariance_sub_right hX hY hg, hc, ← total_covariance hf hg]
  ring

end Product

/-! ## Two cones and correlated probes -/

variable {d : ℕ} {c : ℝ}

abbrev Probe (d : ℕ) := MatE d × MatE d
abbrev Joint (d : ℕ) := (Fin d → ℝ) × Probe d
abbrev probes (d : ℕ) := GaussianPath.pairLaw (MatE d)
abbrev jointLaw (d : ℕ) := (standardPointLaw d).prod (probes d)

def mix (c : ℝ) (z : Probe d) := c • z.1 + Real.sqrt (1-c^2) • z.2

theorem mix_preserving (hc : c ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (mix c) (probes d) (stdGaussian (MatE d)) := by
  have h : 0 ≤ 1 - c^2 := by nlinarith [hc.1, hc.2]
  exact GaussianPath.mix_preserving c _ (by rw [Real.sq_sqrt h]; ring)

@[simp] lemma mix_one (z : Probe d) : mix 1 z = z.1 := by simp [mix]

variable (K M : SectionCone (MatE d))

def radius := Real.sqrt K.dimension / d

def overlap (c : ℝ) (K M : SectionCone (MatE d)) :=
  (∫ z, ⟪K.proj z.1, M.proj (mix c z)⟫ ∂probes d) / Real.sqrt (K.dimension * M.dimension)

def probeCov (c : ℝ) (K M : SectionCone (MatE d)) :=
  covariance (fun z : Probe d => K.energy z.1) (fun z => M.energy (mix c z)) (probes d)

def dimensionLoss (a : ℝ) (K : SectionCone (MatE d)) (g : Fin d → ℝ) :=
  K.dimension - (K.cut (Level.rowVector a g)).dimension

def leftLoss (a : ℝ) (K : SectionCone (MatE d)) (p : Joint d) :=
  K.energy p.2.1 - (K.cut (Level.rowVector a p.1)).energy p.2.1

def rightLoss (c b : ℝ) (M : SectionCone (MatE d)) (p : Joint d) :=
  M.energy (mix c p.2) - (M.cut (Level.rowVector b p.1)).energy (mix c p.2)

def lossCov (c a b : ℝ) (K M : SectionCone (MatE d)) :=
  covariance (leftLoss a K) (rightLoss c b M) (jointLaw d)

def mixedLeft (c a : ℝ) (K M : SectionCone (MatE d)) :=
  covariance (leftLoss a K) (fun p => M.energy (mix c p.2)) (jointLaw d)

def mixedRight (c b : ℝ) (K M : SectionCone (MatE d)) :=
  covariance (fun p => K.energy p.2.1) (rightLoss c b M) (jointLaw d)

/-- Conditional mean of the change in probe covariance plus the covariance
of the dimension losses, before division by d².
Paper: Companion Proposition 8.3. -/
def step (c a b : ℝ) (K M : SectionCone (MatE d)) :=
  (∫ g, probeCov c (K.cut (Level.rowVector a g)) (M.cut (Level.rowVector b g))
    ∂standardPointLaw d) - probeCov c K M +
  covariance (dimensionLoss a K) (dimensionLoss b M) (standardPointLaw d)

theorem probeCov_one :
    probeCov 1 K M = covariance K.energy M.energy (stdGaussian (MatE d)) := by
  simp only [probeCov, mix_one, covariance, probes, GaussianPath.pairLaw, integral_fun_fst,
    probReal_univ, one_smul]
  rw [integral_fun_fst (fun g => (K.energy g - ∫ z, K.energy z ∂stdGaussian (MatE d)) *
    (M.energy g - ∫ z, M.energy z ∂stdGaussian (MatE d))), probReal_univ, one_smul]

theorem probeCov_diag :
    probeCov 1 K K = ∫ g, (K.energy g - K.dimension)^2 ∂stdGaussian (MatE d) := by
  rw [probeCov_one, covariance_self K.continuous_energy.measurable.aemeasurable,
    variance_eq_integral K.continuous_energy.measurable.aemeasurable]
  rfl

theorem probeCov_comm : probeCov 1 K M = probeCov 1 M K := by
  rw [probeCov_one, probeCov_one, covariance_comm]

theorem overlap_diag {K : SectionCone (MatE d)} (h : 0 < K.dimension) :
    overlap 1 K K = 1 := by
  simp only [overlap, mix_one, real_inner_self_eq_norm_sq, ← K.energy_eq,
    probes, GaussianPath.pairLaw, integral_fun_fst, probReal_univ, one_smul]
  rw [← pow_two, Real.sqrt_sq h.le]
  exact div_self h.ne'

private lemma norm_sq_lp : MemLp (fun g : MatE d => ‖g‖^2) 2 (stdGaussian (MatE d)) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  simpa only [← pow_mul, show 2*2 = (4:ℕ) by decide, id_eq] using
    (IsGaussian.memLp_id (stdGaussian (MatE d)) 4 (by norm_num)).integrable_norm_pow
      (p := 4) (by norm_num)

lemma energy_lp : MemLp K.energy 2 (stdGaussian (MatE d)) := by
  refine norm_sq_lp.mono K.continuous_energy.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (K.energy_nonneg g), Real.norm_of_nonneg (sq_nonneg _)]
  exact K.energy_le _

variable {U : Probe d → MatE d}

lemma cut_lp (a : ℝ) (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    MemLp (fun p : Joint d => (K.cut (Level.rowVector a p.1)).energy (U p.2)) 2
      (jointLaw d) := by
  have h₁ : Measurable (fun p : Joint d => Level.rowVector a p.1) :=
    (Level.continuous_rowVector a).measurable.comp measurable_fst
  have h₂ : Measurable (fun p : Joint d => U p.2) := hu.measurable.comp measurable_snd
  have hm := K.measurable_cutEnergy.comp (h₁.prodMk h₂)
  refine ((norm_sq_lp.comp_measurePreserving hu).comp_snd (standardPointLaw d)).mono
    hm.aestronglyMeasurable (.of_forall fun p => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (SectionCone.energy_nonneg _ _), Real.norm_of_nonneg (sq_nonneg _)]
  exact SectionCone.energy_le _ _

private lemma average_energy (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    (∫ z, K.energy (U z) ∂probes d) = K.dimension := by
  rw [SectionCone.dimension, ← hu.map_eq,
    integral_map hu.measurable.aemeasurable K.continuous_energy.aestronglyMeasurable]

private lemma first_preserving : MeasurePreserving Prod.fst (probes d)
    (stdGaussian (MatE d)) := measurePreserving_fst

theorem dimensionLoss_lp (a : ℝ) : MemLp (dimensionLoss a K) 2 (standardPointLaw d) := by
  have ht := (memLp_const K.dimension).sub (average_lp (cut_lp K a first_preserving))
  refine ht.ae_eq (.of_forall fun g => ?_)
  dsimp only [Pi.sub_apply, average, dimensionLoss]
  rw [average_energy _ first_preserving]

/-- At a common rank-one cut the change of covariance is precisely the
loss-loss covariance minus both mixed terms, including at correlation
zero and one.
Paper: Companion Proposition 8.3, covariance identity. -/
theorem step_eq (hc : c ∈ Icc (0:ℝ) 1) (a b : ℝ) (K M : SectionCone (MatE d)) :
    step c a b K M = lossCov c a b K M - mixedLeft c a K M - mixedRight c b K M := by
  have hu := mix_preserving (d := d) hc
  have hf := first_preserving (d := d)
  have h := change ((energy_lp K).comp_measurePreserving hf)
    ((energy_lp M).comp_measurePreserving hu) (cut_lp K a hf) (cut_lp M b hu)
  dsimp only [Function.comp_apply, average] at h
  simp_rw [average_energy _ hf, average_energy _ hu] at h
  exact h

/-! ## Error in the one-step drift -/

/-- Total absolute error in the loss-loss estimate and both mixed estimates.
Paper: Companion Proposition 8.3, equations (8.4) and (8.5). -/
def localError (c a b : ℝ) (K M : SectionCone (MatE d)) :=
  |lossCov c a b K M - 2 * (overlap c K M)^2| +
    |mixedLeft c a K M - 2 * (c * radius M / radius K) * overlap c K M| +
    |mixedRight c b K M - 2 * (c * radius K / radius M) * overlap c K M|

private lemma three_errors (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| :=
  (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)

/-- One-step drift at arbitrary levels and probe correlation.
Paper: Companion Proposition 8.3, equation (8.6). -/
theorem step_bound (hc : c ∈ Icc (0:ℝ) 1) (a b : ℝ) (K M : SectionCone (MatE d)) :
    |step c a b K M - (2 * (overlap c K M)^2 -
      2*c*(radius M / radius K + radius K / radius M) * overlap c K M)| ≤
        localError c a b K M := by
  rw [step_eq hc]
  unfold localError
  refine le_trans (le_of_eq ?_) (three_errors _ _ _)
  congr 1
  ring

/-- The compensation on the diagonal has constant drift −2.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem step_diag_bound (a : ℝ) {K : SectionCone (MatE d)}
    (hd : 0 < d) (hk : 0 < K.dimension) :
    |step 1 a a K K + 2| ≤ localError 1 a a K K := by
  have h := step_bound (c := 1) (by simp) a a K K
  have hr : 0 < radius K := by unfold radius; positivity
  rw [overlap_diag hk, div_self hr.ne',
    show (2 * (1:ℝ)^2 - 2 * 1 * (1 + 1) * 1) = -2 by norm_num, sub_neg_eq_add] at h
  exact h

private lemma diff_errors {x y z q t u v w : ℝ}
    (hx : |x + 2| ≤ u) (hy : |y + 2| ≤ v) (hz : |z - (2*q^2 - 2*t*q)| ≤ w) :
    |x + y - 2*z + 4*(1-q)^2| ≤ u + v + 2*w + 4*|(t-2)*q| := by
  rw [show x + y - 2*z + 4*(1-q)^2 =
    x + 2 + (y + 2) - 2 * (z - (2*q^2 - 2*t*q)) + 4*((t-2)*q) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) ?_)) ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]

/-- For two levels and a common probe the drift of the difference is
−4(1−q)², up to the three local errors and a correction for unequal radii.
Paper: Companion Proposition 8.3, difference case. -/
theorem step_diff_bound (a b : ℝ) {K M : SectionCone (MatE d)}
    (hd : 0 < d) (hk : 0 < K.dimension) (hm : 0 < M.dimension) :
    |step 1 a a K K + step 1 b b M M - 2*step 1 a b K M + 4*(1-overlap 1 K M)^2| ≤
      localError 1 a a K K + localError 1 b b M M + 2 * localError 1 a b K M +
        4 * |(radius M / radius K + radius K / radius M - 2) * overlap 1 K M| := by
  refine diff_errors (step_diag_bound a hd hk) (step_diag_bound b hd hm) ?_
  simpa only [mul_one] using step_bound (c := 1) (by simp) a b K M

/-! ## The mixed terms in centered form -/

private lemma covariance_centered {B : Type*} [MeasurableSpace B]
    {ν : Measure B} [IsProbabilityMeasure ν] {X Y : B → ℝ}
    (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν) {D : ℝ} (hd : (∫ b, Y b ∂ν) = D) :
    covariance X Y ν = ∫ b, X b * (Y b - D) ∂ν := by
  simp_rw [mul_sub]
  have hi : Integrable (fun b => X b * Y b) ν := hx.integrable_mul hy
  rw [integral_sub hi ((hx.integrable one_le_two).mul_const D),
    integral_mul_const, covariance_eq_sub hx hy, hd]
  rfl

private lemma joint_mean (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    (∫ p : Joint d, K.energy (U p.2) ∂jointLaw d) = K.dimension := by
  rw [integral_fun_snd (fun z => K.energy (U z)), probReal_univ, one_smul, average_energy K hu]

/-- Mixed term with the old energy centered over the probes.
Paper: Companion Proposition 8.3, equation (8.5). -/
theorem mixedLeft_eq (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d)) :
    mixedLeft c a K M =
      ∫ p, leftLoss a K p * (M.energy (mix c p.2) - M.dimension) ∂jointLaw d := by
  have hf := first_preserving (d := d)
  have hu := mix_preserving (d := d) hc
  have hx : MemLp (leftLoss a K) 2 (jointLaw d) :=
    (((energy_lp K).comp_measurePreserving hf).comp_snd (standardPointLaw d)).sub (cut_lp K a hf)
  exact covariance_centered hx (((energy_lp M).comp_measurePreserving hu).comp_snd
    (standardPointLaw d)) (joint_mean M hu)

/-- Mixed term in the opposite order.
Paper: Companion Proposition 8.3, equation (8.5). -/
theorem mixedRight_eq (hc : c ∈ Icc (0:ℝ) 1) (b : ℝ) (K M : SectionCone (MatE d)) :
    mixedRight c b K M =
      ∫ p, rightLoss c b M p * (K.energy p.2.1 - K.dimension) ∂jointLaw d := by
  have hf := first_preserving (d := d)
  have hu := mix_preserving (d := d) hc
  have hy : MemLp (rightLoss c b M) 2 (jointLaw d) :=
    (((energy_lp M).comp_measurePreserving hu).comp_snd (standardPointLaw d)).sub (cut_lp M b hu)
  rw [mixedRight, covariance_comm]
  exact covariance_centered hy (((energy_lp K).comp_measurePreserving hf).comp_snd
    (standardPointLaw d)) (joint_mean K hf)

/-! ## Bounds on the normalized overlap -/

private lemma inner_integral {X Y : Probe d → MatE d}
    (hx : MemLp X 2 (probes d)) (hy : MemLp Y 2 (probes d)) :
    ⟪hx.toLp X, hy.toLp Y⟫ = ∫ z, ⟪X z, Y z⟫ ∂probes d := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with z hz hz'
  rw [hz, hz']

private lemma projected_lp (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    MemLp (fun z => K.proj (U z)) 2 (probes d) := by
  have hm : Measurable (fun z => K.proj (U z)) := K.continuous_proj.measurable.comp hu.measurable
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  simp_rw [← K.energy_eq]
  exact ((energy_lp K).comp_measurePreserving hu).integrable one_le_two

private lemma projected_dimension (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    ‖(projected_lp K hu).toLp (fun z => K.proj (U z))‖^2 = K.dimension := by
  rw [← real_inner_self_eq_norm_sq, inner_integral]
  simp only [real_inner_self_eq_norm_sq, ← K.energy_eq, average_energy K hu]

theorem overlap_abs_le_one (hc : c ∈ Icc (0:ℝ) 1) (K M : SectionCone (MatE d)) :
    |overlap c K M| ≤ 1 := by
  have hf := first_preserving (d := d)
  have hu := mix_preserving (d := d) hc
  rw [overlap, ← inner_integral (projected_lp K hf) (projected_lp M hu),
    ← projected_dimension K hf, ← projected_dimension M hu, ← mul_pow,
    Real.sqrt_sq (by positivity), abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact div_le_one_of_le₀ (abs_real_inner_le_norm _ _) (by positivity)

theorem overlap_nonneg (c : ℝ) (h : ∀ x ∈ K, ∀ y ∈ M, 0 ≤ ⟪x,y⟫) :
    0 ≤ overlap c K M := by
  refine div_nonneg (integral_nonneg fun z => ?_) (Real.sqrt_nonneg _)
  exact h _ (K.proj_mem z.1) _ (M.proj_mem (mix c z))

end EllipsoidFitting.CriticalCLT.CovarianceCut
