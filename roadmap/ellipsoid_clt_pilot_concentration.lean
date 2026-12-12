import roadmap.ellipsoid_clt_pilot_tails
import roadmap.ellipsoid_clt_energy_gradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Replacing the pilot energy by its conditional mean

Gaussian Poincaré bounds the variance of the squared projection length by
a constant times its conditional mean. When the probe is subquadratic in
probability, this suffices to replace the energy by its conditional mean in
the characteristic function on scale d.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

/-- Concentration of the pilot energy around its Gaussian conditional mean, on scale d. -/
def PilotEnergyConcentration (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d =>
    ((pilotLawMeasure d (m d)).prod (rowNoiseLaw d)).real
      {p | ε * d < |pilotEnergy p.1 (canonicalGaussian p.2.2.2) - pilotDimension p.1|})
    atTop (𝓝 0)

/-! ## Variance at a fixed pilot -/

section Variance

open EllipsoidFitting.Roadmap EllipsoidFitting.Graph.GaussianQuadratic

private def unflattenProbe (d : ℕ) :
    (Fin (d * d) → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := unflatten d d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem gradSq_unflattenProbe {d : ℕ} {F : (Fin d → Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 F) (x : Fin (d * d) → ℝ) :
    gradSq (F ∘ unflattenProbe d) x = sampleGradSq F (unflattenProbe d x) := by
  have hsingle (i j : Fin d) :
      unflattenProbe d (Pi.single (finProdFinEquiv (i, j)) 1) =
        Pi.single i (Pi.single j (1 : ℝ)) := by
    change unflatten d d (Pi.single (finProdFinEquiv (i, j)) 1) = _
    ext k l
    by_cases hk : k = i <;> simp [unflatten, Pi.single_apply, hk]
  unfold gradSq sampleGradSq
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)),
    Fintype.sum_prod_type, fderiv_comp x (hf.differentiable one_ne_zero _)
      (unflattenProbe d).differentiableAt, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hsingle]

private theorem flatProbe_memLp {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (hf : Continuous (fun g => pilotEnergy v (canonicalGaussian g))) :
    MemLp (fun x => pilotEnergy v (canonicalGaussian (unflattenProbe d x))) 2
      (standardGaussian (d * d)) := by
  have hraw (i j : Fin d) :
      MemLp (fun x => unflattenProbe d x i j) 4 (standardGaussian (d * d)) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin (d * d) => gaussianReal 0 1) (finProdFinEquiv (i, j)))
    exact h
  have hentry (i j : Fin d) : MemLp (fun x => canonicalGaussian (unflattenProbe d x) i j)
      4 (standardGaussian (d * d)) :=
    ((hraw i j).add (hraw j i)).const_mul (2 : ℝ)⁻¹
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hsq : MemLp (fun x => frobInner (canonicalGaussian (unflattenProbe d x))
      (canonicalGaussian (unflattenProbe d x))) 2 (standardGaussian (d * d)) := by
    simp_rw [frobInner_eq_sum]
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      (hentry i j).fun_mul (hentry i j)
  refine hsq.mono' (hf.comp (unflattenProbe d).continuous).aestronglyMeasurable
    (.of_forall fun x => ?_)
  obtain ⟨hn, hu⟩ := pilotEnergy_bounds v (canonicalGaussian (unflattenProbe d x))
  rwa [Real.norm_of_nonneg hn]

private theorem flatProbe_preserving (d : ℕ) :
    MeasurePreserving (fun z : RowNoise d => flatten d d z.2.2)
      (rowNoiseLaw d) (standardGaussian (d * d)) := by
  have hmat : MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d)
      (Measure.pi fun _ : Fin d => standardPointLaw d) :=
    (measurePreserving_snd (μ := standardPointLaw d)).comp
      (measurePreserving_snd (μ := standardPointLaw d))
  have hflat : MeasurePreserving (flatten d d) (Measure.pi fun _ : Fin d => standardPointLaw d)
      (standardGaussian (d * d)) :=
    ⟨measurable_flatten d d, (gammaN_eq_map_flatten d d).symm⟩
  exact hflat.comp hmat

/-- Gaussian Poincaré for the squared projection length of a fixed pilot cone.
Paper: Successive sections, Section 7. -/
theorem probe_variance_bound {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    Integrable (fun z : RowNoise d =>
      (pilotEnergy v (canonicalGaussian z.2.2) - pilotDimension v) ^ 2) (rowNoiseLaw d) ∧
    (∫ z : RowNoise d, (pilotEnergy v (canonicalGaussian z.2.2) - pilotDimension v) ^ 2
      ∂rowNoiseLaw d) ≤ (Real.pi ^ 2 / 2) * pilotDimension v := by
  have hf := arrayEnergy_contDiff v
  have hg := arrayEnergy_gradient v
  unfold arrayEnergy at hf hg
  let F := fun g => pilotEnergy v (canonicalGaussian g)
  let f := F ∘ unflattenProbe d
  let γ := standardGaussian (d * d)
  have hfd : ContDiff ℝ 1 f := hf.comp (unflattenProbe d).contDiff
  have hlp : MemLp f 2 γ := flatProbe_memLp v hf.continuous
  have hbound (x) : gradSq f x ≤ 4 * f x := by
    rw [show f = F ∘ unflattenProbe d from rfl, gradSq_unflattenProbe hf]
    exact hg _
  have hcont : Continuous (gradSq f) := by
    unfold gradSq
    exact continuous_finsetSum _ fun _ _ =>
      ((hfd.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
  have hi : Integrable (fun x => 4 * f x) γ := (hlp.integrable one_le_two).const_mul _
  have hgi : Integrable (gradSq f) γ :=
    hi.mono_nonneg hcont.aestronglyMeasurable (.of_forall (gradSq_nonneg f)) (.of_forall hbound)
  have hp := gaussian_poincare hfd hlp.integrable_sq hgi
  have hm := flatProbe_preserving d
  have he (z : RowNoise d) : f (flatten d d z.2.2) = pilotEnergy v (canonicalGaussian z.2.2) := by
    change F (unflatten d d (flatten d d z.2.2)) = _
    rw [unflatten_flatten]
  have hmean : ∫ x, f x ∂γ = pilotDimension v := by
    rw [show γ = _ from hm.map_eq.symm, integral_map hm.measurable.aemeasurable
      hfd.continuous.aestronglyMeasurable]
    simp only [he, pilotDimension]
  have hvar : Integrable (fun x => (f x - pilotDimension v) ^ 2) γ :=
    (hlp.sub (memLp_const (pilotDimension v))).integrable_sq
  constructor
  · have h := (hm.integrable_comp hvar.aestronglyMeasurable).2 hvar
    simpa only [Function.comp_def, he] using h
  · have htransfer : (∫ x, (f x - pilotDimension v) ^ 2 ∂γ) =
        ∫ z : RowNoise d, (pilotEnergy v (canonicalGaussian z.2.2) - pilotDimension v) ^ 2
          ∂rowNoiseLaw d := by
      rw [show γ = _ from hm.map_eq.symm, integral_map hm.measurable.aemeasurable
        (f := fun x => (f x - pilotDimension v) ^ 2)
        ((hfd.continuous.sub continuous_const).pow 2).aestronglyMeasurable]
      simp only [he]
    rw [← htransfer]
    change (∫ x, (f x - ∫ y, f y ∂γ) ^ 2 ∂γ) ≤ _ at hp
    rw [hmean] at hp
    refine hp.trans ((mul_le_mul_of_nonneg_left (integral_mono hgi hi hbound)
      (by positivity : 0 ≤ Real.pi ^ 2 / 8)).trans_eq ?_)
    rw [integral_const_mul, hmean]
    ring

end Variance

/-! ## Conditional Chebyshev bounds

For small means, apply Chebyshev directly. For large means, the energy
exceeds the cutoff with conditional probability at least one half.
-/

/-- The probe energy divided by d² converges to zero in probability. -/
def SubquadraticEnergy (m : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → Tendsto (fun d =>
    ((pilotLawMeasure d (m d)).prod (rowNoiseLaw d)).real
      {p | η * (d : ℝ)^2 < pilotEnergy p.1 (canonicalGaussian p.2.2.2)})
    atTop (𝓝 0)

private theorem conditional_probe_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {δ d ε η : ℝ}
    (hvar : Integrable (fun z => (Y z - δ)^2) μ ∧
      (∫ z, (Y z - δ)^2 ∂μ) ≤ (Real.pi^2 / 2) * δ)
    (hd : 0 < d) (hε : 0 < ε) (hη : 0 < η) (hbig : 2 * Real.pi^2 ≤ η * d^2) :
    μ.real {z | ε * d < |Y z - δ|} ≤
      Real.pi^2 * η / ε^2 + 2 * μ.real {z | η * d^2 < Y z} := by
  have htail (S : Set Ω) (a : ℝ) (ha : ∀ z ∈ S, a^2 ≤ (Y z - δ)^2) :
      a^2 * μ.real S ≤ Real.pi^2 / 2 * δ := by
    have hp := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun z => sq_nonneg (Y z - δ)) hvar.1 (a^2)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (fun z hz => ha z hz))
      (sq_nonneg a)).trans (hp.trans hvar.2)
  by_cases hδ : δ ≤ 2 * η * d^2
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) measureReal_nonneg)
    apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < d^2)
    have hb := htail {z | ε * d < |Y z - δ|} (ε * d) (fun z hz => by
      rw [← sq_abs (Y z - δ)]
      exact pow_le_pow_left₀ (by positivity) (le_of_lt hz) 2)
    linarith [mul_le_mul_of_nonneg_left hδ (sq_nonneg Real.pi)]
  · let S := {z | η * d^2 < Y z}
    have hδ' : 0 < δ := by linarith [sq_nonneg Real.pi]
    have hb := htail Sᶜ (δ / 2) (fun z hz => by
      have hz' : Y z ≤ η * d^2 := le_of_not_gt hz
      rw [← neg_sq (Y z - δ)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hs : μ.real Sᶜ ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ / 2)^2)
      apply hb.trans
      have h4 : 4 * Real.pi^2 ≤ δ := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h4 hδ'.le]
    rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_const hY)] at hs
    apply measureReal_le_one.trans
    change 1 ≤ Real.pi^2 * η / ε^2 + 2 * μ.real S
    linarith [show 0 ≤ Real.pi^2 * η / ε^2 by positivity]

private theorem prod_real_by_fibers {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S T : Set (A × B)} (hs : MeasurableSet S) (ht : MeasurableSet T) (c : ℝ)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ c + 2 * ν.real (Prod.mk x ⁻¹' T)) :
    (μ.prod ν).real S ≤ c + 2 * (μ.prod ν).real T := by
  have hf {U : Set (A × B)} (hu : MeasurableSet U) :
      (μ.prod ν).real U = ∫ x, ν.real (Prod.mk x ⁻¹' U) ∂μ := by
    simp only [measureReal_def, Measure.prod_apply hu]
    exact (integral_toReal (measurable_measure_prodMk_left hu).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)).symm
  have hi := Measure.integrable_measure_prodMk_left ht (measure_ne_top (μ.prod ν) _)
  rw [hf hs, hf ht, ← integral_const_mul]
  have he : c = ∫ _ : A, c ∂μ := by simp
  rw [he, ← integral_add (integrable_const c) (hi.const_mul 2)]
  exact integral_mono (Measure.integrable_measure_prodMk_left hs (measure_ne_top _ _))
    ((integrable_const c).add (hi.const_mul 2)) h

private theorem joint_probe_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : A × B → ℝ) (Y : A → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hv : ∀ v, Integrable (fun z => (X (v, z) - Y v)^2) ν ∧
      (∫ z, (X (v, z) - Y v)^2 ∂ν) ≤ Real.pi^2 / 2 * Y v)
    {d ε η : ℝ} (hd : 0 < d) (hε : 0 < ε) (hη : 0 < η) (hbig : 2 * Real.pi^2 ≤ η * d^2) :
    (μ.prod ν).real {p | ε * d < |X p - Y p.1|} ≤
      Real.pi^2 * η / ε^2 + 2 * (μ.prod ν).real {p | η * d^2 < X p} := by
  refine prod_real_by_fibers μ ν (measurableSet_lt measurable_const
    (hX.sub (hY.comp measurable_fst)).abs) (measurableSet_lt measurable_const hX) _ fun v => ?_
  exact conditional_probe_bound ν (Y := fun z => X (v,z)) (δ := Y v)
    (hX.comp measurable_prodMk_left) (hv v) hd hε hη hbig

/-- Subquadratic joint probe energy and the conditional variance bound imply that the
energy and its conditional mean agree up to a term negligible on the scale d.
Paper: Successive sections, Section 7. -/
theorem pilotEnergyConcentration_of_variance {m : ℕ → ℕ} (h : SubquadraticEnergy m)
    (hv : ∀ (d : ℕ) (v : Fin (m d) → Fin d → ℝ),
      Integrable (fun z : RowNoise d =>
        (pilotEnergy v (canonicalGaussian z.2.2) - pilotDimension v)^2) (rowNoiseLaw d) ∧
      (∫ z : RowNoise d, (pilotEnergy v (canonicalGaussian z.2.2) - pilotDimension v)^2
        ∂rowNoiseLaw d) ≤ (Real.pi^2 / 2) * pilotDimension v) :
    PilotEnergyConcentration m := by
  intro ε hε
  refine Metric.tendsto_nhds.2 fun b hb => ?_
  let η := b * ε^2 / (2 * Real.pi^2)
  have hη : 0 < η := by unfold η; positivity
  have he : Real.pi^2 * η / ε^2 = b/2 := by
    unfold η
    field_simp [Real.pi_pos.ne']
  have hd : Tendsto (fun d : ℕ => (d : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hd.eventually_ge_atTop (2 * Real.pi^2 / η),
    (h η hη).eventually_lt_const (show 0 < b/4 by positivity)] with d hd' hbig hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hX : Measurable (fun p : (Fin (m d) → Fin d → ℝ) × RowNoise d =>
      pilotEnergy p.1 (canonicalGaussian p.2.2.2)) :=
    measurable_prefixIntegrand d (m d) (m d - lastBlockSize d)
  have hY : Measurable (fun v : Fin (m d) → Fin d → ℝ => pilotDimension v) :=
    (hX.stronglyMeasurable.integral_prod_right' (ν := rowNoiseLaw d)).measurable
  have hbd := joint_probe_bound (pilotLawMeasure d (m d)) (rowNoiseLaw d)
    (fun p => pilotEnergy p.1 (canonicalGaussian p.2.2.2)) pilotDimension hX hY (hv d)
    (by exact_mod_cast hd' : (0 : ℝ) < d) hε hη
    (by rw [mul_comm η]; exact (div_le_iff₀ hη).mp hbig)
  exact lt_of_le_of_lt hbd (by rw [he]; linarith only [hp])

/-! ## Approximation in the phase -/

private theorem phase_sub_le (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have hx : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      (Complex.exp (Complex.I * ↑(x - y)) - 1) * Complex.exp (y * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    ring_nf
  rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem integrable_phase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun p => Complex.exp (↑(t * X p) * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1
    (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

private theorem phase_expectations_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (u : ℝ) :
    ‖(∫ p, Complex.exp (↑((u/d) * X p) * Complex.I) ∂μ) -
      ∫ p, Complex.exp (↑((u/d) * Y p) * Complex.I) ∂μ‖ ≤
      |u| * ε + 2 * μ.real {p | ε * d < |X p - Y p|} := by
  let B := {p | ε * d < |X p - Y p|}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hX.sub hY).abs
  have hi : Integrable (B.indicator fun _ => (2 : ℝ)) μ :=
    (integrable_const _).indicator hB
  rw [← integral_sub (integrable_phase hX _) (integrable_phase hY _)]
  apply le_trans (b := ∫ p, |u| * ε + B.indicator (fun _ => (2 : ℝ)) p ∂μ)
  · apply norm_integral_le_of_norm_le ((integrable_const _).add hi)
    refine .of_forall fun p => ?_
    rw [Pi.add_apply]
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      linarith [mul_nonneg (abs_nonneg u) hε.le]
    · rw [indicator_of_notMem hp, add_zero]
      have hp' : |X p - Y p| ≤ ε * d := le_of_not_gt hp
      refine (phase_sub_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ |u| / d)).trans_eq
        (by field_simp)
  · rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hB, smul_eq_mul, mul_comm _ (2 : ℝ)]

/-- The Gaussian average over the objective may be taken before exponentiating the
pilot energy if the fluctuations about that average vanish on scale d.
Paper: Successive sections, Section 7. -/
theorem PilotEnergyConcentration.phase {m : ℕ → ℕ} (h : PilotEnergyConcentration m) (u : ℝ) :
    Tendsto (fun d =>
      (∫ v, (∫ z : RowNoise d,
          Complex.exp (↑((u/(d:ℝ)) * pilotEnergy v (canonicalGaussian z.2.2)) * Complex.I)
          ∂rowNoiseLaw d) ∂pilotLawMeasure d (m d)) -
       ∫ v, Complex.exp (↑((u/(d:ℝ)) * pilotDimension v) * Complex.I)
          ∂pilotLawMeasure d (m d)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  let ε := δ / 2 / (|u| + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hu : |u| * ε ≤ δ / 2 := by
    calc
      _ ≤ (|u| + 1) * ε := by gcongr; linarith
      _ = δ / 2 := mul_div_cancel₀ _ (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), (h ε hε).eventually_lt_const
    (show 0 < δ / 4 by positivity)] with d hd hp
  have hX : Measurable (fun p : (Fin (m d) → Fin d → ℝ) × RowNoise d =>
      pilotEnergy p.1 (canonicalGaussian p.2.2.2)) :=
    measurable_prefixIntegrand d (m d) (m d - lastBlockSize d)
  have hY : Measurable (fun v : Fin (m d) → Fin d → ℝ => pilotDimension v) :=
    (hX.stronglyMeasurable.integral_prod_right' (ν := rowNoiseLaw d)).measurable
  have hb := phase_expectations_bound ((pilotLawMeasure d (m d)).prod (rowNoiseLaw d))
    hX (hY.comp measurable_fst) (by exact_mod_cast hd : (0 : ℝ) < d) hε u
  simp only [Function.comp_apply] at hb
  rw [integral_prod _ (integrable_phase hX _),
    integral_fun_fst (fun v : Fin (m d) → Fin d → ℝ =>
      Complex.exp (↑((u/(d:ℝ)) * pilotDimension v) * Complex.I)), probReal_univ, one_smul] at hb
  rw [dist_zero_right]
  exact lt_of_le_of_lt hb (by linarith)

end EllipsoidFitting.CriticalCLT
