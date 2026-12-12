import roadmap.ellipsoid_clt_row_variation
import tighter.exact_covering_gauss

/-!
# Gaussian translation of the projection loss

Integrate the two descending rays and translate the probe back to the original
Gaussian distribution. The unweighted loss along each ray is bounded by the
initial energy. This supplies absolute integrability for swapping the time
and probe integrals, even for a degenerate or tangent new row.
-/

noncomputable section

open MeasureTheory Matrix Set Filter
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

variable {d m : ℕ}

/-! ## Translation on the raw array and the symmetric projection -/

namespace RowVariation
open EllipsoidFitting.TighterWindow

private theorem raw_preserving (d : ℕ) :
    MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d) (matGauss d d) :=
  (measurePreserving_snd (μ := standardPointLaw d)).comp
    (measurePreserving_snd (μ := standardPointLaw d))

private theorem raw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : (Fin d → Fin d → ℝ) → F} (hf : Measurable f) :
    (∫ z : RowNoise d, f z.2.2 ∂rowNoiseLaw d) = ∫ g, f g ∂matGauss d d := by
  rw [← (raw_preserving d).map_eq, integral_map (raw_preserving d).measurable.aemeasurable
    hf.aestronglyMeasurable]

private theorem raw_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (x : Fin d → Fin d → ℝ) {f : (Fin d → Fin d → ℝ) → F} (hf : Measurable f) :
    (∫ g, f (g + x) ∂matGauss d d) =
      ∫ g, Real.exp (mdot x g - msq x / 2) • f g ∂matGauss d d := by
  rw [← integral_map (measurable_add_const x).aemeasurable hf.aestronglyMeasurable,
    matGauss_map_add,
    integral_withDensity_eq_integral_toReal_smul (measurable_cov_density x)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

private def arr (A : Mat d) : Fin d → Fin d → ℝ := fun i j => A i j

private theorem symm_shift {A : Mat d} (ha : A.IsSymm) (g : Fin d → Fin d → ℝ) :
    canonicalGaussian (g + arr A) = canonicalGaussian g + A := by
  have e : Matrix.of (g + arr A) = Matrix.of g + A := rfl
  rw [canonicalGaussian, canonicalGaussian, e, transpose_add, ha.eq, add_add_add_comm,
    smul_add, ← two_smul ℝ A, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem symm_dot {A : Mat d} (ha : A.IsSymm) (g : Fin d → Fin d → ℝ) :
    mdot (arr A) g = frobInner A (canonicalGaussian g) := by
  have ht : frobInner (Matrix.of g)ᵀ A = frobInner (Matrix.of g) A := by
    rw [frobInner, frobInner, transpose_transpose, ← Matrix.trace_transpose (Matrix.of g * A),
      transpose_mul, ha.eq, Matrix.trace_mul_comm]
  rw [frobInner_comm, canonicalGaussian, frobInner_smul_left, frobInner_add_left, ht,
    frobInner_comm, frobInner_eq_sum]
  change mdot (arr A) g = (2 : ℝ)⁻¹ * (mdot (arr A) g + mdot (arr A) g)
  ring

private theorem symm_sq (A : Mat d) : msq (arr A) = frobInner A A := by
  rw [frobInner_eq_sum]
  simp only [msq, arr, sq]

theorem canonicalGaussian_measurable (d : ℕ) : Measurable (@canonicalGaussian d) := by
  apply Continuous.measurable
  unfold canonicalGaussian
  fun_prop

/-- Translation by an arbitrary symmetric shift under the Gaussian probe.
Off-diagonal coordinates are counted twice in the Frobenius product. -/
theorem translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {A : Mat d} (ha : A.IsSymm) {f : Mat d → F} (hf : Measurable f) :
    (∫ z : RowNoise d, f (canonicalGaussian z.2.2 + A) ∂rowNoiseLaw d) =
      ∫ z : RowNoise d, Real.exp (frobInner A (canonicalGaussian z.2.2) -
        frobInner A A / 2) • f (canonicalGaussian z.2.2) ∂rowNoiseLaw d := by
  have hg := canonicalGaussian_measurable d
  have hraw (g : Fin d → Fin d → ℝ) : f (canonicalGaussian g + A) =
      (f ∘ canonicalGaussian) (g + arr A) := by rw [Function.comp_apply, symm_shift ha]
  simp_rw [hraw, ← symm_dot ha, ← symm_sq]
  have h1 : Measurable (fun g => (f ∘ canonicalGaussian) (g + arr A)) :=
    (hf.comp hg).comp (measurable_add_const _)
  have h2 : Measurable (fun g =>
      Real.exp (mdot (arr A) g - msq (arr A) / 2) • f (canonicalGaussian g)) :=
    Measurable.smul (by unfold mdot; fun_prop) (hf.comp hg)
  rw [raw_integral h1, raw_integral h2]
  exact raw_shift (arr A) (hf.comp hg)


/-! ## The two affine rays -/

/-- The negative part of the directional derivative at the original probe. -/
def falling (v : Fin m → Fin d → ℝ) (l : ℕ) (A H : Mat d) : ℝ :=
  max (-(2 * frobInner A (prefixProjection v l H))) 0

/-- Measurability in the probe follows by taking difference quotients of the
continuous variational value. No measurable choice of optimizer is required. -/
theorem falling_measurable (v : Fin m → Fin d → ℝ) (l : ℕ) (A : Mat d) :
    Measurable (falling v l A) := by
  have h : Measurable (fun H => 2 * frobInner A (prefixProjection v l H)) := by
    let f (t : ℝ) (H : Mat d) := t⁻¹ •
      (prefixEnergy v l (H + t • A) - prefixEnergy v l H)
    refine measurable_of_tendsto_metrizable' (f := f) (𝓝[>] (0 : ℝ)) (fun t => ?_)
      (tendsto_pi_nhds.mpr fun H => ?_)
    · exact ((measurable_const (a := t⁻¹)).smul ((((continuous_prefixEnergy v l).comp
        (continuous_id.add continuous_const)).sub (continuous_prefixEnergy v l)).measurable))
    · simpa only [f, zero_add, zero_smul, add_zero] using
        (prefixEnergy_line_deriv v l H A 0).tendsto_slope_zero_right
  exact h.neg.max measurable_const

def speed (v : Fin m → Fin d → ℝ) (l : ℕ) (A H : Mat d) (t : ℝ) : ℝ :=
  falling v l A (H + t • A)

def fourier (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (A H : Mat d) : ℂ :=
  falling v l A H • phaseDeriv (u/d) (prefixEnergy v l H)

def ray (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (A H : Mat d) (t : ℝ) : ℂ :=
  fourier v l u A (H + t • A)

theorem fourier_measurable (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (A : Mat d) :
    Measurable (fourier v l u A) :=
  (falling_measurable v l A).smul
    ((phaseDeriv_continuous (u/d)).comp (continuous_prefixEnergy v l)).measurable

/-- The translated function of time for one orientation of the new row.
The ratio of Gaussian densities is taken at the original unshifted probe.
Paper: Successive sections, Section 1, equation (3). -/
def translated (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (A : Mat d) (t : ℝ) : ℂ :=
  ∫ z : RowNoise d, Real.exp (t * frobInner A (canonicalGaussian z.2.2) -
      t^2 * frobInner A A / 2) • fourier v l u A (canonicalGaussian z.2.2) ∂rowNoiseLaw d

theorem translate_ray (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) {A : Mat d}
    (ha : A.IsSymm) (t : ℝ) :
    (∫ z : RowNoise d, ray v l u A (canonicalGaussian z.2.2) t ∂rowNoiseLaw d) =
      translated v l u A t := by
  have hsq : frobInner (t • A) (t • A) = t^2 * frobInner A A := by
    rw [frobInner_smul_left, frobInner_comm, frobInner_smul_left, sq, mul_assoc]
  unfold ray translated
  rw [translate (ha.smul t) (fourier_measurable v l u A)]
  simp_rw [hsq, frobInner_smul_left]


/-! ## Absolute integrability on an entire ray -/

open private integral_descending from roadmap.ellipsoid_clt_row_variation

theorem speed_nonneg (v : Fin m → Fin d → ℝ) (l : ℕ) (A H : Mat d) (t : ℝ) :
    0 ≤ speed v l A H t := le_max_right _ _

private theorem speed_anti (v : Fin m → Fin d → ℝ) (l : ℕ) (A H : Mat d) :
    Antitone (speed v l A H) :=
  (prefixSlope_monotone v l H A).neg.max antitone_const

/-- Total variation on the descending part of a ray is bounded by its
starting energy, uniformly in the direction and upper endpoint. -/
theorem speed_interval_bound (v : Fin m → Fin d → ℝ) (l : ℕ) (A H : Mat d)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, speed v l A H t) ≤ prefixEnergy v l H := by
  let e := fun t : ℝ => prefixEnergy v l (H + t • A)
  have ce : Continuous e := continuous_iff_continuousAt.mpr
    fun t => (prefixEnergy_line_deriv v l H A t).continuousAt
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) ce.continuousOn
  have h := integral_descending (prefixEnergy_line_deriv v l H A)
    (prefixEnergy_tangent v l H A) (fun t : ℝ => hasDerivAt_id t)
    (continuous_const (y := (1:ℝ))) hs (fun t ht => hm ht)
  simp only [descending, smul_eq_mul, mul_one, id_eq, zero_smul, add_zero] at h
  have he : (∫ t in (0 : ℝ)..T, speed v l A H t) =
      prefixEnergy v l H - e s := h
  exact he.trans_le (sub_le_self _ (prefixEnergy_bounds _ _ _).1)

theorem speed_integrable (v : Fin m → Fin d → ℝ) (l : ℕ) (A H : Mat d) :
    IntegrableOn (speed v l A H) (Ioi 0) volume := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (b := id) (l := atTop) (prefixEnergy v l H) 0
    (fun t => (speed_anti v l A H).intervalIntegrable.1) tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp_rw [Real.norm_of_nonneg (speed_nonneg v l A H _)]
  exact speed_interval_bound v l A H hT

theorem speed_bound (v : Fin m → Fin d → ℝ) (l : ℕ) (A H : Mat d) :
    (∫ t in Ioi (0 : ℝ), speed v l A H t) ≤ prefixEnergy v l H := by
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi
    (b := id) (l := atTop) 0 (speed_integrable v l A H) tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact speed_interval_bound v l A H hT

private theorem shifted_measurable (A : Mat d) : Measurable (fun p : RowNoise d × ℝ =>
    canonicalGaussian p.1.2.2 + p.2 • A) := by
  apply Continuous.measurable
  unfold canonicalGaussian
  fun_prop

private theorem prod_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α × ℝ → ℝ} {g : α → ℝ} (hm : Measurable F) (hn : ∀ x t, 0 ≤ F (x,t))
    (hi : ∀ x, IntegrableOn (fun t => F (x,t)) (Ioi 0) volume)
    (hb : ∀ x, (∫ t in Ioi (0:ℝ), F (x,t)) ≤ g x) (hg : Integrable g μ) :
    Integrable F (μ.prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall hi, ?_⟩
  simp_rw [Real.norm_of_nonneg (hn _ _)]
  exact hg.mono_nonneg
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).aestronglyMeasurable
    (.of_forall fun x => integral_nonneg (hn x)) (.of_forall hb)

theorem speed_prod_integrable (v : Fin m → Fin d → ℝ) (l : ℕ) (A : Mat d) :
    Integrable (fun p : RowNoise d × ℝ => speed v l A (canonicalGaussian p.1.2.2) p.2)
      ((rowNoiseLaw d).prod (volume.restrict (Ioi 0))) := by
  have hmeas : Measurable (fun p : RowNoise d × ℝ =>
      speed v l A (canonicalGaussian p.1.2.2) p.2) :=
    (falling_measurable v l A).comp (shifted_measurable A)
  exact prod_nonneg hmeas (fun z => speed_nonneg v l A (canonicalGaussian z.2.2))
    (fun z => speed_integrable v l A (canonicalGaussian z.2.2))
    (fun z => speed_bound v l A (canonicalGaussian z.2.2)) (integrable_prefixEnergy v l)

private theorem ray_norm (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (A H : Mat d) (t : ℝ) :
    ‖ray v l u A H t‖ = |u/(d : ℝ)| * speed v l A H t := by
  change ‖speed v l A H t • phaseDeriv (u/d) _‖ = _
  rw [norm_smul, Real.norm_of_nonneg (speed_nonneg v l A H t),
    phaseDeriv, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, mul_one, one_mul, mul_comm]

theorem ray_prod_integrable (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (A : Mat d) :
    Integrable (fun p : RowNoise d × ℝ => ray v l u A (canonicalGaussian p.1.2.2) p.2)
      ((rowNoiseLaw d).prod (volume.restrict (Ioi 0))) := by
  have hmeas : Measurable (fun p : RowNoise d × ℝ =>
      ray v l u A (canonicalGaussian p.1.2.2) p.2) :=
    (fourier_measurable v l u A).comp (shifted_measurable A)
  exact ((speed_prod_integrable v l A).const_mul |u / (d:ℝ)|).mono'
    hmeas.aestronglyMeasurable (.of_forall fun p => (ray_norm v l u A _ _).le)


/-! ## The translated Fourier loss -/

theorem translated_integrable (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) {A : Mat d}
    (ha : A.IsSymm) : IntegrableOn (translated v l u A) (Ioi 0) volume := by
  rw [show translated v l u A = _ from (funext (translate_ray v l u ha)).symm]
  exact (ray_prod_integrable v l u A).integral_prod_right

private theorem translated_eq (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) {A : Mat d}
    (ha : A.IsSymm) :
    (∫ t in Ioi (0 : ℝ), translated v l u A t) =
      ∫ z : RowNoise d, (∫ t in Ioi (0 : ℝ), ray v l u A (canonicalGaussian z.2.2) t)
        ∂rowNoiseLaw d := by
  simp_rw [← translate_ray v l u ha]
  exact (integral_integral_swap (f := fun z : RowNoise d =>
    ray v l u A (canonicalGaussian z.2.2)) (ray_prod_integrable v l u A)).symm

private theorem ray_neg (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ)
    (A H : Mat d) (t : ℝ) :
    ray v l u (-A) H t = max (prefixSlope v l H A (-t)) 0 •
      phaseDeriv (u/d) (prefixEnergy v l (H + (-t) • A)) := by
  have h (X : Mat d) : frobInner (-A) X = -frobInner A X := by
    rw [← neg_one_smul ℝ A, frobInner_smul_left, neg_one_mul]
  simp only [ray, fourier, falling, prefixSlope, h, smul_neg, neg_smul, mul_neg, neg_neg]

private theorem loss_eq_two_rays (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (u : ℝ) (H : Mat d)
    (hp : IntegrableOn (ray v i.val u (pilotRowDirection (v i)) H) (Ioi 0) volume)
    (hn : IntegrableOn (ray v i.val u (-(pilotRowDirection (v i))) H) (Ioi 0) volume) :
    phase (u/d) (prefixEnergy v i.val H) - phase (u/d) (prefixEnergy v (i.val+1) H) =
      (∫ t in Ioi (0 : ℝ), ray v i.val u (pilotRowDirection (v i)) H t) +
      (∫ t in Ioi (0 : ℝ), ray v i.val u (-(pilotRowDirection (v i))) H t) := by
  have hlim := prefixEnergy_loss_integral hd v i H
    (phase_hasDerivAt (u/d)) (phaseDeriv_continuous (u/d))
  have hpos := intervalIntegral_tendsto_integral_Ioi (b := id) (l := atTop) 0 hp tendsto_id
  have hneg := intervalIntegral_tendsto_integral_Ioi (b := id) (l := atTop) 0 hn tendsto_id
  simp_rw [ray_neg] at hneg ⊢
  exact tendsto_nhds_unique hlim (hpos.add hneg)

private theorem phase_integrable (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) :
    Integrable (fun z : RowNoise d =>
      phase (u/d) (prefixEnergy v l (canonicalGaussian z.2.2))) (rowNoiseLaw d) := by
  have hg : Continuous (fun z : RowNoise d => canonicalGaussian z.2.2) := by
    unfold canonicalGaussian
    fun_prop
  refine (integrable_const (1 : ℝ)).mono'
    ((phase_continuous _).comp ((continuous_prefixEnergy v l).comp hg)).aestronglyMeasurable ?_
  exact .of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le

theorem pilotRowDirection_symm (g : Fin d → ℝ) : (pilotRowDirection g).IsSymm := by
  unfold pilotRowDirection
  exact ((show (vecMulVec g g).IsSymm from transpose_vecMulVec g g).sub
    (isSymm_one.smul _)).smul _

end RowVariation

open RowVariation in
/-- The exact one-row loss of the probe characteristic function. Both terms
on the right evaluate the projection at the original Gaussian probe. The
new row enters through one linear functional and a density ratio.
Paper: Successive sections, Section 1, equation (3). -/
theorem energyChar_loss_gaussian (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (u : ℝ) :
    energyChar u i.val v - energyChar u (i.val+1) v =
      ∫ t in Ioi (0 : ℝ), translated v i.val u (pilotRowDirection (v i)) t +
        translated v i.val u (-(pilotRowDirection (v i))) t := by
  let A := pilotRowDirection (v i)
  have hs : A.IsSymm := pilotRowDirection_symm _
  have hp := ray_prod_integrable v i.val u A
  have hn := ray_prod_integrable v i.val u (-A)
  have he (l : ℕ) : energyChar u l v =
      ∫ z : RowNoise d, phase (u/d) (prefixEnergy v l (canonicalGaussian z.2.2))
        ∂rowNoiseLaw d := rfl
  rw [he, he, ← integral_sub (phase_integrable v i.val u) (phase_integrable v (i.val+1) u),
    integral_add (translated_integrable v i.val u hs) (translated_integrable v i.val u hs.neg),
    translated_eq v i.val u hs, translated_eq v i.val u hs.neg,
    ← integral_add hp.integral_prod_left hn.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [hp.prod_right_ae, hn.prod_right_ae] with z hz hz'
  exact loss_eq_two_rays hd v i u (canonicalGaussian z.2.2) hz hz'


/-! ## Redrawing the next row while keeping the prefix fixed -/

namespace RowVariation

private theorem energy_update (v : Fin m → Fin d → ℝ) (i : Fin m) (g : Fin d → ℝ)
    (H : Mat d) :
    prefixEnergy (Function.update v i g) i.val H = prefixEnergy v i.val H := by
  have h (X : Mat d) : InSectionCone (Function.update v i g) i.val X ↔
      InSectionCone v i.val X := by
    unfold InSectionCone
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Function.update_of_ne (show j ≠ i by intro e; subst j; omega)]
  simp_rw [prefixEnergy, h]

private theorem falling_update (v : Fin m → Fin d → ℝ) (i : Fin m) (g : Fin d → ℝ)
    (A H : Mat d) : falling (Function.update v i g) i.val A H = falling v i.val A H := by
  have h := prefixEnergy_line_deriv (Function.update v i g) i.val H A 0
  simp_rw [energy_update] at h
  have he := h.unique (prefixEnergy_line_deriv v i.val H A 0)
  rw [zero_smul, add_zero] at he
  rw [falling, falling, he]

private theorem translated_update (v : Fin m → Fin d → ℝ) (i : Fin m) (g : Fin d → ℝ)
    (u : ℝ) (A : Mat d) (t : ℝ) :
    translated (Function.update v i g) i.val u A t = translated v i.val u A t := by
  simp_rw [translated, fourier, falling_update, energy_update]

/-- Expected translated loss integrand with a specified incoming row g.
The pilot cone and all of its projections use only rows strictly before l.
Paper: Successive sections, Section 1, equation (3). -/
def rowLoss (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (g : Fin d → ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), translated v l u (pilotRowDirection g) t +
    translated v l u (-(pilotRowDirection g)) t

theorem rowLoss_eq (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i : Fin m) (u : ℝ)
    (g : Fin d → ℝ) :
    rowLoss v i.val u g = energyChar u i.val v -
      energyChar u (i.val+1) (Function.update v i g) := by
  have h := energyChar_loss_gaussian hd (Function.update v i g) i u
  have he : energyChar u i.val (Function.update v i g) = energyChar u i.val v := by
    simp_rw [energyChar, energy_update]
  simp_rw [he, Function.update_self, translated_update] at h
  exact h.symm

theorem rowLoss_bound (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i : Fin m) (u : ℝ)
    (g : Fin d → ℝ) : ‖rowLoss v i.val u g‖ ≤ 2 := by
  rw [rowLoss_eq hd v i]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (norm_energyChar_le _ _ _) (norm_energyChar_le _ _ _)).trans (by norm_num)

private theorem redraw (d : ℕ) (i : Fin m) :
    MeasurePreserving (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
      Function.update p.1 i p.2)
      ((pilotLawMeasure d m).prod (standardPointLaw d)) (pilotLawMeasure d m) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin d → ℝ) i
    have he : MeasurePreserving e (pilotLawMeasure d (n+1))
        ((standardPointLaw d).prod (pilotLawMeasure d n)) :=
      measurePreserving_piFinSuccAbove (fun _ => standardPointLaw d) i
    have h := (he.symm e).comp (Measure.measurePreserving_swap.comp (measurePreserving_snd.comp
      ((measurePreserving_prodAssoc (standardPointLaw d) (pilotLawMeasure d n)
        (standardPointLaw d)).comp (he.prod (MeasurePreserving.id (standardPointLaw d))))))
    convert h using 1
    funext z
    exact (Fin.insertNth_removeNth i _ _).symm

private theorem integral_redraw (i : Fin m) {F : (Fin m → Fin d → ℝ) → ℂ}
    (hf : Integrable F (pilotLawMeasure d m))
    {S : Set (Fin m → Fin d → ℝ)} (hs : MeasurableSet S)
    (hind : ∀ v g, Function.update v i g ∈ S ↔ v ∈ S) :
    (∫ v in S, F v ∂pilotLawMeasure d m) =
      ∫ v in S, ∫ g, F (Function.update v i g) ∂standardPointLaw d ∂pilotLawMeasure d m := by
  have h := redraw d i
  have hfi := hf.indicator hs
  have hcomp := (h.integrable_comp hfi.aestronglyMeasurable).mpr hfi
  simp only [Function.comp_def] at hcomp
  have hmap : (∫ v, S.indicator F v ∂pilotLawMeasure d m) =
      ∫ p : (Fin m → Fin d → ℝ) × (Fin d → ℝ), S.indicator F (Function.update p.1 i p.2)
        ∂(pilotLawMeasure d m).prod (standardPointLaw d) := by
    have hm : AEStronglyMeasurable (S.indicator F) (Measure.map
        (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) => Function.update p.1 i p.2)
        ((pilotLawMeasure d m).prod (standardPointLaw d))) := by
      rw [h.map_eq]
      exact hfi.aestronglyMeasurable
    rw [← integral_map h.measurable.aemeasurable hm, h.map_eq]
  rw [← integral_indicator hs, hmap, integral_prod _ hcomp, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv]
    exact integral_congr_ae (.of_forall fun g => indicator_of_mem ((hind v g).mpr hv) _)
  · rw [indicator_of_notMem hv]
    simp_rw [show ∀ g, S.indicator F (Function.update v i g) = 0 from
      fun g => indicator_of_notMem (mt (hind v g).mp hv) F]
    exact integral_zero _ _

/-- The discrepancy of the translated loss from its predicted drift averaged
over a *fresh* standard Gaussian row. -/
def frozenError (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) : ℂ :=
  ∫ g, (1 - rowMultiplier angularDrift u d) * energyChar u l v - rowLoss v l u g
    ∂standardPointLaw d

/-- The stopped energy increment equals the integral of the frozen-prefix
error whenever the survival event is unchanged by redrawing the next row.
Paper: Successive sections, Section 7. -/
theorem stopped_step_eq (hd : 0 < d) (i : Fin m) (u : ℝ)
    {S : Set (Fin m → Fin d → ℝ)} (hs : MeasurableSet S)
    (hind : ∀ v g, Function.update v i g ∈ S ↔ v ∈ S) :
    (∫ v in S, energyChar u (i.val+1) v - rowMultiplier angularDrift u d *
      energyChar u i.val v ∂pilotLawMeasure d m) =
    ∫ v in S, frozenError v i.val u ∂pilotLawMeasure d m := by
  have hi := (integrable_energyChar d m u (i.val+1)).sub
    ((integrable_energyChar d m u i.val).const_mul (rowMultiplier angularDrift u d))
  change Integrable (fun v => energyChar u (i.val+1) v - rowMultiplier angularDrift u d *
    energyChar u i.val v) (pilotLawMeasure d m) at hi
  rw [integral_redraw i hi hs hind]
  apply integral_congr_ae
  filter_upwards with v
  unfold frozenError
  apply integral_congr_ae
  filter_upwards with g
  have he : energyChar u i.val (Function.update v i g) = energyChar u i.val v := by
    simp_rw [energyChar, energy_update]
  rw [rowLoss_eq hd v i, he]
  ring

end RowVariation

open RowVariation in
/-- A deterministic envelope for the fresh-row discrepancy can depend on
the equation index. Only the sum up to the pilot size has to vanish, so this
covers larger errors near either endpoint of the iteration.
Paper: Successive sections, Sections 6–7. -/
theorem pilotStepEstimate_of_frozen {n : ℕ → ℕ}
    (h : ∀ u : ℝ, ∃ (τ : ∀ d, (Fin (n d) → Fin d → ℝ) → ℕ) (b : ℕ → ℕ → ℝ),
      (∀ d, Measurable (τ d)) ∧
      Tendsto (fun d => (pilotLawMeasure d (n d)).real
        {v | τ d v < pilotCount d (n d)}) atTop (𝓝 0) ∧
      Tendsto (fun d => ∑ l ∈ Finset.range (pilotCount d (n d)), b d l) atTop (𝓝 0) ∧
      ∀ᶠ d in atTop, ∀ i : Fin (n d), i.val < pilotCount d (n d) →
        (∀ v g, i.val < τ d (Function.update v i g) ↔ i.val < τ d v) ∧
        0 ≤ b d i.val ∧ ∀ v, i.val < τ d v → ‖frozenError v i.val u‖ ≤ b d i.val) :
    PilotStepEstimate n := by
  intro u
  obtain ⟨τ, b, hτ, hstop, hsum, hrow⟩ := h u
  refine ⟨τ, hτ, hstop, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum (.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hrow] with d hd hdrow
  apply Finset.sum_le_sum
  intro l hl
  have hl' := Finset.mem_range.mp hl
  let i : Fin (n d) := ⟨l, hl'.trans_le (Nat.sub_le _ _)⟩
  obtain ⟨hind, hb, hbound⟩ := hdrow i hl'
  have hs : MeasurableSet {v | l < τ d v} := measurableSet_lt measurable_const (hτ d)
  have he := stopped_step_eq hd i u hs hind
  dsimp only [i] at he
  rw [he]
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hbound).trans
    (mul_le_of_le_one_right hb measureReal_le_one)


/-! ## Radial part of the tilted row -/

namespace RowVariation

private theorem dot_self (g : Fin d → ℝ) : g ⬝ᵥ g = radiusSq g := by
  simp only [dotProduct, radiusSq, sq]

private theorem outer_sq (g : Fin d → ℝ) :
    frobInner (vecMulVec g g) (vecMulVec g g) = (radiusSq g)^2 := by
  rw [frobInner_eq_sum, radiusSq, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_apply]
  ring

private theorem diff_sq (g : Fin d → ℝ) (c : ℝ) :
    frobInner (vecMulVec g g - c • (1 : Mat d)) (vecMulVec g g - c • (1 : Mat d)) =
      (radiusSq g)^2 - 2 * c * radiusSq g + (d : ℝ) * c^2 := by
  rw [frobInner_sub_right, frobInner_comm _ (vecMulVec g g),
    frobInner_comm _ (c • (1 : Mat d)), frobInner_sub_right, frobInner_sub_right,
    outer_sq, frobInner_comm _ (c • (1 : Mat d)), frobInner_smul_left, frobInner_smul_left,
    frobInner_one_left, frobInner_one_left, trace_vecMulVec, dot_self, trace_smul, smul_eq_mul,
    trace_one, Fintype.card_fin]
  ring

/-- The squared norm of the row direction is determined by the single
squared radius, with no dependence on the direction of the point. -/
theorem pilotRowDirection_sq (g : Fin d → ℝ) :
    let c := 1 - 4 / (d : ℝ)
    frobInner (pilotRowDirection g) (pilotRowDirection g) =
      ((radiusSq g)^2 - 2 * c * radiusSq g + (d : ℝ) * c^2) / (2 * (d : ℝ)^2) := by
  unfold pilotRowDirection
  rw [frobInner_smul_left, frobInner_comm, frobInner_smul_left, diff_sq, ← mul_assoc,
    ← sq, inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact (div_eq_inv_mul _ _).symm

private theorem radial_algebra (r D c B Δ : ℝ) (hB : B^2 = 2*D) (hr : r = D + B*Δ) :
    (r^2 - 2*c*r + D*c^2) / 2 =
      D*(D+1)/2 + B*(D-c)*Δ + D*(Δ^2-1) + D*(c-1)^2/2 := by
  rw [hr]
  linear_combination Δ^2 / 2 * hB

/-- Centered chi-square expansion of the row norm, with the factor d removed
from the direction before squaring.
Paper: Successive sections, Section 3, radial decomposition following (6). -/
theorem pilotRowDirection_sq_centered (hd : 0 < d) (g : Fin d → ℝ) :
    let c := 1 - 4 / (d : ℝ)
    let Δ := traceCoordinate d (radiusSq g)
    (d : ℝ)^2 * frobInner (pilotRowDirection g) (pilotRowDirection g) =
      (d : ℝ)*(d+1)/2 + Real.sqrt (2*d)*(d-c)*Δ +
        (d : ℝ)*(Δ^2-1) + (d : ℝ)*(c-1)^2/2 := by
  let D : ℝ := d
  let B := Real.sqrt (2*D)
  let Δ := traceCoordinate d (radiusSq g)
  have hD : 0 < D := by unfold D; exact_mod_cast hd
  have hb : B^2 = 2*D := Real.sq_sqrt (by positivity)
  have hr : radiusSq g = D + B*Δ := by
    have hn : B ≠ 0 := by unfold B; positivity
    change radiusSq g = D + B * ((radiusSq g - D) / B)
    rw [mul_div_cancel₀ _ hn, add_sub_cancel]
  dsimp only
  rw [pilotRowDirection_sq]
  refine Eq.trans ?_ (radial_algebra _ D (1 - 4/D) B Δ hb hr)
  change D^2 * (_ / (2 * D^2)) = _
  field_simp
  unfold D; ring


private theorem radial_tilt (R D c B Δ n x w : ℝ) (hD : 0 < D) (hB : B^2 = 2*D)
    (hR : R = D + B*Δ) (hw : D^2*w = n + B*(D-c)*Δ + D*(Δ^2-1) + D*(c-1)^2/2) :
    -(x * D) * w / 2 =
      -n*x/(2*D) + D*x/2 - x*R/2 +
      (x/2 - x*(c-1)^2/4 - x*Δ^2/2 + c*x*Δ/B) := by
  have hb : B ≠ 0 := by intro e; rw [e] at hB; nlinarith
  rw [hR]
  field_simp
  ring_nf
  linear_combination -4 * B * x * hw + 4 * c * x * Δ * hB

/-- Exact splitting of the negative quadratic exponent into the deterministic
normalization, a Gaussian quadratic tilt, and a remainder in the centered
radius. Here x is the *square* of the manuscript parameter T/√d.
Paper: Successive sections, Section 3, Gaussian tilt following (6). -/
theorem pilotRow_radial_tilt (hd : 0 < d) (g : Fin d → ℝ) (T : ℝ) :
    let c := 1 - 4 / (d : ℝ)
    let Δ := traceCoordinate d (radiusSq g)
    let x := T^2 / (d : ℝ)
    let n := (d : ℝ)*(d+1)/2;
    -T^2 * frobInner (pilotRowDirection g) (pilotRowDirection g) / 2 =
      -n*x/(2*d) + (d:ℝ)*x/2 - x*radiusSq g/2 +
        (x/2 - x*(c-1)^2/4 - x*Δ^2/2 + c*x*Δ/Real.sqrt (2*d)) := by
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr : radiusSq g = (d : ℝ) + Real.sqrt (2*d) * traceCoordinate d (radiusSq g) := by
    rw [traceCoordinate, mul_div_cancel₀ _ (by positivity), add_sub_cancel]
  have ht := radial_tilt _ _ _ _ _ _ (T^2 / (d:ℝ)) _ hD (Real.sq_sqrt (by positivity))
    hr (pilotRowDirection_sq_centered hd g)
  rw [div_mul_cancel₀ _ hD.ne'] at ht
  exact ht

end RowVariation
end EllipsoidFitting.CriticalCLT
