import roadmap.ellipsoid_clt_steiner
import roadmap.ellipsoid_clt_goe_variance
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Moments.ComplexMGF

/-!
# The intrinsic-volume central limit theorem from projection energy

The real Master Steiner identity extends to imaginary arguments by analyticity on the
left half-plane and bounded convergence on its boundary. A second-order logarithm
expansion extracts the chi-square contribution to the variance. The remaining error
is controlled by the first absolute centered moment of the degree. Finally we reflect
the degree about the integer cutoff to read the upper tail at zero.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal
namespace EllipsoidFitting.CriticalCLT

/-- Exponent in the characteristic transform of one chi-square degree. -/
private def steinerExponent (z : ℂ) := -Complex.log (1-2*z) / 2

private lemma steiner_analytic {z : ℂ} (hz : z.re ≤ 0) :
    AnalyticAt ℂ steinerExponent z := by
  have h : (1 - 2*z) ∈ Complex.slitPlane := by
    simp only [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact Or.inl (by linarith)
  exact ((((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).clog h).neg).div
    analyticAt_const (by norm_num))

private def steinerTransform (d : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  ∑ j : Degree d, (coneWeights d t j : ℂ) * Complex.exp (j.val * steinerExponent z)

private lemma steinerTransform_analytic (d : ℕ) (t : ℝ) {z : ℂ} (hz : z.re ≤ 0) :
    AnalyticAt ℂ (steinerTransform d t) z :=
  Finset.analyticAt_fun_sum _ fun _ _ =>
    analyticAt_const.mul ((analyticAt_const.mul (steiner_analytic hz)).cexp)

private lemma steiner_real {d : ℕ} {t : ℝ} (hw : IsIntrinsicLaw d t (coneWeights d t))
    {r : ℝ} (hr : r < 0) :
    complexMGF (energyRV d t) (rowNoiseLaw d) r = steinerTransform d t r := by
  let u := -Real.log (1-2*r) / 2
  have hpos : 0 < 1-2*r := by linarith
  have hu : u ≤ 0 := by
    have h := Real.log_nonneg (show 1 ≤ 1-2*r by linarith)
    unfold u; linarith
  have hscale : -((Real.exp u)⁻¹ ^ 2-1)/2 = r := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, show (↑(2:ℕ) : ℝ) * -u = Real.log (1-2*r) by
      unfold u; push_cast; ring, Real.exp_log hpos]
    ring
  have h := hw.2.2 (Real.exp u) (Real.exp_pos u) (Real.exp_le_one_iff.mpr hu)
  simp only [hscale] at h
  rw [complexMGF_ofReal, mgf, ← h]
  have hu' : (u : ℂ) = steinerExponent r := by
    simp only [u, steinerExponent, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_log hpos.le]
    push_cast
    rfl
  simp only [steinerTransform, ← Real.exp_nat_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_natCast, hu']

private lemma energy_nonneg (d : ℕ) (t : ℝ) (z : RowNoise d) : 0 ≤ energyRV d t z :=
  (projectionEnergy_bounds (t / d) (haarMatrix z)).1

private lemma steiner_left {d : ℕ} {t : ℝ} (hw : IsIntrinsicLaw d t (coneWeights d t)) :
    EqOn (complexMGF (energyRV d t) (rowNoiseLaw d)) (steinerTransform d t) {z | z.re < 0} := by
  have hX : AEMeasurable (energyRV d t) (rowNoiseLaw d) :=
    (energyRV_memLp d t).aestronglyMeasurable.aemeasurable
  have hE : Iio (0 : ℝ) ⊆ integrableExpSet (energyRV d t) (rowNoiseLaw d) := by
    intro r hr
    exact (integrable_const (μ := rowNoiseLaw d) (1:ℝ)).mono' (by fun_prop)
      (.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (le_of_lt hr) (energy_nonneg d t z)))
  have hA : AnalyticOnNhd ℂ (complexMGF (energyRV d t) (rowNoiseLaw d)) {z | z.re < 0} :=
    fun z hz => analyticOnNhd_complexMGF z (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (Iio_mem_nhds hz) hE))
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hA
    (fun z hz => steinerTransform_analytic d t (le_of_lt hz))
    (convex_halfSpace_re_lt 0).isPreconnected (z₀ := ((-1 : ℝ) : ℂ)) (by simp) ?_
  have hreal : ∃ᶠ (x : ℝ) in 𝓝[≠] (-1:ℝ),
      complexMGF (energyRV d t) (rowNoiseLaw d) x = steinerTransform d t x := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (-1:ℝ) < 0))]
      with x hx using steiner_real hw hx
  rw [frequently_iff_seq_forall] at hreal ⊢
  obtain ⟨xs, hx, he⟩ := hreal
  refine ⟨fun n => xs n, ?_, he⟩
  rw [tendsto_nhdsWithin_iff] at hx ⊢
  refine ⟨tendsto_ofReal_iff.mpr hx.1, hx.2.mono fun n hn => ?_⟩
  exact fun hh => hn (Complex.ofReal_injective hh)

/-- The imaginary boundary of the Laplace identity follows by bounded convergence.
This step avoids any unproved exponential moment hypothesis on positive energies. -/
private theorem steiner_imaginary {d : ℕ} {t : ℝ} (hw : IsIntrinsicLaw d t (coneWeights d t))
    {z : ℂ} (hz : z.re = 0) :
    complexMGF (energyRV d t) (rowNoiseLaw d) z = steinerTransform d t z := by
  have hX : AEMeasurable (energyRV d t) (rowNoiseLaw d) :=
    (energyRV_memLp d t).aestronglyMeasurable.aemeasurable
  have hlim : Tendsto (fun r : ℝ => z - r) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).sub
      (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, (z-r).re < 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [hz] using (show 0 < r from hr)
  have hL : Tendsto (fun r : ℝ => complexMGF (energyRV d t) (rowNoiseLaw d) (z-r))
      (𝓝[>] 0) (𝓝 (complexMGF (energyRV d t) (rowNoiseLaw d) z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun _ => by fun_prop) ?_ (integrable_const _) ?_
    · filter_upwards [h] with r hr
      refine .of_forall fun x => ?_
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr.le (energy_nonneg d t x))
    · exact .of_forall fun _ => (hlim.mul tendsto_const_nhds).cexp
  have hR := (steinerTransform_analytic d t hz.le).continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique (hL.congr' (h.mono fun _ hr => steiner_left hw hr)) hR


private lemma exp_lipschitz_left (a b : ℂ) (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ := by
  simpa only [one_mul] using (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp) (C := 1)
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz)
    (show b.re ≤ 0 from hb) (show a.re ≤ 0 from ha)

private lemma steinerExponent_nonpos (z : ℂ) (hz : z.re = 0) :
    (steinerExponent z).re ≤ 0 := by
  have h : 1 ≤ ‖1 - 2*z‖ :=
    le_trans (by simp [hz]) (Complex.re_le_norm _)
  simp only [steinerExponent, Complex.div_ofNat_re, Complex.neg_re, Complex.log_re]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg h)) (by norm_num)

private lemma steiner_taylor (z : ℂ) (hz : ‖z‖ ≤ 1/4) :
    ‖steinerExponent z - z - z^2‖ ≤ 4 * ‖z‖ ^ 3 := by
  have hn : ‖-2 * z‖ = 2 * ‖z‖ := by rw [norm_mul, norm_neg]; norm_num
  have h := Complex.norm_log_sub_logTaylor_le 2 (z := -2*z) (by rw [hn]; linarith)
  have he : steinerExponent z - z - z^2 =
      -(Complex.log (1 + -2*z) - Complex.logTaylor (2+1) (-2*z)) / 2 := by
    norm_num [steinerExponent, Complex.logTaylor, Finset.sum_range_succ, sub_eq_add_neg, neg_mul]
    ring_nf
  rw [he, norm_div, norm_neg]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [hn]
  norm_num
  have hpos : 0 < 1-2*‖z‖ := by linarith
  have h1 : (1-2*‖z‖)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ ‖z‖^3 by positivity),
    show 0 ≤ ‖z‖^3 by positivity]

private def steinerPoint (u : ℝ) (d : ℕ) : ℂ := -↑(u / d) * Complex.I

private lemma steinerPoint_re (u : ℝ) (d : ℕ) : (steinerPoint u d).re = 0 := by
  simp [steinerPoint]

private lemma steinerPoint_norm (u : ℝ) (d : ℕ) : ‖steinerPoint u d‖ = |u| / d := by
  simp [steinerPoint]

private def steinerCorrection (u : ℝ) (d : ℕ) :=
  (d:ℂ)^2 * (steinerExponent (steinerPoint u d) - steinerPoint u d)

private lemma steinerCorrection_limit (u : ℝ) :
    Tendsto (steinerCorrection u) atTop (𝓝 (-(u:ℂ)^2)) := by
  have h0 : Tendsto (fun d : ℕ => 4*|u|^3 / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4*|u|)] with d hd hu
  have hr : (0:ℝ) < d := by positivity
  have hc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let z := steinerPoint u d
  have hz : ‖z‖ ≤ 1/4 := by
    rw [steinerPoint_norm, div_le_iff₀ hr]; linarith
  have hsq : (d:ℂ)^2 * z^2 = -(u:ℂ)^2 := by
    unfold z steinerPoint
    rw [mul_pow, Complex.I_sq, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp
  change ‖(d:ℂ)^2 * (steinerExponent z - z) - _‖ ≤ _
  rw [← hsq, ← mul_sub, norm_mul, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (steiner_taylor z hz) (by positivity : 0 ≤ (d:ℝ)^2)).trans_eq ?_
  rw [steinerPoint_norm]
  field_simp

private lemma intrinsic_l1 {d : ℕ} {t : ℝ} (hd : 0 < d)
    (hw : IsIntrinsicLaw d t (coneWeights d t)) :
    (∑ j : Degree d, coneWeights d t j * |(j.val : ℝ) - statDimension d t|) ≤
      d + intrinsicVariance d t / d := by
  have hp : (0:ℝ) < d := by positivity
  have h (x : ℝ) : |x| ≤ d + x^2 / d := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hp]
    nlinarith [sq_nonneg (d-|x|), sq_abs x]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (h (j.val - statDimension d t)) (hw.1 j))).trans_eq ?_
  simp_rw [mul_add, ← mul_div_assoc, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, hw.2.1, one_mul]
  rfl

private def degreeTransform (d : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  ∑ j : Degree d, (coneWeights d t j : ℂ) * Complex.exp (j.val * z)

private lemma steiner_compare {d : ℕ} {t : ℝ} (hd : 0 < d)
    (hw : IsIntrinsicLaw d t (coneWeights d t))
    (z : ℂ) (hz : z.re = 0) :
    ‖complexMGF (energyRV d t) (rowNoiseLaw d) z -
      degreeTransform d t z * Complex.exp (statDimension d t * (steinerExponent z - z))‖ ≤
      (d + intrinsicVariance d t / d) * ‖steinerExponent z - z‖ := by
  rw [steiner_imaginary hw hz, steinerTransform, degreeTransform,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((le_trans ?_ (mul_le_mul_of_nonneg_right
    (intrinsic_l1 hd hw) (norm_nonneg _))))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc, ← Complex.exp_add, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hw.1 j), mul_assoc]
  have he := steinerExponent_nonpos z hz
  have hδ : 0 ≤ statDimension d t := integral_nonneg (energy_nonneg d t)
  refine mul_le_mul_of_nonneg_left ((exp_lipschitz_left _ _ ?_ ?_).trans_eq ?_) (hw.1 j)
  · simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) he
  · simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, hz, zero_mul, mul_zero, sub_zero,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hδ he
  · have hfac : (j.val:ℂ) * steinerExponent z -
        (j.val*z + statDimension d t * (steinerExponent z - z)) =
        ↑((j.val:ℝ)-statDimension d t) * (steinerExponent z - z) := by
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma steiner_compare_limit (t u : ℝ)
    (hw : ∀ᶠ d : ℕ in atTop, IsIntrinsicLaw d t (coneWeights d t))
    (hv : Tendsto (fun d : ℕ => intrinsicVariance d t / (d:ℝ)^2) atTop (𝓝 sigmaSq)) :
    Tendsto (fun d => complexMGF (energyRV d t) (rowNoiseLaw d) (steinerPoint u d) -
      degreeTransform d t (steinerPoint u d) * Complex.exp
        (statDimension d t * (steinerExponent (steinerPoint u d) - steinerPoint u d)))
      atTop (𝓝 0) := by
  have h := ((hv.const_add 1).mul (steinerCorrection_limit u).norm).mul
    tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ h)
  filter_upwards [hw, eventually_gt_atTop (0:ℕ)] with d hw hd
  refine (steiner_compare hd hw _ (steinerPoint_re u d)).trans_eq ?_
  rw [steinerCorrection, norm_mul, norm_pow, Complex.norm_natCast]
  have hr : (d:ℝ) ≠ 0 := by positivity
  field_simp

private def negPhase (u x : ℝ) := Complex.exp (↑(-u*x)*Complex.I)

private lemma negPhase_dist (u x y : ℝ) :
    ‖negPhase u x - negPhase u y‖ ≤ |u| * |x-y| := by
  refine (exp_lipschitz_left _ _ (by simp) (by simp)).trans_eq ?_
  rw [← sub_mul, ← Complex.ofReal_sub, ← mul_sub, norm_mul]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, Complex.norm_I, mul_one]

private lemma negPhase_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (u : ℝ) :
    Integrable (fun x => negPhase u (X x)) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (by unfold negPhase; fun_prop)
    (.of_forall fun x => ?_)
  simp [negPhase, Complex.norm_exp]

private lemma negPhase_compare {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (u : ℝ) :
    dist (∫ z, negPhase u (X z) ∂μ) (∫ z, negPhase u (Y z) ∂μ) ≤
      |u| * Real.sqrt (∫ z, (Y z-X z)^2 ∂μ) := by
  rw [dist_comm, dist_eq_norm, ← integral_sub (negPhase_integrable hY.aemeasurable u)
    (negPhase_integrable hX.aemeasurable u)]
  have hr : MemLp (fun z => |Y z-X z|) 2 μ := (hY.sub hX).abs
  have hv := variance_nonneg (fun z => |Y z-X z|) μ
  rw [variance_eq_sub hr] at hv
  simp only [Pi.pow_apply, sq_abs] at hv
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((hr.integrable (by norm_num)).const_mul |u|)
      (.of_forall fun _ => negPhase_dist _ _ _)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (sub_nonneg.mp hv)) (abs_nonneg _)

private def baseline (d : ℕ) (z : RowNoise d) := (energyRV d 0 z - haarCenter d) / d
private def shifted (t : ℝ) (d : ℕ) (z : RowNoise d) :=
  (energyRV d t z - haarCenter d) / d - -kappa*t
private def energyPhase (t u : ℝ) (d : ℕ) :=
  Complex.exp ((↑(u * (haarCenter d / d + -kappa*t))) * Complex.I)

private lemma baseline_limit (hi : InitialEnergyCLT) (u : ℝ) :
    Tendsto (fun d => ∫ z, negPhase u (baseline d z) ∂rowNoiseLaw d)
      atTop (𝓝 (charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) (-u))) := by
  have h := initialEnergyCLT_iff_goe.mp hi
  have hm (d : ℕ) : Measurable (goeProjectionFluctuation d) :=
    ((TighterWindow.continuous_coneSup.pow 2).sub continuous_const).measurable.div_const _
  rw [tendstoInDistribution_iff_tendsto_charFun (fun d => (hm d).aemeasurable)
    measurable_id.aemeasurable, Measure.map_id] at h
  refine (h (-u)).congr fun d => ?_
  have he : baseline d = goeProjectionFluctuation d ∘ initialProbe := by
    funext z
    rw [baseline, energyRV_eq_coneSup_sq]
    rfl
  rw [charFun_apply_real, ← (initialProbe_preserving d).map_eq, Measure.map_map (hm d)
    (initialProbe_preserving d).measurable, he,
    integral_map ((hm d).comp (initialProbe_preserving d).measurable).aemeasurable (by fun_prop)]
  simp [negPhase]

private lemma energyPhase_limit (hi : InitialEnergyCLT) (t u : ℝ)
    (hslope : Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2 ∂rowNoiseLaw d) atTop (𝓝 0)) :
    Tendsto (fun d => energyPhase t u d *
      complexMGF (energyRV d t) (rowNoiseLaw d) (steinerPoint u d)) atTop
        (𝓝 (charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) (-u))) := by
  have hB (d : ℕ) : MemLp (baseline d) 2 (rowNoiseLaw d) := by
    unfold baseline
    simp only [div_eq_mul_inv]
    exact ((energyRV_memLp d 0).sub (memLp_const _)).mul_const _
  have hS (d : ℕ) : MemLp (shifted t d) 2 (rowNoiseLaw d) := by
    unfold shifted
    simp only [div_eq_mul_inv]
    exact (((energyRV_memLp d t).sub (memLp_const _)).mul_const _).sub (memLp_const _)
  have herr := (deformation_error t hslope).sqrt.const_mul |u|
  rw [Real.sqrt_zero, mul_zero] at herr
  have hlim : Tendsto (fun d => ∫ z, negPhase u (shifted t d z) ∂rowNoiseLaw d) atTop
      (𝓝 (charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) (-u))) := by
    apply (baseline_limit hi u).congr_dist
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun d => ?_) herr
    refine (negPhase_compare (hB d) (hS d) u).trans_eq ?_
    congr 3
    funext z
    unfold shifted baseline
    ring
  refine hlim.congr fun d => ?_
  rw [complexMGF, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change negPhase u (shifted t d z) = energyPhase t u d * Complex.exp (steinerPoint u d * energyRV d t z)
  rw [negPhase, shifted, energyPhase, ← Complex.exp_add]
  unfold steinerPoint
  congr 1
  push_cast
  ring

private lemma steiner_correction_phase (t u : ℝ)
    (hδ : Tendsto (fun d : ℕ => (statDimension d t - haarCenter d) / (d:ℝ))
      atTop (𝓝 (-kappa*t))) :
    Tendsto (fun d => Complex.exp
      (statDimension d t * (steinerExponent (steinerPoint u d) - steinerPoint u d))) atTop
      (𝓝 (Complex.exp (-(u:ℂ)^2 / 4))) := by
  have hsmall : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hδ' : Tendsto (fun d : ℕ => statDimension d t / (d:ℝ)^2) atTop (𝓝 (1/4:ℝ)) := by
    have h := ((hδ.mul hsmall).add (hsmall.const_mul (1/4:ℝ))).add_const (1/4:ℝ)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hne : (d:ℝ) ≠ 0 := by positivity
    dsimp [haarCenter]
    field_simp
    ring
  apply Filter.Tendsto.cexp
  have h := (tendsto_ofReal_iff.mpr hδ').mul (steinerCorrection_limit u)
  rw [show (↑(1/4:ℝ) : ℂ) * -(u:ℂ)^2 = -(u:ℂ)^2 / 4 by push_cast; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  have hc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold steinerCorrection
  push_cast
  field_simp

private lemma intrinsic_char_limit (hi : InitialEnergyCLT) (t u : ℝ)
    (hslope : Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2 ∂rowNoiseLaw d) atTop (𝓝 0))
    (hw : ∀ᶠ d : ℕ in atTop, IsIntrinsicLaw d t (coneWeights d t))
    {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun d : ℕ => (statDimension d t - (j d:ℝ))/(d:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun d => Complex.exp (↑(u * (j d / (d:ℝ))) * Complex.I) *
      degreeTransform d t (steinerPoint u d)) atTop
        (𝓝 (charFun (gaussianReal (-x) sigmaSq.toNNReal) u)) := by
  have he := deformed_energy_moments_of_limits t hslope (GOE_energy_moments_of_initial hi).2
  have hv := intrinsic_variance_limit_of_law t hw he
  let C (d : ℕ) := Complex.exp (statDimension d t *
    (steinerExponent (steinerPoint u d) - steinerPoint u d))
  let G := charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) (-u)
  have hphase : Tendsto (fun d => energyPhase t u d * (degreeTransform d t (steinerPoint u d)
      * C d)) atTop (𝓝 G) := by
    apply (energyPhase_limit hi t u hslope).congr_dist
    refine (tendsto_zero_iff_norm_tendsto_zero.mp (steiner_compare_limit t u hw hv)).congr
      fun d => ?_
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    simp only [energyPhase, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, Real.exp_zero, one_mul]
    rfl
  have hshift : Tendsto (fun d : ℕ => (j d / (d:ℝ)) - (haarCenter d / d + -kappa*t))
      atTop (𝓝 (-x)) := by
    have h := (he.1.sub hj).sub_const (-kappa*t)
    rw [show -kappa*t-x- -kappa*t = -x by ring] at h
    exact h.congr (fun _ => by ring)
  have hshift' := ((tendsto_ofReal_iff.mpr (hshift.const_mul u)).mul_const Complex.I).cexp
  have hC : Tendsto C atTop (𝓝 (Complex.exp (-(u:ℂ)^2 / 4))) := steiner_correction_phase t u he.1
  have hlim := hshift'.mul (hphase.div hC (Complex.exp_ne_zero _))
  have heq : Complex.exp (↑(u * -x) * Complex.I) * (G / Complex.exp (-(u:ℂ)^2 / 4)) =
      charFun (gaussianReal (-x) sigmaSq.toNNReal) u := by
    have hpos : 0 ≤ sigmaSq + 1/2 := by linarith [sigmaSq_pos]
    unfold G
    rw [charFun_gaussianReal, charFun_gaussianReal, Real.coe_toNNReal _ hpos,
      Real.coe_toNNReal _ sigmaSq_pos.le, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq] at hlim
  refine hlim.congr fun d => ?_
  have hc : C d ≠ 0 := Complex.exp_ne_zero _
  rw [Pi.div_apply, ← mul_assoc, mul_div_cancel_right₀ _ hc, ← mul_assoc, energyPhase, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private def reflectedLaw (d : ℕ) (t : ℝ) (k : ℕ) : Measure ℝ := by
  classical
  exact if IsIntrinsicLaw d t (coneWeights d t) then
    ∑ j : Degree d, ENNReal.ofReal (coneWeights d t j) • Measure.dirac (((k:ℝ)-j.val)/d)
  else Measure.dirac 0

private def reflectedDegree (d : ℕ) (t : ℝ) (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨reflectedLaw d t k, by
    constructor
    unfold reflectedLaw
    split_ifs with h
    · simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => h.1 j), h.2.1, ENNReal.ofReal_one]
    · simp⟩

private lemma reflectedDegree_charFun {d : ℕ} {t : ℝ} (k : ℕ) (u : ℝ)
    (hw : IsIntrinsicLaw d t (coneWeights d t)) :
    charFun (reflectedDegree d t k : Measure ℝ) u =
      Complex.exp (↑(u * (k / (d:ℝ))) * Complex.I) * degreeTransform d t (steinerPoint u d) := by
  change charFun (reflectedLaw d t k) u = _
  rw [charFun_apply_real, reflectedLaw, ite_eq_left hw]
  rw [integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    degreeTransform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw.1 j), Complex.real_smul,
    mul_left_comm (Complex.exp _), ← Complex.exp_add]
  unfold steinerPoint
  congr 2
  push_cast
  ring

private lemma reflectedDegree_Iic {d : ℕ} {t : ℝ} (hd : 0 < d) (k : ℕ)
    (hw : IsIntrinsicLaw d t (coneWeights d t)) :
    (reflectedDegree d t k : Measure ℝ).real (Iic 0) = intrinsicTail d t k := by
  change (reflectedLaw d t k).real (Iic 0) = _
  rw [Measure.real, reflectedLaw, ite_eq_left hw]
  rw [sum_apply, ENNReal.toReal_sum (fun j _ => by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), intrinsicTail]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : (0 : ℝ) < d := by positivity
  have hm : ((k:ℝ)-j.val)/d ∈ Iic (0:ℝ) ↔ k ≤ j.val := by
    rw [mem_Iic, div_le_iff₀ hp, zero_mul, sub_nonpos, Nat.cast_le]
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator]
  by_cases h : k ≤ j.val <;> simp [hm, h, ENNReal.toReal_ofReal (hw.1 j)]

private lemma limiting_degree_cdf (x : ℝ) :
    (gaussianReal (-x) sigmaSq.toNNReal).real (Iic 0) = Phi (x/sigma) := by
  have heq : gaussianReal (-x) sigmaSq.toNNReal =
      ((gaussianReal 0 1).map (fun y : ℝ => sigma * y)).map (fun y : ℝ => -x + y) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    have he : sigmaSq.toNNReal = NNReal.mk (sigma^2) (sq_nonneg _) := by
      ext
      exact (Real.coe_toNNReal _ sigmaSq_pos.le).trans (Real.sq_sqrt sigmaSq_pos.le).symm
    rw [he]
  rw [heq, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.preimage (by fun_prop)),
    Phi, cdf_eq_real]
  congr 1
  ext y
  change -x + sigma*y ≤ 0 ↔ y ≤ x/sigma
  rw [le_div_iff₀ sigma_pos, mul_comm y]
  constructor <;> intro h <;> linarith

/-- Intrinsic-volume CLT from the ordinary energy CLT, the mean-square deformation slope,
and the real Laplace identity. Reflecting the degree about the varying integer cutoff
turns the moving upper tail into a fixed closed half-line. -/
theorem intrinsic_tail_CLT_of_initial (hi : InitialEnergyCLT)
    (hslope : Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2 ∂rowNoiseLaw d) atTop (𝓝 0))
    (t : ℝ) (hw : ∀ᶠ d : ℕ in atTop, IsIntrinsicLaw d t (coneWeights d t))
    {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun d : ℕ => (statDimension d t - (j d:ℝ))/(d:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun d => intrinsicTail d t (j d)) atTop (𝓝 (Phi (x/sigma))) := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal (-x) sigmaSq.toNNReal, inferInstance⟩
  have hweak : Tendsto (fun d => reflectedDegree d t (j d)) atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    refine (intrinsic_char_limit hi t u hslope hw hj).congr' ?_
    filter_upwards [hw] with d h using (reflectedDegree_charFun (j d) u h).symm
  let : NullSingletonClass (gaussianReal (-x) sigmaSq.toNNReal) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr sigmaSq_pos).ne'
  have hb : (ν : Measure ℝ) (frontier (Iic 0)) = 0 := by
    rw [frontier_Iic]
    exact measure_singleton (μ := gaussianReal (-x) sigmaSq.toNNReal) _
  have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hb
  have hreal : Tendsto (fun d => (reflectedDegree d t (j d) : Measure ℝ).real (Iic 0))
      atTop (𝓝 ((gaussianReal (-x) sigmaSq.toNNReal).real (Iic 0))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hprob
  rw [limiting_degree_cdf] at hreal
  refine hreal.congr' ?_
  filter_upwards [hw, eventually_gt_atTop (0 : ℕ)] with d h hd using reflectedDegree_Iic hd (j d) h

end EllipsoidFitting.CriticalCLT
