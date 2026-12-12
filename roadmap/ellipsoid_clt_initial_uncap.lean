import roadmap.ellipsoid_clt_pilot_law
import tighter.gaussian_opnorm

/-!
# Removing the cap in the initial energy CLT

The capped projection agrees with the ordinary positive part except with
exponentially small probability. This gives an equivalence of the initial
characteristic-function estimate and the ordinary Gaussian PSD projection CLT.

The key deterministic inequality is ‖P‖² ≤ ‖H‖op tr P for P the positive part
of H. We tighten the finite-net Slepian bound to 1.5√d and use Gaussian
concentration for ‖P‖. This avoids a separate semicircle estimate for tr P.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology

namespace EllipsoidFitting.CriticalCLT
open EllipsoidFitting.TighterWindow

/-! ## The spectral comparison -/

private lemma initial_cap_arith {D r t e : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = D)
    (hl : 12 / 25 * D ≤ e) (h : e ^ 2 ≤ 3 / 2 * r * t) :
    D * (3 / 2 * r) ≤ 10 * t := by
  have hs : (12 / 25 * D)^2 ≤ e^2 :=
    pow_le_pow_left₀ (by rw [← hr2]; positivity) hl 2
  apply le_of_mul_le_mul_left _ hr
  calc
    r * (D * (3 / 2 * r)) = 3 / 2 * D^2 := by rw [← hr2]; ring
    _ ≤ r * (10 * t) := by nlinarith [sq_nonneg D]

private lemma positive_cap {d : ℕ} (hd : 0 < d) (g : MatE d)
    (hop : OpBound (symPart (toMat g)) (3 / 2 * Real.sqrt d))
    (hlarge : 12 / 25 * d ≤ coneSup g) :
    InSectionCone (0 : Fin 0 → Fin d → ℝ) 0
      (TighterWindow.posPart (symPart_isHermitian (toMat g))) := by
  let hS := symPart_isHermitian (toMat g)
  let p := fun i => max (hS.eigenvalues i) 0
  let P := specMat hS p
  have hP : P.PosSemidef := posSemidef_iff_loewnerLB_zero.mpr
    (loewnerLB_specMat hS fun i => le_max_right _ _)
  have hup (i) : p i ≤ 3 / 2 * Real.sqrt d := by
    obtain ⟨e1,e2⟩ := eigenvalue_eq_quad hS i
    have hi := hop ⇑(hS.eigenvectorBasis i)
    rw [e2, mul_one, ← e1] at hi
    exact max_le ((le_abs_self _).trans hi) (by positivity)
  have hE : coneSup g ^ 2 ≤ 3 / 2 * Real.sqrt d * P.trace := by
    rw [coneSup_eq_posPart, Real.sq_sqrt (frobInner_self_nonneg _)]
    change frobInner (specMat hS p) (specMat hS p) ≤ _
    rw [frobInner_specMat, trace_specMat, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hup i) (le_max_right _ _)
  have hc := initial_cap_arith (Real.sqrt_pos.mpr (by exact_mod_cast hd : (0:ℝ) < d))
    (Real.sq_sqrt (Nat.cast_nonneg d)) hlarge hE
  refine ⟨hP, ?_, fun i => Fin.elim0 i⟩
  have hB (i) : 0 ≤ 10 * P.trace - (d:ℝ) * p i :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hup i) (Nat.cast_nonneg d)).trans hc)
  have hb := posSemidef_iff_loewnerLB_zero.mpr (loewnerLB_specMat hS hB)
  have h1 (a : ℝ) : specMat hS (fun _ => a) = a • (1 : Mat d) := by
    simpa [specMat] using specMat_add_const hS (fun _ => 0) a
  rwa [specMat_sub, h1, specMat_smul] at hb

/-- At a probe with ordinary PSD projection large in Frobenius norm and small
in operator norm, the cap is inactive.
Paper: Successive sections, Section 5. -/
theorem initial_energy_exact {d : ℕ} (hd : 0 < d) (g : MatE d)
    (hop : OpBound (symPart (toMat g)) (3 / 2 * Real.sqrt d))
    (hlarge : 12 / 25 * d ≤ coneSup g) :
    prefixEnergy (0 : Fin 0 → Fin d → ℝ) 0 (symPart (toMat g)) = coneSup g ^ 2 := by
  let hS := symPart_isHermitian (toMat g)
  let p := fun i => max (hS.eigenvalues i) 0
  let q := fun i => max (-hS.eigenvalues i) 0
  let P := specMat hS p
  let Q := specMat hS q
  have he : symPart (toMat g) = P - Q := by
    have hdiff : (fun i => p i - q i) = hS.eigenvalues := by
      funext i
      unfold p q
      rcases le_total 0 (hS.eigenvalues i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    unfold P Q
    rw [← specMat_sub, hdiff]
    exact eq_specMat_eigenvalues hS
  have hqp : frobInner Q P = 0 := by
    rw [frobInner_specMat]
    apply Finset.sum_eq_zero
    intro i _
    rcases le_total 0 (hS.eigenvalues i) with hi | hi
    · simp [q, neg_nonpos.mpr hi]
    · simp [p, hi]
  rw [coneSup_eq_posPart, Real.sq_sqrt (frobInner_self_nonneg _)]
  change _ = frobInner P P
  rw [prefixEnergy, he]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨P, positive_cap hd g hop hlarge, ?_⟩
    rw [frobInner_sub_left, hqp]
    ring
  · rintro _ ⟨X,hX,rfl⟩
    have hx : 0 ≤ frobInner Q X := frobInner_specMat_nonneg hS (fun _ => le_max_right _ _) hX.1
    have h := frobInner_self_nonneg (X-P)
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_comm X P] at h
    rw [frobInner_sub_left]
    linarith

/-! ## Tight operator tail and lower tail of the ordinary projection -/

open Real

/-- Slepian comparison on a finer finite net than in
`TighterWindow.opNormTail_holds`. The two deviations and the mesh must
be small enough for the constant 3/2 needed by the cap. -/
theorem initial_probe_op_tail (d : ℕ) :
    stdGaussian (MatE d) {g | ¬ OpBound (symPart (toMat g)) (3 / 2 * Real.sqrt d)} ≤
      ENNReal.ofReal (6 * Real.exp (-(d / 12500 : ℝ))) := by
  set r := Real.sqrt d
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  set ε : ℝ := 1 / 100
  obtain ⟨m, v, hv, hnet⟩ := exists_net d (ε := ε) (by norm_num)
  set t := 1 / 50 * r
  let t₀ := t
  set c' := Real.sqrt 2 * (r + t) + t₀
  have hs2 : Real.sqrt 2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc' : c' / (1 - 2 * ε) ≤ 3 / 2 * r := by
    rw [div_le_iff₀ (by norm_num)]
    simp only [c', t₀, t, ε]
    nlinarith [Real.sqrt_nonneg 2]
  -- the bad set in `y`-coordinates
  set Bad := {g : MatE d | ¬ OpBound (symPart (toMat g)) (3 / 2 * r)}
  have hBad : MeasurableSet Bad := (isClosed_opBound _).measurableSet.compl
  have hsub : embedMat ⁻¹' Bad ⊆
      {y | ∃ j, Real.sqrt 2 * (r + t) + t₀ ≤ 1 * quadNet (v j) y} ∪
        {y | ∃ j, Real.sqrt 2 * (r + t) + t₀ ≤ (-1) * quadNet (v j) y} := by
    intro y hy
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hno
    apply hy
    have hS : (symPart (toMat (embedMat y))).IsSymm :=
      (isHermitian_iff_isSymm).mp (symPart_isHermitian _)
    refine opBound_mono (opBound_of_net hS v hv (ε := ε) (c := c') (by norm_num) (by norm_num)
      hnet fun j => ?_) hc'
    have hq : v j ⬝ᵥ (symPart (toMat (embedMat y)) *ᵥ v j) = quadNet (v j) y := by
      simp only [quadNet, symPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul]
      rw [show v j ⬝ᵥ ((toMat (embedMat y))ᵀ *ᵥ v j) = v j ⬝ᵥ (toMat (embedMat y) *ᵥ v j) by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]]
      ring
    rw [hq, abs_le]
    have h1 := hno.1 j
    have h2 := hno.2 j
    constructor <;> linarith
  have hσ1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσ2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have ht : 0 ≤ t := by positivity
  have ht₀ : 0 ≤ t₀ := by positivity
  have hside1 := net_side_tail v hv hσ1 ht ht₀
  have hside2 := net_side_tail v hv hσ2 ht ht₀
  have he1 : exp (-(t ^ 2 / 2)) ≤ exp (-(d / 12500 : ℝ)) := by
    apply exp_le_exp.mpr
    unfold t
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have he2 : exp (-(2 * t₀ ^ 2 / (π ^ 2 * 1 ^ 2))) ≤ exp (-(d / 12500 : ℝ)) := by
    apply exp_le_exp.mpr
    rw [neg_le_neg_iff, one_pow, mul_one, le_div_iff₀ (by positivity : 0 < π ^ 2)]
    unfold t₀ t
    nlinarith [mul_le_mul_of_nonneg_left pi_sq_lt_ten.le (Nat.cast_nonneg (α := ℝ) d)]
  rw [← stdGaussianPi_map_embedMat, Measure.map_apply measurable_embedMat hBad]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hside1 hside2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

private theorem initial_probe_small {d : ℕ} (hd : 50 ≤ d) :
    stdGaussian (MatE d) {g | coneSup g < 12 / 25 * d} ≤
      ENNReal.ofReal (2 * Real.exp (-(d / 12500 : ℝ))) := by
  have hd' : (50 : ℝ) ≤ d := by exact_mod_cast hd
  have h := concentration_matE (coneSup_lipschitz (d := d))
    (show 0 ≤ (d:ℝ) / 100 by positivity)
  refine (measure_mono ?_).trans (h.trans <| ENNReal.ofReal_le_ofReal ?_)
  · intro g hg
    change coneSup g < 12 / 25 * d at hg
    refine le_trans ?_ (neg_le_abs (coneSup g - ∫ y, coneSup y ∂stdGaussian (MatE d)))
    linarith [mean_coneSup_ge (d := d) (by omega)]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    rw [neg_le_neg_iff, one_pow, mul_one, le_div_iff₀ (by positivity : 0 < π ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left pi_sq_lt_ten.le (Nat.cast_nonneg (α := ℝ) d)]

/-! ## Transport to the pilot probe -/

/-- Array of Gaussian coordinates in the Euclidean space of all matrices. -/
def initialProbe {d : ℕ} (z : RowNoise d) : MatE d := toLp 2 fun p => z.2.2 p.1 p.2

theorem initialProbe_preserving (d : ℕ) :
    MeasurePreserving (@initialProbe d) (rowNoiseLaw d) (stdGaussian (MatE d)) := by
  let μ := Measure.pi fun _ : Fin d => standardPointLaw d
  let e (g : Fin d → Fin d → ℝ) : MatE d := toLp 2 fun p => g p.1 p.2
  have hmat : MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d) μ :=
    (measurePreserving_snd (μ := standardPointLaw d)).comp
      (measurePreserving_snd (μ := standardPointLaw d))
  have he : Measurable e := by unfold e; fun_prop
  have hcurry : (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1).map
      (MeasurableEquiv.curry (Fin d) (Fin d) ℝ) = μ := by
    have h := Measure.infinitePi_map_curry
      (fun (_ : Fin d) (_ : Fin d) => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have heq : μ.map e = stdGaussian (MatE d) := by
    rw [← hcurry, Measure.map_map he (MeasurableEquiv.curry (Fin d) (Fin d) ℝ).measurable]
    exact map_pi_eq_stdGaussian
  exact (show MeasurePreserving e μ (stdGaussian (MatE d)) from ⟨he, heq⟩).comp hmat

/-- Exponential exception bound for equality of the capped and uncapped energies.
Paper: Successive sections, Section 5. -/
theorem initial_uncap_tail {d : ℕ} (hd : 50 ≤ d) :
    (rowNoiseLaw d).real {z |
      prefixEnergy (0 : Fin 0 → Fin d → ℝ) 0 (canonicalGaussian z.2.2) ≠
        coneSup (initialProbe z) ^ 2} ≤ 8 * exp (-(d / 12500 : ℝ)) := by
  let B := {g : MatE d | ¬ OpBound (symPart (toMat g)) (3 / 2 * Real.sqrt d)} ∪
    {g : MatE d | coneSup g < 12 / 25 * d}
  have hB : MeasurableSet B :=
    (isClosed_opBound _).measurableSet.compl.union
      (measurableSet_lt continuous_coneSup.measurable measurable_const)
  have hsmall : stdGaussian (MatE d) B ≤ ENNReal.ofReal (8 * exp (-(d / 12500 : ℝ))) := by
    refine (measure_union_le _ _).trans ((add_le_add (initial_probe_op_tail d)
      (initial_probe_small hd)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans (measureReal_mono (s₂ := initialProbe ⁻¹' B) ?_) ?_
  · intro z hz
    by_contra h
    change initialProbe z ∉ B at h
    simp only [B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at h
    apply hz
    rw [show canonicalGaussian z.2.2 = symPart (toMat (initialProbe z)) by
      simp only [canonicalGaussian, symPart, one_div]; rfl]
    exact initial_energy_exact (by omega) _ h.1 h.2
  · rw [(initialProbe_preserving d).measureReal_preimage hB.nullMeasurableSet]
    simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ 8 * exp (-(d / 12500 : ℝ)))]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall

/-! ## Characteristic functions -/

/-- Standardized projection energy of a symmetric Gaussian onto the PSD cone. -/
def goeProjectionFluctuation (d : ℕ) (g : MatE d) : ℝ :=
  (coneSup g ^ 2 - haarCenter d) / d

private theorem continuous_goeProjectionFluctuation (d : ℕ) :
    Continuous (goeProjectionFluctuation d) := by
  unfold goeProjectionFluctuation
  exact ((continuous_coneSup.pow 2).sub continuous_const).div_const _

private theorem uncap_phase_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (t : ℝ) :
    ‖(∫ p, Complex.exp (↑(t * X p) * Complex.I) ∂μ) -
      ∫ p, Complex.exp (↑(t * Y p) * Complex.I) ∂μ‖ ≤ 2 * μ.real {p | X p ≠ Y p} := by
  let B := {p | X p ≠ Y p}
  have hB : MeasurableSet B := (measurableSet_eq_fun hX hY).compl
  have hi (Z : Ω → ℝ) (hZ : Measurable Z) :
      Integrable (fun p => Complex.exp (↑(t * Z p) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [← integral_sub (hi X hX) (hi Y hY)]
  refine (norm_integral_le_of_norm_le
    ((integrable_const (μ := μ) (2 : ℝ)).indicator hB) (.of_forall fun p => ?_)).trans_eq ?_
  · by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp]
      exact (norm_sub_le _ _).trans (by simp only [Complex.norm_exp_ofReal_mul_I]; norm_num)
    · have he : X p = Y p := not_ne_iff.mp hp
      simp [Set.indicator_of_notMem hp, he]
  · rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]

private theorem phase_scale {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) (u b r : ℝ) :
    charFun (μ.map fun z => (Y z - b) / r) u =
      Complex.exp (↑(u * ((0 - b) / r)) * Complex.I) *
        ∫ z, Complex.exp (↑((u / r) * Y z) * Complex.I) ∂μ := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  congr with z
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_dist {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (u b r a : ℝ)
    (he : μ.real {z | X z ≠ Y z} ≤ 8 * a) :
    dist (Complex.exp (↑(u * ((0 - b) / r)) * Complex.I) *
      ∫ z, Complex.exp (↑((u / r) * X z) * Complex.I) ∂μ)
      (charFun (μ.map fun z => (Y z - b) / r) u) ≤ 16 * a := by
  rw [dist_eq_norm, phase_scale hY, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (uncap_phase_bound μ hX hY (u / r)).trans (by linarith)

private theorem initial_probe_map (d : ℕ) :
    (stdGaussian (MatE d)).map (goeProjectionFluctuation d) =
      (rowNoiseLaw d).map (fun z => (coneSup (initialProbe z) ^ 2 - haarCenter d) / d) := by
  rw [← (initialProbe_preserving d).map_eq,
    Measure.map_map (continuous_goeProjectionFluctuation d).measurable
      (initialProbe_preserving d).measurable]
  rfl

private theorem measurable_initial_first (d : ℕ) :
    Measurable (fun z : RowNoise d =>
      prefixEnergy (0 : Fin 0 → Fin d → ℝ) 0 (canonicalGaussian z.2.2)) := by
  have h := (measurable_prefixIntegrand d 0 0).comp
    (show Measurable (fun z : RowNoise d => ((0 : Fin 0 → Fin d → ℝ), z)) by fun_prop)
  simp only [Function.comp_def] at h
  exact h

private theorem measurable_initial_second (d : ℕ) :
    Measurable (fun z : RowNoise d => coneSup (initialProbe z) ^ 2) :=
  (continuous_coneSup.measurable.comp (initialProbe_preserving d).measurable).pow_const 2

/-- The characteristic function error from removing the initial cap is
exponentially small, uniformly in frequency.
Paper: Successive sections, Section 5. -/
theorem initial_char_error {d : ℕ} (hd : 50 ≤ d) (u : ℝ) :
    dist (Complex.exp (↑(u * ((0 - haarCenter d) / d)) * Complex.I) * initialChar d u)
      (charFun ((stdGaussian (MatE d)).map (goeProjectionFluctuation d)) u)
        ≤ 16 * exp (-(d / 12500 : ℝ)) := by
  have h := phase_dist (rowNoiseLaw d) (measurable_initial_first d)
    (measurable_initial_second d) u (haarCenter d) d (exp (-(d / 12500 : ℝ))) (initial_uncap_tail hd)
  rw [initial_probe_map, initialChar, energyChar]
  exact h

/-- The remaining initial estimate is exactly the ordinary GOE energy CLT,
centered at d(d+1)/4 and with Gaussian probe variance included.
Paper: Successive sections, Section 7. -/
theorem initialEnergyCLT_iff_goe :
    InitialEnergyCLT ↔ TendstoInDistribution goeProjectionFluctuation atTop id
      (fun d => stdGaussian (MatE d)) (gaussianReal 0 (sigmaSq + 1/2).toNNReal) := by
  rw [tendstoInDistribution_iff_tendsto_charFun
    (fun d => (continuous_goeProjectionFluctuation d).measurable.aemeasurable)
    measurable_id.aemeasurable, Measure.map_id]
  have hdist (u : ℝ) : Tendsto (fun d : ℕ =>
      dist (Complex.exp (↑(u * ((0 - haarCenter d) / d)) * Complex.I) * initialChar d u)
        (charFun ((stdGaussian (MatE d)).map (goeProjectionFluctuation d)) u)) atTop (𝓝 0) := by
    have hzero := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 12500))
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop 50).mono fun _ hd => initial_char_error hd u)
    simpa only [Function.comp_def, mul_zero] using hzero.const_mul (16 : ℝ)
  constructor
  · exact fun h u => (h u).congr_dist (hdist u)
  · intro h u
    exact (h u).congr_dist (by simpa only [dist_comm] using hdist u)

/-! ## Linearizing the energy into a 1-Lipschitz statistic -/

/-- Fluctuation of the Gaussian support of the PSD ball. Its centering accounts
for both the d² and d terms in the statistical dimension. -/
def goeSupportFluctuation (d : ℕ) (g : MatE d) : ℝ := coneSup g - d / 2 - 1 / 4

theorem goeSupport_lipschitz (d : ℕ) : LipschitzWith 1 (goeSupportFluctuation d) := by
  refine LipschitzWith.of_dist_le_mul fun g g' => ?_
  simpa only [goeSupportFluctuation, dist_sub_right] using
    (coneSup_lipschitz (d := d)).dist_le_mul g g'

private theorem coneSup_deviation_integral (d : ℕ) :
    (∫ g : MatE d, (coneSup g - d / 2)^2 ∂stdGaussian (MatE d)) =
      d * (d / 2 + 1 / 4 - ∫ g, coneSup g ∂stdGaussian (MatE d)) := by
  have he : (fun g : MatE d => (coneSup g - d / 2)^2) =
      fun g => coneSup g ^ 2 - d * coneSup g + ((d:ℝ) / 2)^2 := by funext g; ring
  have hi : Integrable (fun g : MatE d => coneSup g ^ 2 - d * coneSup g)
      (stdGaussian (MatE d)) := integrable_coneSup_sq.sub (integrable_coneSup.const_mul (d:ℝ))
  rw [he, integral_add hi
    (integrable_const _), integral_sub integrable_coneSup_sq (integrable_coneSup.const_mul _),
    integral_const_mul, integral_const, integral_coneSup_sq, probReal_univ, one_smul, muD]
  ring

/-- Uniform second-moment control for the support centered at d/2. -/
theorem coneSup_deviation_bound {d : ℕ} (hd : 10 ≤ d) :
    (∫ g : MatE d, (coneSup g - d / 2)^2 ∂stdGaussian (MatE d)) ≤ 11 / 4 := by
  let m := ∫ g, coneSup g ∂stdGaussian (MatE d)
  have hl : (d:ℝ)/2 - 1/2 ≤ m := mean_coneSup_ge hd
  have hu : m ≤ d / 2 + 1/4 := by
    have h : 0 ≤ ∫ g : MatE d, (coneSup g - d / 2)^2 ∂stdGaussian (MatE d) :=
      integral_nonneg fun _ => sq_nonneg _
    rw [coneSup_deviation_integral] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by exact_mod_cast (by omega : 0 < d)))
  have hm : muD d - 5/2 ≤ m^2 := by
    simpa only [integral_coneSup_sq] using sq_mean_ge_matE (coneSup_lipschitz (d := d))
  rw [coneSup_deviation_integral]
  change (d:ℝ) * (d / 2 + 1/4 - m) ≤ 11 / 4
  unfold muD at hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ (d:ℝ) / 2 + 1/2 - m by linarith)]

/-- The 1/4 offset in the support has a quantitative bias estimate. -/
theorem goeSupport_mean_error {d : ℕ} (hd : 10 ≤ d) :
    |(∫ g, coneSup g ∂stdGaussian (MatE d)) - (d / 2 + 1 / 4)| ≤ (11 / 4) / d := by
  have h := coneSup_deviation_bound hd
  have hn : 0 ≤ ∫ g : MatE d, (coneSup g - d / 2)^2 ∂stdGaussian (MatE d) :=
    integral_nonneg fun _ => sq_nonneg _
  rw [coneSup_deviation_integral] at h hn
  have hp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [abs_sub_comm, abs_of_nonneg (nonneg_of_mul_nonneg_right hn hp), le_div_iff₀ hp, mul_comm]
  exact h

/-- Explicit L¹ error for replacing the quadratic statistic by the support. -/
theorem goeSupport_linearization {d : ℕ} (hd : 10 ≤ d) :
    (∫ g, |goeProjectionFluctuation d g - goeSupportFluctuation d g| ∂stdGaussian (MatE d))
      ≤ (11 / 4) / d := by
  have hp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he : (fun g => |goeProjectionFluctuation d g - goeSupportFluctuation d g|) =
      fun g => (coneSup g - d / 2)^2 / (d : ℝ) := by
    funext g
    rw [show goeProjectionFluctuation d g - goeSupportFluctuation d g =
        (coneSup g - d / 2)^2 / (d : ℝ) by
      unfold goeProjectionFluctuation goeSupportFluctuation haarCenter
      field_simp
      ring]
    exact abs_of_nonneg (by positivity)
  rw [he, integral_div]
  exact div_le_div_of_nonneg_right (coneSup_deviation_bound hd) hp.le

private theorem char_dist_of_integrable_difference {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (fun z => |X z - Y z|) μ) (t : ℝ) :
    dist (charFun (μ.map X) t) (charFun (μ.map Y) t) ≤ |t| * ∫ z, |X z - Y z| ∂μ := by
  have he (x y : ℝ) : ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤
      |x - y| := by
    have hx : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
        (Complex.exp (Complex.I * ↑(x - y)) - 1) * Complex.exp (y * Complex.I) := by
      rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
      ring_nf
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hphase (Z : Ω → ℝ) (hZ : Measurable Z) :
      Integrable (fun z => Complex.exp (↑(t * Z z) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [dist_eq_norm, charFun_apply_real, charFun_apply_real,
    integral_map hX.aemeasurable (by fun_prop), integral_map hY.aemeasurable (by fun_prop)]
  simp only [← Complex.ofReal_mul]
  rw [← integral_sub (hphase X hX) (hphase Y hY), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul |t|) (.of_forall fun z => ?_)
  exact (he (t * X z) (t * Y z)).trans_eq (by rw [← mul_sub, abs_mul])

/-- Equivalent proof target on the globally 1-Lipschitz support function. -/
theorem initialEnergyCLT_iff_goeSupport :
    InitialEnergyCLT ↔ TendstoInDistribution goeSupportFluctuation atTop id
      (fun d => stdGaussian (MatE d)) (gaussianReal 0 (sigmaSq + 1/2).toNNReal) := by
  have hm (d : ℕ) := (goeSupport_lipschitz d).continuous.measurable
  rw [initialEnergyCLT_iff_goe, tendstoInDistribution_iff_tendsto_charFun
    (fun d => (continuous_goeProjectionFluctuation d).measurable.aemeasurable)
    measurable_id.aemeasurable, tendstoInDistribution_iff_tendsto_charFun
      (fun d => (hm d).aemeasurable) measurable_id.aemeasurable]
  have hdist (u : ℝ) : Tendsto (fun d : ℕ =>
      dist (charFun ((stdGaussian (MatE d)).map (goeProjectionFluctuation d)) u)
        (charFun ((stdGaussian (MatE d)).map (goeSupportFluctuation d)) u)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun d : ℕ => (11 / 4 : ℝ) / d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (g := fun d : ℕ => |u| * ((11 / 4 : ℝ) / d)) ?_ (by simpa using hzero.const_mul |u|)
    filter_upwards [eventually_ge_atTop 10] with d hd
    have hi : Integrable (fun z => |goeProjectionFluctuation d z - goeSupportFluctuation d z|)
        (stdGaussian (MatE d)) :=
      (((integrable_coneSup_sq.sub (integrable_const (haarCenter d))).div_const (d:ℝ)).sub
        ((integrable_coneSup.sub (integrable_const ((d:ℝ)/2))).sub (integrable_const (1/4:ℝ)))).abs
    exact (char_dist_of_integrable_difference _ (continuous_goeProjectionFluctuation d).measurable
      (hm d) hi u).trans (mul_le_mul_of_nonneg_left (goeSupport_linearization hd) (abs_nonneg _))
  constructor
  · exact fun h u => (h u).congr_dist (hdist u)
  · intro h u
    exact (h u).congr_dist (by simpa only [dist_comm] using hdist u)

/-! ## Uniform exponential tails for the GOE variable -/

private lemma support_tail_arith {D x m t : ℝ} (hd : 10 ≤ D) (ht : 1 ≤ t)
    (hm : |m - (D / 2 + 1 / 4)| ≤ (11 / 4) / D)
    (hx : |x - m| < Real.sqrt t / 8) :
    |(x^2 - D * (D + 1) / 4) / D| < t := by
  have hp : 0 < D := by linarith
  have hr : 1 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    simpa using ht
  have hr' : Real.sqrt t ≤ t := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hm' := hm.trans (show (11 / 4) / D ≤ 11 / 40 by
    rw [div_le_iff₀ hp]; linarith)
  let y := x - D / 2
  have hy : |y| ≤ 2 / 3 * Real.sqrt t := by
    unfold y
    rw [abs_le] at hm' ⊢
    rw [abs_lt] at hx
    constructor <;> linarith
  have hy2 : y^2 ≤ 4 / 9 * t := by
    rw [← sq_abs y]
    refine (pow_le_pow_left₀ (abs_nonneg _) hy 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have he : (x^2 - D * (D + 1) / 4) / D = y - 1 / 4 + y^2 / D := by
    unfold y
    field_simp
    ring
  have hy3 : y ^ 2 / D ≤ t / 20 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ t)]
  rw [he, abs_lt]
  rw [abs_le] at hy
  constructor <;> linarith [show 0 ≤ y^2 / D by positivity]

/-- Uniform tail control for the standardized projection, including deviations
above the dimension. This bound can be used to pass moments to a weak limit. -/
theorem goeProjectionFluctuation_tail {d : ℕ} (hd : 10 ≤ d) {t : ℝ} (ht : 1 ≤ t) :
    stdGaussian (MatE d) {g | t ≤ |goeProjectionFluctuation d g|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t/320))) := by
  have ht' : 0 < t := by linarith
  have h := concentration_matE (coneSup_lipschitz (d := d))
    (show 0 ≤ Real.sqrt t / 8 by positivity)
  refine (measure_mono ?_).trans (h.trans <| ENNReal.ofReal_le_ofReal ?_)
  · intro g hg
    exact le_of_not_gt fun hx =>
      (support_tail_arith (by exact_mod_cast hd : (10:ℝ) ≤ d) ht
        (goeSupport_mean_error hd) hx).not_ge hg
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    rw [neg_le_neg_iff, one_pow, mul_one, le_div_iff₀ (by positivity : 0 < π ^ 2),
      div_pow, Real.sq_sqrt ht'.le]
    nlinarith [mul_le_mul_of_nonneg_left pi_sq_lt_ten.le ht'.le]

end EllipsoidFitting.CriticalCLT
