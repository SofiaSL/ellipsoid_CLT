import roadmap.ellipsoid_clt_coefficient
import roadmap.ellipsoid_clt_pilot_concentration

/-!
# The displacement of the rank-one pilot law

We compute the accumulated drift and prove the pilot law from two estimates
on Gaussian projection energy, one for the initial cone and one for the
effect of an extra equation before stopping. We deduce concentration around
the conditional mean from the same estimates and Gaussian Poincaré.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

/-! ## Stopped expectations -/

section Stopping

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The increment at index l contributes only while l is strictly before
the stopping index. On an early stop the two final values differ by at
most the diameter of the unit disk. -/
theorem stopped_expectation_sub_le {F : ℕ → Ω → ℂ} (hF : ∀ i, Integrable (F i) μ)
    (hB : ∀ i ω, ‖F i ω‖ ≤ 1) (j : ℕ) (τ : Ω → ℕ) (hτ : Measurable τ) :
    ‖(∫ ω, F j ω ∂μ) - (∫ ω, F 0 ω ∂μ)‖ ≤
      (∑ l ∈ Finset.range j, ‖∫ ω in {ω | l < τ ω}, F (l+1) ω - F l ω ∂μ‖) +
        2 * μ.real {ω | τ ω < j} := by
  let D := fun l : ℕ => {ω | l < τ ω}.indicator (fun ω => F (l+1) ω - F l ω)
  have hi (l : ℕ) : Integrable (D l) μ :=
    ((hF (l+1)).sub (hF l)).indicator (measurableSet_lt measurable_const hτ)
  let S := fun ω => ∑ l ∈ Finset.range j, D l ω
  have hS : Integrable S μ := integrable_finsetSum _ fun l _ => hi l
  have hs (ω : Ω) : S ω = F (min j (τ ω)) ω - F 0 ω := by
    have he (l : ℕ) : D l ω = F (min (l+1) (τ ω)) ω - F (min l (τ ω)) ω := by
      by_cases hl : l < τ ω
      · simp [D, hl, min_eq_left hl.le]
      · simp [D, hl, min_eq_right (le_of_not_gt hl), min_eq_right (show τ ω ≤ l+1 by omega)]
    simpa only [S, he, Nat.zero_min] using
      (Finset.sum_range_sub (fun l => F (min l (τ ω)) ω) j)
  have hsum : ‖∫ ω, S ω ∂μ‖ ≤
      ∑ l ∈ Finset.range j, ‖∫ ω in {ω | l < τ ω}, F (l+1) ω - F l ω ∂μ‖ := by
    unfold S
    rw [integral_finsetSum _ (fun l _ => hi l)]
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun l _ => le_of_eq
      (congrArg norm (integral_indicator (measurableSet_lt measurable_const hτ)))
  have hstop : MeasurableSet {ω | τ ω < j} := measurableSet_lt hτ measurable_const
  have herr : ‖∫ ω, F j ω - F 0 ω - S ω ∂μ‖ ≤ 2 * μ.real {ω | τ ω < j} := by
    refine (norm_integral_le_of_norm_le ((integrable_const (2 : ℝ)).indicator hstop)
      (.of_forall fun ω => ?_)).trans ?_
    · rw [hs, sub_sub_sub_cancel_right]
      by_cases hj : τ ω < j
      · simp only [Set.indicator_of_mem (show ω ∈ {ω | τ ω < j} from hj)]
        exact (norm_sub_le _ _).trans (by linarith [hB j ω, hB (min j (τ ω)) ω])
      · simp [hj, min_eq_left (le_of_not_gt hj)]
    · rw [integral_indicator hstop, setIntegral_const, smul_eq_mul, mul_comm]
  rw [integral_sub ((hF j).sub' (hF 0)) hS, integral_sub (hF j) (hF 0)] at herr
  exact (norm_le_norm_add_norm_sub' _ (∫ ω, S ω ∂μ)).trans (add_le_add hsum herr)

/-- Apply the stopped estimate after multiplying each phase by `a i`.
The recursion for `a` cancels the factor `b`. Replacing it by `c` costs
at most `‖c - b‖` per step. -/
theorem stopped_multiplier_sub_le {F : ℕ → Ω → ℂ} (hF : ∀ i, Integrable (F i) μ)
    (hB : ∀ i ω, ‖F i ω‖ ≤ 1) (j : ℕ) (τ : Ω → ℕ) (hτ : Measurable τ)
    (a : ℕ → ℂ) (b c : ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (he : ∀ i, a (i+1) * b = a i) :
    ‖a j * (∫ ω, F j ω ∂μ) - a 0 * (∫ ω, F 0 ω ∂μ)‖ ≤
      (∑ l ∈ Finset.range j, ‖∫ ω in {ω | l < τ ω}, F (l+1) ω - c * F l ω ∂μ‖) +
        (j : ℝ) * ‖c - b‖ + 2 * μ.real {ω | τ ω < j} := by
  have hb (i : ℕ) (ω : Ω) : ‖a i * F i ω‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hB i ω)
  have h := stopped_expectation_sub_le μ (fun i => (hF i).const_mul (a i)) hb j τ hτ
  rw [integral_const_mul, integral_const_mul] at h
  refine h.trans (add_le_add_left ?_ _)
  rw [show (j : ℝ) * ‖c - b‖ = ∑ _l ∈ Finset.range j, ‖c - b‖ by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  let ν := μ.restrict {ω | l < τ ω}
  have hi (i : ℕ) : Integrable (F i) ν := (hF i).integrableOn
  have hnorm : ‖∫ ω, F l ω ∂ν‖ ≤ 1 := by
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ {ω | l < τ ω})
      (fun ω _ => hB l ω)).trans ?_
    rw [one_mul]
    exact measureReal_le_one
  rw [integral_sub ((hi (l+1)).const_mul _) ((hi l).const_mul _),
    integral_sub (hi (l+1)) ((hi l).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, ← he l, mul_assoc, ← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans ?_
  rw [show (∫ ω, F (l+1) ω ∂ν) - b * (∫ ω, F l ω ∂ν) =
    ((∫ ω, F (l+1) ω ∂ν) - c * (∫ ω, F l ω ∂ν)) + (c - b) * (∫ ω, F l ω ∂ν) by ring]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hnorm

end Stopping

variable {m : ℕ → ℕ} {α : ℝ}

/-! ## Accumulated drift -/

/-- The fixed-level drift is multiplied by twice the pilot length in units of d².
Paper: Successive sections, Section 7. -/
theorem CriticalScale.pilotDrift_limit (hm : CriticalScale m α) :
    Tendsto (fun d => 2 * angularDrift * ((pilotCount d (m d) : ℝ) / (d : ℝ)^2))
      atTop (𝓝 kappaT) := by
  have h := hm.pilotCount_div_sq.const_mul (2 * angularDrift)
  rwa [show 2 * angularDrift * (1/4) = kappaT by rw [← angularDrift_half]; ring] at h

/-- The sign is fixed by measuring the surplus as dimension minus equations. -/
theorem CriticalScale.pilotSlack_limit (hm : CriticalScale m α) :
    Tendsto (fun d => (haarCenter d - (m d : ℝ)) / d -
      2 * angularDrift * ((pilotCount d (m d) : ℝ) / (d : ℝ)^2))
      atTop (𝓝 (α + sectionShift)) := by
  rw [sectionShift_eq, ← add_sub_assoc]
  exact hm.haar_slack.sub hm.pilotDrift_limit

/-! ## Projection energy at a prefix -/

/-- Conditional characteristic function of twice the variational energy F,
averaged over a fresh symmetric Gaussian probe. -/
def energyChar {d m : ℕ} (u : ℝ) (l : ℕ) (v : Fin m → Fin d → ℝ) : ℂ :=
  ∫ z : RowNoise d, Complex.exp
    (↑((u / (d : ℝ)) * prefixEnergy v l (canonicalGaussian z.2.2)) * Complex.I) ∂rowNoiseLaw d

theorem norm_energyChar_le {d m : ℕ} (u : ℝ) (l : ℕ) (v : Fin m → Fin d → ℝ) :
    ‖energyChar u l v‖ ≤ 1 := by
  unfold energyChar
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [Complex.norm_exp_ofReal_mul_I]
  simp

theorem integrable_energyChar (d m : ℕ) (u : ℝ) (l : ℕ) :
    Integrable (energyChar u l) (pilotLawMeasure d m) := by
  have h := (((measurable_prefixIntegrand d m l).const_mul (u / (d : ℝ))).complex_ofReal.mul_const
    Complex.I).cexp
  exact (integrable_const (1 : ℝ)).mono'
    (h.stronglyMeasurable.integral_prod_right' (ν := rowNoiseLaw d)).aestronglyMeasurable
    (.of_forall (norm_energyChar_le u l))

/-- With no equations the section depends only on the cap and dimension. -/
def initialChar (d : ℕ) (u : ℝ) : ℂ := energyChar u 0 (0 : Fin 0 → Fin d → ℝ)

theorem energyChar_zero {d m : ℕ} (u : ℝ) (v : Fin m → Fin d → ℝ) :
    energyChar u 0 v = initialChar d u := by
  simp [initialChar, energyChar, prefixEnergy, InSectionCone]

/-- The initial projection energy, in units of d, has the additional variance
1/2 from the Gaussian probe. This estimate includes removal of the initial cap.
Paper: Successive sections, Section 7. -/
def InitialEnergyCLT : Prop := ∀ u : ℝ,
  Tendsto (fun d : ℕ => Complex.exp (↑(u * ((0 - haarCenter d) / d)) * Complex.I) *
    initialChar d u) atTop (𝓝 (charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) u))

private theorem initial_gaussian_factor (u : ℝ) :
    charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) u =
      Complex.exp (↑(-(u^2) / 4 : ℝ)) * charFun (gaussianReal 0 1) (sigma * u) := by
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  rw [Real.coe_toNNReal _ (by linarith [sigmaSq_pos])]
  push_cast
  rw [mul_pow, ← Complex.ofReal_pow sigma, sigma_sq]
  ring

/-! ## Normalization of the recursion -/

/-- This factor cancels the one-step multiplier to second order and has modulus
at most one, even on exceptional histories. -/
private def pilotWeight (d : ℕ) (u : ℝ) (l : ℕ) : ℂ :=
  Complex.exp (Complex.ofReal (-(u^2) * ((l : ℝ) / (d : ℝ)^2)) +
    Complex.ofReal (u * (((l : ℝ) - haarCenter d) / d + 2 * angularDrift * ((l : ℝ) / (d : ℝ)^2))) *
      Complex.I)

private theorem norm_pilotWeight_le (d : ℕ) (u : ℝ) (l : ℕ) : ‖pilotWeight d u l‖ ≤ 1 := by
  rw [pilotWeight, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- The last block changes the phase when we use the surplus instead of
the full pilot dimension. -/
private def terminalFactor (d m : ℕ) (u : ℝ) : ℂ :=
  pilotWeight d u (pilotCount d m) *
    Complex.exp (↑(u * ((lastBlockSize d : ℝ) / d)) * Complex.I)

private theorem terminalFactor_limit (hm : CriticalScale m α) (u : ℝ) :
    Tendsto (fun d => terminalFactor d (m d) u) atTop
      (𝓝 (Complex.exp (↑(-(u^2) / 4 : ℝ) + ↑(-u * (α + sectionShift)) * Complex.I))) := by
  have hr := hm.pilotCount_div_sq.const_mul (-(u^2))
  rw [mul_one_div] at hr
  apply (hr.ofReal.add ((hm.pilotSlack_limit.const_mul (-u)).ofReal.mul_const Complex.I)).cexp.congr'
  filter_upwards [hm.eventually_lastBlockSize_le] with d hd
  rw [terminalFactor, pilotWeight, ← Complex.exp_add]
  congr 1
  unfold pilotCount
  rw [Nat.cast_sub hd]
  push_cast
  ring

private theorem pilotWeight_step (d : ℕ) (u : ℝ) (l : ℕ) :
    pilotWeight d u (l+1) * pilotMultiplier angularDrift u d = pilotWeight d u l := by
  rw [pilotWeight, pilotWeight, pilotMultiplier, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem pilotWeight_zero (d m : ℕ) (u : ℝ) :
    pilotWeight d u 0 * (∫ v, energyChar u 0 v ∂pilotLawMeasure d m) =
      Complex.exp (↑(u * ((0 - haarCenter d) / d)) * Complex.I) * initialChar d u := by
  simp_rw [energyChar_zero]
  simp [pilotWeight]

/-- The one-row recursion on histories before the first failed estimate.
The errors are integrated on those histories before taking absolute values.
Paper: Successive sections, Section 7. -/
def PilotStepEstimate (m : ℕ → ℕ) : Prop :=
  ∀ u : ℝ, ∃ τ : ∀ d, (Fin (m d) → Fin d → ℝ) → ℕ,
    (∀ d, Measurable (τ d)) ∧
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v | τ d v < pilotCount d (m d)})
      atTop (𝓝 0) ∧
    Tendsto (fun d => ∑ l ∈ Finset.range (pilotCount d (m d)),
      ‖∫ v in {v | l < τ d v}, energyChar u (l+1) v -
        rowMultiplier angularDrift u d * energyChar u l v ∂pilotLawMeasure d (m d)‖)
      atTop (𝓝 0)

private theorem multiplier_error_sum (hm : CriticalScale m α) (u : ℝ) :
    Tendsto (fun d => (pilotCount d (m d) : ℝ) *
      ‖rowMultiplier angularDrift u d - pilotMultiplier angularDrift u d‖) atTop (𝓝 0) := by
  have ht := hm.pilotCount_div_sq.mul (rowMultiplier_error angularDrift u)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

private theorem weighted_energy_limit (hm : CriticalScale m α) (h₀ : InitialEnergyCLT)
    (hstep : PilotStepEstimate m) (u : ℝ) :
    Tendsto (fun d => pilotWeight d u (pilotCount d (m d)) *
      ∫ v, energyChar u (pilotCount d (m d)) v ∂pilotLawMeasure d (m d))
      atTop (𝓝 (charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) u)) := by
  obtain ⟨τ, hτ, hbad, herr⟩ := hstep u
  have ht := (herr.add (multiplier_error_sum hm u)).add (hbad.const_mul 2)
  rw [mul_zero, add_zero, add_zero] at ht
  have hdiff : Tendsto (fun d => pilotWeight d u (pilotCount d (m d)) *
        (∫ v, energyChar u (pilotCount d (m d)) v ∂pilotLawMeasure d (m d)) -
      pilotWeight d u 0 * (∫ v, energyChar u 0 v ∂pilotLawMeasure d (m d))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) ht
    exact stopped_multiplier_sub_le _ (integrable_energyChar d (m d) u)
      (norm_energyChar_le u) _ _ (hτ d) _ _ _ (norm_pilotWeight_le d u) (pilotWeight_step d u)
  simp_rw [pilotWeight_zero] at hdiff
  simpa only [sub_add_cancel, zero_add] using hdiff.add (h₀ u)

/-- The positive quadratic term from the recursion cancels exactly the
variance contributed by the Gaussian probe.
Paper: Successive sections, Section 7. -/
private theorem unweight_limit (hm : CriticalScale m α) (u : ℝ) {F : ℕ → ℂ}
    (h : Tendsto (fun d => terminalFactor d (m d) u * F d) atTop
      (𝓝 (charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) u))) :
    Tendsto F atTop
      (𝓝 (Complex.exp (↑(u * (α + sectionShift)) * Complex.I) *
        charFun (gaussianReal 0 1) (sigma * u))) := by
  have ht := h.div
    (terminalFactor_limit hm u) (Complex.exp_ne_zero _)
  rw [initial_gaussian_factor, mul_div_right_comm, ← Complex.exp_sub,
    show (↑(-(u^2) / 4 : ℝ) : ℂ) -
        (↑(-(u^2) / 4 : ℝ) + ↑(-u * (α + sectionShift)) * Complex.I) =
        ↑(u * (α + sectionShift)) * Complex.I by push_cast; ring] at ht
  apply ht.congr
  intro d
  exact mul_div_cancel_left₀ _ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))

/-! ## Size of the Gaussian probe -/

private def probeSurplus {d m : ℕ} (p : (Fin m → Fin d → ℝ) × RowNoise d) : ℝ :=
  (pilotEnergy p.1 (canonicalGaussian p.2.2.2) - (lastBlockSize d : ℝ)) / d

private theorem measurable_probeSurplus (d m : ℕ) :
    Measurable (probeSurplus (d := d) (m := m)) :=
  ((measurable_prefixIntegrand d m (pilotCount d m)).sub_const _).div_const _

private theorem weighted_probe_char (d m : ℕ) (u : ℝ) :
    terminalFactor d m u *
      charFun (((pilotLawMeasure d m).prod (rowNoiseLaw d)).map probeSurplus) u =
    pilotWeight d u (pilotCount d m) *
      ∫ v, energyChar u (pilotCount d m) v ∂pilotLawMeasure d m := by
  have hi : Integrable (fun p => Complex.exp ((u : ℂ) * probeSurplus p * Complex.I))
      ((pilotLawMeasure d m).prod (rowNoiseLaw d)) := by
    have hm := measurable_probeSurplus d m
    refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun p => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, integral_map (measurable_probeSurplus d m).aemeasurable (by fun_prop),
    integral_prod _ hi, terminalFactor, mul_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  dsimp only
  rw [← integral_const_mul]
  unfold energyChar
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only [probeSurplus, pilotEnergy, pilotCount]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The energy itself has tight fluctuations about the reserved count on
scale d. In particular it is subquadratic, without any prior bound on the
mean dimension of the random section. -/
theorem subquadraticEnergy_of_step (hm : CriticalScale m α) (h₀ : InitialEnergyCLT)
    (hstep : PilotStepEstimate m) : SubquadraticEnergy m := by
  have ht := section_tails_of_char (fun d => (pilotLawMeasure d (m d)).prod (rowNoiseLaw d))
    (fun _ => probeSurplus) (fun _ => measurable_probeSurplus _ _) (α := α) (fun u => by
      apply unweight_limit hm u
      simp_rw [weighted_probe_char]
      exact weighted_energy_limit hm h₀ hstep u)
  intro η hη
  refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,
    fun b hb => ?_⟩
  have hPhi : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _
  obtain ⟨y, hy⟩ := (hPhi.eventually_lt_const hb).exists
  let t := α + sectionShift - y * sigma
  have hb' : sectionProfile (α - t) < b := by
    unfold sectionProfile profile
    rwa [show (α - t + sectionShift) / sigma = y from
      (div_eq_iff sigma_pos.ne').mpr (by unfold t; ring)]
  have htiny : Tendsto (fun d : ℕ => (lastBlockSize d : ℝ)/(d:ℝ)^2 + t / d)
      atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, add_zero] using
      lastBlockSize_div_sq.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul t)
  filter_upwards [htiny.eventually_lt_const hη, (ht t).eventually_lt_const hb',
    eventually_gt_atTop (0 : ℕ)] with d hsmall htail hd
  refine lt_of_le_of_lt (measureReal_mono ?_) htail
  intro p hp
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  change η * (d : ℝ)^2 < pilotEnergy p.1 (canonicalGaussian p.2.2.2) at hp
  change t ≤ (_ - _) / (d : ℝ)
  rw [le_div_iff₀ hd']
  field_simp at hsmall
  linarith

/-- Poincaré for the actual pilot cone and tightness of the probe suffice
to replace the probe by its conditional mean.
Paper: Successive sections, Section 7. -/
theorem pilotEnergyConcentration_of_step (hm : CriticalScale m α) (h₀ : InitialEnergyCLT)
    (hstep : PilotStepEstimate m) : PilotEnergyConcentration m :=
  pilotEnergyConcentration_of_variance (subquadraticEnergy_of_step hm h₀ hstep)
    (fun _ v => probe_variance_bound v)

/-! ## Removing the Gaussian probe -/

private theorem terminalFactor_mul (d m : ℕ) (u : ℝ) :
    terminalFactor d m u * pilotChar d m u = pilotWeight d u (pilotCount d m) *
      ∫ v, Complex.exp (↑((u/(d:ℝ)) * pilotDimension v) * Complex.I) ∂pilotLawMeasure d m := by
  rw [terminalFactor, pilotChar, mul_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  dsimp only
  rw [← Complex.exp_add, pilotSurplusRV]
  congr 1
  push_cast
  ring

private theorem weighted_surplus_limit (hm : CriticalScale m α) (h₀ : InitialEnergyCLT)
    (hstep : PilotStepEstimate m) (hc : PilotEnergyConcentration m) (u : ℝ) :
    Tendsto (fun d => terminalFactor d (m d) u * pilotChar d (m d) u) atTop
      (𝓝 (charFun (gaussianReal 0 (sigmaSq + 1/2).toNNReal) u)) := by
  have hdiff : Tendsto (fun d => pilotWeight d u (pilotCount d (m d)) *
      ((∫ v, energyChar u (pilotCount d (m d)) v ∂pilotLawMeasure d (m d)) -
       ∫ v, Complex.exp (↑((u/(d:ℝ)) * pilotDimension v) * Complex.I) ∂pilotLawMeasure d (m d)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (hc.phase u))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_pilotWeight_le _ _ _)
  simp_rw [terminalFactor_mul]
  simpa only [mul_sub, sub_sub_cancel, sub_zero] using
    (weighted_energy_limit hm h₀ hstep u).sub hdiff

/-- The pilot has the Gaussian characteristic function in the limit.
Paper: Successive sections, Section 7. -/
theorem pilotChar_limit (hm : CriticalScale m α) (h₀ : InitialEnergyCLT)
    (hstep : PilotStepEstimate m) (u : ℝ) :
    Tendsto (fun d => pilotChar d (m d) u) atTop
      (𝓝 (Complex.exp (↑(u * (α + sectionShift)) * Complex.I) *
        charFun (gaussianReal 0 1) (sigma * u))) :=
  unweight_limit hm u (weighted_surplus_limit hm h₀ hstep
    (pilotEnergyConcentration_of_step hm h₀ hstep) u)

/-- Pilot law deduced from the initial energy and stopped one-row estimates.
Paper: Successive sections, equation (2). -/
theorem pilotLaw_of_energy (hm : CriticalScale m α) (h₀ : InitialEnergyCLT)
    (hstep : PilotStepEstimate m) : PilotLaw m α :=
  pilotLaw_of_char (pilotChar_limit hm h₀ hstep)

end EllipsoidFitting.CriticalCLT
