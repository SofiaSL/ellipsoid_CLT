import roadmap.ellipsoid_clt_sections
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The pilot schedule and surplus probabilities

The last block is subquadratic, so the pilot uses asymptotically d²/4 rows.
Lévy's theorem converts pointwise convergence of the characteristic functions of the
normalized pilot surplus into convergence in distribution. Every closed upper ray is a
continuity set of the limiting Gaussian, so Portmanteau gives the shifted pilot profile.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace EllipsoidFitting.CriticalCLT

/-! ## Size of the pilot section -/

section Schedule

/-- Number of pilot equations, denoted by `j` in the manuscript. -/
def pilotCount (d m : ℕ) : ℕ := m - lastBlockSize d

/-- Rounding down preserves the subquadratic bound on the reserved block. -/
theorem lastBlockSize_div_sq :
    Tendsto (fun d : ℕ => (lastBlockSize d : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun d : ℕ => Real.log (d : ℝ) ^ (1000 : ℕ) / (d : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((1000 : ℕ) : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (Eventually.of_forall fun d => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := zero_lt_one.trans_le h1
  have hfloor := Nat.floor_le (mul_nonneg hp.le (pow_nonneg (Real.log_nonneg h1) 1000))
  unfold lastBlockSize
  exact (div_le_div_of_nonneg_right hfloor (sq_nonneg (d : ℝ))).trans_eq
    (by rw [sq, mul_div_mul_left _ _ hp.ne'])

variable {m : ℕ → ℕ} {α : ℝ}

/-- The normalized slack relative to the Haar center includes the one-leg displacement. -/
theorem CriticalScale.haar_slack (hm : CriticalScale m α) :
    Tendsto (fun d : ℕ => (haarCenter d - (m d : ℝ)) / (d : ℝ))
      atTop (𝓝 (α + kappa)) := by
  apply (hm.add_const kappa).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  unfold center
  field_simp
  ring

/-- The full sample has leading term d²/4. -/
theorem CriticalScale.sampleCount_div_sq (hm : CriticalScale m α) :
    Tendsto (fun d : ℕ => (m d : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 (1 / 4)) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ) / 4) atTop (𝓝 (1 / 4)) := tendsto_const_nhds
  have ht := hc.add ((hc.sub hm.haar_slack).mul tendsto_one_div_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  unfold haarCenter
  field_simp
  ring

theorem CriticalScale.eventually_lastBlockSize_le (hm : CriticalScale m α) :
    ∀ᶠ d in atTop, lastBlockSize d ≤ m d := by
  filter_upwards [lastBlockSize_div_sq.eventually_lt hm.sampleCount_div_sq (by norm_num),
    eventually_gt_atTop (0 : ℕ)] with d h hd
  have hp : 0 < (d : ℝ) ^ 2 := by positivity
  exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp h).le

/-- Reserving the last block leaves the leading term unchanged. -/
theorem CriticalScale.pilotCount_div_sq (hm : CriticalScale m α) :
    Tendsto (fun d : ℕ => (pilotCount d (m d) : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 (1 / 4)) := by
  have ht := hm.sampleCount_div_sq.sub lastBlockSize_div_sq
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hm.eventually_lastBlockSize_le] with d hd
  rw [pilotCount, Nat.cast_sub hd, sub_div]

end Schedule

/-! ## Gaussian tails from Lévy's theorem -/

/-- Law of the full Gaussian sample on which the pilot is computed. -/
abbrev pilotLawMeasure (d m : ℕ) := Measure.pi fun _ : Fin m => standardPointLaw d

/-- Statistical dimension left over after reserving the last block, in units of dimension. -/
def pilotSurplusRV {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ :=
  (pilotDimension v - (lastBlockSize d : ℝ)) / d

/-- Characteristic function of the normalized pilot surplus. -/
def pilotChar (d m : ℕ) (u : ℝ) : ℂ :=
  ∫ v, Complex.exp (↑(u * pilotSurplusRV v) * Complex.I) ∂pilotLawMeasure d m

theorem pilotSurplusRV_preimage_Ici {d : ℕ} (hd : 0 < d) (m : ℕ) (ε : ℝ) :
    pilotSurplusRV ⁻¹' Ici ε = pilotSurplus d m ε := by
  ext v
  change ε ≤ (pilotDimension v - (lastBlockSize d : ℝ)) / d ↔
    (lastBlockSize d : ℝ) + ε * d ≤ pilotDimension v
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < d), le_sub_iff_add_le, add_comm]

@[fun_prop]
theorem measurable_pilotSurplusRV (d m : ℕ) :
    Measurable (pilotSurplusRV (d := d) (m := m)) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · unfold pilotSurplusRV
    simp only [Nat.cast_zero, div_zero]
    exact measurable_const
  apply measurable_of_Ici
  intro ε
  rw [pilotSurplusRV_preimage_Ici hd]
  exact measurableSet_pilotSurplus _ _ _

theorem charFun_pilotSurplusRV (d m : ℕ) (u : ℝ) :
    charFun ((pilotLawMeasure d m).map pilotSurplusRV) u = pilotChar d m u := by
  rw [charFun_apply_real, integral_map (measurable_pilotSurplusRV d m).aemeasurable (by fun_prop)]
  simp only [pilotChar, Complex.ofReal_mul]

private theorem charFun_sectionGaussian (α u : ℝ) :
    charFun ((gaussianReal 0 1).map (fun x : ℝ => α + sectionShift + sigma * x)) u =
      Complex.exp (↑(u * (α + sectionShift)) * Complex.I) *
        charFun (gaussianReal 0 1) (sigma * u) := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    charFun_apply_real, ← integral_const_mul]
  congr with x
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sectionGaussian_tail (α ε : ℝ) :
    ((gaussianReal 0 1).map (fun x : ℝ => α + sectionShift + sigma * x)).real (Ici ε) =
      sectionProfile (α - ε) := by
  have href : (gaussianReal 0 1).map (fun y : ℝ => -y) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := (0:ℝ)) (v := 1))
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, sectionProfile, profile, Phi,
    cdf_eq_real, ← href, map_measureReal_apply (by fun_prop) measurableSet_Iic, href]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ici, mem_Iic, le_div_iff₀ sigma_pos]
  constructor <;> intro h <;> linarith

/-- Apply Lévy and Portmanteau to either the joint Gaussian probe or its
conditional mean over the probe. -/
theorem section_tails_of_char {Ω : ℕ → Type} [∀ d, MeasurableSpace (Ω d)]
    (μ : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (μ d)] (X : ∀ d, Ω d → ℝ)
    (hX : ∀ d, Measurable (X d)) {α : ℝ}
    (h : ∀ u : ℝ, Tendsto (fun d => charFun ((μ d).map (X d)) u) atTop
      (𝓝 (Complex.exp (↑(u * (α + sectionShift)) * Complex.I) *
        charFun (gaussianReal 0 1) (sigma * u)))) (ε : ℝ) :
    Tendsto (fun d => (μ d).real {v | ε ≤ X d v}) atTop (𝓝 (sectionProfile (α - ε))) := by
  let Y (x : ℝ) := α + sectionShift + sigma * x
  have hY : Measurable Y := by unfold Y; fun_prop
  have hdist : TendstoInDistribution X atTop Y μ (gaussianReal 0 1) := by
    refine .of_tendsto_charFun (fun d => (hX d).aemeasurable)
      hY.aemeasurable fun u => ?_
    simpa only [Y, charFun_sectionGaussian] using h u
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hb : ((gaussianReal 0 1).map Y) (frontier (Ici ε)) = 0 := by
    apply measure_mono_null (frontier_Ici_subset ε)
    rw [Measure.map_apply hY (measurableSet_singleton ε)]
    refine measure_mono_null ?_ (measure_singleton ((ε - (α + sectionShift)) / sigma))
    intro x hx
    change α + sectionShift + sigma * x = ε at hx
    rw [mem_singleton_iff, eq_div_iff sigma_pos.ne']
    linarith
  have hx := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hdist.tendsto hb
  have ht := (ENNReal.tendsto_toReal (measure_ne_top ((gaussianReal 0 1).map Y) (Ici ε))).comp hx
  change Tendsto (fun d => ((μ d).map (X d)).real (Ici ε))
    atTop (𝓝 (((gaussianReal 0 1).map Y).real (Ici ε))) at ht
  rw [show ((gaussianReal 0 1).map Y).real (Ici ε) = _ from sectionGaussian_tail α ε] at ht
  exact ht.congr fun d => map_measureReal_apply (hX d) measurableSet_Ici

/-- Pointwise convergence to the shifted Gaussian characteristic function implies
all the pilot surplus limits, including the threshold at zero.
Paper: Successive sections, Section 7. -/
theorem pilotLaw_of_char {m : ℕ → ℕ} {α : ℝ}
    (h : ∀ u : ℝ, Tendsto (fun d => pilotChar d (m d) u) atTop
      (𝓝 (Complex.exp (↑(u * (α + sectionShift)) * Complex.I) *
        charFun (gaussianReal 0 1) (sigma * u)))) : PilotLaw m α := by
  intro ε
  have ht := section_tails_of_char (fun d => pilotLawMeasure d (m d))
    (fun _ => pilotSurplusRV) (fun _ => measurable_pilotSurplusRV _ _) (α := α)
    (fun u => by simpa only [charFun_pilotSurplusRV] using h u) ε
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  unfold surplusProb
  rw [← pilotSurplusRV_preimage_Ici hd]
  rfl

end EllipsoidFitting.CriticalCLT
