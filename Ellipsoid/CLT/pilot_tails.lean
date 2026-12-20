import Ellipsoid.CLT.sections

/-! # The pilot schedule and surplus probabilities -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace EllipsoidFitting.CriticalCLT

section Schedule

/-- Number of pilot equations, denoted by m₀ in the machinascript. -/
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

/-- Before the rank-one drift, the normalized slack tends to x + κ. -/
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
    charFun ((gaussianReal 0 1).map (fun x : ℝ => α + sigma * x)) u =
      Complex.exp (↑(u * α) * Complex.I) *
        charFun (gaussianReal 0 1) (sigma * u) := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    charFun_apply_real, ← integral_const_mul]
  congr with x
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sectionGaussian_tail (α ε : ℝ) :
    ((gaussianReal 0 1).map (fun x : ℝ => α + sigma * x)).real (Ici ε) =
      profile (α - ε) := by
  have href : (gaussianReal 0 1).map (fun y : ℝ => -y) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := (0:ℝ)) (v := 1))
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, profile, Phi,
    cdf_eq_real, ← href, map_measureReal_apply (by fun_prop) measurableSet_Iic, href]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ici, mem_Iic, le_div_iff₀ sigma_pos]
  constructor <;> intro h <;> linarith

/-- Both the dimension surplus and the stopping index have the same limiting
variance. This change of variables retains their respective means. -/
theorem gaussian_shift_scale (x : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ => x + sigma * z) = gaussianReal x sigmaSq.toNNReal := by
  change (gaussianReal 0 1).map ((x + ·) ∘ (sigma * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
  congr 1
  exact NNReal.eq (by simp [sigma_sq, sigmaSq_pos.le])

/-- Lévy's continuity theorem applied to the characteristic function
of the remaining energy or of its conditional mean. -/
theorem surplus_limit_of_char {Ω : ℕ → Type} [∀ d, MeasurableSpace (Ω d)]
    (μ : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (μ d)] (X : ∀ d, Ω d → ℝ)
    (hX : ∀ d, Measurable (X d)) {α : ℝ}
    (h : ∀ u : ℝ, Tendsto (fun d => charFun ((μ d).map (X d)) u) atTop
      (𝓝 (Complex.exp (↑(u * α) * Complex.I) *
        charFun (gaussianReal 0 1) (sigma * u)))) :
    TendstoInDistribution X atTop id μ (gaussianReal α sigmaSq.toNNReal) := by
  refine .of_tendsto_charFun (fun d => (hX d).aemeasurable) measurable_id.aemeasurable fun u => ?_
  rw [Measure.map_id, ← gaussian_shift_scale, charFun_sectionGaussian]
  exact h u

/-- The closed half-line is a continuity set at every threshold ε. -/
theorem gaussian_surplus_tails {Ω : ℕ → Type} [∀ d, MeasurableSpace (Ω d)]
    {μ : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (μ d)] {X : ∀ d, Ω d → ℝ}
    (hX : ∀ d, Measurable (X d)) {x : ℝ}
    (h : TendstoInDistribution X atTop id μ (gaussianReal x sigmaSq.toNNReal)) (ε : ℝ) :
    Tendsto (fun d => (μ d).real {v | ε ≤ X d v}) atTop (𝓝 (profile (x - ε))) := by
  let ν := gaussianReal x sigmaSq.toNNReal
  have : NullSingletonClass ν :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr sigmaSq_pos).ne'
  have hb : (ν.map id) (frontier (Ici ε)) = 0 := by
    rw [Measure.map_id]
    exact measure_mono_null (frontier_Ici_subset ε) (measure_singleton ε)
  have hx := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hb
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (ν.map id) (Ici ε))).comp hx
  change Tendsto (fun d => ((μ d).map (X d)).real (Ici ε))
    atTop (𝓝 ((ν.map id).real (Ici ε))) at ht
  unfold ν at ht
  rw [Measure.map_id, ← gaussian_shift_scale, sectionGaussian_tail] at ht
  exact ht.congr fun d => map_measureReal_apply (hX d) measurableSet_Ici

/-- The tail form of Proposition 1.2 used by both sign tests. -/
theorem pilotLaw_of_surplus_CLT {m : ℕ → ℕ} {x : ℝ}
    (h : TendstoInDistribution (fun d => pilotSurplusRV (d := d) (m := m d))
      atTop id (fun d => pilotLawMeasure d (m d)) (gaussianReal x sigmaSq.toNNReal)) :
    PilotLaw m x := by
  intro ε
  apply (gaussian_surplus_tails (fun _ => measurable_pilotSurplusRV _ _) h ε).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  unfold surplusProb
  rw [← pilotSurplusRV_preimage_Ici hd]
  rfl

end EllipsoidFitting.CriticalCLT
