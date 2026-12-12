import roadmap.ellipsoid_clt_gaussian_smoothing
import roadmap.ellipsoid_clt_transfer

/-!
# Signed comparison averaged over the critical window

A fixed Gaussian perturbation of the row count allows comparison over a window
of order the dimension. The signed response first enters through its truncation
to the range of a difference of probabilities. Uniform control at central counts
and an integrable quadratic bound outside that window show that the truncation
error tends to zero in Gaussian L¹. Under the one-leg profile, testing the raw
Gaussian averages at every center is equivalent to deterministic signed balance.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace EllipsoidFitting.CriticalCLT

/-- Projection of the total signed interval response to the range of a probability
difference. At critical scale the discarded part tends to zero. -/
def boundedSignedResponse (d m : ℕ) : ℝ :=
  max (-1) (min 1 (signedResponse d m))

private theorem boundedSignedResponse_abs (d m : ℕ) : |boundedSignedResponse d m| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem gap_mem_range (d m : ℕ) :
    -1 ≤ actualProb d m - oneLegProb d m ∧ actualProb d m - oneLegProb d m ≤ 1 := by
  have h₁ : 0 ≤ actualProb d m := ENNReal.toReal_nonneg
  have h₂ : 0 ≤ oneLegProb d m := ENNReal.toReal_nonneg
  have h₃ : actualProb d m ≤ 1 := by
    simpa [actualProb] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) (fitProb_le_one d m)
  have h₄ : oneLegProb d m ≤ 1 := by
    unfold oneLegProb commonProb
    exact measureReal_le_one
  constructor <;> linarith

/-- Clipping cannot increase the discrepancy between the flux sum and the
endpoint difference, which lies in the clipping interval. -/
theorem boundedSignedResponse_error_tendsto_zero {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => (actualProb d (m d) - oneLegProb d (m d)) - boundedSignedResponse d (m d))
      atTop (𝓝 0) := by
  have h := (tendsto_zero_iff_abs_tendsto_zero _).mp (comparison_remainder_tendsto_zero hm)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero (fun _ => abs_nonneg _) _ h
  intro d
  simp only [Function.comp_apply]
  obtain ⟨hl, hu⟩ := gap_mem_range d (m d)
  unfold boundedSignedResponse signedResponse
  generalize (actualProb d (m d) - oneLegProb d (m d)) = p at *
  generalize (∑ k ∈ Finset.range (m d), (angularFlux d (m d) k - ghostFlux d (m d) k)) = s
  rcases le_total s (-1) with hs | hs
  · rw [min_eq_right (by linarith), max_eq_left hs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total s 1 with ht | ht
    · rw [min_eq_right ht, max_eq_right hs]
    · rw [min_eq_left ht, max_eq_right (by norm_num), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith

private theorem measurable_shifted_counts (x : ℝ) (d : ℕ) (f : ℕ → ℝ) :
    Measurable (fun y => f (crossingIndex (x-y) d)) := by
  apply (measurable_of_countable f).comp
  unfold crossingIndex
  fun_prop

private theorem response_measurable (x : ℝ) (d : ℕ) :
    Measurable (fun y : ℝ => boundedSignedResponse d (crossingIndex (x-y) d)) :=
  measurable_shifted_counts x d (boundedSignedResponse d)

private def thresholdLaw (d : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(gaussianSample d (symDim d)).map (standardizedThreshold d),
    inferInstance⟩

private theorem thresholdLaw_cdf_eq (x : ℝ) :
    ∀ᶠ d : ℕ in atTop, (thresholdLaw d : Measure ℝ).real (Iic x) =
      1 - actualProb d (crossingIndex x d) := by
  filter_upwards [threshold_cdf_eq x] with d hd
  simpa only [thresholdLaw, ProbabilityMeasure.coe_mk, map_measureReal_apply
    (measurable_standardizedThreshold _) measurableSet_Iic, preimage, mem_Iic] using hd

private theorem threshold_response_limit
    (hproxy : ∀ (m : ℕ → ℕ) (α : ℝ), CriticalScale m α →
      Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α))) (x : ℝ) :
    Tendsto (fun d => (thresholdLaw d : Measure ℝ).real (Iic x) +
      boundedSignedResponse d (crossingIndex x d)) atTop (𝓝 (Phi x)) := by
  have hm := crossingIndex_criticalScale x
  have hp := hproxy _ _ hm
  have hpr : profile (-(sigma*x)) = Phi (-x) := by
    unfold profile
    congr 1
    field_simp [sigma_pos.ne']
  rw [hpr] at hp
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hp).sub
    (boundedSignedResponse_error_tendsto_zero hm)
  rw [sub_zero, Phi_reflected] at h
  apply h.congr'
  filter_upwards [thresholdLaw_cdf_eq x] with d hd
  rw [hd]
  ring

private theorem measurable_threshold_cdf (d : ℕ) (x : ℝ) :
    Measurable (fun y : ℝ => (thresholdLaw d : Measure ℝ).real (Iic (x-y))) := by
  simp_rw [← cdf_eq_real]
  exact (cdf (thresholdLaw d)).mono.measurable.comp (by fun_prop : Measurable fun y : ℝ => x-y)

private theorem integrated_threshold_response_limit
    (hproxy : ∀ (m : ℕ → ℕ) (α : ℝ), CriticalScale m α →
      Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α))) (x : ℝ) :
    Tendsto (fun d =>
      (∫ y, (thresholdLaw d : Measure ℝ).real (Iic (x-y)) ∂gaussianReal 0 1) +
      ∫ y, boundedSignedResponse d (crossingIndex (x-y) d) ∂gaussianReal 0 1)
      atTop (𝓝 (∫ y, Phi (x-y) ∂gaussianReal 0 1)) := by
  let γ := gaussianReal 0 1
  let F (d : ℕ) (y : ℝ) := (thresholdLaw d : Measure ℝ).real (Iic (x-y))
  let S (d : ℕ) (y : ℝ) := boundedSignedResponse d (crossingIndex (x-y) d)
  have hf d : Integrable (F d) γ := (integrable_const (μ := γ) (1:ℝ)).mono'
    (measurable_threshold_cdf d x).aestronglyMeasurable (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hs d : Integrable (S d) γ := (integrable_const (μ := γ) (1:ℝ)).mono'
    (response_measurable x d).aestronglyMeasurable (ae_of_all _ fun y => boundedSignedResponse_abs _ _)
  change Tendsto (fun d => (∫ y, F d y ∂γ) + ∫ y, S d y ∂γ) atTop _
  simp_rw [← integral_add (hf _) (hs _)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 2)
  · exact fun d => (hf d).1.add (hs d).1
  · exact integrable_const _
  · intro d
    refine ae_of_all _ fun y => (norm_add_le _ _).trans ?_
    have hF : ‖F d y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have hS : ‖S d y‖ ≤ 1 := boundedSignedResponse_abs _ _
    linarith
  · exact ae_of_all _ fun y => threshold_response_limit hproxy (x-y)

/-- Given the surrogate critical profile, the signed balance at all deterministic
critical schedules is equivalent to testing the bounded response at every center
with one fixed Gaussian smoothing width. In count units that width is σd. -/
theorem signed_balance_iff_gaussian_average
    (hproxy : ∀ (m : ℕ → ℕ) (α : ℝ), CriticalScale m α →
      Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α))) :
    (∀ (m : ℕ → ℕ) (α : ℝ), CriticalScale m α →
      Tendsto (fun d => ∑ k ∈ Finset.range (m d),
        (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0)) ↔
    ∀ x : ℝ, Tendsto (fun d => ∫ y, boundedSignedResponse d (crossingIndex (x-y) d)
      ∂gaussianReal 0 1) atTop (𝓝 0) := by
  constructor
  · intro h x
    have hlim (y : ℝ) := h _ _ (crossingIndex_criticalScale (x-y))
    have hc : ∀ y : ℝ, Tendsto (fun d => boundedSignedResponse d (crossingIndex (x-y) d))
        atTop (𝓝 0) := by
      intro y
      unfold boundedSignedResponse signedResponse
      rw [← show max (-1 : ℝ) (min 1 0) = 0 by norm_num]
      exact tendsto_const_nhds.max (tendsto_const_nhds.min (hlim y))
    simpa using tendsto_integral_of_dominated_convergence (μ := gaussianReal 0 1)
      (f := fun _ : ℝ => (0:ℝ)) (fun _ => (1:ℝ))
      (fun d => (response_measurable x d).aestronglyMeasurable) (integrable_const _)
      (fun d => ae_of_all _ fun y => boundedSignedResponse_abs d (crossingIndex (x-y) d))
      (ae_of_all _ hc)
  · intro h
    let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    have hweak : Tendsto thresholdLaw atTop (𝓝 ν) := by
      apply (gaussian_smoothing_iff thresholdLaw ν).mpr
      intro x
      have hh := (integrated_threshold_response_limit hproxy x).sub (h x)
      simpa only [add_sub_cancel_right, sub_zero, ν, ProbabilityMeasure.coe_mk, Phi, cdf_eq_real] using hh
    have hdist : TendstoInDistribution standardizedThreshold atTop id
        (fun d => gaussianSample d (symDim d)) (gaussianReal 0 1) := by
      refine ⟨fun d => (measurable_standardizedThreshold d).aemeasurable, measurable_id.aemeasurable, ?_⟩
      change Tendsto thresholdLaw atTop (𝓝 _)
      have he : (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) = ν :=
        Subtype.ext (by simp [ν])
      rwa [he]
    have hfit := fitProfile_iff_threshold_clt.mpr hdist
    intro m α hm
    apply (signed_balance_iff_endpoint_comparison hm).mpr
    simpa using (hfit m α hm).sub (hproxy m α hm)

/-! ## Removing the clipping under Gaussian averaging -/

private lemma abs_insertionFlux_le_one {d : ℕ} (f : RowNoise d → Mat d → ℝ) (m k : ℕ) :
    |insertionFlux f m k| ≤ 1 := by
  have hc (s : ℝ) : 0 ≤ invRadiusCDF d s ∧ invRadiusCDF d s ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have hmass {C : Set (Mat d)} (g : Mat d → ℝ) : |intervalMass C g| ≤ 1 := by
    classical
    rw [intervalMass]
    split_ifs
    · exact abs_le.mpr ⟨by linarith [(hc (sSup (g '' C))).1, (hc (sInf (g '' C))).2],
        by linarith [(hc (sSup (g '' C))).2, (hc (sInf (g '' C))).1]⟩
    · norm_num
  unfold insertionFlux
  calc _ ≤ (1:ℝ) * (noiseLaw d m).real univ := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le_const
        refine ae_of_all _ fun z => ?_
        rw [Real.norm_eq_abs]
        split_ifs <;> first | exact hmass _ | norm_num
       _ = 1 := by simp

private theorem signedResponse_abs_le (d m : ℕ) : |signedResponse d m| ≤ 2 * (m:ℝ) := by
  unfold signedResponse
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range m, (2:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [angularFlux, ghostFlux, sub_sub_sub_cancel_right]
      have h1 := abs_insertionFlux_le_one (d := d) trueInverseLevel m k
      have h2 := abs_insertionFlux_le_one (d := d) oneLegInverseLevel m k
      exact (abs_sub _ _).trans (by linarith)
    _ = _ := by simp [mul_comm]

private theorem raw_minus_clipped_limit {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => signedResponse d (m d) - boundedSignedResponse d (m d)) atTop (𝓝 0) := by
  have h := (boundedSignedResponse_error_tendsto_zero hm).sub (comparison_remainder_tendsto_zero hm)
  convert h using 1
  · funext d
    unfold signedResponse
    ring
  · simp

/-- The finite comparison bounds the raw sum simultaneously at every quadratic-size
row count in this range once the dimension is sufficiently large. -/
theorem eventually_central_abs_signed_response_le :
    ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, (d:ℝ)^2/8 ≤ ((m-1:ℕ):ℝ) → (m:ℝ) ≤ (d:ℝ)^2 →
      |∑ k ∈ Finset.range m, (angularFlux d m k - ghostFlux d m k)| ≤ 2 := by
  let q := crossingIndex 0
  have hq : CriticalScale q 0 := by simpa [q] using crossingIndex_criticalScale 0
  let G (d : ℕ) := ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d
  let E (n : ℕ) := Real.exp (-((n-1:ℕ):ℝ)/18432)
  let R (d : ℕ) := Real.exp (-(d:ℝ)/512)
  have h₁ : Tendsto (fun d => (q d:ℝ) * G d * Real.exp (-((q d-1:ℕ):ℝ)/147456))
      atTop (𝓝 0) := hq.grid_mul_exp_cavity_tendsto (by norm_num)
  have h₂ : Tendsto (fun d => (q d:ℝ)^2 * R d) atTop (𝓝 0) :=
    hq.sq_mul_exp_dimension_tendsto (by norm_num)
  filter_upwards [hq.eventually_quadratic_bounds, hq.eventually_interior,
    h₁.eventually_lt_const (by norm_num : (0:ℝ) < 1/1024),
    h₂.eventually_lt_const (by norm_num : (0:ℝ) < 1/1024), eventually_ge_atTop (8:ℕ)]
    with d hqb hqi h1 h2 hd m hml hmu
  have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < d := by omega
  have hmpos : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    subst m
    norm_num at hml
    nlinarith [sq_nonneg ((d:ℝ)-8)]
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hml
  rw [Nat.cast_sub (by omega : 1 ≤ q d), Nat.cast_one] at hqb
  have hdm : d ≤ m := by
    exact_mod_cast (show (d:ℝ) ≤ m by nlinarith [mul_nonneg (sub_nonneg.mpr hd8) (Nat.cast_nonneg (α:=ℝ) d)])
  have hm : 2 ≤ m := by omega
  have hmq : (m:ℝ) ≤ 8*(q d:ℝ) := by linarith [hqb.1]
  have hE : E m ≤ Real.exp (-((q d-1:ℕ):ℝ)/147456) := by
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ q d)]
    push_cast
    linarith [hqb.2]
  have hG0 : 0 ≤ G d := by dsimp [G]; positivity
  have hR0 : 0 ≤ R d := (Real.exp_pos _).le
  have hA : (m:ℝ) * G d * E m ≤ 8*((q d:ℝ)*G d*Real.exp (-((q d-1:ℕ):ℝ)/147456)) := by
    calc _ ≤ (8*(q d:ℝ)) * G d * Real.exp (-((q d-1:ℕ):ℝ)/147456) := by gcongr
         _ = _ := by ring
  have hB : (m:ℝ)^2 * R d ≤ 64*((q d:ℝ)^2 * R d) := by
    calc _ ≤ (8*(q d:ℝ))^2 * R d := by gcongr
         _ = _ := by ring
  have hsum : (∑ k ∈ Finset.range m, badCavityProb d m k) ≤
      (m:ℝ) * (4 * G d * E m + 3 * (m:ℝ) * R d) := by
    calc _ ≤ ∑ _k ∈ Finset.range m, (4 * G d * E m + 3 * (m:ℝ)*R d) :=
            Finset.sum_le_sum (fun k hk => badCavityProb_le hdpos hm (Finset.mem_range.mp hk))
         _ = _ := by simp [mul_add]
  have hbad : (∑ k ∈ Finset.range m, badCavityProb d m k) ≤ 1 := by
    nlinarith only [hsum, hA, hB, h1, h2]
  have hfit : 0 ≤ actualProb d m ∧ actualProb d m ≤ 1 := by
    rw [show actualProb d m = (fitProb d m).toReal from rfl, fitProb_eq_std hdpos]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsur : 0 ≤ oneLegProb d m ∧ oneLegProb d m ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have h := abs_le.mp ((comparison_error_le hdpos hm hdm).trans hbad)
  exact abs_le.mpr ⟨by linarith [h.2, hfit.1, hsur.2], by linarith [h.1,hfit.2,hsur.1]⟩

/-- Coefficient of the linear term in the Gaussian-shifted row cutoff. -/
private def cutoffSlope (x y : ℝ) : ℝ := 1/4 - kappa + sigma * (x - y)

/-- Outside the quadratic-size central range, the row count is bounded by a
fixed quadratic polynomial in the shift, uniformly in the dimension. -/
private theorem crossingIndex_window_or_bound (x y : ℝ) {d : ℕ} (hd : 16 ≤ d) :
    ((d : ℝ)^2 / 8 ≤ ((crossingIndex (x-y) d - 1 : ℕ) : ℝ) ∧
      (crossingIndex (x-y) d : ℝ) ≤ (d : ℝ)^2) ∨
      (crossingIndex (x-y) d : ℝ) ≤ 2000 * (1 + cutoffSlope x y ^ 2) := by
  let b := cutoffSlope x y
  let t := (d : ℝ)^2 / 4 + b * d
  have ht : crossingIndex (x-y) d = ⌊t⌋₊ + 1 := by
    unfold crossingIndex t b cutoffSlope
    rw [center_expanded]
    congr 2
    ring
  have hd' : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [ht]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  change _ ∨ _ ≤ 2000 * (1 + b ^ 2)
  by_cases hb : |b| ≤ d / (16 : ℝ)
  · left
    have hbd := abs_le.mp hb
    have hlo := mul_le_mul_of_nonneg_right hbd.1 hd₀
    have hhi := mul_le_mul_of_nonneg_right hbd.2 hd₀
    have hsq : (256 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 16) hd']
    have ht₀ : 0 ≤ t := by dsimp [t]; nlinarith
    have hfloor := Nat.floor_le ht₀
    have hfloor' := Nat.lt_floor_add_one t
    dsimp only [t] at hfloor hfloor'
    constructor <;> nlinarith
  · right
    by_cases hpos : 0 ≤ t
    · have hfloor := Nat.floor_le hpos
      have hab : (d : ℝ) ≤ 16 * |b| := by linarith [lt_of_not_ge hb]
      have hdsq := mul_self_le_mul_self hd₀ hab
      have hprod := mul_le_mul (le_abs_self b) hab hd₀ (abs_nonneg b)
      dsimp only [t] at hfloor
      nlinarith only [hfloor, hdsq, hprod, sq_abs b, sq_nonneg b]
    · rw [Nat.floor_of_nonpos (le_of_not_ge hpos), Nat.cast_zero, zero_add]
      nlinarith [sq_nonneg b]

private theorem integrable_cutoffSlope_sq_bound (x : ℝ) :
    Integrable (fun y => 1 + cutoffSlope x y ^ 2) (gaussianReal 0 1) := by
  have hid : MemLp (fun y : ℝ => y) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have hc : MemLp (cutoffSlope x) 2 (gaussianReal 0 1) :=
    (memLp_const _).add (((memLp_const x).sub hid).const_mul sigma)
  exact (integrable_const (1 : ℝ)).add hc.integrable_sq

private theorem eventually_shifted_response_bound (x : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ y : ℝ,
      |signedResponse d (crossingIndex (x-y) d)| + 1 ≤ 4001 * (1 + cutoffSlope x y ^ 2) := by
  filter_upwards [eventually_central_abs_signed_response_le, eventually_ge_atTop (16 : ℕ)]
    with d hc hd y
  rcases crossingIndex_window_or_bound x y hd with h | h
  · have h' := hc _ h.1 h.2
    change |signedResponse d (crossingIndex (x-y) d)| ≤ 2 at h'
    linarith [sq_nonneg (cutoffSlope x y)]
  · linarith [signedResponse_abs_le d (crossingIndex (x-y) d), sq_nonneg (cutoffSlope x y)]

/-- Averaging over a Gaussian shift of the critical row count, clipping the raw response
changes it by a quantity tending to zero in L¹. -/
theorem gaussian_integral_abs_response_sub_clip_tendsto (x : ℝ) :
    Tendsto (fun d => ∫ y, |signedResponse d (crossingIndex (x-y) d) -
      boundedSignedResponse d (crossingIndex (x-y) d)| ∂gaussianReal 0 1) atTop (𝓝 0) := by
  let F (d : ℕ) (y : ℝ) := |signedResponse d (crossingIndex (x-y) d) -
    boundedSignedResponse d (crossingIndex (x-y) d)|
  have hm (d : ℕ) : Measurable (F d) :=
    ((measurable_shifted_counts x d (signedResponse d)).sub
      (measurable_shifted_counts x d (boundedSignedResponse d))).abs
  have hb : ∀ᶠ d : ℕ in atTop, ∀ᵐ y ∂gaussianReal 0 1,
      ‖F d y‖ ≤ 4001 * (1 + cutoffSlope x y ^ 2) := by
    filter_upwards [eventually_shifted_response_bound x] with d hd
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    calc
      _ ≤ |signedResponse d (crossingIndex (x-y) d)| + |boundedSignedResponse d (crossingIndex (x-y) d)| :=
        abs_sub _ _
      _ ≤ |signedResponse d (crossingIndex (x-y) d)| + 1 := add_le_add le_rfl (boundedSignedResponse_abs _ _)
      _ ≤ _ := hd y
  have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
    (F := F) (f := fun _ : ℝ => (0:ℝ)) (fun y => 4001 * (1 + cutoffSlope x y ^ 2))
    (Eventually.of_forall fun d => (hm d).aestronglyMeasurable) hb
    ((integrable_cutoffSlope_sq_bound x).const_mul 4001)
    (ae_of_all _ fun y => by simpa [F] using
      (raw_minus_clipped_limit (crossingIndex_criticalScale (x-y))).abs)
  simpa only [integral_zero] using h

private theorem gaussian_integral_response_sub_clip_tendsto (x : ℝ) :
    Tendsto (fun d =>
      (∫ y, signedResponse d (crossingIndex (x-y) d) ∂gaussianReal 0 1) -
      ∫ y, boundedSignedResponse d (crossingIndex (x-y) d) ∂gaussianReal 0 1)
      atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
    (gaussian_integral_abs_response_sub_clip_tendsto x)
  filter_upwards [eventually_shifted_response_bound x] with d hd
  have hr : Integrable (fun y => signedResponse d (crossingIndex (x-y) d)) (gaussianReal 0 1) := by
    apply ((integrable_cutoffSlope_sq_bound x).const_mul 4001).mono'
      (measurable_shifted_counts x d (signedResponse d)).aestronglyMeasurable
    exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; linarith [hd y]
  have hc : Integrable (fun y => boundedSignedResponse d (crossingIndex (x-y) d)) (gaussianReal 0 1) := by
    apply (integrable_const (1:ℝ)).mono'
      (measurable_shifted_counts x d (boundedSignedResponse d)).aestronglyMeasurable
    exact ae_of_all _ fun y => boundedSignedResponse_abs _ _
  rw [← integral_sub hr hc]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := gaussianReal 0 1)
    (fun y : ℝ => signedResponse d (crossingIndex (x-y) d) - boundedSignedResponse d (crossingIndex (x-y) d))

/-- Under the one-leg critical profile, fixed-width Gaussian averages of the full
signed replacement sums determine balance at every deterministic critical schedule. -/
theorem signed_balance_iff_raw_gaussian_average
    (hproxy : ∀ (m : ℕ → ℕ) (α : ℝ), CriticalScale m α →
      Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α))) :
    (∀ (m : ℕ → ℕ) (α : ℝ), CriticalScale m α → Tendsto (fun d =>
      ∑ k ∈ Finset.range (m d), (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0)) ↔
    ∀ x : ℝ, Tendsto (fun d => ∫ y, signedResponse d (crossingIndex (x-y) d)
      ∂gaussianReal 0 1) atTop (𝓝 0) := by
  rw [signed_balance_iff_gaussian_average hproxy]
  constructor
  · intro h x
    simpa only [sub_add_cancel, zero_add] using (gaussian_integral_response_sub_clip_tendsto x).add (h x)
  · intro h x
    simpa only [sub_sub_cancel, sub_zero] using (h x).sub (gaussian_integral_response_sub_clip_tendsto x)

end EllipsoidFitting.CriticalCLT
