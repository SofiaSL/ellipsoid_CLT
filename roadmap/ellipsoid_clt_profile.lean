import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Center, width, and integer schedules for the one-leg reference law

The Gaussian CDF is standard. A positive offset means fewer constraints and a larger
chance of fitting. All divisions and center calculations take place in the reals before
rounding. The convention at dimension zero has no effect on a limit at infinity.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace EllipsoidFitting.CriticalCLT

noncomputable section

/-- The displacement per dimension relative to the Haar center. -/
def kappa : ℝ := 16 / (9 * Real.pi ^ 2)

/-- Limiting intrinsic-volume variance divided by dimension squared. -/
def sigmaSq : ℝ := 4 / Real.pi ^ 2 - 1/4

/-- Standard deviation of the proposed limiting law in units of dimension. -/
def sigma : ℝ := Real.sqrt sigmaSq

def haarCenter (d : ℕ) : ℝ := (d : ℝ) * ((d : ℝ) + 1) / 4

/-- The one-leg reference center lies κd below the Haar center. -/
def center (d : ℕ) : ℝ := haarCenter d - kappa * (d : ℝ)

theorem center_expanded (d : ℕ) :
    center d = (d : ℝ)^2 / 4 + (1/4 - kappa) * (d : ℝ) := by
  unfold center haarCenter
  ring

theorem kappa_pos : 0 < kappa := by unfold kappa; positivity

theorem kappa_lt_one_fifth : kappa < 1 / 5 := by
  unfold kappa
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]

theorem sigmaSq_gt_tenth : 1 / 10 < sigmaSq := by
  have h : (0.35 : ℝ) * Real.pi ^ 2 < 4 := by
    nlinarith [mul_self_lt_mul_self (le_of_lt Real.pi_pos) Real.pi_lt_d2]
  have hp : (0.35 : ℝ) < 4 / Real.pi ^ 2 := (lt_div_iff₀ (by positivity)).2 (by linarith)
  unfold sigmaSq
  linarith

theorem sigmaSq_pos : 0 < sigmaSq := lt_trans (by norm_num) sigmaSq_gt_tenth
theorem sigma_pos : 0 < sigma := Real.sqrt_pos.2 sigmaSq_pos
theorem sigma_sq : sigma ^ 2 = sigmaSq := Real.sq_sqrt sigmaSq_pos.le

/-- The remaining variance after deconvolving the independent standard trace load. -/
theorem capacity_variance_pos : 0 < sigmaSq / kappa^2 - 2 := by
  have h : kappa * kappa < (1 / 5 : ℝ) * (1 / 5) :=
    mul_self_lt_mul_self kappa_pos.le kappa_lt_one_fifth
  have h' : 2 < sigmaSq / kappa^2 :=
    (lt_div_iff₀ (sq_pos_of_pos kappa_pos)).2 (by nlinarith [sigmaSq_gt_tenth])
  linarith

/-- Standard, unit-variance normal distribution function. -/
def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem Phi_reflected (x : ℝ) : 1 - Phi (-x) = Phi x := by
  let μ := gaussianReal 0 1
  haveI : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have href : μ.map (fun y : ℝ => -y) = μ := by
    simpa [μ] using (gaussianReal_map_neg (μ := (0:ℝ)) (v := 1))
  have heq : μ.real (Iic (-x)) = μ.real (Ici x) := by
    change (μ (Iic (-x))).toReal = _
    rw [← href, Measure.map_apply (by fun_prop) measurableSet_Iic, href]
    simp [Measure.real, Set.preimage, Set.Ici]
  have hmass : μ.real (Ioi x) = μ.real (Ici x) :=
    measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton x))
  have hc := probReal_compl_eq_one_sub (μ := μ) (measurableSet_Iic (a := x))
  rw [compl_Iic] at hc
  change 1 - cdf μ (-x) = cdf μ x
  rw [cdf_eq_real, cdf_eq_real, heq, ← hmass, hc]
  ring

theorem continuous_Phi : Continuous Phi := by
  let μ := gaussianReal 0 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  let F := cdf μ
  apply continuous_iff_continuousAt.mpr
  intro x
  change ContinuousAt F x
  apply continuousAt_iff_continuous_left'_right'.2
  refine ⟨F.mono.continuousWithinAt_Iio_iff_leftLim_eq.2 ?_,
    (F.right_continuous x).mono Ioi_subset_Ici_self⟩
  have h := F.measure_singleton x
  change (cdf μ).measure {x} = _ at h
  rw [measure_cdf, measure_singleton] at h
  exact le_antisymm (F.mono.leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm))

def profile (α : ℝ) : ℝ := Phi (α / sigma)

/-- Every nonempty interval of positive length has positive standard Gaussian mass. -/
theorem strictMono_Phi : StrictMono Phi := by
  intro x y hxy
  have he : Iic y \ Iic x = Ioc x y := by ext z; simp [and_comm]
  unfold Phi
  rw [cdf_eq_real, cdf_eq_real, ← sub_pos, ← measureReal_sdiff (Iic_subset_Iic.2 hxy.le)
    measurableSet_Iic, he]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hzero
  have hvol := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) hzero
  rw [Real.volume_Ioc] at hvol
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' hvol

theorem strictMono_profile : StrictMono profile :=
  fun _ _ h => strictMono_Phi (div_lt_div_of_pos_right h sigma_pos)

/-- Every integer schedule m(d) = center(d) - α d + o(d) is allowed. -/
def CriticalScale (m : ℕ → ℕ) (α : ℝ) : Prop :=
  Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / (d : ℝ)) atTop (𝓝 α)

theorem CriticalScale.eventually_admissible {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) : ∀ᶠ d : ℕ in atTop, 0 < d ∧ d ≤ m d := by
  have hd : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually_lt_const (show α < α+1 by linarith),
    hd.eventually_ge_atTop (4 * (kappa + α + 3)), eventually_gt_atTop (0 : ℕ)]
    with d h hl hd'
  refine ⟨hd', ?_⟩
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd'
  have hx := (div_lt_iff₀ hp).1 h
  rw [center_expanded] at hx
  have := mul_nonneg (sub_nonneg.mpr hl) hp.le
  exact_mod_cast (show (d : ℝ) ≤ (m d : ℝ) by nlinarith)

/-- The contrast map has fewer equations than traceless matrix coordinates in this window. -/
theorem CriticalScale.eventually_interior {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ 2 ≤ m d ∧ m d < d*(d+1)/2 := by
  have hd : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually_admissible, eventually_ge_atTop (2 : ℕ),
    hm.eventually_const_lt (show α-1 < α by linarith),
    hd.eventually_ge_atTop (4 * (3 - kappa - α))]
    with d h hm2 hlow hbig
  refine ⟨h.1, hm2.trans h.2, ?_⟩
  have hp : 0 < (d : ℝ) := by exact_mod_cast h.1
  have hx := (lt_div_iff₀ hp).1 hlow
  rw [center_expanded] at hx
  have hmul := mul_nonneg (sub_nonneg.mpr hbig) hp.le
  have htwo : (2 : ℝ) ≤ d := by exact_mod_cast hm2
  have hbound : (m d + 1) * 2 ≤ d*(d+1) := by
    exact_mod_cast (show ((m d : ℝ)+1)*2 ≤ (d : ℝ)*(d+1) by nlinarith)
  exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.2 hbound

/-- The rounded-up critical schedule used to turn the upper tail into an ordinary CDF. -/
def crossingIndex (x : ℝ) (d : ℕ) : ℕ := ⌊center d + sigma * x * d⌋₊ + 1

/-- Eventually the cutoff is positive and within the symmetric-matrix dimension. -/
theorem crossingIndex_bounds (x : ℝ) : ∀ᶠ d : ℕ in atTop,
    0 ≤ center d + sigma * x * d ∧ crossingIndex x d ≤ d * (d + 1) / 2 := by
  have hd : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let b := (1/4 : ℝ) - kappa + sigma*x
  filter_upwards [hd.eventually_ge_atTop (-4*b), hd.eventually_ge_atTop (4*(b+1)),
    hd.eventually_ge_atTop 2] with d hl hu htwo
  have hpos : 0 ≤ (d : ℝ) := by positivity
  have hform : center d + sigma*x*d = (d:ℝ)^2/4+b*d := by rw [center_expanded]; dsimp [b]; ring
  have hh : 0 ≤ center d + sigma*x*d := by
    rw [hform]; nlinarith [mul_nonneg (sub_nonneg.mpr hl) hpos]
  refine ⟨hh, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 ?_⟩
  have hf := Nat.floor_le hh
  rw [hform] at hf
  unfold crossingIndex
  exact_mod_cast (show ((⌊center d + sigma*x*d⌋₊ : ℝ)+1)*2 ≤ (d:ℝ)*(d+1) by
    rw [hform]; nlinarith [mul_nonneg (sub_nonneg.mpr hu) hpos])

theorem crossingIndex_criticalScale (x : ℝ) :
    CriticalScale (crossingIndex x) (-(sigma * x)) := by
  have hsmall : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  unfold CriticalScale
  have hl : Tendsto (fun d : ℕ => -(sigma * x) - 1 / (d : ℝ)) atTop (𝓝 (-(sigma*x))) := by
    simpa using (tendsto_const_nhds (x := -(sigma*x))).sub hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [crossingIndex_bounds x, eventually_gt_atTop (0 : ℕ)] with d h hd
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd
    have hf := Nat.floor_le h.1
    unfold crossingIndex
    push_cast
    rw [le_div_iff₀ hp]
    field_simp [ne_of_gt hp]
    nlinarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd
    have hf := Nat.lt_floor_add_one (center d + sigma * x * d)
    unfold crossingIndex
    push_cast
    rw [div_le_iff₀ hp]
    linarith

end
end EllipsoidFitting.CriticalCLT
