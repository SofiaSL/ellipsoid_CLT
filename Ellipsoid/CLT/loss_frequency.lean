import Ellipsoid.CLT.loss_stop
import Ellipsoid.CLT.loss_probe
import Ellipsoid.CLT.goe_limit

/-! # Probe characteristic functions and variance under successive cuts

Write V for the predictable variance through cut l. Multiply the characteristic
function of the centered probe energy by exp(−t²(V/2 + l/d²)). Its argument
changes by the centered loss when one refreshes the next row. The conditional
estimate below leaves only the two comparison errors and the drift error.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open CenteredLoss RowVariation
open private PilotError.conditioned PilotError.char_measurable PilotError.same_prefix
  from Ellipsoid.CLT.adaptive
open private phase_sub_le from Ellipsoid.CLT.pilot_concentration
open private multiplier_error_sum from Ellipsoid.CLT.pilot_law

variable {d n : ℕ} {m : ℕ → ℕ} {x t : ℝ}

def price (l : ℕ) (v : Sample d n) := bracket l v / 2 + (l : ℝ) / (d : ℝ)^2

lemma price_nonneg (l : ℕ) (v : Sample d n) : 0 ≤ price l v := by
  have := bracket_nonneg l v
  unfold price
  positivity

def testCF (t : ℝ) (l : ℕ) (v : Sample d n) : ℂ :=
  (Real.exp (-t^2 * price l v) : ℂ) * probeChar (prefixCone v l) t

lemma testCF_bound (t : ℝ) (l : ℕ) (v : Sample d n) : ‖testCF t l v‖ ≤ 1 := by
  rw [testCF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (price_nonneg _ _)))).trans ?_
  unfold probeChar
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [Complex.norm_exp_ofReal_mul_I]
  simp

lemma testCF_eq (t : ℝ) (l : ℕ) (v : Sample d n) :
    testCF t l v = Complex.exp (↑(-t^2 * price l v) +
      ↑(-(t / d) * (prefixCone v l).dimension) * Complex.I) * energyChar t l v := by
  have h := initialProbe_preserving d
  rw [testCF, probeChar, ← h.map_eq, integral_map h.measurable.aemeasurable
    (by have := (prefixCone v l).continuous_energy; fun_prop), energyChar,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [prefixCone_energy, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma testCF_meas (t : ℝ) (l : ℕ) :
    Measurable (testCF (d := d) (n := n) t l) := by
  have hm : Measurable (fun v : Sample d n => (prefixCone v l).dimension) := by
    simp_rw [prefixCone_dimension]
    exact ((measurable_prefixIntegrand d n l).stronglyMeasurable.integral_prod_right'
      (ν := rowNoiseLaw d)).measurable
  simp_rw [show testCF (d := d) (n := n) t l = _ from funext (testCF_eq t l)]
  have := bracket_meas (d := d) (n := n) l
  have := PilotError.char_measurable (d := d) (m := n) t l
  unfold price
  fun_prop

lemma testCF_past (t : ℝ) (v : Sample d n) (i : Fin n) (g : Fin d → ℝ) :
    testCF t i.val (Function.update v i g) = testCF t i.val v := by
  rw [testCF, testCF, price, price, bracket_update v i (by omega), PilotError.same_prefix _ _ i le_rfl]

def mismatch (t : ℝ) (d : ℕ) :=
  ‖rowMultiplier angularDrift t d - pilotMultiplier angularDrift t d‖

lemma mismatch_small (hm : CriticalScale m x) (t : ℝ) :
    Tendsto (fun d => (pilotCount d (m d) : ℝ) * mismatch t d) atTop (𝓝 0) :=
  multiplier_error_sum hm t

private def factor (t : ℝ) (l : ℕ) (v : Sample d n) :=
  Complex.exp (↑(-t^2 * price (l+1) v) +
    ↑(t / d * (1 - drift offset l v - (prefixCone v l).dimension)) * Complex.I)

private lemma factor_bound (t : ℝ) (l : ℕ) (v : Sample d n) : ‖factor t l v‖ ≤ 1 := by
  rw [factor, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t))
    (price_nonneg (l+1) v)

private lemma factor_step (t : ℝ) (v : Sample d n) (i : Fin n) (hi : v ∈ inBand i.val)
    (g : Fin d → ℝ) :
    Complex.exp (↑(t * stoppedX offset inBand i.val (Function.update v i g)) * Complex.I) *
      testCF t (i.val+1) (Function.update v i g) =
    factor t i.val v * energyChar t (i.val+1) (Function.update v i g) := by
  rw [testCF_eq, ← mul_assoc, ← Complex.exp_add, stoppedX, indicator_of_mem
    ((adapted_band.pastA _ v i le_rfl g).mpr hi), adapted_band.past_drift _ v i le_rfl,
    offset_update _ v i le_rfl, factor, price, bracket_update v i le_rfl, price]
  congr 2
  unfold offset
  push_cast
  ring

private lemma factor_cancel (t : ℝ) (l : ℕ) (v : Sample d n) :
    factor t l v * (pilotMultiplier angularDrift t d * energyChar t l v) =
    Complex.exp (↑(-t * ((drift offset l v + 2 * angularDrift / d) / d)) * Complex.I) *
      (Complex.exp (Complex.ofReal (-(t^2/2 * stoppedV offset inBand l v))) * testCF t l v) := by
  rw [testCF_eq, factor, pilotMultiplier, ← mul_assoc, ← Complex.exp_add, ← mul_assoc
    (Complex.exp (Complex.ofReal (-(t^2/2 * stoppedV offset inBand l v)))), ← Complex.exp_add,
    ← mul_assoc, ← Complex.exp_add, price, price, bracket_succ]
  congr 2
  push_cast
  ring

private lemma factor_error (t : ℝ) (l : ℕ) (v : Sample d n) :
    ‖factor t l v * (pilotMultiplier angularDrift t d * energyChar t l v) -
      Complex.exp (Complex.ofReal (-(t^2/2 * stoppedV offset inBand l v))) * testCF t l v‖ ≤
      |t| * (|drift offset l v + 2 * angularDrift / d| / d) := by
  rw [factor_cancel, ← sub_one_mul, norm_mul]
  have h : ‖Complex.exp (Complex.ofReal (-(t^2/2 * stoppedV offset inBand l v)))‖ ≤ 1 := by
    have := stoppedV_nonneg offset inBand l v
    rw [Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (testCF_bound _ _ _)
  simpa [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)] using
    phase_sub_le (-t * ((drift offset l v + 2 * angularDrift / d) / d)) 0

/-- A fresh row changes the centered probe transform by a multiplier determined
by its predictable variance. The extra phase is the normalized centered loss.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem frequency_step (hd : 0 < d) (ht : t = 1 ∨ t = 2)
    (v : Sample d n) (i : Fin n) (hi : v ∈ inBand i.val) :
    ‖(∫ g, Complex.exp (↑(t * stoppedX offset inBand i.val (Function.update v i g)) * Complex.I) *
        testCF t (i.val+1) (Function.update v i g) ∂standardPointLaw d) -
      Complex.exp (Complex.ofReal (-(t^2/2 * stoppedV offset inBand i.val v))) *
        testCF t i.val v‖ ≤ 2 * stepCost i.val v + mismatch t d := by
  have hm : Measurable (fun g => energyChar t (i.val+1) (Function.update v i g)) :=
    (PilotError.char_measurable _ _).comp (by fun_prop)
  have hi' : Integrable (fun g => energyChar t (i.val+1) (Function.update v i g))
      (standardPointLaw d) := Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun _ => norm_energyChar_le _ _ _)
  have he := PilotError.conditioned hd v i t
  rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ, one_smul] at he
  simp_rw [factor_step t v i hi]
  rw [integral_const_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (factor t i.val v *
    (pilotMultiplier angularDrift t d * energyChar t i.val v)) _).trans
  rw [← mul_sub, norm_mul]
  refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (factor_bound _ _ _))
    (factor_error _ _ _)).trans ?_
  refine (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _
    (rowMultiplier angularDrift t d * energyChar t i.val v) _) _).trans ?_
  rw [← he, ← sub_mul, norm_mul]
  have h := mul_le_of_le_one_right (norm_nonneg
    (rowMultiplier angularDrift t d - pilotMultiplier angularDrift t d))
    (norm_energyChar_le t i.val v)
  unfold stepCost mismatch
  have h0 := abs_nonneg (drift offset i.val v + 2 * angularDrift / d)
  have hn := div_nonneg h0 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  rcases ht with rfl | rfl <;> norm_num <;>
    linarith only [h, hn, norm_nonneg (frozenError v i.val 1), norm_nonneg (frozenError v i.val 2)]

end EllipsoidFitting.CriticalCLT.PilotWidth
