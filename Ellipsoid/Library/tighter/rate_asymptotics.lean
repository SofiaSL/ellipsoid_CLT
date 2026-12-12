import Mathlib
import Ellipsoid.Library.tighter.parameters

/-! # Rate asymptotics of the tighter window (worker A05) -/

open Filter Topology Real

namespace EllipsoidFitting.TighterWindow

/-- `(log (e x))^b / x^a → 0` for every `a > 0` and every real `b`. -/
theorem tendsto_log_exp_mul_rpow_div_rpow {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => Real.log (Real.exp 1 * x) ^ b / x ^ a) atTop (𝓝 0) := by
  have hg : Tendsto (fun y : ℝ => Real.log y ^ b / y ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop b ha).tendsto_div_nhds_zero
  have he : Tendsto (fun x : ℝ => Real.exp 1 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.exp_pos 1)
  have hc := (hg.comp he).const_mul (Real.exp 1 ^ a)
  rw [mul_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp]
  rw [Real.mul_rpow (Real.exp_pos 1).le hx.le]
  have : 0 < Real.exp 1 ^ a := by positivity
  field_simp

/-- Log-versus-power domination along the integers: `L(d)^b / d^a → 0` for `a > 0`. -/
theorem tendsto_logScale_rpow_div_rpow {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun d : ℕ => logScale d ^ b / (d : ℝ) ^ a) atTop (𝓝 0) := by
  refine ((tendsto_log_exp_mul_rpow_div_rpow ha b).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  simp only [Function.comp, logScale_eq_log hd]

end EllipsoidFitting.TighterWindow
