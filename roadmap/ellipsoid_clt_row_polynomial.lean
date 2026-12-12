import roadmap.ellipsoid_clt_row_scales

/-!
# Cubic and quartic bounds in the central transform

Cancel the pure moments and the terms linear in the direction using
the first four semicircle moments. The remaining noncommuting terms
have at least two copies of the direction and are bounded by the
second variation estimate for traces of powers.
-/

noncomputable section
open Real Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Spectral
open RowVariation

variable {d : ℕ} {U Y : CMat d} {y p η : ℝ}

/-! ## The low degree polynomials in precision coordinates -/

def cubicPart (M : CMat d) (q : ℂ) := 2*M.trace/d + (traceTerm M 2 - q*M.trace)/2
def fourthPart (M : CMat d) (q : ℂ) :=
  (traceTerm M 3 - 2*q*traceTerm M 1 + (d:ℂ)*q^2/2)/2

private theorem cubic_algebra (b s D t u v : ℂ)
    (hb : b^2 = 2) (hs : s^2 = D) (hn : D ≠ 0) :
    (2*b*(u/D)+b*(v/D)/3-t^2*(u/D)/b)/s =
      2*(b/s*u)/D + ((b/s)^3*v/3 - t^2/D*(b/s*u))/2 := by
  have h1 : b ≠ 0 := by intro h; simp [h] at hb
  have h2 : s ≠ 0 := by intro h; simp [h,hn.symm] at hs
  subst D
  field_simp
  ring_nf
  simp only [show b^4 = 4 by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,hb];ring,hb]
  ring

theorem cubicPart_eq (hd : 0 < d) (A : CMat d) (T : ℝ) :
    angularP A T/(√d:ℂ) = cubicPart (precisionScale d • A) (precisionShift d T) := by
  have hb : (√2:ℂ)^2 = 2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
  have hs : (√d:ℂ)^2 = d := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)];norm_cast
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold cubicPart traceTerm angularP tau precisionScale precisionShift
  norm_num only [Nat.cast_ofNat,show (2:ℕ)+1 = 3 by norm_num,show (2:ℂ)+1 = 3 by norm_num,
    smul_pow,trace_smul,smul_eq_mul]
  exact cubic_algebra _ _ _ _ _ _ hb hs hn

theorem fourthPart_eq (hd : 0 < d) (A : CMat d) (T : ℝ) :
    quarticLog A T - angularJ A T - angularP A T/(√d:ℂ) =
      fourthPart (precisionScale d • A) (precisionShift d T) := by
  have hb : (√2:ℂ)^2 = 2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
  have hs : (√d:ℂ)^2 = d := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)];norm_cast
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : precisionScale d ^ 2 = 2/(d:ℂ) := by rw [precisionScale,div_pow,hb,hs]
  have h4 : precisionScale d ^ 4 = (2/(d:ℂ))^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,h2]
  unfold quarticLog angularR tau fourthPart traceTerm precisionShift
  norm_num only [Nat.cast_ofNat,show (3:ℕ)+1 = 4 by norm_num,show (3:ℂ)+1 = 4 by norm_num,
    show (1:ℕ)+1 = 2 by norm_num,show (1:ℂ)+1 = 2 by norm_num,Nat.cast_one,
    smul_pow,trace_smul,smul_eq_mul,h2,h4]
  field_simp
  ring

private def nonlinear (H Y : CMat d) (k : ℕ) :=
  traceTerm (H+Y) (k+1) - traceTerm H (k+1) - (Y*H^(k+1)).trace

private theorem cubic_split (U Y : CMat d) (y : ℝ) :
    let H := (y:ℂ) • U
    cubicPart (H+Y) ((y:ℂ)^2) = 2*(H+Y).trace/d +
      (nonlinear H Y 1 + (y:ℂ)^3*(traceDefect U 3/3 - traceDefect U 1) +
        (y:ℂ)^2*testDefect U Y 2)/2 := by
  dsimp only
  rw [cubicPart,nonlinear,traceDefect_first,traceDefect_third,testDefect_second]
  norm_num [traceTerm,smul_pow,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]
  ring

private theorem fourth_split (U Y : CMat d) (y : ℝ) :
    let H := (y:ℂ) • U
    fourthPart (H+Y) ((y:ℂ)^2) =
      (nonlinear H Y 2 - 2*(y:ℂ)^2*nonlinear H Y 0 +
        (y:ℂ)^4*(traceDefect U 4/4 - traceDefect U 2) +
        (y:ℂ)^3*(testDefect U Y 3 - 2*testDefect U Y 1))/2 := by
  dsimp only
  rw [fourthPart,nonlinear,nonlinear,traceDefect_second,traceDefect_fourth,
    testDefect_first,testDefect_third]
  norm_num [traceTerm,smul_pow,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]
  ring

/-! ## Control of the cubic correction -/

namespace ProbeData

variable (h : ProbeData U Y y p η)
include h

private theorem nonlinear_bound (k : ℕ) :
    ‖nonlinear ((y:ℂ) • U) Y k‖ ≤ ((k:ℝ)+1)*(50*p*η)^k*(1600*p^2) :=
  h.trace_variation_bound k

private theorem pure_cubic :
    ‖(y:ℂ)^3*(traceDefect U 3/3 - traceDefect U 1)‖ ≤ 10000000*p^4*η := by
  have hp := h.ppos
  have he := h.pos
  have hv := pow_le_pow_of_le_one he.le h.upper (show 1 ≤ (3:ℕ) by decide)
  rw [pow_one] at hv
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h.tilt 3)
    (norm_sub_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    ((div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 3)).trans (h.pure.2 3)) (h.pure.2 1))
    (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ p^4 by positivity),
    show 0 ≤ p^4*η by positivity]

private theorem test_cubic :
    ‖(y:ℂ)^2*testDefect U Y 2‖ ≤ 65536000*p^3*η := by
  have hp := h.ppos
  have he := h.pos
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h.tilt 2) (h.directional.2 _)
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp;ring)

theorem cubic_bound : ‖cubicPart ((y:ℂ) • U + Y) ((y:ℂ)^2)‖ ≤ p^20*η := by
  have hp := h.ppos
  have he := h.pos
  rw [cubic_split]
  refine (norm_add_le _ _).trans (add_le_add h.norm_trace_linear
    (le_refl _ ) |>.trans ?_)
  rw [norm_div,Complex.norm_ofNat]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (h.nonlinear_bound 1) h.pure_cubic)) h.test_cubic)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  have hu : 100000000*p^4 ≤ p^20 := by
    rw [show (20:ℕ) = 16+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (100000000:ℝ) ≤ 32000^16).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
  norm_num only [Nat.cast_one,pow_one]
  linarith only [mul_le_mul_of_nonneg_right hu he.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (show 3 ≤ (4:ℕ) by decide)) he.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (show 1 ≤ (4:ℕ) by decide)) he.le,
    show 0 ≤ p^4*η by positivity]

/-! ## The quartic term and the remaining error budget -/

private theorem pure_fourth :
    ‖(y:ℂ)^4*(traceDefect U 4/4 - traceDefect U 2)‖ ≤ 1100000000*p^5*η^2 := by
  have hp := h.ppos
  have he := h.pos
  have hv := pow_le_pow_of_le_one he.le h.upper (show 2 ≤ (4:ℕ) by decide)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h.tilt 4)
    (norm_sub_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    ((div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans (h.pure.2 4)) (h.pure.2 2))
    (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ p^5 by positivity),
    show 0 ≤ p^5*η^2 by positivity]

private theorem test_fourth :
    ‖(y:ℂ)^3*(testDefect U Y 3 - 2*testDefect U Y 1)‖ ≤ 9000000000*p^4*η^2 := by
  have hp := h.ppos
  have he := h.pos
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h.tilt 3)
    (norm_sub_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h.directional.2 3)
    (mul_le_mul_of_nonneg_left (h.directional.2 1) (by norm_num : (0:ℝ) ≤ 2)))
      (by positivity)).trans ?_
  field_simp
  linarith only [show 0 ≤ p^4*η^2 by positivity]

private theorem quadratic :
    ‖2*(y:ℂ)^2*nonlinear ((y:ℂ) • U) Y 0‖ ≤ 3200*p^4*η^2 := by
  have hp := h.ppos
  have he := h.pos
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) h.tilt 2) (by norm_num : (0:ℝ) ≤ 2))
    (h.nonlinear_bound 0) (norm_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem fourth_bound :
    ‖fourthPart ((y:ℂ) • U + Y) ((y:ℂ)^2)‖ ≤ 10000000000*p^5*η^2 := by
  have hp := h.ppos
  rw [fourth_split,norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (h.nonlinear_bound 2) h.quadratic)) h.pure_fourth)) h.test_fourth))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.hp (show 4 ≤ (5:ℕ) by decide)) (sq_nonneg η),
    show 0 ≤ p^5*η^2 by positivity]

theorem total_error :
    20000*p*|y|^2 + (‖fourthPart ((y:ℂ) • U + Y) ((y:ℂ)^2)‖ + 10*|y|^2) +
    (1200000000*p^3*η^2 + 40000000000*p^4*η^2 + 16*((d:ℝ)*(50*p*η)^3*‖Y‖^2))/2 ≤ (p^20*η)^2 := by
  have hp := h.ppos
  have hy := pow_le_pow_left₀ (abs_nonneg _) h.tilt 2
  have hu : 100000000000*p^5 ≤ p^40 := by
    rw [show (40:ℕ) = 35+5 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (100000000000:ℝ) ≤ 32000^35).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
  have hh (k : ℕ) (hk : k ≤ 5) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.hp hk) (sq_nonneg η)
  linarith only [h.fourth_bound,h.mixed_error,hy,mul_le_mul_of_nonneg_left hy hp.le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg η),hh 2 (by decide),hh 3 (by decide),hh 4 (by decide),
    show 0 ≤ p^5*η^2 by positivity]

end ProbeData

/-! ## The constant radial shift -/

private theorem radialShift_formula (hd : 0 < d) (T : ℝ) :
    let c := 1-4/(d:ℝ)
    radialShift d T = (((tilt d T)^2 / 4 * (2*c - c^2 + c^2/d + 1):ℝ):ℂ) := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb : (√2:ℂ)^2 = 2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : (√2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ 0)
  dsimp only
  unfold radialShift radialConstant RowVariation.rowScale radialCenter precisionShift
  rw [tilt_sq]
  push_cast
  rw [mul_pow,inv_pow,mul_pow,hb]
  field_simp
  ring

theorem radialShift_bound (hd : 4 ≤ d) (T : ℝ) :
    ‖radialShift d T‖ ≤ 10*|tilt d T|^2 := by
  have hD : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD' : 0 < (d:ℝ) := by linarith
  let c := 1-4/(d:ℝ)
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one hD').mpr hD)
  have hc' : c ≤ 1 := sub_le_self _ (by positivity)
  have hv : |2*c-c^2+c^2/d+1| ≤ 40 := by
    have ht := div_le_self (sq_nonneg c) (by linarith : 1 ≤ (d:ℝ))
    have h0 : 0 ≤ c^2/(d:ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  rw [radialShift_formula (by omega),Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

end EllipsoidFitting.CriticalCLT.Spectral
