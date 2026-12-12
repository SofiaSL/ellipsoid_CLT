import roadmap.ellipsoid_clt_row_mixed_tail

/-!
# Fourth-order expansion in the line-search parameter

The scalar precision shift has weight two. Expanding through degree four
with this convention identifies the exact pure and resolvent remainders
to which the semicircle cancellations apply. All terms nonlinear in the
Fourier variable admit a uniform operator-norm estimate.
-/

noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

variable {d : ℕ}

/-! ## Correcting the degree of the scalar shift -/

/-- Fourth-order part of minus log determinant of I − M + q I,
counting M as degree one and q as degree two.
Paper: Successive sections, Section 3, expansion of B in (6). -/
def traceQuartic (M : CMat d) (q : ℂ) :=
  M.trace - d*q + (M^2).trace/2 - q*M.trace + d*q^2/2 +
    (M^3).trace/3 - q*(M^2).trace + (M^4).trace/4

def pureTail (M : CMat d) (q : ℂ) :=
  traceSeries (M - q • (1:CMat d)) 1 - traceQuartic M q

/-- Residual in the inverse precision after removing all terms through
weighted degree three. Its coefficient is paired with the Fourier test. -/
def resolventRemainder (H : CMat d) (q : ℂ) :=
  (∑' n : ℕ, (H - q • (1:CMat d))^n) -
    (1 + H + (H^2 - q • (1:CMat d)) + (H^3 - (2*q) • H))

private def correction (M : CMat d) (q : ℂ) :=
  (q^2-q^3)*M.trace + (3*q^2/2)*(M^2).trace - q*(M^3).trace +
    d*(q^4/4-q^3/3)

private theorem quartic_eq (M : CMat d) (q : ℂ) :
    tracePartial (M - q • (1:CMat d)) 4 = traceQuartic M q + correction M q := by
  simp only [tracePartial,Finset.sum_range_succ,Finset.sum_range_zero,traceQuartic,
    correction,traceTerm,Nat.cast_zero,Nat.cast_succ,pow_succ,pow_zero, Matrix.mul_sub,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,
    trace_sub,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin]
  ring

private theorem pureTail_eq (M : CMat d) (q : ℂ) :
    pureTail M q = traceTail (M - q • (1:CMat d)) 4 + correction M q := by
  rw [pureTail,traceTail,quartic_eq]
  ring

private theorem resolvent_sum (X : CMat d) (hX : ‖X‖ < 1) :
    (∑' n : ℕ, X^n) = (1 + X + X^2 + X^3) + X^4*(∑' n : ℕ, X^n) := by
  have h := (summable_geometric_of_norm_lt_one hX).sum_add_tsum_nat_add 4
  rw [← ((summable_geometric_of_norm_lt_one hX).hasSum.mul_left (X^4)).tsum_eq]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add,
    Nat.add_comm _ 4,← pow_add] at h ⊢
  exact h.symm

private theorem linear_eq (H Y : CMat d) (q : ℂ) (hx : ‖H-q • (1:CMat d)‖ < 1) :
    (Y * resolventRemainder H q).trace =
      linearTail (H-q • (1:CMat d)) Y + ((q^2-q^3)*Y.trace +
        3*q^2*(Y*H).trace - 3*q*(Y*H^2).trace) := by
  unfold resolventRemainder
  rw [resolvent_sum _ hx,add_sub_right_comm,Matrix.mul_add,trace_add,
    ← Matrix.mul_assoc Y (_ ^ 4),add_comm]
  refine congrArg ((linearTail (H-q • (1:CMat d)) Y) + ·) ?_
  simp only [pow_succ,pow_zero,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_add,trace_add,trace_sub,trace_smul,smul_eq_mul]
  ring

private theorem square_trace (H Y : CMat d) :
    ((H+Y)^2).trace = (H^2).trace + 2*(Y*H).trace + (Y^2).trace := by
  simp only [sq, Matrix.add_mul,Matrix.mul_add,trace_add]
  rw [trace_mul_comm H Y]
  ring

private theorem cube_trace (H Y : CMat d) :
    ((H+Y)^3).trace = (H^3).trace + 3*(Y*H^2).trace + 3*(H*Y^2).trace + (Y^3).trace := by
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul, Matrix.mul_add,
    trace_add,Matrix.mul_assoc]
  rw [trace_mul_cycle' H H Y,trace_mul_cycle' H Y H,trace_mul_cycle' H H Y,
    trace_mul_cycle' Y Y H,trace_mul_cycle' Y H Y,trace_mul_cycle' Y Y H]
  ring

private theorem mixed_eq (H Y : CMat d) (q : ℂ) (hx : ‖H-q • (1:CMat d)‖ < 1) :
    let X := H - q • (1:CMat d)
    pureTail (H+Y) q - pureTail H q - (Y*resolventRemainder H q).trace =
      traceTail (X+Y) 4 - traceTail X 4 - linearTail X Y +
        ((3*q^2/2)*(Y^2).trace - 3*q*(H*Y^2).trace - q*(Y^3).trace) := by
  dsimp only
  rw [pureTail_eq,pureTail_eq,linear_eq H Y q hx,add_sub_right_comm H Y]
  unfold correction
  rw [trace_add,square_trace,cube_trace]
  ring

/-! ## Uniform bounds after removing the two trace tests -/

private theorem correction_bound (H Y : CMat d) (q : ℂ) {r : ℝ}
    (hh : ‖H‖ ≤ r) (hy : ‖Y‖ ≤ r) (hq : ‖q‖ ≤ r^2) (hr : r ≤ 1/2) :
    ‖(3*q^2/2)*(Y^2).trace - 3*q*(H*Y^2).trace - q*(Y^3).trace‖ ≤
      6*((d:ℝ)*r^3*‖Y‖^2) := by
  have hp := (norm_nonneg _).trans hh
  have h2 : ‖(Y^2).trace‖ ≤ (d:ℝ)*‖Y‖^2 :=
    (norm_trace_le _).trans (mul_le_mul_of_nonneg_left (norm_pow_le' Y (by norm_num))
      (by positivity))
  have h3 : ‖(Y^3).trace‖ ≤ (d:ℝ)*‖Y‖^2*r := by
    rw [pow_succ]
    refine (norm_trace_le _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (norm_pow_le' Y (by norm_num)) hy (norm_nonneg _) (by positivity))) (by positivity)
  have hh2 : ‖(H*Y^2).trace‖ ≤ (d:ℝ)*(r*‖Y‖^2) :=
    (norm_trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hh (norm_pow_le' Y (by norm_num)) (norm_nonneg _) hp)) (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ 3*(r^2)^2/2 * (d*‖Y‖^2) + 3*r^2*(d*(r*‖Y‖^2)) + r^2*(d*‖Y‖^2*r) := by gcongr
    _ ≤ _ := by
      have hu : 3*r/2 + 3 + 1 ≤ 6 := by linarith
      linarith only [mul_le_mul_of_nonneg_right hu
        (by positivity : 0 ≤ (d:ℝ)*r^3*‖Y‖^2)]

/-- The whole weighted remainder is controlled by exactly two pure-data
trace quantities and a dimension-explicit, quadratic Fourier error.
Paper: Successive sections, Section 3, log remainder after (6). -/
theorem quartic_mixed {H Y : CMat d} {q : ℂ} {r : ℝ}
    (hh : ‖H‖ ≤ r) (hy : ‖Y‖ ≤ r) (hq : ‖q‖ ≤ r^2)
    (hx : ‖H-q • (1:CMat d)‖ ≤ r) (hz : ‖H-q • (1:CMat d)+Y‖ ≤ r) (hr : r ≤ 1/2) :
    ‖pureTail (H+Y) q - pureTail H q - (Y*resolventRemainder H q).trace‖ ≤
      16*((d:ℝ)*r^3*‖Y‖^2) := by
  rw [mixed_eq H Y q (by linarith)]
  refine (norm_add_le _ _).trans ((add_le_add (traceTail_mixed hx hz hr)
    (correction_bound H Y q hh hy hq hr)).trans_eq ?_)
  ring

theorem quartic_control {H Y : CMat d} {q : ℂ} {r a b : ℝ}
    (hh : ‖H‖ ≤ r) (hy : ‖Y‖ ≤ r) (hq : ‖q‖ ≤ r^2)
    (hx : ‖H-q • (1:CMat d)‖ ≤ r) (hz : ‖H-q • (1:CMat d)+Y‖ ≤ r) (hr : r ≤ 1/2)
    (hp : ‖pureTail H q‖ ≤ a) (hl : ‖(Y*resolventRemainder H q).trace‖ ≤ b) :
    ‖traceSeries (H+Y - q • (1:CMat d)) 1 - traceQuartic (H+Y) q‖ ≤
      a+b+16*((d:ℝ)*r^3*‖Y‖^2) := by
  let L := (Y*resolventRemainder H q).trace
  have hm := quartic_mixed hh hy hq hx hz hr
  have h := norm_add_le (pureTail H q + L) (pureTail (H+Y) q - pureTail H q - L)
  rw [show pureTail H q + L + (pureTail (H+Y) q - pureTail H q - L) =
    pureTail (H+Y) q by abel] at h
  exact h.trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hl)) hm)

/-! ## Coefficients of the tilted transform -/

/-- Normalized matrix trace for the transform calculation. -/
def tau (A : CMat d) := A.trace / d

/-- The quadratic exponent, with A = zV − TH. -/
def angularJ (A : CMat d) (T : ℝ) :=
  tau (A^2)/2 - ((d:ℂ)+1)*(T:ℂ)^2/(4*d)

/-- The odd cubic correction, including the pilot centering shift. -/
def angularP (A : CMat d) (T : ℝ) :=
  2*(Real.sqrt 2:ℂ)*tau A + (Real.sqrt 2:ℂ)*tau (A^3)/3 - (T:ℂ)^2*tau A/(Real.sqrt 2:ℂ)

/-- Fourth-order correction after averaging the auxiliary normal. -/
def angularR (A : CMat d) (T : ℝ) :=
  tau (A^4)/2 - (T:ℂ)^2*tau (A^2) + (T:ℂ)^4/4 - (T:ℂ)^2*(tau A)^2/2

def precisionScale (d : ℕ) : ℂ := (Real.sqrt 2:ℂ) / (Real.sqrt d:ℂ)
def precisionShift (d : ℕ) (T : ℝ) : ℂ := (T:ℂ)^2 / d
def logBase (A : CMat d) (T : ℝ) : ℂ :=
  -((d:ℂ)+1)*precisionShift d T/4 + (d:ℂ)*precisionShift d T/2 -
    (1-4/(d:ℂ))*precisionScale d*A.trace/2

def quarticLog (A : CMat d) (T : ℝ) :=
  angularJ A T + angularP A T / (Real.sqrt d:ℂ) +
    (angularR A T + (T:ℂ)^2*(tau A)^2/2)/d

private theorem coeff_algebra (b s D t u v w y : ℂ)
    (hb : b^2 = 2) (hs : s^2 = D) (hn : D ≠ 0) :
    let q := t^2/D
    let a := b/s;
    -(D+1)*q/4 + D*q/2 - (1-4/D)*a*u/2 +
      (a*u - D*q + a^2*v/2 - q*(a*u) + D*q^2/2 +
        a^3*w/3 - q*(a^2*v) + a^4*y/4)/2 =
      v/D/2 - (D+1)*t^2/(4*D) +
        (2*b*(u/D)+b*(w/D)/3-t^2*(u/D)/b)/s +
        (y/D/2 - t^2*(v/D) + t^4/4)/D := by
  dsimp only
  have hb' : b ≠ 0 := by intro e; simp [e] at hb
  have hs' : s ≠ 0 := by intro e; simp [e] at hs; exact hn hs.symm
  subst D
  field_simp
  ring_nf
  simp only [show b^5 = 4*b by rw [show (5:ℕ) = 2*2+1 by norm_num,pow_succ,pow_mul,hb];ring,
    show b^4 = 4 by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,hb];ring,
    show b^3 = 2*b by rw [pow_succ,hb],hb]
  ring

/-- Expanding the shifted trace polynomial gives exactly J, P, and
the non-radial part of R. No commutation of V and H is assumed.
Paper: Successive sections, Section 3, calculation of B. -/
theorem quarticLog_eq (hd : 0 < d) (A : CMat d) (T : ℝ) :
    logBase A T + traceQuartic (precisionScale d • A) (precisionShift d T)/2 =
      quarticLog A T := by
  have hb : (Real.sqrt 2:ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hs : (Real.sqrt d:ℂ)^2 = d := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]; norm_cast
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold traceQuartic quarticLog angularJ angularP angularR tau
  simp only [smul_pow,trace_smul,smul_eq_mul,sub_add_cancel]
  exact coeff_algebra _ _ _ _ _ _ _ _ hb hs hn

theorem quarticLog_bound (hd : 0 < d) (A : CMat d) (T : ℝ)
    {H Y : CMat d} {r a b : ℝ} (he : precisionScale d • A = H+Y)
    (hh : ‖H‖ ≤ r) (hy : ‖Y‖ ≤ r) (hq : ‖precisionShift d T‖ ≤ r^2)
    (hx : ‖H-precisionShift d T • (1:CMat d)‖ ≤ r)
    (hz : ‖H-precisionShift d T • (1:CMat d)+Y‖ ≤ r) (hr : r ≤ 1/2)
    (hp : ‖pureTail H (precisionShift d T)‖ ≤ a)
    (hl : ‖(Y*resolventRemainder H (precisionShift d T)).trace‖ ≤ b) :
    ‖logBase A T + traceSeries (precisionScale d • A - precisionShift d T • (1:CMat d)) 1/2 -
      quarticLog A T‖ ≤ (a+b+16*((d:ℝ)*r^3*‖Y‖^2))/2 := by
  rw [← quarticLog_eq hd, he,add_sub_add_left_eq_sub,← sub_div,norm_div,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (quartic_control hh hy hq hx hz hr hp hl) (by norm_num)

theorem angularJ_eq (V H : CMat d) (z : ℂ) (T : ℝ) (hv : tau (V^2) = 1) :
    angularJ (z • V - (T:ℂ) • H) T =
      z^2/2 - z*T*tau (V*H) + (T:ℂ)^2/2 * (tau (H^2) - ((d:ℂ)+1)/(2*d)) := by
  rw [angularJ]
  simp only [sq,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,tau,
    trace_smul,trace_sub,smul_eq_mul,trace_mul_comm H V]
  rw [sq,tau] at hv
  linear_combination z^2/2 * hv

theorem angularP_neg (A : CMat d) (T : ℝ) : angularP (-A) (-T) = -angularP A T := by
  simp only [angularP, tau, (by decide : Odd 3).neg_pow,trace_neg,Complex.ofReal_neg]
  ring

theorem angularR_neg (A : CMat d) (T : ℝ) : angularR (-A) (-T) = angularR A T := by
  simp only [angularR,tau,(by decide : Even 4).neg_pow,neg_sq,trace_neg,Complex.ofReal_neg]
  ring

end RowVariation
end EllipsoidFitting.CriticalCLT
