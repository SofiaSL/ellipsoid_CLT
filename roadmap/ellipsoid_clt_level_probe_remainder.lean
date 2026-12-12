import roadmap.ellipsoid_clt_level_probe_uncapped

/-!
# Trace-log and radial remainders for uncapped directions

The mixed trace estimate supplies the third-order error even when the
operator radius is larger than the typical tilt. The inverse covariance
identity needs only one Hilbert–Schmidt factor. These estimates allow
the same scalar integration and angular expansion as in the capped case.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral RowVariation

variable {d : ℕ} {U Y A : CMat d} {y p η b r t : ℝ}

namespace Data

/-! ## Remainder of the quartic trace formula -/

open private RowVariation.mixed_eq from roadmap.ellipsoid_clt_row_quartic

variable (h : Data U Y y p η b r t)
include h

theorem pure_sharp : ‖pureTail ((y:ℂ) • U) ((y:ℂ)^2)‖ ≤ 1200000000*p^4*η^3 := by
  have hp := h.ppos
  exact (pureTail_cubic h.hermitian h.op h.tiny_tilt h.pure).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h.tilt 3)
      (by positivity)).trans_eq (by ring))

theorem linear_sharp :
    ‖(Y*resolventRemainder ((y:ℂ) • U) ((y:ℂ)^2)).trace‖ ≤ 2800000000000*p^5*η^3 := by
  have hp := h.ppos
  have he := h.pos
  exact (resolventRemainder_fourth Y h.op h.tiny_tilt h.directional).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h.tilt 4)
      (by positivity)).trans_eq (by field_simp;ring))


private theorem correction_bound :
    let H := (y:ℂ) • U
    let q := (y:ℂ)^2
    ‖(3*q^2/2)*(Y^2).trace - 3*q*(H*Y^2).trace - q*(Y^3).trace‖ ≤
      100000*p^5*(b^2*r) := by
  intro H q
  have hp := h.ppos
  have he := h.pos
  have hr := h.outer.pos
  have hb := h.inner_scale.pos
  have hq : ‖q‖ ≤ (p*b)^2 := by
    rw [show q = _ from rfl,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.tilt.trans (mul_le_mul_of_nonneg_left h.base hp.le)) _
  have h2 : ‖(Y^2).trace‖ ≤ (4*p)^2 := by
    rw [sq,sq]
    exact (hs_trace_mul _ _).trans (mul_le_mul h.size h.size (hs_pos _) (by positivity))
  have h3 : ‖(Y^3).trace‖ ≤ (4*p)^2*(40*p*r) := by
    rw [pow_succ,sq,sq]
    exact (hs_trace_mul _ _).trans ((mul_le_mul
      ((hs_right _ _).trans (mul_le_mul h.size h.test (norm_nonneg _) (by positivity)))
      h.size (hs_pos _) (by positivity)).trans_eq (by ring))
  have hh2 : ‖(H*Y^2).trace‖ ≤ (4*p*r)*(4*p)^2 := by
    rw [sq,← Matrix.mul_assoc,sq,← mul_assoc]
    exact (hs_trace_mul _ _).trans (mul_le_mul ((hs_left _ _).trans
      (mul_le_mul (h.probe_bound.trans (mul_le_mul_of_nonneg_left h.finish (by positivity)))
        h.size (hs_pos _) (by positivity))) h.size (hs_pos _) (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ 3*((p*b)^2)^2/2 * (4*p)^2 + 3*(p*b)^2*((4*p*r)*(4*p)^2) +
        (p*b)^2*((4*p)^2*(40*p*r)) := by gcongr
    _ ≤ _ := by
      have hu : p*b^2 ≤ r := by
        linarith only [mul_le_mul_of_nonneg_right h.inner_scale.tiny hb.le,h.order,hb]
      linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ p^5*b^2 by positivity),
        show 0 ≤ p^5*b^2*r by positivity]

theorem total_error : ‖pureTail ((y:ℂ) • U + Y) ((y:ℂ)^2)‖ ≤ 3000000000000*p^5*t^3 := by
  let H := (y:ℂ) • U
  let q := (y:ℂ)^2
  have hp := h.ppos
  have he := h.pos
  have ht := h.bound.pos
  have hb := h.inner_scale.pos
  have hr := h.outer.pos
  have ha : ‖H - q • (1:CMat d)‖ < 1 := (probeShift_small h.op h.tiny_tilt).trans (by norm_num)
  have hx := RowVariation.mixed_eq H Y q ha
  have hm := (h.mixed h.shifted_bound).tail h.outer.radius.le
  have hd := norm_add_le (pureTail H q + (Y*resolventRemainder H q).trace)
    (pureTail (H+Y) q - pureTail H q - (Y*resolventRemainder H q).trace)
  rw [show pureTail H q + (Y*resolventRemainder H q).trace +
      (pureTail (H+Y) q - pureTail H q - (Y*resolventRemainder H q).trace) =
      pureTail (H+Y) q by abel,hx] at hd
  refine hd.trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h.pure_sharp h.linear_sharp))
    ((norm_add_le _ _).trans (add_le_add hm h.correction_bound))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h.error_scale (show 0 ≤ p^5 by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h.start 3) (show 0 ≤ p^5 by positivity),
    mul_le_mul_of_nonneg_right h.hp (show 0 ≤ p^4*η^3 by positivity),
    show 0 ≤ p^5*t^3 by positivity]

/-- In the trace certificate the input is the full argument and the
separate perturbation is zero. The trace error was bounded above
before grouping the terms, using the Frobenius variation estimate. -/
theorem traces_sharp {T : ℝ}
    (ha : precisionScale d • A = (y:ℂ) • U+Y) (ht : precisionShift d T = (y:ℂ)^2) :
    TraceBounds A ((y:ℂ) • U+Y) 0 T (50*p*r) (3000000000000*p^5*t^3) 0 := by
  have hp := h.ppos
  have hr := h.outer.pos
  refine ⟨by rw [ha,add_zero],h.raw.total,by rw [norm_zero];positivity,?_,?_,?_,
    h.outer.radius,?_,by simp⟩
  · rw [ht,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.tilt.trans
      (by linarith only [mul_le_mul_of_nonneg_left h.finish hp.le,show 0 ≤ p*r by positivity])) _
  · rw [ht,add_sub_right_comm]
    exact h.total_bound
  · rw [ht,add_sub_right_comm,add_zero]
    exact h.total_bound
  rw [ht]
  exact h.total_error

/-! ## Covariance and inverse trace -/

open private Spectral.neumann_shift Spectral.sqrt_double from roadmap.ellipsoid_clt_row_radial_error

theorem inverse_bound : ‖neumann (probeShift U y + Y)‖ ≤ 2 :=
  neumann_bound h.hd (h.total_bound.trans h.outer.radius.le)

theorem inverse_difference : hs (neumann (probeShift U y + Y) - neumann (probeShift U y)) ≤ 4*hs Y := by
  have hm := probeShift_small h.op h.tiny_tilt
  rw [neumann_variation (hm.trans (by norm_num))
    ((h.total_bound.trans_lt h.outer.radius).trans (by norm_num))]
  exact (hs_right _ _).trans ((mul_le_mul ((hs_left _ _).trans
    (mul_le_mul_of_nonneg_right h.inverse_bound (hs_pos _)))
    (neumann_bound h.hd hm.le) (norm_nonneg _) (by have := hs_pos Y; positivity)).trans_eq (by ring))

theorem inverse_mean :
    ‖(neumann (probeShift U y + Y)).trace - RowVariation.radialCenter d‖ ≤ 200*p*√d := by
  have hp := h.ppos
  have hd := h.dim
  have hD : 4 ≤ (d:ℝ) := by exact_mod_cast h.dimension
  have hb : (4*hs Y)*√d ≤ 160*p*√d := by
    exact mul_le_mul_of_nonneg_right (by linarith [h.size]) (Real.sqrt_nonneg _)
  have hc : ‖(d:ℂ)-RowVariation.radialCenter d‖ ≤ 1 := by
    rw [RowVariation.radialCenter,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sub_add_cancel_left,abs_neg,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hD))]
    exact sub_le_self _ (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (neumann (probeShift U y)).trace _).trans ?_
  rw [← trace_sub]
  refine (add_le_add ((hs_trace _).trans
    ((mul_le_mul_of_nonneg_right h.inverse_difference (Real.sqrt_nonneg _)).trans hb))
    ((norm_sub_le_norm_sub_add_norm_sub _ (d:ℂ) _).trans
      (add_le_add (inverse_trace_bound h.op h.tiny_tilt h.pure) hc))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.root hp.le,h.hp]

theorem covariance_norm : ‖covariance U Y y-1‖ ≤ 100*p*r := by
  rw [covariance,Spectral.neumann_shift ((h.total_bound.trans_lt h.outer.radius).trans (by norm_num))]
  exact (norm_mul_le _ _).trans ((mul_le_mul h.total_bound h.inverse_bound
    (norm_nonneg _) ((norm_nonneg _).trans h.total_bound)).trans_eq (by ring))

theorem covariance_sq : ‖1 - tau (covariance U Y y ^ 2)‖ ≤ 300*p*r := by
  let S := covariance U Y y
  have hs : ‖S‖ ≤ 2 := h.inverse_bound
  have he : S^2-1 = (S-1)*S+(S-1) := by noncomm_ring
  have hx : ‖S^2-1‖ ≤ 300*p*r := by
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul h.covariance_norm hs (norm_nonneg _)
        ((norm_nonneg _).trans h.covariance_norm))) h.covariance_norm).trans_eq (by ring))
  have hD := h.dim
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast h.hd.ne'
  rw [norm_sub_rev,tau,div_sub_one hn,norm_div,Complex.norm_natCast,div_le_iff₀ hD]
  have hh := (norm_trace_le _).trans (mul_le_mul_of_nonneg_left hx hD.le)
  rw [trace_sub,trace_one,Fintype.card_fin,mul_comm (d:ℝ)] at hh
  exact hh

private theorem covariance_variation :
    let S := covariance U Y y
    let R := neumann (probeShift U y)
    hs (S-R-Y) ≤ 210*p*r*hs Y := by
  intro S R
  have hp := h.ppos
  have he := h.pos
  have hrp := h.outer.pos
  have hm := probeShift_small h.op h.tiny_tilt
  have hr : ‖R‖ ≤ 2 := neumann_bound h.hd hm.le
  have ht : ‖R-1‖ ≤ 10*p*r := by
    unfold R
    rw [Spectral.neumann_shift (hm.trans (by norm_num))]
    exact (norm_mul_le _ _).trans ((mul_le_mul (h.shifted_bound.trans
      (mul_le_mul_of_nonneg_left h.finish (by positivity))) hr
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hf : S-R = S*Y*R := neumann_variation (hm.trans (by norm_num))
    ((h.total_bound.trans_lt h.outer.radius).trans (by norm_num))
  rw [hf,show S*Y*R-Y = (S-1)*Y*R+Y*(R-1) by noncomm_ring]
  have hy := hs_pos Y
  exact (hs_add _ _).trans ((add_le_add ((hs_right _ _).trans
    (mul_le_mul ((hs_left _ _).trans (mul_le_mul_of_nonneg_right h.covariance_norm
      hy)) hr (norm_nonneg _) (by positivity)))
    ((hs_right _ _).trans (mul_le_mul_of_nonneg_left ht hy))).trans_eq (by ring))

private theorem covariance_remainder :
    ‖(covariance U Y y).trace - d - ((y:ℂ) • U+Y).trace‖ ≤ 10000*p^2*r*√d := by
  let S := covariance U Y y
  let R := neumann (probeShift U y)
  have hp := h.ppos
  have he := h.pos
  have hd := h.dim
  have hr := h.outer.pos
  have hv : ‖(S-R-Y).trace‖ ≤ 8400*p^2*r*√d := by
    refine (hs_trace _).trans (mul_le_mul_of_nonneg_right
      (h.covariance_variation.trans ((mul_le_mul_of_nonneg_left h.size
        (by positivity)).trans ?_)) (Real.sqrt_nonneg _))
    linarith only [show 0 ≤ p^2*r by positivity]
  have hu : ‖((y:ℂ) • U).trace‖ ≤ 512*p := by
    have h1 := h.pure.2 1
    rw [traceDefect_first] at h1
    rw [trace_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul ((h.tiny_tilt).trans (by norm_num : (1:ℝ)/256 ≤ 1)) h1
      (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have hx : (covariance U Y y).trace - d - ((y:ℂ) • U+Y).trace =
      (S-R-Y).trace + (R.trace-d) - ((y:ℂ) • U).trace := by
    rw [trace_sub,trace_sub,trace_add]
    unfold S
    ring
  rw [hx]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hv (inverse_trace_bound h.op h.tiny_tilt h.pure))) hu).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h.outer.lower (show 0 ≤ p^2 by positivity),
    mul_le_mul_of_nonneg_left h.hp hp.le, hp]

theorem mean_error (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    ‖tau A - covarianceMean (covariance U Y y)‖ ≤ 10000*p^2*r := by
  have hp := h.ppos
  have he := h.outer.pos
  have hd := h.dim
  rw [norm_sub_rev,covarianceMean,tau_scaled h.hd,ha,← sub_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact h.covariance_remainder.trans (mul_le_mul_of_nonneg_left (Spectral.sqrt_double d) (by positivity))

theorem mean_bound : ‖covarianceMean (covariance U Y y)‖ ≤ 210*p := by
  have hp := h.ppos
  have hd := h.dim
  have hd4 : 4 ≤ (d:ℝ) := by exact_mod_cast h.dimension
  have hc : ‖(RowVariation.radialCenter d:ℂ) - d‖ ≤ 1 := by
    rw [RowVariation.radialCenter,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hd4))]
    exact sub_le_self _ (by positivity)
  rw [covarianceMean,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (RowVariation.radialCenter d:ℂ) _).trans
    ((add_le_add h.inverse_mean hc).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (Spectral.sqrt_double d) hp.le,
    mul_le_mul_of_nonneg_left h.root hp.le,h.hp]

theorem tau_bound (ha : precisionScale d • A = (y:ℂ) • U+Y) : ‖tau A‖ ≤ 11000*p^2 := by
  have hp := h.ppos
  refine (norm_le_norm_sub_add _ (covarianceMean (covariance U Y y))).trans
    ((add_le_add (h.mean_error ha) h.mean_bound).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h.outer.upper (sq_nonneg p),
    mul_le_mul_of_nonneg_left h.hp hp.le,hp]

private theorem radial_small :
    2*‖1-4/(d:ℂ)‖*(210*p)/√(2*d) + (4/(d:ℝ))^2/2 ≤ 500*p*r := by
  have hd := h.dim
  have hp := h.ppos
  have he := h.outer.pos
  have hd4 : 4 ≤ (d:ℝ) := by exact_mod_cast h.dimension
  have hh : ‖1-4/(d:ℂ)‖ ≤ 1 := by
    have hi : 1-(4:ℂ)/d = ((1-4/(d:ℝ):ℝ):ℂ) := by push_cast;rfl
    rw [hi,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hd4))]
    exact sub_le_self _ (by positivity)
  have ht : 2*‖1-4/(d:ℂ)‖*(210*p)/√(2*d) ≤ 420*p*r := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh hp.le,
      mul_le_mul_of_nonneg_right h.outer.lower hp.le,
      mul_le_mul_of_nonneg_left (Spectral.sqrt_double d) (show 0 ≤ p*r by positivity)]
  have hu : √d ≤ (d:ℝ)^2 := by
    have h1 : √d ≤ (d:ℝ) := by rw [Real.sqrt_le_iff];exact ⟨hd.le,by nlinarith⟩
    exact h1.trans (by nlinarith)
  have hv : (4/(d:ℝ))^2/2 ≤ 8*r := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hu he.le,h.outer.lower]
  linarith only [ht,hv,mul_le_mul_of_nonneg_right h.hp he.le,he]

private theorem radial_inner (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    300*p*r + 10000*p^2*r*(‖tau A‖+210*p) + 2*‖1-4/(d:ℂ)‖*(210*p)/√(2*d) +
      (4/(d:ℝ))^2/2 ≤ 200000000*p^4*r := by
  have hp := h.ppos
  have he := h.outer.pos
  have h1 := mul_le_mul_of_nonneg_left (h.tau_bound ha) (show 0 ≤ p^2*r by positivity)
  have h2 (k : ℕ) (hk : k ≤ 4) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp hk) he.le
  linarith only [h1,h2 1 (by decide),h2 3 (by decide),h.radial_small,
    show 0 ≤ p^4*r by positivity]

theorem radial_bound {T : ℝ} (ht : y = Spectral.tilt d T)
    (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    ‖radialError A (covariance U Y y) T‖ ≤ 100000000*p^6*t^3 := by
  have hp := h.ppos
  have he := h.outer.pos
  have hu := radialError_bound h.hd A _ T (h.mean_error ha) h.covariance_sq h.mean_bound
  rw [show T^2/(2*d) = |y|^2/2 by rw [sq_abs,ht,tilt_sq];ring] at hu
  refine hu.trans ((mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) h.tilt 2) (by norm_num : (0:ℝ) ≤ 2))
      (h.radial_inner ha) (by positivity) (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le h.base 2) he.le).trans h.error_scale)
    (show 0 ≤ p^6 by positivity)]

theorem angular_bound {T : ℝ} (ht : y = Spectral.tilt d T)
    (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    ‖angularR A T/d‖ ≤ 11000000000*p^6*b^2 := by
  have hp := h.ppos
  have hD := h.dim
  have hh : angularR A T/d = fourthPart ((y:ℂ) • U + Y) ((y:ℂ)^2) -
      (y:ℂ)^2*(tau A)^2/2 := by
    rw [← ha,ht,← precisionShift_tilt,← fourthPart_eq h.hd,quarticLog,precisionShift]
    ring
  rw [hh]
  refine (norm_sub_le _ _).trans ((add_le_add h.fourth_bound le_rfl).trans ?_)
  rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg _) h.tilt 2)
    (pow_le_pow_left₀ (norm_nonneg _) (h.tau_bound ha) 2)
    (sq_nonneg _) (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.hp (show 0 ≤ p^5*b^2 by have := h.inner_scale.pos; positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.pos.le h.base 2)
      (show 0 ≤ p^6 by positivity),show 0 ≤ p^6*b^2 by positivity]

theorem angular_sharp {T : ℝ} (ht : y = Spectral.tilt d T)
    (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    ‖angularR A T/d‖ ≤ (p^6*b)^2 := by
  have hp := h.ppos
  refine (h.angular_bound ht ha).trans ?_
  rw [mul_pow,sq (p^6)]
  have hh : 11000000000 ≤ p^6 := (by norm_num : (11000000000:ℝ) ≤ 32000^6).trans
    (pow_le_pow_left₀ (by norm_num) h.large _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (sq_nonneg _)


theorem error_sharp {T : ℝ} (ht : y = Spectral.tilt d T)
    (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    (3000000000000*p^5*t^3+0+16*((d:ℝ)*(50*p*r)^3*‖(0:CMat d)‖^2))/2 +
      ‖radialError A (covariance U Y y) T‖ ≤ (p^6*t)^3 := by
  have hp := h.ppos
  have he := h.bound.pos
  have hu : 3000000000000*p^6 ≤ p^18 := by
    rw [show (18:ℕ) = 12+6 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (3000000000000:ℝ) ≤ 32000^12).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
  rw [norm_zero]
  linarith only [h.radial_bound ht ha,mul_le_mul_of_nonneg_right hu
    (show 0 ≤ t^3 by positivity),mul_le_mul_of_nonneg_right h.hp
    (show 0 ≤ p^5*t^3 by positivity),show 0 ≤ p^6*t^3 by positivity]

end Data

end EllipsoidFitting.CriticalCLT.Level.Free
