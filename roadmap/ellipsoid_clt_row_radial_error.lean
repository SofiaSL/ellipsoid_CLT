import roadmap.ellipsoid_clt_row_cubic_error

/-!
# Third-order radial error on the tilt segment

The trace of the pure inverse has a small discrepancy by the semicircle
identity. Its perturbation to first order is the trace of the directional
test. After dividing by the square root of the dimension, this identifies
the covariance mean with the linear statistic in the angular expansion.
-/

noncomputable section
open Real Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Spectral
open RowVariation

variable {d : ℕ} {U Y A S : CMat d} {y p η : ℝ}

/-! ## First-order approximation of the inverse -/

private theorem neumann_shift {M : CMat d} (hm : ‖M‖ < 1) :
    neumann M - 1 = M*neumann M := by
  have h : (1-M)*neumann M = 1 := mul_neg_geom_series _ hm
  rw [Matrix.sub_mul,Matrix.one_mul] at h
  exact sub_eq_iff_eq_add.mpr (by rw [← h];abel)

def covariance (U Y : CMat d) (y : ℝ) := neumann (probeShift U y + Y)

namespace ProbeData

variable (h : ProbeData U Y y p η)
include h

theorem covariance_norm : ‖covariance U Y y-1‖ ≤ 100*p*η := by
  rw [covariance,neumann_shift ((h.total_bound.trans_lt h.radius).trans (by norm_num))]
  exact (norm_mul_le _ _).trans ((mul_le_mul h.total_bound h.inverse_bound
    (norm_nonneg _) ((norm_nonneg _).trans h.total_bound)).trans_eq (by ring))

theorem covariance_sq : ‖1 - tau (covariance U Y y ^ 2)‖ ≤ 300*p*η := by
  let S := covariance U Y y
  have hs : ‖S‖ ≤ 2 := h.inverse_bound
  have he : S^2-1 = (S-1)*S+(S-1) := by noncomm_ring
  have hx : ‖S^2-1‖ ≤ 300*p*η := by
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
    ‖S-R-Y‖ ≤ 210*p*η*‖Y‖ := by
  intro S R
  have hp := h.ppos
  have he := h.pos
  have hm := probeShift_small h.op h.tiny_tilt
  have hr : ‖R‖ ≤ 2 := neumann_bound h.hd hm.le
  have ht : ‖R-1‖ ≤ 10*p*η := by
    unfold R
    rw [neumann_shift (hm.trans (by norm_num))]
    exact (norm_mul_le _ _).trans ((mul_le_mul h.shifted_bound hr
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hf : S-R = S*Y*R := neumann_variation (hm.trans (by norm_num))
    ((h.total_bound.trans_lt h.radius).trans (by norm_num))
  rw [hf,show S*Y*R-Y = (S-1)*Y*R+Y*(R-1) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h.covariance_norm
      (norm_nonneg _))) hr (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))).trans_eq (by ring))

private theorem covariance_remainder :
    ‖(covariance U Y y).trace - d - ((y:ℂ) • U+Y).trace‖ ≤ 10000*p^2*η*√d := by
  let S := covariance U Y y
  let R := neumann (probeShift U y)
  have hp := h.ppos
  have he := h.pos
  have hd := h.dim
  have hv : ‖(S-R-Y).trace‖ ≤ 8400*p^2*η*√d := by
    refine (norm_trace_le _).trans ((mul_le_mul_of_nonneg_left
      (h.covariance_variation.trans (mul_le_mul_of_nonneg_left h.test (by positivity)))
      hd.le).trans_eq ?_)
    field_simp
    rw [sq_sqrt hd.le]
    ring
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
  linarith only [mul_le_mul_of_nonneg_left h.lower (show 0 ≤ p^2 by positivity),
    mul_le_mul_of_nonneg_left h.hp hp.le, hp]

end ProbeData

/-! ## The covariance mean and the remaining radial correction -/

theorem tau_scaled (hd : 0 < d) (A : CMat d) :
    tau A = (precisionScale d • A).trace/(√(2*d):ℂ) := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu : (√2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ 0)
  have hn : (√d:ℂ) ≠ 0 := by exact_mod_cast (by positivity : √d ≠ 0)
  have hs : (√d:ℂ)^2 = d := by rw [← Complex.ofReal_pow,sq_sqrt hD.le];norm_cast
  rw [tau,precisionScale,trace_smul,smul_eq_mul,Real.sqrt_mul (by norm_num),Complex.ofReal_mul,
    ← hs]
  field_simp

private theorem sqrt_double (d : ℕ) : √d ≤ √(2*d) :=
  Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d])

namespace ProbeData

variable (h : ProbeData U Y y p η)
include h

theorem mean_error (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    ‖tau A - covarianceMean (covariance U Y y)‖ ≤ 10000*p^2*η := by
  have hp := h.ppos
  have he := h.pos
  have hd := h.dim
  rw [norm_sub_rev,covarianceMean,tau_scaled h.hd,ha,← sub_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact h.covariance_remainder.trans (mul_le_mul_of_nonneg_left (sqrt_double d) (by positivity))

theorem mean_bound : ‖covarianceMean (covariance U Y y)‖ ≤ 210*p := by
  have hp := h.ppos
  have hd := h.dim
  have hd4 : 4 ≤ (d:ℝ) := by exact_mod_cast h.dimension
  have hc : ‖(radialCenter d:ℂ) - d‖ ≤ 1 := by
    rw [radialCenter,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hd4))]
    exact sub_le_self _ (by positivity)
  rw [covarianceMean,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (radialCenter d:ℂ) _).trans
    ((add_le_add h.inverse_mean hc).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (sqrt_double d) hp.le,
    mul_le_mul_of_nonneg_left h.root hp.le,h.hp]

theorem tau_bound (ha : precisionScale d • A = (y:ℂ) • U+Y) : ‖tau A‖ ≤ 11000*p^2 := by
  have hp := h.ppos
  refine (norm_le_norm_sub_add _ (covarianceMean (covariance U Y y))).trans
    ((add_le_add (h.mean_error ha) h.mean_bound).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h.upper (sq_nonneg p),
    mul_le_mul_of_nonneg_left h.hp hp.le,hp]

private theorem radial_small :
    2*‖1-4/(d:ℂ)‖*(210*p)/√(2*d) + (4/(d:ℝ))^2/2 ≤ 500*p*η := by
  have hd := h.dim
  have hp := h.ppos
  have he := h.pos
  have hd4 : 4 ≤ (d:ℝ) := by exact_mod_cast h.dimension
  have hh : ‖1-4/(d:ℂ)‖ ≤ 1 := by
    have hi : 1-(4:ℂ)/d = ((1-4/(d:ℝ):ℝ):ℂ) := by push_cast;rfl
    rw [hi,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hd4))]
    exact sub_le_self _ (by positivity)
  have ht : 2*‖1-4/(d:ℂ)‖*(210*p)/√(2*d) ≤ 420*p*η := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh hp.le,
      mul_le_mul_of_nonneg_right h.lower hp.le,
      mul_le_mul_of_nonneg_left (sqrt_double d) (show 0 ≤ p*η by positivity)]
  have hu : √d ≤ (d:ℝ)^2 := by
    have h1 : √d ≤ (d:ℝ) := by rw [Real.sqrt_le_iff];exact ⟨hd.le,by nlinarith⟩
    exact h1.trans (by nlinarith)
  have hv : (4/(d:ℝ))^2/2 ≤ 8*η := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hu he.le,h.lower]
  linarith only [ht,hv,mul_le_mul_of_nonneg_right h.hp he.le,he]

private theorem radial_inner (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    300*p*η + 10000*p^2*η*(‖tau A‖+210*p) + 2*‖1-4/(d:ℂ)‖*(210*p)/√(2*d) +
      (4/(d:ℝ))^2/2 ≤ 200000000*p^4*η := by
  have hp := h.ppos
  have he := h.pos
  have h1 := mul_le_mul_of_nonneg_left (h.tau_bound ha) (show 0 ≤ p^2*η by positivity)
  have h2 (k : ℕ) (hk : k ≤ 4) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp hk) he.le
  linarith only [h1,h2 1 (by decide),h2 3 (by decide),h.radial_small,
    show 0 ≤ p^4*η by positivity]

theorem radial_bound {T : ℝ} (ht : y = Spectral.tilt d T)
    (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    ‖radialError A (covariance U Y y) T‖ ≤ 100000000*p^6*η^3 := by
  have hp := h.ppos
  have he := h.pos
  have hu := radialError_bound h.hd A _ T (h.mean_error ha) h.covariance_sq h.mean_bound
  rw [show T^2/(2*d) = |y|^2/2 by rw [sq_abs,ht,tilt_sq];ring] at hu
  exact hu.trans ((mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) h.tilt 2) (by norm_num : (0:ℝ) ≤ 2))
      (h.radial_inner ha) (by positivity) (by positivity)).trans_eq (by ring))

theorem angular_bound {T : ℝ} (ht : y = Spectral.tilt d T)
    (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    ‖angularR A T/d‖ ≤ 11000000000*p^6*η^2 := by
  have hp := h.ppos
  have he := h.pos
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
  linarith only [mul_le_mul_of_nonneg_left h.hp (show 0 ≤ p^5*η^2 by positivity),
    show 0 ≤ p^6*η^2 by positivity]

end ProbeData
end EllipsoidFitting.CriticalCLT.Spectral
