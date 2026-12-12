import roadmap.ellipsoid_clt_row_lift

/-!
# Uniform scaling of the trace expansion

Write η for the square root of d divided by the statistical dimension.
The natural tilt variable y has size at most pη. In the row test the
operator norm is bounded by 40p/√d, which controls terms containing at
least two copies of the test without a trace concentration argument.
-/

noncomputable section
open Real Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Spectral
open RowVariation

variable {d : ℕ} {U Y : CMat d} {y p η : ℝ}

/-! ## Scales for the uniform expansion -/

structure ProbeScale (d : ℕ) (p η : ℝ) : Prop where
  dimension : 4 ≤ d
  large : 32000 ≤ p
  pos : 0 < η
  lower : 1 ≤ √d*η
  small : p^20*η ≤ 1/3

namespace ProbeScale

theorem hd (h : ProbeScale d p η) : 0 < d := by have := h.dimension;omega

theorem dim (h : ProbeScale d p η) : 0 < (d:ℝ) := by exact_mod_cast h.hd

theorem root (h : ProbeScale d p η) : 1 ≤ √d := by
  rw [Real.le_sqrt (by norm_num) h.dim.le,one_pow]
  exact_mod_cast h.hd

theorem hp (h : ProbeScale d p η) : 1 ≤ p := by linarith [h.large]

theorem ppos (h : ProbeScale d p η) : 0 < p := by linarith [h.hp]

theorem tiny (h : ProbeScale d p η) : p*η ≤ 1/256 := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (show 2 ≤ (20:ℕ) by decide)) h.pos.le
  linarith only [hh,h.small,mul_le_mul_of_nonneg_right h.large (mul_pos h.ppos h.pos).le,
    (mul_pos h.ppos h.pos).le]

theorem upper (h : ProbeScale d p η) : η ≤ 1 := by
  linarith only [h.tiny,mul_le_mul_of_nonneg_right h.hp h.pos.le]

theorem radius (h : ProbeScale d p η) : 50*p*η < 1/2 := by linarith [h.tiny]

theorem error (h : ProbeScale d p η) : 0 ≤ p^20*η := mul_nonneg (by positivity) h.pos.le

end ProbeScale

structure ProbeData (U Y : CMat d) (y p η : ℝ) : Prop extends ProbeScale d p η where
  hermitian : U.IsHermitian
  op : ‖U‖ ≤ 4
  test : ‖Y‖ ≤ 40*p/√d
  tilt : |y| ≤ p*η
  pure : DefectBound (traceDefect U) (4*p)
  directional : DefectBound (testDefect U Y) (4000*p/η)

namespace ProbeData

variable (h : ProbeData U Y y p η)
include h

theorem tiny_tilt : |y| ≤ 1/256 := h.tilt.trans h.toProbeScale.tiny

theorem probe_bound : ‖(y:ℂ) • U‖ ≤ 4*p*η := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul h.tilt h.op (norm_nonneg _) (mul_pos h.ppos h.pos).le).trans_eq (by ring)

theorem test_bound : ‖Y‖ ≤ 40*p*η := by
  have hp := h.ppos
  have hd := h.dim
  refine h.test.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left h.lower (show 0 ≤ 40*p by positivity)]

theorem test_variance : (d:ℝ)*‖Y‖^2 ≤ 1600*p^2 := by
  have hd := h.dim
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.test 2) hd.le).trans_eq ?_
  rw [div_pow,Real.sq_sqrt hd.le]
  field_simp
  ring

theorem shifted_bound : ‖probeShift U y‖ ≤ 5*p*η :=
  (probeShift_norm h.op h.tiny_tilt).trans (by linarith only [h.tilt])

theorem total_bound : ‖probeShift U y + Y‖ ≤ 50*p*η :=
  (norm_add_le _ _).trans ((add_le_add h.shifted_bound h.test_bound).trans
    (by linarith only [(mul_pos h.ppos h.pos).le]))

theorem mixed_bound : ‖(y:ℂ) • U+Y‖ ≤ 50*p*η :=
  (norm_add_le _ _).trans ((add_le_add h.probe_bound h.test_bound).trans
    (by linarith only [(mul_pos h.ppos h.pos).le]))

theorem pure_error : ‖pureTail ((y:ℂ) • U) ((y:ℂ)^2)‖ ≤ 1200000000*p^3*η^2 := by
  have hp := h.ppos
  exact (pureTail_defect_bound h.hermitian h.op h.tiny_tilt h.pure).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h.tilt 2)
      (by positivity)).trans_eq (by ring))

theorem linear_error :
    ‖(Y*resolventRemainder ((y:ℂ) • U) ((y:ℂ)^2)).trace‖ ≤ 40000000000*p^4*η^2 := by
  have hp := h.ppos
  have he := h.pos
  exact (resolventRemainder_defect_bound Y h.op h.tiny_tilt h.directional).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h.tilt 3)
      (by positivity)).trans_eq (by field_simp;ring))

theorem traces {A : CMat d} {T : ℝ}
    (ha : precisionScale d • A = (y:ℂ) • U+Y) (ht : precisionShift d T = (y:ℂ)^2) :
    TraceBounds A ((y:ℂ) • U) Y T (50*p*η) (1200000000*p^3*η^2) (40000000000*p^4*η^2) := by
  have hp := (mul_pos h.ppos h.pos).le
  refine ⟨ha,h.probe_bound.trans (by linarith),h.test_bound.trans (by linarith),?_,?_,?_,
    h.radius,?_,?_⟩
  · rw [ht,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [h.tilt]) _
  · rw [ht]
    exact h.shifted_bound.trans (by linarith)
  · rw [ht]
    exact h.total_bound
  · rw [ht]
    exact h.pure_error
  · rw [ht]
    exact h.linear_error

/-! ## Dimension-free bounds for nonlinear mixed terms -/

theorem trace_variation_bound (k : ℕ) :
    ‖traceTerm ((y:ℂ) • U + Y) (k+1) - traceTerm ((y:ℂ) • U) (k+1) -
      (Y*((y:ℂ) • U)^(k+1)).trace‖ ≤ ((k:ℝ)+1)*(50*p*η)^k*(1600*p^2) := by
  have hp := h.ppos
  have he := h.pos
  refine (traceTerm_mixed (h.probe_bound.trans (show 4*p*η ≤ 50*p*η by
    linarith only [show 0 ≤ p*η by positivity])) h.mixed_bound k).trans ?_
  exact (le_of_eq (by ring : (d:ℝ)*((k:ℝ)+1)*(50*p*η)^k*‖Y‖^2 =
    ((k:ℝ)+1)*(50*p*η)^k*((d:ℝ)*‖Y‖^2))).trans
      (mul_le_mul_of_nonneg_left h.test_variance (by positivity))

theorem norm_trace_linear :
    ‖2*((y:ℂ) • U+Y).trace/d‖ ≤ 100*p*η := by
  have hd := h.dim
  rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,div_le_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left ((norm_trace_le _).trans
    (mul_le_mul_of_nonneg_left h.mixed_bound hd.le)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem mixed_error :
    16*((d:ℝ)*(50*p*η)^3*‖Y‖^2) ≤ 3200000000*p^5*η^2 := by
  have hp := h.ppos
  have he := h.pos
  rw [mul_right_comm (d:ℝ),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.test_variance
    (by norm_num : (0:ℝ) ≤ 16)) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.upper (show 0 ≤ p^5*η^2 by positivity)]

end ProbeData
end EllipsoidFitting.CriticalCLT.Spectral
