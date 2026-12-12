import roadmap.ellipsoid_clt_level_probe_frob

/-!
# Low-order terms for a nearly capped direction

A small operator bound controls convergence. The first angular
coefficient and its even correction have a sharper bound from the
Frobenius sandwich inequality. This implements the estimates in
the uncapping argument, equations (U6) and (U7).
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral RowVariation

variable {d : ℕ} {U Y A : CMat d} {y p η b r t : ℝ}

/-! ## Three parameters for the power series -/

/-- The typical tilt is bounded by pη. The operator radius is O(pr).
The nonlinear part of the second variation costs O(b) per two factors,
so the cubic remainder is governed by b²r rather than r³. -/
structure Scales (d : ℕ) (p η b r t : ℝ) : Prop extends ProbeScale d p η where
  base : η ≤ b
  inner : b ≤ t
  middle : t ≤ r
  error_scale : b^2*r ≤ t^3
  outer_small : p^20*r ≤ 1/3

namespace Scales

variable (h : Scales d p η b r t)
include h

theorem order : b ≤ r := h.inner.trans h.middle

theorem start : η ≤ t := h.base.trans h.inner

theorem finish : η ≤ r := h.start.trans h.middle

theorem enlarged {a : ℝ} (hl : η ≤ a) (hu : a ≤ r) : ProbeScale d p a :=
  ⟨h.dimension,h.large,h.pos.trans_le hl,h.lower.trans
    (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)),
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans h.outer_small⟩

theorem outer : ProbeScale d p r := h.enlarged h.finish le_rfl

theorem bound : ProbeScale d p t := h.enlarged h.start h.middle

theorem inner_scale : ProbeScale d p b := h.enlarged h.base h.order

end Scales

structure Data (U Y : CMat d) (y p η b r t : ℝ) : Prop extends Scales d p η b r t where
  hermitian : U.IsHermitian
  op : ‖U‖ ≤ 4
  test : ‖Y‖ ≤ 40*p*r
  size : hs Y ≤ 4*p
  pair : ∀ Z : CMat d, hs (Y*Z*Y) ≤ 1000*p^2*b*‖Z‖
  tilt : |y| ≤ p*η
  pure : DefectBound (traceDefect U) (4*p)
  directional : DefectBound (testDefect U Y) (4000*p/η)

namespace Data

variable (h : Data U Y y p η b r t)
include h

theorem tiny_tilt : |y| ≤ 1/256 := h.tilt.trans h.toProbeScale.tiny

theorem probe_bound : ‖(y:ℂ) • U‖ ≤ 4*p*η := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul h.tilt h.op (norm_nonneg _) (mul_pos h.ppos h.pos).le).trans_eq (by ring)

theorem shifted_bound : ‖probeShift U y‖ ≤ 5*p*η :=
  (probeShift_norm h.op h.tiny_tilt).trans (by linarith only [h.tilt])


theorem mixed {X : CMat d} (hx : ‖X‖ ≤ 5*p*η) : Mixed X Y (50*p) b r := by
  have hp := h.ppos
  have hb := h.inner_scale.pos
  have hr := h.outer.pos
  refine ⟨by positivity,hb.le,h.order,hx.trans ?_,(norm_add_le _ _).trans
    ((add_le_add hx h.test).trans ?_),h.size.trans (by linarith),fun Z => ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h.base hp.le,show 0 ≤ p*b by positivity]
  · linarith only [mul_le_mul_of_nonneg_left h.finish hp.le,show 0 ≤ p*r by positivity]
  rw [Matrix.mul_add]
  have h1 := (hs_right Y Z).trans (mul_le_mul_of_nonneg_right h.size (norm_nonneg _))
  refine (hs_add _ _).trans ((add_le_add ((hs_right _ _).trans
    (mul_le_mul h1 hx (norm_nonneg _) (by positivity))) (h.pair Z)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.base (show 0 ≤ p^2*‖Z‖ by positivity),
    show 0 ≤ p^2*b*‖Z‖ by positivity]

theorem raw : Mixed ((y:ℂ) • U) Y (50*p) b r := h.mixed
  (h.probe_bound.trans (by linarith only [(mul_pos h.ppos h.pos).le]))

theorem total_bound : ‖probeShift U y + Y‖ ≤ 50*p*r := (h.mixed h.shifted_bound).total

theorem norm_trace_linear : ‖2*((y:ℂ) • U+Y).trace/d‖ ≤ 100*p*η := by
  have hd := h.dim
  have hp := h.ppos
  have h1 := mul_le_mul_of_nonneg_left h.lower (show 0 ≤ p*√d by positivity)
  rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,div_le_iff₀ hd,trace_add]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_trace_le _).trans (mul_le_mul_of_nonneg_left h.probe_bound hd.le))
    ((hs_trace _).trans (mul_le_mul_of_nonneg_right h.size (Real.sqrt_nonneg _)))))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [show p*√d*(√d*η) = p*d*η by rw [← mul_assoc, mul_assoc p,← sq,sq_sqrt hd.le]] at h1
  linarith only [h1,show 0 ≤ p*√d by positivity]

/-! ## Cubic and fourth order contributions -/

open private Spectral.cubic_split Spectral.fourth_split Spectral.nonlinear
  from roadmap.ellipsoid_clt_row_polynomial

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

theorem cubic_sharp : ‖cubicPart ((y:ℂ) • U + Y) ((y:ℂ)^2)‖ ≤ p^6*b := by
  have hp := h.ppos
  have he := h.pos
  rw [Spectral.cubic_split]
  refine (norm_add_le _ _).trans (add_le_add h.norm_trace_linear
    (le_refl _ ) |>.trans ?_)
  rw [norm_div,Complex.norm_ofNat]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h.raw.third h.pure_cubic)) h.test_cubic)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  have hu : 100000000*p^4 ≤ p^6 := by
    rw [show (6:ℕ) = 2+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (100000000:ℝ) ≤ 32000^2).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hu he.le,
    mul_le_mul_of_nonneg_left h.base (show 0 ≤ p^6 by positivity),
    mul_le_mul_of_nonneg_left h.base (show 0 ≤ (p^6 - 125000*p^3) from by
      have h1 := pow_le_pow_left₀ (by norm_num) h.large 3
      linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ p^3 by positivity),
        show 0 ≤ p^3 by positivity]),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (show 3 ≤ (4:ℕ) by decide)) he.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (show 1 ≤ (4:ℕ) by decide)) he.le,
    show 0 ≤ p^4*η by positivity]

/-! ## Tightening the Taylor remainders -/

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
    ‖2*(y:ℂ)^2*Spectral.nonlinear ((y:ℂ) • U) Y 0‖ ≤ 5000*p^4*η^2 := by
  have hp := h.ppos
  have he := h.pos
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) h.tilt 2) (by norm_num : (0:ℝ) ≤ 2))
    h.raw.second (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem fourth_bound :
    ‖fourthPart ((y:ℂ) • U + Y) ((y:ℂ)^2)‖ ≤ 10000000000*p^5*b^2 := by
  have hp := h.ppos
  rw [Spectral.fourth_split,norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (h.raw.higher 0) h.quadratic)) h.pure_fourth)) h.test_fourth))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hx := pow_le_pow_left₀ h.pos.le h.base 2
  have hb := h.inner_scale.pos
  norm_num only [Nat.cast_zero,zero_add,pow_zero,mul_one]
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ p^5 by positivity),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ p^4 by positivity),
    mul_le_mul_of_nonneg_right h.hp (show 0 ≤ p^4*b^2 by positivity),
    show 0 ≤ p^4*b^2 by positivity]

end Data

end EllipsoidFitting.CriticalCLT.Level.Free
