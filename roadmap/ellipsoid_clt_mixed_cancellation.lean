import roadmap.ellipsoid_clt_mixed_blend

/-!
# Evaluation of the signed polynomial at the mixed limiting moments

The cancellation of the two terms linear in the probe from the quartic
and the cancellation of the large tilt terms from the cubic leave only
the bounded integration variable t times the relative projection length.
-/

noncomputable section
open Matrix Real
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open RowVariation PilotWidth TighterWindow Spectral Graph.OriginalEstimatesProof

def law (n : ℕ) := (unitSemicircleMoment n : ℂ)
def beta : ℝ := 2*√2/(3*π)
def cubic (w b z s : ℂ) :=
  w*b*(4*z + 32/15*z^3 - 32/5*z^2*s + 12/5*z*s^2)
def quartic (b z s : ℂ) := 2*z^2*(z-2*s)^2-8*b^2*z^2*s^2

private theorem cancel_cubic (w b z t r : ℂ) (hw : w^2=2) :
    let M := ideal (w*b) (2*r)
    let q := blend1 (w*z) (-(w/2*t)) M law
    let u := blend3 (w*z) (-(w/2*t)) M law
    2*w*q + w*u/3 - t^2*q/w = cubic w b z (t*r) := by
  intro M q u
  have h2 : w⁻¹ = w/2 := by
    have hn : w ≠ 0 := by intro he; simp [he] at hw
    field_simp
    rw [hw]
  have h3 : w^3 = 2*w := by rw [pow_succ,hw]
  have h4 : w^4 = 4 := by rw [show w^4 = (w^2)^2 by ring,hw];norm_num
  have h5 : w^5 = 4*w := by rw [pow_succ,h4]
  rw [div_eq_mul_inv _ w,h2]
  simp only [q,u,M,cubic,blend1,blend3,ideal,law,semicircle_first,semicircle_third,
    Complex.ofReal_zero,mul_zero,add_zero]
  ring_nf
  simp only [h5,h3]
  ring

private theorem cancel_quartic (w b z t r : ℂ) (hw : w^2=2) :
    let M := ideal (w*b) (2*r)
    let q := blend1 (w*z) (-(w/2*t)) M law
    let u := blend2 (w*z) (-(w/2*t)) M law
    let v := blend4 (w*z) (-(w/2*t)) M law
    v/2 - t^2*u + t^4/4 - t^2*q^2/2 = quartic b z (t*r) := by
  intro M q u v
  have h4 : w^4 = 4 := by rw [show w^4 = (w^2)^2 by ring,hw];norm_num
  have h6 : w^6 = 8 := by rw [show w^6 = (w^2)^3 by ring,hw];norm_num
  simp only [q,u,v,M,quartic,blend1,blend2,blend4,ideal,law,semicircle_first,semicircle_second,
    semicircle_fourth,Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_ofNat,mul_zero,add_zero]
  ring_nf
  simp only [h6,h4,hw]
  ring

theorem beta_norm : ‖(beta:ℂ)‖ ≤ 20 := by
  rw [Complex.norm_real,Real.norm_eq_abs,beta,abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three,show √2 ≤ 2 by rw [Real.sqrt_le_iff];norm_num]

theorem root_sq : (√2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem root_norm : ‖(√2:ℂ)‖ ≤ 20 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.sqrt_le_iff]
  norm_num

theorem root_one : 1 ≤ ‖(√2:ℂ)‖ := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact Real.one_le_sqrt.mpr (by norm_num)

theorem base_eq : (base:ℂ) = (√2:ℂ)*beta := by
  have h : base = √2*beta := by
    rw [base,beta]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  exact_mod_cast h

theorem cubic_bound {L : ℝ} (hl : 20 ≤ L) {z s : ℂ} (hz : ‖z‖ ≤ L^2) (hs : ‖s‖ ≤ L^2) :
    ‖cubic (√2:ℂ) beta z s‖ ≤ L^20 := by
  have h4 := Close.const (x:=4) hl (by norm_num)
  have h5 := Close.const (x:=(32:ℂ)/15) hl (by rw [norm_div];norm_num)
  have h6 := Close.const (x:=(32:ℂ)/5) hl (by rw [norm_div];norm_num)
  have h7 := Close.const (x:=(12:ℂ)/5) hl (by rw [norm_div];norm_num)
  have hw := (Close.const hl root_norm).mul (Close.const hl beta_norm)
  have hu := Close.same hl hz
  have ht := Close.same hl hs
  have h1 := (h4.mul hu).add (h5.mul hu.cube)
  have h2 := h1.sub ((h6.mul hu.sq).mul ht)
  have h3 := h2.add ((h7.mul hu).mul ht.sq)
  exact ((hw.mul h3).weaken (j:=20) (by decide)).right

variable {L : ℝ} {z t r : ℂ}

theorem cubic_close (hl : 20 ≤ L) (ht : ‖t‖ ≤ L^102) {X Y : ℂ}
    (hx : Close L 125 X (blend1 ((√2:ℂ)*z) (-((√2:ℂ)/2*t)) (ideal base (2*r)) law))
    (hy : Close L 345 Y (blend3 ((√2:ℂ)*z) (-((√2:ℂ)/2*t)) (ideal base (2*r)) law)) :
    Close L 350 (2*(√2:ℂ)*X + (√2:ℂ)*Y/3 - t^2*X/(√2:ℂ)) (cubic (√2:ℂ) beta z (t*r)) := by
  have hw := Close.const hl root_norm
  have h2 := Close.const (x:=2) hl (by norm_num)
  have h1 := ((h2.mul hw).mul hx).add ((hw.mul hy).div 3 (by norm_num))
  have h3 := ((Close.same hl ht).sq.mul hx).div (√2:ℂ) root_one
  have h := (h1.sub h3).weaken (j:=350) (by decide)
  rw [base_eq] at h
  rw [← cancel_cubic _ _ _ _ _ root_sq]
  exact h

theorem quartic_close (hl : 20 ≤ L) (ht : ‖t‖ ≤ L^102) {X Y Z : ℂ}
    (hx : Close L 125 X (blend1 ((√2:ℂ)*z) (-((√2:ℂ)/2*t)) (ideal base (2*r)) law))
    (hy : Close L 235 Y (blend2 ((√2:ℂ)*z) (-((√2:ℂ)/2*t)) (ideal base (2*r)) law))
    (hz : Close L 455 Z (blend4 ((√2:ℂ)*z) (-((√2:ℂ)/2*t)) (ideal base (2*r)) law)) :
    Close L 460 (Z/2 - t^2*Y + t^4/4 - t^2*X^2/2) (quartic beta z (t*r)) := by
  have hT := Close.same hl ht
  have h1 := (hz.div 2 (by norm_num)).sub (hT.sq.mul hy)
  have h2 := h1.add (hT.fourth.div 4 (by norm_num))
  have h3 := h2.sub ((hT.sq.mul hx.sq).div 2 (by norm_num))
  have h := h3.weaken (j:=460) (by decide)
  rw [base_eq] at h
  rw [← cancel_quartic _ _ _ _ _ root_sq]
  exact h

private theorem close_sum (hl : 20 ≤ L) :
    L^460*(L^500)⁻¹+L^(350+20+1)*(L^500)⁻¹ ≤ 1/L^3 := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  have hh : L^460+L^(350+20+1) ≤ L^497 := by
    have hu : L^(350+20+1) ≤ L^460 := pow_le_pow_right₀ hp (by decide)
    have hw : L*L^460 ≤ L^497 := by rw [← pow_succ']; exact pow_le_pow_right₀ hp (by decide)
    linarith only [hu,hw,mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith) (by positivity : 0 ≤ L^460)]
  rw [← add_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ L^3)).trans_eq (pow_add L 497 3).symm

theorem polynomial_close (hl : 20 ≤ L) (hz : ‖z‖ ≤ L^2) (hs : ‖t*r‖ ≤ L^2)
    {P R : ℂ} (hp : Close L 350 P (cubic (√2:ℂ) beta z (t*r)))
    (hr : Close L 460 R (quartic beta z (t*r))) :
    ‖R + P^2/2 - signedPolynomial beta 4 z (t*r)‖ ≤ 1/L^3 := by
  have he : signedPolynomial beta 4 z (t*r) =
      quartic beta z (t*r) + (cubic (√2:ℂ) beta z (t*r))^2/2 := by
    unfold signedPolynomial quartic cubic
    push_cast
    rfl
  rw [he,add_sub_add_comm,← sub_div]
  refine (norm_add_le _ _).trans ((add_le_add hr.err ?_).trans (close_sum hl))
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) (by norm_num : 1 ≤ ‖(2:ℂ)‖)).trans
    (hp.square_error (by decide) (cubic_bound hl hz hs))

end EllipsoidFitting.CriticalCLT.GOE.Mixed
