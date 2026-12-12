import Ellipsoid.CLT.mixed_cancellation

/-! # Trace estimates for the signed scalar test at small radius

Only the two traces with three copies of the direction require a factor of
the radius. The trace with four copies has coefficient zero after integration.
-/

noncomputable section
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
variable {M P : ℕ → ℂ} {L r : ℝ}

structure Control (M P : ℕ → ℂ) (r L : ℝ) : Prop where
  large : 10^20 ≤ L
  pos : 0 < r
  small : r ≤ (L^23)⁻¹
  m0 : ‖M 0‖ ≤ 20
  m5 : r*‖M 5‖ ≤ 4*(L^23)⁻¹
  m7 : ‖M 7‖ ≤ (L^23)⁻¹
  m8 : r*‖M 8‖ ≤ 4*(L^23)⁻¹
  pair : ‖2*M 9 + M 10 - 2*M 4 - M 0^2‖ ≤ (L^23)⁻¹
  second : ‖M 2 - M 0‖ ≤ 10*r*(L^23)⁻¹
  third : ‖M 3 - 2*M 1 - M 0*P 1‖ ≤ 40*r*(L^23)⁻¹
  p1 : ‖P 1‖ ≤ r^2*(L^23)⁻¹
  p3 : ‖P 3/3 - P 1‖ ≤ 2*r^2*(L^23)⁻¹
  p4 : ‖P 4/2 - 2*P 2 + 1 - P 1^2‖ ≤ 5*r^2*(L^23)⁻¹

namespace Control
variable (h : Control M P r L)
include h

lemma one : 1 ≤ L := by linarith only [h.large]
lemma le_one : r ≤ 1 := h.small.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.one))

end Control

lemma sum_cost (hl : 10^20 ≤ L) (hr : 0 < r) (hr' : r ≤ (L^80)⁻¹) :
    10^9*L^4*(L^23)⁻¹/r^2 + L^44 ≤ 1/(L^18*r^2) := by
  have hh : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hu : L^80*r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (by rw [one_div];exact hr')
  have h1 : 10^9*L^4*(L^23)⁻¹/r^2 ≤ 1/(2*(L^18*r^2)) := by
    field_simp;linarith
  have h3 : L^44 ≤ 1/(2*(L^18*r^2)) := by
    field_simp
    have he : 2*L^62 ≤ L^160 := by
      rw [show (160:ℕ)=98+62 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ hh (by decide : (98:ℕ) ≠ 0)])
        (by positivity)
    have hf := pow_le_pow_left₀ (by positivity) hu 2
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg r),hf]
  exact (add_le_add h1 h3).trans_eq (by ring)

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
