import Ellipsoid.CLT.joint_tail

/-! # Conditional second moments at unequal levels -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open PilotWidth (cutoffTime)
variable {K M : SectionCone (MatE d)}

private lemma scalar {A B x y p q r t D : ℝ}
    (ha : 1-A ≤ 2*x+p ∧ 2*x ≤ 1-A ∧ 1-A ≤ D ∧ 0 ≤ 1-A)
    (hb : 1-B ≤ 2*y+q ∧ 2*y ≤ 1-B ∧ 1-B ≤ D ∧ 0 ≤ 1-B)
    (hr : 0 ≤ r) (h : |x-y| ≤ t+r) :
    (A-B)^2 ≤ (2*t)^2 + 2*D*(2*r+(p+q)) := by
  have hu : |A-B| ≤ 2*t+(2*r+(p+q)) := by
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hd : |A-B| ≤ D := by rw [abs_le]; constructor <;> linarith
  have hn : 0 ≤ 2*r+(p+q) := by linarith [abs_nonneg (x-y)]
  nlinarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (A-B)),
    mul_le_mul_of_nonneg_right hd hn,sq_nonneg (|A-B|-2*t),sq_abs (A-B)]

private lemma size (h : Large d) :
    (2*(22/log d^34))^2+2*(d:ℝ)^2*(2*(100/(d:ℝ)^7)+(4/(d:ℝ)^6+4/(d:ℝ)^6)) ≤
      1/log d^2 := by
  have hp := h.pos
  have hd := h.hd
  have h1 : (2*(22/log d^34))^2 ≤ 1/(2*log d^2) := by
    field_simp
    nlinarith only [pow_le_pow_right₀ h.one (by decide : 2 ≤ 66),h.high]
  have h2 : 2*(d:ℝ)^2*(2*(100/(d:ℝ)^7)+(4/(d:ℝ)^6+4/(d:ℝ)^6)) ≤
      1/(2*log d^2) := by
    field_simp
    have hu : 1000 * log d^2 ≤ (d:ℝ) := by
      exact (mul_le_mul_of_nonneg_right h.high (sq_nonneg _)).trans
        (by rw [← pow_succ'];exact h.pow (by decide))
    have he : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hm : (d:ℝ)^2 ≤ (d:ℝ)^5 := pow_le_pow_right₀ he (by decide)
    nlinarith only [hm,hu,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d),sq_nonneg (log d)]
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Nearby projections give a small second moment for the difference of the two losses.
Paper: Lemma 5.16. -/
theorem second (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (hK : Sym K) (hM : Sym M)
    (hc : Close K M) (hu : Tail a K) (hv : Tail 4 M)
    (ht : cutoffTime K ≤ log d^6) (hs : cutoffTime M ≤ log d^6) :
    (∫ g, (increment a K g - increment 4 M g)^2 ∂standardPointLaw d) ≤ 1/log d^2 := by
  have hi := ((inc_lp a K).sub (inc_lp 4 M)).integrable_sq
  obtain ⟨hj,hj',_⟩ := err_est h ha hK hM hc
  have hk : Integrable (tail a K) (standardPointLaw d) := boundaryCost_integrable _ _ _
  have hm : Integrable (tail 4 M) (standardPointLaw d) := boundaryCost_integrable _ _ _
  have hn := ((hj.const_mul 2).fun_add (hk.fun_add hm)).const_mul (2*(d:ℝ)^2)
  refine (integral_mono_ae hi ((integrable_const ((2*(22/log d^34))^2)).fun_add hn)
    ?_).trans ?_
  · filter_upwards [loss_gap h ha hK hM hc] with g hg
    exact scalar (trunc h a K g ht) (trunc h 4 M g hs) (integral_nonneg fun p =>
      add_nonneg (err_nonneg _ _ _ _ _) (err_nonneg _ _ _ _ _)) hg
  rw [integral_add (integrable_const _) hn,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_add (hj.const_mul 2) (hk.fun_add hm),integral_const_mul,
    integral_add hk hm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hj' (by norm_num)) (add_le_add hu hv))
    (by positivity))).trans (size h)

end EllipsoidFitting.CriticalCLT.Level.Joint
