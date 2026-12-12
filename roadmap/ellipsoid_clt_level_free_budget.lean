import roadmap.ellipsoid_clt_level_free_ends

/-!
# Allowance for the smaller shift on the free section

At the smaller shift the row loss has an additional factor of the
inverse logarithm to power 52. The common backward clock and tilt from
the capped iteration still apply.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral PilotWidth
open PilotWidth.Shift (Pair law D prev amp mult clock prev_control D_step D_lower D_upper
  D_mono eligible base_eligible prev_eligible cutoff_nonneg conditional_mgf clock_one clock_step
  clock_bound amp_one amp_bound late_eligible clipped regression_bound regression_error factor_one
  normalized_error slope Regime sign terminal_range)
variable {d m l : ℕ} {q a : ℝ}
def portion (d : ℕ) (a q : ℝ) :=
  2*d*log d^90 + (a+1)*q^2/log d^112
def budget (d l : ℕ) (q : ℝ) :=
  amp q * clock d l * portion d (D d l) q

lemma portion_prev (ha : 1 ≤ a) (hq : q ∈ Icc (0:ℝ) 1) :
    portion d a (prev a q) ≤ portion d (a-1) q := by
  rw [portion,portion,sub_add_cancel]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (prev_control ha hq).2.1
    (Even.pow_nonneg (by decide) _))

lemma payment (hd : 1 ≤ (d:ℝ)) (hl : 1 ≤ log d) (ha : 1 ≤ a)
    (hu : a ≤ (d:ℝ)^2) (q : ℝ) :
    d*log d^90/a + q^2/log d^112 + log d^5/d ≤ (1/a)*portion d (a-1) q := by
  have hD : 0 < (d:ℝ) := by linarith
  have hL : 0 < log d := by linarith
  have hA : 0 < a := by linarith
  have hx : log d^5/d ≤ d*log d^90/a := by
    rw [div_le_div_iff₀ hD hA]
    linarith only [mul_le_mul (pow_le_pow_right₀ hl (by decide : 5 ≤ 90)) hu hA.le
      (by positivity)]
  refine (add_le_add le_rfl hx).trans_eq ?_
  rw [portion,sub_add_cancel]
  field_simp
  ring

lemma budget_step (hd : 1 ≤ (d:ℝ)) (hl : 1 ≤ log d) (ha : 1 ≤ D d l)
    (hu : D d l ≤ (d:ℝ)^2) (hq : q ∈ Icc (0:ℝ) 1) :
    mult (D d l) q * budget d l (prev (D d l) q) +
      (d*log d^90/D d l + q^2/log d^112 + log d^5/d) ≤ budget d (l+1) q := by
  have ha' : 0 < D d l := by linarith
  have hC := clock_one ha'
  have hC' : 0 ≤ clock d l := by linarith
  have hL : 0 < log d := by linarith
  have hp : 0 ≤ portion d (D d l) (prev (D d l) q) := by unfold portion;positivity
  have hp' := portion_prev (d:=d) ha hq
  have he := (prev_control ha hq).2.2
  rw [budget,budget,clock_step,D_step,← mul_assoc,← mul_assoc,mul_add (amp q),add_mul]
  apply add_le_add
  · exact mul_le_mul (mul_le_mul_of_nonneg_right he hC') hp' hp
      (mul_nonneg (exp_pos _).le hC')
  · apply (payment hd hl ha hu q).trans
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (by positivity) (hp.trans hp')) (amp_one _)

lemma allowance {L r n : ℝ} (hl : 100 ≤ L) (hn : 1 ≤ n) (hr : n*L^900 ≤ r) :
    1 ≤ r ∧ 2*n*L^90 + (r+1)/L^112 ≤ 4*r/L^112 ∧
    L*(7*L)*(4*r/L^112) ≤ r/(2*L^108) ∧ 5*L ≤ 1/(n*L)*(r/(2*L^108)) := by
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hr' := (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ h1)).trans hr
  have hs (k : ℕ) (hk : k ≤ 900) := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 hk) (zero_le_one.trans hn)).trans hr
  refine ⟨hr',?_,?_,?_⟩
  · field_simp
    linarith only [hs 202 (by decide),hr']
  · field_simp
    nlinarith only [hl]
  · field_simp
    have h := hs 111 (by decide)
    linarith only [h,mul_le_mul_of_nonneg_right hl (show 0 ≤ n*L^110 by positivity),
      show 0 ≤ n*L^110 by positivity]

lemma budget_bound (hd : 1 ≤ (d:ℝ)) (hL : 100 ≤ log d) (hm : l ≤ m)
    (hlog : log ((m:ℝ)+1) ≤ 3*log d) (hr : (d:ℝ)*log d^900 ≤ D d l) :
    budget d l 1 ≤ D d l/(2*log d^108) := by
  obtain ⟨ha,hb,hc,-⟩ := allowance hL hd hr
  have hv : 0 < log d := by linarith
  have hh : 0 < D d l := by linarith
  have h1 := clock_bound (by linarith : 1 ≤ log d) hm hlog ha
  have ht := amp_bound hL
  rw [budget,portion,one_pow,mul_one]
  apply le_trans _ hc
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by unfold amp;positivity) |>.trans
    (mul_le_mul_of_nonneg_right ht (by positivity))) hb (by positivity) (by positivity)

end EllipsoidFitting.CriticalCLT.Level.Free
