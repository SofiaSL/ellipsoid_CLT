import roadmap.ellipsoid_clt_shift_process

/-!
# Deterministic allowance for the shifted energy recurrence

Weights travel backwards from the terminal tilt. A decreasing function of
the tilt controls the possible amplification of the exponential parameter.
The quantity (D+1)q² does not increase in a backwards step, so the error
proportional to q² costs only a harmonic sum on the terminal scale.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
variable {d m l : ℕ} {q a b : ℝ}


def amp (q : ℝ) := exp (2*q^2)
def mult (a q : ℝ) := 1+q^2/a
def clock (d l : ℕ) := 1 + ∑ i ∈ Finset.range l, 1 / D d i
def portion (d : ℕ) (a q : ℝ) :=
  2*d*log d^90 + (a+1)*q^2/log d^60
def budget (d l : ℕ) (q : ℝ) :=
  amp q * clock d l * portion d (D d l) q

lemma amp_one (q : ℝ) : 1 ≤ amp q := Real.one_le_exp_iff.mpr (by positivity)

lemma D_mono {i j : ℕ} (h : i ≤ j) : D d j ≤ D d i := by
  unfold D; gcongr

lemma D_step (d l : ℕ) : D d (l+1) = D d l-1 := by unfold D;push_cast;ring

lemma prev_control (ha : 1 ≤ a) (hq : q ∈ Icc (0:ℝ) 1) :
    prev a q ∈ Icc (0:ℝ) 1 ∧ (a+1)*(prev a q)^2 ≤ a*q^2 ∧
    mult a q * amp (prev a q) ≤ amp q := by
  have hp : 0 < a := by linarith
  have hq' := hq.1
  have hu := pow_le_one₀ hq.1 hq.2 (n:=2)
  have hm : 0 ≤ prev a q := by
    rw [prev,sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith
  have hh : prev a q ≤ q-q/(2*a) := by
    unfold prev
    gcongr
    nlinarith
  have hh' := pow_le_pow_left₀ hm hh 2
  refine ⟨⟨hm,hh.trans ((sub_le_self _ (by positivity)).trans hq.2)⟩,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ a+1)).trans
    rw [show q-q/(2*a) = q*(1-1/(2*a)) by ring,mul_pow,mul_left_comm]
    have h : (a+1)*(1-1/(2*a))^2 ≤ a := by field_simp;nlinarith
    simpa only [mul_comm (q^2)] using mul_le_mul_of_nonneg_left h (sq_nonneg q)
  · have h : q^2/a + 2*(q-q/(2*a))^2 ≤ 2*q^2 := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg q),sq_nonneg q]
    have he : mult a q ≤ exp (q^2/a) := by
      rw [mult,add_comm];exact add_one_le_exp _
    unfold amp
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
      (by rw [← exp_add,exp_le_exp];linarith only [hh',h])

lemma clock_one (ha : 0 < D d l) : 1 ≤ clock d l := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => ?_)
  exact one_div_nonneg.mpr (ha.le.trans (D_mono (Finset.mem_range.mp hi).le))

lemma clock_step (d l : ℕ) : clock d (l+1) = clock d l + 1/D d l := by
  rw [clock,clock,Finset.sum_range_succ,add_assoc]

lemma portion_prev (ha : 1 ≤ a) (hq : q ∈ Icc (0:ℝ) 1) :
    portion d a (prev a q) ≤ portion d (a-1) q := by
  rw [portion,portion,sub_add_cancel]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (prev_control ha hq).2.1
    (Even.pow_nonneg (by decide) _))

lemma payment (hd : 1 ≤ (d:ℝ)) (hl : 1 ≤ log d) (ha : 1 ≤ a)
    (hu : a ≤ (d:ℝ)^2) (q : ℝ) :
    d*log d^90/a + q^2/log d^60 + log d^5/d ≤ (1/a)*portion d (a-1) q := by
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
      (d*log d^90/D d l + q^2/log d^60 + log d^5/d) ≤ budget d (l+1) q := by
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

