import Ellipsoid.CLT.late_estimate
import Ellipsoid.CLT.shift_initial
import Ellipsoid.CLT.shift_iteration

/-! # Terminal energy control uniform over late prefixes -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
variable {d m l : ℕ} {q a b : ℝ}

lemma clock_bound (hl : 1 ≤ log d) (hm : l ≤ m)
    (hlog : log ((m:ℝ)+1) ≤ 3*log d) (hr : 1 ≤ D d l) : clock d l ≤ 7*log d := by
  have hr' := sub_nonneg.mp (zero_le_one.trans hr : 0 ≤ haarCenter d - l)
  have h := remaining_sum l l le_rfl
  have h' : log ((l:ℝ)+1) ≤ log ((m:ℝ)+1) := log_le_log (by positivity) (by gcongr)
  refine (add_le_add le_rfl (Finset.sum_le_sum (s:=Finset.range l) ?_)).trans
    (show 1 + (∑ i ∈ Finset.range l, 1 / ((l-i:ℕ):ℝ)) ≤ 7*log d from by linarith)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply one_div_le_one_div_of_le (by exact_mod_cast Nat.sub_pos_of_lt hi')
  rw [Nat.cast_sub hi'.le,D]
  gcongr

private lemma allowance {L r n : ℝ} (hl : 100 ≤ L) (hn : 1 ≤ n) (hr : n*L^900 ≤ r) :
    1 ≤ r ∧ 2*n*L^90 + (r+1)/L^60 ≤ 4*r/L^60 ∧
    L*(7*L)*(4*r/L^60) ≤ r/(2*L^56) ∧ 5*L ≤ 1/(n*L)*(r/(2*L^56)) := by
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hr' := (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ h1)).trans hr
  have hs (k : ℕ) (hk : k ≤ 900) := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 hk) (zero_le_one.trans hn)).trans hr
  refine ⟨hr',?_,?_,?_⟩
  · field_simp
    linarith only [hs 150 (by decide),hr']
  · field_simp
    nlinarith only [hl]
  · field_simp
    have h := hs 59 (by decide)
    linarith only [h,mul_le_mul_of_nonneg_right hl (show 0 ≤ n*L^58 by positivity),
      show 0 ≤ n*L^58 by positivity]

lemma late_eligible (hd : 1 ≤ (d:ℝ)) (hL : 100 ≤ log d) (hp : log d^240 ≤ (d:ℝ))
    (hl : Late.start d ≤ (l:ℝ)) : eligible d l 1 := by
  have h1 : 1 ≤ log d := by linarith
  have hv : 0 < log d := by linarith
  have hx : (d:ℝ)*log d^200 ≤ (d:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 (by decide : 200 ≤ 240)).trans hp)
      (by positivity : 0 ≤ (d:ℝ))).trans_eq (sq _).symm
  have hh := (le_div_iff₀ (by positivity)).mpr hx
  have hu : 3*((d:ℝ)^2/log d^200) ≤ (d:ℝ)^2/log d^170 := by
    field_simp
    linarith [le_self_pow₀ h1 (by decide : (30:ℕ) ≠ 0)]
  unfold Late.start at hl
  rw [eligible,D,haarCenter,one_pow,mul_one]
  linarith

lemma amp_bound (hL : 100 ≤ log d) : amp 1 ≤ log d := by
  rw [amp,one_pow,mul_one,show (2:ℝ)=1+1 by norm_num,exp_add]
  nlinarith [exp_one_lt_d9,exp_pos 1]

lemma budget_bound (hd : 1 ≤ (d:ℝ)) (hL : 100 ≤ log d) (hm : l ≤ m)
    (hlog : log ((m:ℝ)+1) ≤ 3*log d) (hr : (d:ℝ)*log d^900 ≤ D d l) :
    budget d l 1 ≤ D d l/(2*log d^56) := by
  obtain ⟨ha,hb,hc,-⟩ := allowance hL hd hr
  have hv : 0 < log d := by linarith
  have hh : 0 < D d l := by linarith
  have h1 := clock_bound (by linarith : 1 ≤ log d) hm hlog ha
  have ht := amp_bound hL
  rw [budget,portion,one_pow,mul_one]
  apply le_trans _ hc
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by unfold amp;positivity) |>.trans
    (mul_le_mul_of_nonneg_right ht (by positivity))) hb (by positivity) (by positivity)

def overshoot (d m l : ℕ) (i s : Bool) := {v : Cloud d m | v ∈ held d m l ∧
  D d l/log d^56 < U (prefixCone v l) i s 1 - 2*D d l}

lemma terminal_tail (hd : 0 < d) (hL : 100 ≤ log d) (hp : log d^240 ≤ (d:ℝ))
    (hb : Base d) (hrow : Row d) (i s : Bool)
    (hr : (d:ℝ)*log d^900 ≤ D d l) (hm : l ≤ m) (hlog : log ((m:ℝ)+1) ≤ 3*log d)
    (hl : Late.start d ≤ (l:ℝ)) :
    (pilotLawMeasure d m).real (overshoot d m l i s) ≤ 1/(d:ℝ)^5 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hv : 0 < log d := by linarith
  let c := 1/((d:ℝ)*log d)
  have hc : 0 ≤ c := by unfold c;positivity
  have hc' : c*amp 1 ≤ 1/(d:ℝ) := by unfold c;field_simp;exact amp_bound hL
  have hi := iterate hd hL hb hrow i s hr hm (show (1:ℝ) ∈ Icc 0 1 by simp)
    (late_eligible hd' hL hp hl) hc hc'
  have h := mul_meas_ge_le_integral_of_nonneg
    (.of_forall (exp_nonneg l i s 1 c)) (weight_int (m:=m) (d:=d) l i s 1 hc) ((d:ℝ)^5)
  rw [le_div_iff₀' (by positivity)]
  apply le_trans _ (h.trans hi)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨hv',hbad⟩
  change (d:ℝ)^5 ≤ weightExp l i s 1 c v
  rw [weightExp,indicator_of_mem hv',← Real.exp_log (by positivity : 0 < (d:ℝ)^5),
    Real.log_pow,exp_le_exp]
  push_cast
  apply (allowance hL hd' hr).2.2.2.trans
  apply mul_le_mul_of_nonneg_left _ hc
  rw [surplus,one_pow]
  have hbud := budget_bound hd' hL hm hlog hr
  rw [mul_comm (2:ℝ) (log d^56),← div_div] at hbud ⊢;linarith only [hbud,hbad]

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
