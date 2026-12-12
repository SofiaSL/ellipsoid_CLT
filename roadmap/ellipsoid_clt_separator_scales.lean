import roadmap.ellipsoid_clt_separator_frozen

/-!
# Rates for the two nets and the interpolation

Use radius d⁻⁴ for both nets, temperature parameter d(log d)³⁰⁰⁰ and
deviation d/(log d)²⁴⁰⁰. The entropy, interpolation and extension costs
are each bounded by this deviation for all sufficiently large d.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Separator

variable {d m : ℕ}

def deviation (d : ℕ) := (d:ℝ)/(log d ^ 2400)

private theorem entropy_le (hd : 2 ≤ d) (hp : 6 ≤ log d) (q N : ℕ) (hq : q ≤ d^2)
    (hN : (N:ℝ) ≤ (1+2/(1/(d:ℝ)^4))^q) :
    log N / (d*log d^3000) ≤ deviation d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by linarith only [hd']
  have hD : (0:ℝ) < d := by linarith only [hd']
  have hp1 : 1 ≤ log d := by linarith only [hp]
  have hp' : 0 < log d := by linarith only [hp]
  unfold deviation
  by_cases h : N = 0
  · simp only [h,Nat.cast_zero,log_zero,zero_div]; positivity
  have hq' : (q:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hq
  have hb : 1+2/(1/(d:ℝ)^4) ≤ (d:ℝ)^6 := by
    rw [one_div,div_inv_eq_mul,show 6 = (2:ℕ)+4 by decide,pow_add]
    have h4 := one_le_pow₀ (n:=4) hd1
    have h2 : 3 ≤ (d:ℝ)^2 := by nlinarith only [hd']
    linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (d:ℝ)^4), h4]
  have hl := log_le_log (by positivity : (0:ℝ) < N)
    (hN.trans (pow_le_pow_left₀ (by positivity) hb q))
  rw [log_pow,log_pow] at hl
  norm_num at hl
  have hv : log N ≤ (d:ℝ)^2 * (6 * log d) := hl.trans
    (mul_le_mul_of_nonneg_right hq' (by positivity))
  refine (div_le_div_of_nonneg_right hv (by positivity)).trans ?_
  have h6 : 6 ≤ log d ^ 599 := hp.trans (le_self_pow₀ hp1 (by decide))
  field_simp
  linarith only [h6]

private theorem transfer_cost {D p : ℝ} (hD : 0 < D) (hp : 6000000 ≤ p) :
    5952 * (D*p^3000)^2 * (1 / (√D * p ^ 10000)) * (10/√D)^3 * D ≤ D/p^2400 := by
  have hp1 : 1 ≤ p := by linarith
  have hp' : 0 < p := by linarith
  have h6 : 5952000 ≤ p ^ 1600 := (show 5952000 ≤ p by linarith only [hp]).trans
    (le_self_pow₀ hp1 (by decide))
  have h4 : (√D)^4 = D^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt hD.le]
  rw [mul_pow,← pow_mul,show 3000 * 2 = (6000:ℕ) by decide]
  field_simp
  rw [h4]
  nlinarith only [mul_le_mul_of_nonneg_right h6 (sq_nonneg D)]

private theorem net_cost {D M p : ℝ} (hD : 1 ≤ D) (hm : M ≤ D^2)
    (hp : 6000000 ≤ p) (hs : 10000 * p^2400 ≤ √D) :
    4*√D + M * (1/D^4 * (41*√D)) + D/p^2400 + D/p^2400 + 6000*√D +
      5952 * (D*p^3000)^2 * (1 / (√D * p ^ 10000)) * (10/√D)^3 * D +
      1/D^4 * (M * (2*D)) + D/p^2400 ≤ D/(64*p^2200) := by
  have hD' : 0 < D := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp' : 0 < p := by linarith
  have h1 : 1 ≤ √D := Real.one_le_sqrt.mpr hD
  have hA : M * (1/D^4 * (41*√D)) ≤ 41*√D := by
    rw [← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_one_of_le₀ (hm.trans (pow_le_pow_right₀ hD (by decide))) (by positivity)
  have hB : 1/D^4 * (M * (2*D)) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity))
      (by positivity)).trans ?_
    field_simp
    linarith only [hD]
  have hC : 10000*√D ≤ D/p^2400 := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hs (sqrt_nonneg D)
    rw [← sq,sq_sqrt hD'.le] at h
    linarith only [h]
  have hE : 10 * (D/p^2400) ≤ D/(64*p^2200) := by
    have hu : 640 ≤ p^200 := (show 640 ≤ p by linarith).trans (le_self_pow₀ hp1 (by decide))
    field_simp
    linarith only [hu]
  linarith only [h1,hA,hB,hC,hE,transfer_cost hD' hp]

theorem eventually_net_scales {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∀ᶠ d : ℕ in atTop, NetScales d (n d) (1/(d:ℝ)^4) (d*log d^3000)
      (deviation d) (deviation d) := by
  filter_upwards [eventually_size hn,eventually_ge_atTop 2,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 6000000,
    eventually_log_gap 10000 2400 0] with d hm hd hp hs
  change 6000000 ≤ log d at hp
  have hD : 0 < d := by omega
  have hM : (n d:ℝ) ≤ (d:ℝ)^2 := by linarith only [hm,sq_nonneg (d:ℝ)]
  have hl : 0 < log d := by linarith only [hp]
  rw [pow_zero,div_one,div_le_iff₀ (by positivity),one_mul] at hs
  exact ⟨hD,by exact_mod_cast hM,hl,by positivity,by positivity,by unfold deviation; positivity,
    entropy_le hd (by linarith only [hp]),
    net_cost (by exact_mod_cast (show 1 ≤ d by omega)) hM hp hs⟩

end EllipsoidFitting.CriticalCLT.Separator
