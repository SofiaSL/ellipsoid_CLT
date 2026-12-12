import Ellipsoid.CLT.support_condition

/-!
# Uniform lower bound for the support of a reserved block

The finite-sample bound is summed with the specified rates. In particular,
the heavy-part entropy counts multisets of bin averages, while the light
deviation absorbs a union over ordered pairs of grids on the entire block.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow Separator
open private ratio_lower from Ellipsoid.CLT.separator_margin

variable {d m N : ℕ} {s : Finset (Fin m)}

private theorem design_cost (hd : (3:ℝ) ≤ d) (hr : 100 * (d:ℝ) ≤ s.card) :
    9^d * exp (-(s.card:ℝ)) ≤ 1/(d:ℝ)^8 := by
  have h : 0 < (d:ℝ) := by linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,log_div (by positivity)
      (by positivity),log_one,log_pow]
  have hp : log 9 ≤ 9 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]
  norm_num
  linarith only [hr,h,log_le_sub_one_of_pos h,mul_le_mul_of_nonneg_left hp h.le]

private theorem grids_cost {D M n : ℝ} (hd : 3 ≤ D) (hm : M ≤ D^2) (hm' : 0 ≤ M)
    (hn : n ≤ D^10) (hn' : 0 ≤ n) :
    2*n+1 ≤ D^11 ∧ (M+1)*(2*(M*n)+1) ≤ D^16 ∧ M*D*(M*D+2) ≤ D^8 := by
  have hd' : 1 ≤ D := by linarith
  have hd0 : 0 < D := by linarith
  have aux {x : ℝ} {k : ℕ} (hx : x ≤ D^k) : 2*x+1 ≤ D^(k+1) := by
    rw [pow_succ]
    linarith only [hx,one_le_pow₀ (n:=k) hd',
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ D^k)]
  have h1 : M+1 ≤ D^3 := by linarith only [show 2*M+1 ≤ D^3 from aux hm,hm']
  have h2 : M*n ≤ D^12 :=
    (mul_le_mul hm hn hn' (by positivity)).trans_eq (by rw [← pow_add])
  have h3 : M*D ≤ D^3 := by rw [pow_succ]; gcongr
  have h4 : M*D+2 ≤ D^5 := by
    refine le_trans ?_ (pow_le_pow_right₀ hd' (show 4 ≤ (5:ℕ) by decide))
    rw [pow_succ]
    linarith only [h3,one_le_pow₀ (n:=3) hd',
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ D^3)]
  exact ⟨aux hn,(mul_le_mul h1 (aux h2) (by positivity) (by positivity)).trans_eq
    (by rw [← pow_add]),(mul_le_mul h3 h4 (by positivity) (by positivity)).trans_eq
    (by rw [← pow_add])⟩

private theorem heavy_cost {D M n : ℝ} {k : ℕ} (hd : 0 < D)
    (hp : 100000 ≤ log D) (hm : M ≤ D^2) (hm' : 0 ≤ M) (hn : 0 ≤ n)
    (hu : (M+1)*(2*(M*n)+1) ≤ D^16) (hk : (k:ℝ) ≤ log D ^ 2500) :
    ((M+1)*(2*(M*n)+1))^k * (M*(2*exp (-(log D ^ 3000)))) ≤ 1/(3*D) := by
  have hp0 : 0 < log D := by linarith
  have hp1 : 1 ≤ log D := by linarith
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hu k)
    (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity) (by positivity)).trans ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by positivity)
    (by positivity),log_pow,log_mul (by positivity) (by positivity),log_exp,
    log_div (by positivity) (by positivity),log_one,log_mul (by positivity) hd.ne']
  norm_num
  have hbig : 100000 * log D ^ 2501 ≤ log D ^ 3000 := by
    refine (mul_le_mul_of_nonneg_right (hp.trans
      (le_self_pow₀ hp1 (show (499:ℕ) ≠ 0 by decide))) (by positivity)).trans_eq ?_
    rw [← pow_add]
  have hsmall := mul_le_mul_of_nonneg_right hk hp0.le
  rw [← pow_succ,show 2500+1 = (2501:ℕ) by decide] at hsmall
  linarith only [hsmall,hbig,le_self_pow₀ hp1 (show (2501:ℕ) ≠ 0 by decide),hp,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

private theorem light_cost {D n L t : ℝ} {r : ℕ} (hd : 0 < D)
    (hp : 100000 ≤ log D) (hr : 1 ≤ (r:ℝ)) (hn : 0 ≤ n) (hu : 2*n+1 ≤ D^11)
    (he : 40*r*log D ≤ t^2/(2*L^2)) :
    ((2*n+1)^r)^2 * exp (-t^2/(2*L^2)) ≤ 1/(3*D) := by
  have hp0 : 0 < log D := by linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) hu r) 2) (exp_pos _).le).trans ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_exp,neg_div,
    log_div (by positivity) (by positivity),log_one,log_mul (by positivity) hd.ne']
  norm_num
  linarith only [he,mul_le_mul_of_nonneg_right hr hp0.le,hp,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

private theorem light_scales {D r p : ℝ} (hd : 3 ≤ D)
    (hp : 100000 ≤ p) (hr : 100 * D ≤ r) (hu : r ≤ D*p^1000)
    (hs : 10*p^1500 ≤ √D) :
    let L := 10*√r/√D * (p^3500)⁻¹
    let t := √r/(2*p^1500)
    0 < L ∧ L ≤ 1 ∧ 0 ≤ t ∧ t+3 ≤ √r/p^1500 ∧ 40*r*p ≤ t^2/(2*L^2) := by
  have hd' : 0 < D := by linarith
  have hr' : 0 < r := by linarith
  have hp' : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hv : 10*p^1500 ≤ √r := hs.trans (sqrt_le_sqrt (by linarith only [hr,hd]))
  refine ⟨by positivity,?_,by positivity,?_,?_⟩
  · have h : 10*√r ≤ √D * p^3500 := by
      have hr1 := sqrt_le_sqrt hu
      rw [sqrt_mul hd'.le,show 1000 = (500:ℕ)*2 by decide,pow_mul,
        sqrt_sq (by positivity)] at hr1
      have hp2 : 10 * p^500 ≤ p^3500 := by
        refine (mul_le_mul_of_nonneg_right
          ((show 10 ≤ p by linarith only [hp]).trans
            (le_self_pow₀ hp1 (show (3000:ℕ) ≠ 0 by decide))) (by positivity)).trans_eq ?_
        rw [← pow_add]
      linarith only [hr1,mul_le_mul_of_nonneg_left hp2 (sqrt_nonneg D)]
    rw [← div_eq_mul_inv,div_le_one (by positivity),div_le_iff₀ (by positivity),mul_comm (p^3500)]
    exact h
  · field_simp
    linarith only [hv,show 0 ≤ p^1500 by positivity]
  · have h : 32000*r ≤ D*p^3999 := by
      have hp2 := (show 32000 ≤ p by linarith only [hp]).trans
        (le_self_pow₀ hp1 (show (2999:ℕ) ≠ 0 by decide))
      refine (mul_le_mul hp2 hu hr'.le (by positivity)).trans_eq ?_
      rw [← mul_assoc,mul_comm (p^2999),mul_assoc,← pow_add]
    field_simp
    rw [sq_sqrt hd'.le]
    linarith only [h]

private theorem block_bounds (hd : 0 < d) (hp : 100000 ≤ log d)
    (hs : s.card = lastBlockSize d) :
    100 * (d:ℝ) ≤ s.card ∧ (s.card:ℝ) ≤ d * log d ^ 1000 := by
  rw [hs]
  have h := ratio_lower hd (by linarith only [hp])
  have h1 : 1 ≤ log d := by linarith
  have h2 : 100 ≤ log d ^ 202 := (show 100 ≤ log d by linarith only [hp]).trans
    (le_self_pow₀ h1 (by decide))
  exact ⟨(le_div_iff₀ (by positivity : (0:ℝ)<d)).mp (h2.trans h),
    Nat.floor_le (by positivity)⟩

private theorem final_cost {x y z D : ℝ} (hd : 3 ≤ D)
    (hx : x ≤ 1/D^8) (hy : y ≤ 1/(3*D)) (hz : z ≤ 1/(3*D)) :
    x+y+z ≤ 1/D := by
  have h0 : 0 < D := by linarith
  have h : 3*D ≤ D^8 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (hd.trans (le_self_pow₀ (by linarith only [hd]) (by decide))) h0.le
  refine (add_le_add (add_le_add (hx.trans
    (one_div_le_one_div_of_le (by positivity) h)) hy) hz).trans_eq ?_
  field_simp
  ring

private theorem uniform_fixed (hD : 0 < d) (hd' : (3:ℝ) ≤ d) (hp : 100000 ≤ log d)
    (hs : 10*log d ^ 1500 ≤ √d) (hm : m ≤ d^2) (hr : s.card = lastBlockSize d)
    {T : Set (MatE d)} {R : ℝ} (hR : (log d ^ 3500)⁻¹ = R)
    (hz : 0 ∈ T) (hb : ∀ Y ∈ T, ‖Y‖ ≤ R)
    (a : ℝ) (hN : N ≤ d^10) (B : Type) [Fintype B] [DecidableEq B]
    (hB : (Fintype.card B : ℝ) ≤ log d ^ 2500) :
    (pilotLawMeasure d m).real {v | ¬ UniformGain T s a N B v} ≤ 1/(d:ℝ) := by
  have hp1 : 1 ≤ log d := by linarith
  have hm' : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm
  have hN' : (N:ℝ) ≤ (d:ℝ)^10 := by exact_mod_cast hN
  obtain ⟨hr₁,hr₂⟩ := block_bounds hD hp hr
  have hdes := design_cost hd' hr₁
  have hT : ∀ Y ∈ T, ‖Y‖ ≤ 1 := fun Y hY =>
    ((hb Y hY).trans hR.symm.le).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
  obtain ⟨hsmall,hbig,hmoment⟩ := grids_cost hd' hm' (by positivity) hN' (by positivity)
  rw [← Nat.cast_mul] at hmoment
  have hu := light_scales hd' hp hr₁ hr₂ hs
  dsimp only at hu
  rw [hR] at hu
  refine (uniform_tail hT hz hD (by linarith only [hp]) hR.symm.le hb a N B
    hu.2.2.1 hu.2.2.2.1 hu.1 hu.2.1 (by positivity) hmoment hdes).trans ?_
  exact final_cost hd' hdes
    (heavy_cost (by positivity) hp hm' (by positivity) (by positivity) hbig hB)
    (light_cost (by positivity) hp (by linarith only [hr₁,hd']) (by positivity) hsmall hu.2.2.2.2)

theorem uniformGainEstimate : UniformGainEstimate := by
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 100000,
    eventually_log_gap 10 1500 0] with d hd hp hs
  change 100000 ≤ log d at hp
  have hD : 0 < d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  rw [pow_zero,div_one,div_le_iff₀ (by positivity),one_mul] at hs
  intro m hm s hr T hz hb a N hN B _ _ hB
  exact uniform_fixed hD hd' hp hs hm hr rfl hz hb a hN B hB
end EllipsoidFitting.CriticalCLT.Spectral
