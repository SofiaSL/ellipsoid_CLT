import roadmap.ellipsoid_clt_separator_heads
import roadmap.ellipsoid_clt_separator_scales

/-!
# Full-sample delocalization of separating certificates

The Gaussian width gap, the conditional lower tail for a fixed head,
and the support count imply the simultaneous margin with probability
tending to one. The deterministic separator reduction and permutation
sampling then give the required estimate for the reserved block.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Separator
open Offset TighterWindow
open private radial_max_bound radial_eq from roadmap.ellipsoid_clt_separator_radial

variable {d m : ℕ}

private theorem count_log {D x : ℝ} (hd : 2 ≤ D) (hx : x ≤ D^2) (hx0 : 0 ≤ x) :
    log (x+1) ≤ 3*log D := by
  have hp : 0 < D := by linarith
  have h : x+1 ≤ D^3 := by
    rw [pow_succ]
    have h1 : 1 ≤ D^2 := one_le_pow₀ (by linarith)
    linarith only [hx,h1,mul_le_mul_of_nonneg_left hd (sq_nonneg D)]
  have hl := log_le_log (by positivity) h
  rw [log_pow] at hl
  norm_num at hl
  exact hl

private theorem union_rate {D p : ℝ} (hd : 2 ≤ D) (hp : 1 ≤ p)
    (hu : 22400 * p ^ 24803 ≤ D) :
    3*p + (D*p^20002)*(3*p) + D ≤ (D / p^2400)^2 / (2 * 40^2) := by
  have hD : 0 < D := by linarith
  have hp' : 0 < p := by linarith
  have h1 : 1 ≤ D*p^20002 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hp)
  have h2 : D ≤ D*p^20003 := le_mul_of_one_le_right hD.le (one_le_pow₀ hp)
  have h3 : 3*p ≤ (D*p^20002)*(3*p) := le_mul_of_one_le_left (by positivity) h1
  have h4 : 7 * D * p^20003 ≤ (D / p^2400)^2 / (2 * 40^2) := by
    rw [div_pow,← pow_mul,show (2400:ℕ)*2 = 4800 by decide]
    field_simp
    linarith only [hu]
  linarith only [h2,h3,h4]

private theorem count_rate (hd : 2 ≤ d) (hm : m ≤ d^2) (hp : 1 ≤ log d)
    (hu : 22400 * log d ^ 24803 ≤ d) :
    (((headCount d + 1:ℕ) * (m+1)^headCount d : ℕ):ℝ) *
      exp (-(deviation d)^2/(2*40^2)) ≤ exp (-(d:ℝ)) := by
  have hD : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have hk : (headCount d:ℝ) ≤ d * log d ^ 20002 := Nat.floor_le (by positivity)
  have h2 : (headCount d:ℝ) ≤ (d:ℝ)^2 := by
    rw [sq]
    refine hk.trans (mul_le_mul_of_nonneg_left ?_ hd'.le)
    have hh : log d ^ 20002 ≤ log d ^ 24803 := pow_le_pow_right₀ hp (by decide)
    linarith only [hh,hu,one_le_pow₀ (n:=24803) hp]
  have hN : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm
  have ha := count_log hD h2 (Nat.cast_nonneg _)
  have hb := count_log hD hN (Nat.cast_nonneg _)
  have hc := mul_le_mul hk hb (log_nonneg (by simp)) (by positivity)
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_exp,log_mul (by positivity) (by positivity),log_pow]
  unfold deviation
  linarith only [ha,hc,union_rate hD hp hu]

private theorem regular_rate (hd : 1 ≤ d) (hl : 64 ≤ log d)
    (hs : 4 * log d / √d ≤ 1) (hm : m ≤ d^2) :
    (iid (stdGaussianPi d) m).real {v | ¬ ∀ r, Soft.Regular (v r)} ≤ 2/(d:ℝ)^2 := by
  have hD : (0:ℝ) < d := by positivity
  have hμ := radial_max_bound hd hl hs (by exact_mod_cast hm : (m:ℝ) ≤ (d:ℝ)^2)
  have hsub : {v : Fin m → Point d | ¬ ∀ r, Soft.Regular (v r)} ⊆
      {v | ¬ ∀ i, |radial (v i)| ≤ log d} := by
    intro v hv h
    apply hv
    intro i
    have hu := (le_abs_self _).trans (h i)
    rw [radial_eq,div_le_iff₀ (by positivity)] at hu
    rw [div_le_iff₀ (by positivity),one_mul] at hs
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,sq_sqrt hD.le]
    change chiSq d (v i) ≤ _
    nlinarith only [hD,hu,mul_le_mul_of_nonneg_right hs (sqrt_nonneg (d:ℝ)),sq_sqrt hD.le]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsub).trans hμ)).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Simultaneously over all sparse heads, every exceptional light
direction has a nonpositive score on a trace-one matrix in the head
section with high probability. -/
theorem marginEstimate {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) : MarginEstimate n := by
  have hrad : Tendsto (fun d : ℕ => 2 / (d:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_pow₀ (by norm_num))
  have he : Tendsto (fun d : ℕ => exp (-(d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hbound := ((gaussianGap_high_probability hn).add hrad).add he
  rw [zero_add,zero_add] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_net_scales hn,eventually_probe_parameters,
    eventually_log_gap 4 1 0,eventually_log_gap 22400 24803 0] with d hnet hd hs hu
  have hd' := hnet.hd
  have hp := hd.2.1
  have hsqrt : √d ≤ d := Real.sqrt_le_iff.mpr
    ⟨by positivity, le_self_pow₀ (by exact_mod_cast hd' : (1:ℝ) ≤ d) (by decide)⟩
  rw [pow_zero,div_one,pow_one] at hs
  rw [pow_zero,div_one,div_le_iff₀ (by positivity),one_mul] at hu
  exact (margin_bound hnet).trans (add_le_add
    (add_le_add le_rfl (regular_rate hd' (by linarith only [hp]) hs hnet.hm))
    (count_rate (by have := hd.1; omega) hnet.hm (by linarith only [hp]) (hu.trans hsqrt)))

/-- Full-sample certificate estimate, with no assumptions on the
rank-one threshold profile. -/
theorem fullSeparatorEstimate {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    FullSeparatorEstimate n := fullSeparatorEstimate_of_margin hn (marginEstimate hn)

theorem separatorSpread {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    SeparatorSpread n := separatorSpread_of_full hn (fullSeparatorEstimate hn)

end EllipsoidFitting.CriticalCLT.Separator
