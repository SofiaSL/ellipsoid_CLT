import Ellipsoid.CLT.covariance_nested
import Ellipsoid.CLT.row_truncated

/-! # The terminal probe contributes vanishing variance

On survival the dimension one row before the final pilot cut is
subquadratic. The last cut can only decrease it. The conditional
Poincaré bound makes the centered probe negligible on scale d.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow

variable {d m : ℕ}

private lemma terminal_dimension (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (hp : 0 < pilotCount d m)
    (ha : pilotCount d m ≤ stop offset (pilotCount d m) (band d) v) :
    (prefixCone v (pilotCount d m)).dimension ≤
      haarCenter d - pilotCount d m + 1 + band d := by
  let l := pilotCount d m - 1
  have hl : l < pilotCount d m := by unfold l; omega
  let i : Fin m := ⟨l, hl.trans_le (Nat.sub_le _ _)⟩
  have he : i.val + 1 = pilotCount d m := by change l+1 = _; unfold l; omega
  have hu := (abs_le.mp (((alive _ _ _ _ _).mp (hl.trans_le ha)).2 i.val le_rfl)).2
  have hx : (prefixCone v (pilotCount d m)).dimension ≤ (prefixCone v i.val).dimension := by
    rw [← he, prefixCone_succ hd]
    obtain ⟨h0,h1,_⟩ := loss_bounds (prefixCone v i.val) le_rfl (v i) (T:=0)
    unfold increment at h1
    linarith
  unfold offset at hu
  rw [← he] at hx ⊢
  push_cast
  linarith

variable {n : ℕ → ℕ} {x : ℝ}

private lemma terminal_scale (hm : CriticalScale n x) :
    Tendsto (fun d => (haarCenter d - pilotCount d (n d) + 1 + band d) / (d:ℝ)^2)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun d : ℕ => log d ^ 70 / d) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 70 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hi : Tendsto (fun d : ℕ => 1 / (d:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := ((((tendsto_const_nhds (x := (1:ℝ)/4)).add (hi.div_const 4)).sub
    hm.pilotCount_div_sq).add (hi.pow 2)).add hlog
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  unfold band haarCenter
  field_simp

set_option maxRecDepth 4096 in
/-- The normalized variance of the terminal probe tends to zero in probability.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem terminal_variance (hm : CriticalScale n x) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε ≤ probeVariance (prefixCone v (pilotCount d (n d)))}) atTop (𝓝 0) := by
  have hs := (terminal_scale hm).const_mul 4
  rw [mul_zero] at hs
  have hbad := width_control hm ((truncatedEstimate hm).moments hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hs.eventually_lt_const hε,
    hm.pilotCount_div_sq.eventually_const_lt (show (0:ℝ) < 1/4 by norm_num),
    eventually_gt_atTop (0:ℕ)] with d hsmall hc hd
  have hp : 0 < pilotCount d (n d) := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hc
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro v hv
  change ε ≤ probeVariance (prefixCone v (pilotCount d (n d))) at hv
  change stop offset (pilotCount d (n d)) (band d) v < pilotCount d (n d)
  by_contra h
  have hu := terminal_dimension hd v hp (le_of_not_gt h)
  apply hsmall.not_ge
  rw [← mul_div_assoc]
  exact (hv.trans (SectionCone.probe_variance_le _)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (sq_nonneg _))

end EllipsoidFitting.CriticalCLT.PilotWidth
