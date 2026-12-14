import Ellipsoid.CLT.separator_heads
import Ellipsoid.CLT.separator_scales

/-! # Full-sample delocalization of separating certificates -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Separator
open Offset TighterWindow

variable {d m : ℕ}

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
