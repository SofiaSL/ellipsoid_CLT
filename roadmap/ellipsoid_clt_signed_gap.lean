import roadmap.ellipsoid_clt_rank_one_upper
import roadmap.ellipsoid_clt_proxy

/-!
# The rank-one and independent-radii probabilities separate
-/
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace EllipsoidFitting.CriticalCLT
variable {m : ℕ → ℕ} {α : ℝ}

theorem signed_gap (hm : CriticalScale m α) :
    0 < sectionProfile α - profile α ∧
    sectionProfile α - profile α ≤ liminf (fun d => signedResponse d (m d)) atTop :=
  ⟨sub_pos.mpr (profile_lt_sectionProfile α),
    signedResponse_liminf_ge hm (rankOne_section_lower hm) (oneLeg_fit_profile hm)⟩

theorem not_signed_angular_ghost_balance (hm : CriticalScale m α) :
    ¬ SignedAngularGhostBalance m := by
  intro h
  have hg := signed_gap hm
  exact hg.1.not_ge (hg.2.trans_eq h.liminf_eq)

theorem actual_oneLeg_gap (hm : CriticalScale m α) :
    sectionProfile α - profile α ≤
      liminf (fun d => actualProb d (m d) - oneLegProb d (m d)) atTop := by
  have hl := rankOne_section_lower hm
  have he := oneLeg_fit_profile hm
  refine (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _
    (x:=1-(profile α-1)) ?_) (isBoundedUnder_of_eventually_ge (a:= 0) ?_)).mpr ?_
  · filter_upwards [he.eventually_const_lt (sub_lt_self _ zero_lt_one)] with d hh
    have hu : actualProb d (m d) ≤ 1 := by
      simpa [actualProb] using ENNReal.toReal_mono ENNReal.one_ne_top (fitProb_le_one d (m d))
    linarith
  · obtain ⟨c,hc,hc'⟩ := exists_between (profile_lt_sectionProfile α)
    filter_upwards [hl c hc',he.eventually_lt_const hc] with d h1 h2
    linarith

  · intro b hb
    obtain ⟨c,hc,hc'⟩ := exists_between (show b+profile α < sectionProfile α by linarith)
    filter_upwards [hl c hc',he.eventually_lt_const (show profile α < c-b by linarith)] with d h1 h2
    linarith

theorem actual_oneLeg_limit (hm : CriticalScale m α) :
    Tendsto (fun d => actualProb d (m d) - oneLegProb d (m d))
      atTop (𝓝 (sectionProfile α - profile α)) :=
  (shiftedFitProfile m α hm).sub (oneLeg_fit_profile hm)

theorem signedResponse_limit (hm : CriticalScale m α) :
    Tendsto (fun d => signedResponse d (m d)) atTop (𝓝 (sectionProfile α - profile α)) := by
  have h := (actual_oneLeg_limit hm).sub (comparison_remainder_tendsto_zero hm)
  simpa only [sub_zero,sub_sub_cancel,signedResponse] using h

end EllipsoidFitting.CriticalCLT
