import Ellipsoid.CLT.rank_one_lower
import Ellipsoid.CLT.score_fresh

/-! # A reduction of the score estimate to widths at individual fixed levels -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
variable {m : ℕ → ℕ} {α s ε : ℝ}

namespace Score

/-- The two tails outside a fixed interval about the limiting mean have the
same limiting probability. Eventually this interval lies inside the logarithmic band. -/
theorem pilot_tight (hm : CriticalScale m α) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v | log d < |pilotSurplusRV v|})
      atTop (𝓝 0) := by
  let q (x : ℝ) := α - sigma*x
  have tail (x : ℝ) : Tendsto (fun d => surplusProb d (m d) (q x)) atTop (𝓝 (Phi x)) := by
    have ht := pilotLaw hm (q x)
    rwa [profile, show (α - q x) / sigma = x from
      (div_eq_iff sigma_pos.ne').mpr (by unfold q; ring)] at ht
  refine tendsto_order.2 ⟨fun _ hb => .of_forall fun _ => hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  have hPhi : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _
  obtain ⟨x,hx⟩ := (hPhi.eventually_lt_const (show 0 < b/2 by positivity)).exists
  have ht := ((tail (-x)).const_sub 1).add (tail x)
  rw [Phi_reflected] at ht
  have hg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_lt_const (show Phi x + Phi x < b by linarith only [hx]),
    hg.eventually_ge_atTop (-q (-x)), hg.eventually_ge_atTop (q x),
    eventually_gt_atTop (0:ℕ)] with d h ha hc hd
  have he : {v : Cloud d (m d) | log d < |pilotSurplusRV v|} ⊆
      (pilotSurplus d (m d) (q (-x)))ᶜ ∪ pilotSurplus d (m d) (q x) := by
    rw [← pilotSurplusRV_preimage_Ici hd, ← pilotSurplusRV_preimage_Ici hd]
    intro v hv
    change ¬ q (-x) ≤ pilotSurplusRV v ∨ q x ≤ pilotSurplusRV v
    change log d < |pilotSurplusRV v| at hv
    rcases lt_abs.mp hv with h|h
    · exact .inr (hc.trans h.le)
    · exact .inl (not_le.mpr (neg_lt_neg_iff.mp (ha.trans_lt h)))
  refine lt_of_le_of_lt ((measureReal_mono he).trans (measureReal_union_le _ _)) ?_
  rw [probReal_compl_eq_one_sub (measurableSet_pilotSurplus _ _ _)]
  exact h

theorem pilotBad_limit (hm : CriticalScale m α) (hW : Estimate m) (hs : |s| ≤ 1/2)
    (he : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real (pilotBad d (m d) s ε)) atTop (𝓝 0) := by
  have h₁ := hW (-s) (by rw [abs_neg]; linarith) ε he
  have h₂ := hW 0 (by simp) ε he
  have h₃ := hW (2*s) (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith) ε he
  have ht := (pilot_tight hm).add ((pilot_localized hm).add (h₁.add (h₂.add h₃)))
  simp only [add_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d => ?_) ht
  refine (measureReal_union_le _ _).trans (add_le_add ?_
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_)))
  · exact measureReal_mono fun v hv => lt_of_lt_of_le
      (show log d < -pilotSurplusRV v from hv) (neg_le_abs _)
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  exact measureReal_mono fun v hv => (not_and_or.mp hv).imp_right not_and_or.mp

end Score

open Score in
/-- Width control at each fixed level suffices for the three-level upper test.
Paper: Proposition 2.8 (directional score test). -/
theorem scoreEstimate_of_width (hm : CriticalScale m α) (hW : Score.Estimate m) : ScoreEstimate m := by
  intro s hs' hs
  let c := levelPrice*s^2
  have hc : 0 < c := by have := levelPrice_pos; unfold c; positivity
  have he : 0 < c/100 := by positivity
  have hp : c/100 ≤ 1 := by
    have hx : s^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (by linarith)
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hx levelPrice_pos.le,levelPrice_lt]
  have hg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (pilotBad_limit hm hW hs he).add
    ((hg.const_div_atTop (1+cost (c/100))).const_mul 3)
  rw [mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [scales he hp,hm.eventually_lastBlockSize_le] with d h hr
  exact score_budget hc rfl hs h hr

end EllipsoidFitting.CriticalCLT.Offset
