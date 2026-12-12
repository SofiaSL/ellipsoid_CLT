import roadmap.ellipsoid_clt_score_fresh
import roadmap.ellipsoid_clt_rank_one_lower

/-!
# A reduction of the score estimate to widths at individual fixed levels

The law of the pilot surplus supplies a logarithmic cutoff. The calibrated
bounds on the three slices use a single resampled block, so it suffices
for each fixed level to have the asserted width with probability tending
to one.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
variable {m : ℕ → ℕ} {α s ε : ℝ}

namespace Score

theorem pilot_tight (hm : CriticalScale m α) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v | log d < |pilotSurplusRV v|})
      atTop (𝓝 0) := by
  have hl := pilotLaw hm
  have hg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx (y : ℝ) : sectionProfile (α - (α+sectionShift-sigma*y)) = Phi y := by
    unfold sectionProfile profile
    congr 1
    field_simp [sigma_pos.ne']
    ring
  refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun _ =>
    hb.trans_le measureReal_nonneg,?_⟩
  intro b hb
  have hPhi : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _
  have hPsi : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _
  obtain ⟨y,hy⟩ := (hPhi.eventually_const_lt (show 1-b/2 < 1 by linarith)).exists
  obtain ⟨z,hz⟩ := (hPsi.eventually_lt_const (show 0 < b/2 by positivity)).exists
  let a := α+sectionShift-sigma*y
  let c := α+sectionShift-sigma*z
  have hA : 1-b/2 < sectionProfile (α-a) := by rw [hx y]; exact hy
  have hC : sectionProfile (α-c) < b/2 := by rw [hx z]; exact hz
  filter_upwards [(hl a).eventually_const_lt hA,(hl c).eventually_lt_const hC,
    hg.eventually_ge_atTop (-a),hg.eventually_ge_atTop c,eventually_gt_atTop (0:ℕ)]
    with d h₁ h₂ ha hc hd
  change -a ≤ log d at ha
  change c ≤ log d at hc
  let ν := pilotLawMeasure d (m d)
  have he : {v : Cloud d (m d) | log d < |pilotSurplusRV v|} ⊆
      (pilotSurplus d (m d) a)ᶜ ∪ pilotSurplus d (m d) c := by
    rw [← pilotSurplusRV_preimage_Ici hd,← pilotSurplusRV_preimage_Ici hd]
    intro v hv
    change ¬a ≤ pilotSurplusRV v ∨ c ≤ pilotSurplusRV v
    change log d < |pilotSurplusRV v| at hv
    rcases lt_abs.mp hv with h|h
    · exact .inr (hc.trans h.le)
    · exact .inl (by linarith only [h,ha])
  refine lt_of_le_of_lt ((measureReal_mono he (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)) ?_
  rw [measureReal_compl (measurableSet_pilotSurplus _ _ _),probReal_univ]
  change 1 - surplusProb d (m d) a + surplusProb d (m d) c < b
  linarith only [h₁,h₂]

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
  · exact measureReal_mono (fun v hv => lt_of_lt_of_le (show log d < -pilotSurplusRV v from hv) (neg_le_abs _)) (measure_ne_top _ _)
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  exact measureReal_mono (fun v hv => by
    by_contra hh
    apply hv
    exact ⟨Classical.byContradiction fun ha => hh (.inl ha),
      Classical.byContradiction fun hb => hh (.inr (.inl hb)),
      Classical.byContradiction fun hc => hh (.inr (.inr hc))⟩) (measure_ne_top _ _)

end Score

open Score in
/-- Width control at each fixed level suffices for the three-level upper test.
Paper: A test for failure on a deficit in the last block, equations (1)–(2). -/
theorem scoreEstimate_of_width (hm : CriticalScale m α) (hW : Score.Estimate m) : ScoreEstimate m := by
  intro s hs' hs
  let c := kappa/4*s^2
  have hc : 0 < c := by have := kappa_pos; unfold c; positivity
  have he : 0 < c/100 := by positivity
  have hp : c/100 ≤ 1 := by
    have hx : s^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (by linarith)
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hx kappa_pos.le,kappa_lt_one_fifth]
  have hg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (pilotBad_limit hm hW hs he).add
    ((tendsto_const_nhds (x:=(3:ℝ))).mul (hg.const_div_atTop (1+cost (c/100))))
  rw [mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [scales he hp,hm.eventually_lastBlockSize_le] with d h hr
  exact score_budget hc rfl hs h hr

end EllipsoidFitting.CriticalCLT.Offset
