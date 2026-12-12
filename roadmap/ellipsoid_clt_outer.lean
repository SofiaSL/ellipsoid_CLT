import roadmap.ellipsoid_clt_threshold

/-!
# Outside the critical window

A one-sided profile bound at every fixed offset gives the corresponding outer limit.
Each direction uses sample monotonicity and one tail of the Gaussian CDF. Any fixed
shift of the reference profile is allowed.
-/

noncomputable section

open Filter ProbabilityTheory
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

private theorem sampleCount_le_of_offset_le {d i j : ℕ} (hd : 0 < d)
    (h : (center d - (j : ℝ)) / d ≤ (center d - (i : ℝ)) / d) : i ≤ j := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hh := (div_le_div_iff_of_pos_right hp).1 h
  exact_mod_cast (show (i : ℝ) ≤ (j : ℝ) by linarith)

/-- Evaluation at integer cutoffs calibrated to have Gaussian fitting probability Φ(y). -/
theorem ActualFitProfile.crossingProb (h : ActualFitProfile) (y : ℝ) :
    Tendsto (fun d => actualProb d (crossingIndex (-y) d)) atTop (𝓝 (Phi y)) := by
  have ht := h _ _ (crossingIndex_criticalScale (-y))
  have he : profile (-(sigma * (-y))) = Phi y := by
    unfold profile
    congr 1
    field_simp [ne_of_gt sigma_pos]
  rwa [he] at ht

private theorem exists_shifted_cutoff (shift y : ℝ) :
    ∃ n a, CriticalScale n a ∧ profile (a + shift) = Phi y := by
  refine ⟨_, _, crossingIndex_criticalScale (shift / sigma - y), ?_⟩
  unfold profile
  congr 1
  field_simp [sigma_pos.ne']
  ring

/-- A shifted lower bound suffices for fitting at diverging positive slack. -/
theorem fitProb_tendsto_one_of_lower (shift : ℝ)
    (h : ∀ m α, CriticalScale m α → ∀ b < profile (α + shift),
      ∀ᶠ d in atTop, b < actualProb d (m d)) {m : ℕ → ℕ}
    (hm : Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / d) atTop atTop) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hPhi : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _
    obtain ⟨y, hy⟩ := (hPhi.eventually_const_lt hb).exists
    obtain ⟨n, a, ha, he⟩ := exists_shifted_cutoff shift y
    filter_upwards [h n a ha b (he.symm ▸ hy),
      ha.eventually_lt_const (show a < a+1 by linarith), hm.eventually_ge_atTop (a+1),
      eventually_gt_atTop (0 : ℕ)] with d hb' hcut hcount hd
    exact hb'.trans_le (actualProb_antitone d (sampleCount_le_of_offset_le hd
      (hcut.le.trans hcount)))
  · intro b hb
    apply Eventually.of_forall
    intro d
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top (fitProb_le_one d (m d))
    exact lt_of_le_of_lt (by simpa [actualProb] using hle) hb

/-- A shifted upper bound suffices for nonfitting at diverging negative slack. -/
theorem fitProb_tendsto_zero_of_upper (shift : ℝ)
    (h : ∀ m α, CriticalScale m α → ∀ b, profile (α + shift) < b →
      ∀ᶠ d in atTop, actualProb d (m d) < b) {m : ℕ → ℕ}
    (hm : Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / d) atTop atBot) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le ENNReal.toReal_nonneg
  · intro b hb
    have hPhi : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _
    obtain ⟨y, hy⟩ := (hPhi.eventually_lt_const hb).exists
    obtain ⟨n, a, ha, he⟩ := exists_shifted_cutoff shift y
    filter_upwards [h n a ha b (he.symm ▸ hy),
      ha.eventually_const_lt (show a-1 < a by linarith), hm.eventually_le_atBot (a-1),
      eventually_gt_atTop (0 : ℕ)] with d hb' hcut hcount hd
    exact (actualProb_antitone d (sampleCount_le_of_offset_le hd
      (hcount.trans hcut.le))).trans_lt hb'

/-- Sample counts below the center by a diverging multiple of d fit with high probability. -/
theorem ActualFitProfile.fitProb_tendsto_one (h : ActualFitProfile) {m : ℕ → ℕ}
    (hm : Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / d) atTop atTop) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 1) :=
  fitProb_tendsto_one_of_lower 0
    (fun n a hn _ hb => (h n a hn).eventually_const_lt (by simpa using hb)) hm

/-- Sample counts above the center by a diverging multiple of d fail with high probability. -/
theorem ActualFitProfile.fitProb_tendsto_zero (h : ActualFitProfile) {m : ℕ → ℕ}
    (hm : Tendsto (fun d : ℕ => (center d - (m d : ℝ)) / d) atTop atBot) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 0) :=
  fitProb_tendsto_zero_of_upper 0
    (fun n a hn _ hb => (h n a hn).eventually_lt_const (by simpa using hb)) hm

end EllipsoidFitting.CriticalCLT
