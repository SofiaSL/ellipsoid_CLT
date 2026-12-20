import Ellipsoid.CLT.rank_one_upper

/-! # Different levels, the same fluctuation

For a fixed level `4 + θ` with `|θ| ≤ 1`, the difference of the capped
dimensions has a deterministic limit on scale `d`. Removing the cap costs
`o(d)` in probability throughout the first block. Thus the uncapped surplus
has the same fluctuation as the level-four surplus, shifted by the extra drift.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace EllipsoidFitting.CriticalCLT.Level

open private Offset.Score.levelPenalty Offset.Score.price_limit Offset.Score.history_four
  from Ellipsoid.CLT.score_limits

variable {d n : ℕ} {m : ℕ → ℕ} {x θ ε : ℝ}

private lemma level_mem (hθ : |θ| ≤ 1) : 4 + θ ∈ Icc (3 : ℝ) 5 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hθ
  constructor <;> linarith

/-- The common rows cancel the fluctuations of the capped dimensions.
Paper: Proposition 5.17. -/
theorem capped_dimension_coupling (hm : CriticalScale m x) (hθ : |θ| ≤ 1)
    (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v |
      let j := pilotCount d (m d)
      ε < |((cone (4 + θ) v j).dimension - (cone 4 v j).dimension) / d +
        levelPrice * θ^2|}) atTop (𝓝 0) := by
  let η := min (ε / 2) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη' : η + η ≤ ε := by linarith only [show η ≤ ε / 2 from min_le_left _ _]
  have hp := ((Offset.Score.price_limit hm θ).sub_const (levelPrice * θ^2)).abs
  rw [sub_self, abs_zero] at hp
  have ht := Joint.transport_limit hm (level_mem hθ) η hη (min_le_right _ _)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hp.eventually_le_const hη, eventually_gt_atTop (0 : ℕ)] with d hp hd
  refine measureReal_mono ?_
  intro v hv
  let j := pilotCount d (m d)
  by_contra h
  have hc : |Joint.changeAt (4 + θ) j v / d| ≤ η := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d), div_le_iff₀ (by positivity)]
    exact le_of_not_gt h
  have he : ((cone (4 + θ) v j).dimension - (cone 4 v j).dimension) / d + levelPrice * θ^2 =
      Joint.changeAt (4 + θ) j v / d - (Offset.Score.levelPenalty d (m d) θ - levelPrice * θ^2) := by
    unfold Joint.changeAt PilotWidth.offset cone Offset.Score.levelPenalty j
    ring
  change ε < |((cone (4 + θ) v j).dimension - (cone 4 v j).dimension) / d +
    levelPrice * θ^2| at hv
  rw [he] at hv
  exact hv.not_ge ((abs_sub _ _).trans ((add_le_add hc hp).trans hη'))

/-- Uniform removal of the cap up to the end of the first block. The event
expresses that the maximum normalized dimension gap exceeds `ε`.
Paper: Proposition 5.18. -/
theorem cap_removal {a : ℝ} (hm : CriticalScale m x) (ha : a ∈ Icc (3 : ℝ) 5)
    (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ l ≤ pilotCount d (m d),
        ε < ((free a v l).dimension - (cone a v l).dimension) / d}) atTop (𝓝 0) := by
  have hu := Joint.uncap_limit hm ha (min ε 1) (lt_min hε zero_lt_one) (min_le_right _ _)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hu
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  refine measureReal_mono ?_
  rintro v ⟨l, hl, h⟩
  exact ⟨l, hl, (lt_div_iff₀ (by positivity : (0 : ℝ) < d)).mp ((min_le_left _ _).trans_lt h)⟩

/-- The uncapped surplus at level `a` after all first-block rows. -/
def freeSurplus (a : ℝ) (v : Offset.Cloud d n) : ℝ :=
  ((free a v (pilotCount d n)).dimension - (lastBlockSize d : ℝ)) / d

/-- The level-four surplus controls the uncapped surplus on the very same rows.
Paper: Propositions 5.17 and 5.18. -/
theorem free_surplus_coupling (hm : CriticalScale m x) (hθ : |θ| ≤ 1) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε < |freeSurplus (4 + θ) v - (pilotSurplusRV v - levelPrice * θ^2)|})
      atTop (𝓝 0) := by
  have he : 0 < ε / 2 := by positivity
  have ht := (capped_dimension_coupling hm hθ he).add (cap_removal hm (level_mem hθ) he)
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (5 : ℕ)] with d hd
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro v hv
  have hd' : (5 : ℝ) < d := by exact_mod_cast hd
  have h4 : (4 : ℝ) < d := by linarith
  let j := pilotCount d (m d)
  have hg := Free.gap_nonneg h4 ((level_mem hθ).2.trans_lt hd') v j
  have heq : freeSurplus (4 + θ) v - (pilotSurplusRV v - levelPrice * θ^2) =
      (((cone (4 + θ) v j).dimension - (cone 4 v j).dimension) / d + levelPrice * θ^2) +
        Free.gap (4 + θ) v j / d := by
    rw [freeSurplus, pilotSurplusRV, ← Spectral.pilot_dim]
    unfold Free.gap cone Spectral.pilot j
    rw [Offset.Score.history_four h4]
    ring
  change ε < |freeSurplus (4 + θ) v - (pilotSurplusRV v - levelPrice * θ^2)| at hv
  rw [heq] at hv
  by_cases hc : ε / 2 <
      |((cone (4 + θ) v j).dimension - (cone 4 v j).dimension) / d + levelPrice * θ^2|
  · exact .inl hc
  have hb := hv.trans_le (abs_add_le _ _)
  rw [abs_of_nonneg (div_nonneg hg (Nat.cast_nonneg _))] at hb
  exact .inr ⟨j, le_rfl, show ε / 2 < Free.gap (4 + θ) v j / d by linarith only [hb, hc]⟩

@[fun_prop]
theorem measurable_freeSurplus (a : ℝ) :
    Measurable (freeSurplus (d := d) (n := n) a) :=
  ((free_dimension_meas a (pilotCount d n)).sub_const _).div_const _

/-- Closed upper tails of the uncapped surplus converge to those of a Gaussian
with mean `x - levelPrice * θ^2` and variance `sigmaSq`.
Paper: Propositions 1.2, 5.17 and 5.18. -/
theorem free_surplus_tails (hm : CriticalScale m x) (hθ : |θ| ≤ 1) (t : ℝ) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v | t ≤ freeSurplus (4 + θ) v})
      atTop (𝓝 (CriticalCLT.profile (x - levelPrice * θ^2 - t))) := by
  let b := t + levelPrice * θ^2
  have hp := gaussian_surplus_tails (fun d => measurable_pilotSurplusRV d (m d)) (surplus_CLT hm)
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hc : Continuous (fun z => CriticalCLT.profile (x - z)) :=
    continuous_profile.comp (continuous_const.sub continuous_id)
  rw [show x - levelPrice * θ^2 - t = x - b by unfold b; ring]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc'
    have hn : ∀ᶠ η in 𝓝[>] (0 : ℝ), c < CriticalCLT.profile (x - (b + η)) :=
      (hc.comp (continuous_const.add continuous_id)).continuousAt.continuousWithinAt.tendsto
        |>.eventually_const_lt (by simpa using hc')
    obtain ⟨η, hη, h⟩ := (hpos.and hn).exists
    have ht := (hp (b + η)).sub (free_surplus_coupling hm hθ hη)
    rw [sub_zero] at ht
    filter_upwards [ht.eventually_const_lt h] with d hd
    refine hd.trans_le (sub_le_iff_le_add.mpr (le_trans ?_ (measureReal_union_le _ _)))
    refine measureReal_mono fun v hv => ?_
    change b + η ≤ pilotSurplusRV v at hv
    by_cases hfit : t ≤ freeSurplus (4 + θ) v
    · exact .inl hfit
    right
    change η < |freeSurplus (4 + θ) v - (pilotSurplusRV v - levelPrice * θ^2)|
    unfold b at hv
    exact lt_abs.mpr (.inr (by linarith only [hfit, hv]))
  · intro c hc'
    have hn : ∀ᶠ η in 𝓝[>] (0 : ℝ), CriticalCLT.profile (x - (b - η)) < c :=
      (hc.comp (continuous_const.sub continuous_id)).continuousAt.continuousWithinAt.tendsto
        |>.eventually_lt_const (by simpa using hc')
    obtain ⟨η, hη, h⟩ := (hpos.and hn).exists
    have ht := (hp (b - η)).add (free_surplus_coupling hm hθ hη)
    rw [add_zero] at ht
    filter_upwards [ht.eventually_lt_const h] with d hd
    refine lt_of_le_of_lt (le_trans ?_ (measureReal_union_le _ _)) hd
    refine measureReal_mono fun v hv => ?_
    change t ≤ freeSurplus (4 + θ) v at hv
    by_cases hp' : b - η ≤ pilotSurplusRV v
    · exact .inl hp'
    right
    change η < |freeSurplus (4 + θ) v - (pilotSurplusRV v - levelPrice * θ^2)|
    unfold b at hp'
    exact lt_abs.mpr (.inl (by linarith only [hp', hv]))

end EllipsoidFitting.CriticalCLT.Level
