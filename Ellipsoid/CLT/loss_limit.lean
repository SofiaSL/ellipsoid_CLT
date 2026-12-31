import Ellipsoid.CLT.covariance_pilot

/-! # From centered losses to the surplus CLT

On the width band the third moments cost o(1). Stop also before the
predictable variance exceeds four, so Companion Lemma 8.4 applies at every dimension.
The limiting variance lies strictly below the cutoff. The centered sum
therefore gives the surplus after adding the deterministic drift.
-/

noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open CenteredLoss

variable {d n : ℕ} {m : ℕ → ℕ} {x : ℝ}

/-! ## A bounded predictable variance -/

/-- Decide whether to include row i before drawing it.
Paper: Companion Lemma 8.4. -/
def lossEvent (i : ℕ) : Set (Sample d n) :=
  inBand i ∩ {v | bracket (i+1) v ≤ 4}

private lemma adapted_loss : CenteredLoss.Adapted offset (lossEvent (d := d) (n := n)) where
  meas := adapted_band.meas
  bound := adapted_band.bound
  past := adapted_band.past
  measA l := (adapted_band.measA l).inter (measurableSet_le (bracket_meas _) measurable_const)
  pastA l v i hl g := by
    simp only [lossEvent, mem_inter_iff, mem_ofPred_eq, adapted_band.pastA l v i hl,
      bracket_update v i (Nat.succ_le_succ hl)]

private lemma variance_step (l : ℕ) (v : Sample d n) :
    stoppedV offset lossEvent l v =
      if bracket (l+1) v ≤ 4 then stoppedV offset inBand l v else 0 := by
  by_cases hl : l < n
  · let i : Fin n := ⟨l,hl⟩
    have hu (g) : bracket (l+1) (Function.update v i g) = bracket (l+1) v :=
      bracket_update v i le_rfl g
    by_cases hv : bracket (l+1) v ≤ 4
    · have he (g) : stoppedX offset lossEvent l (Function.update v i g) =
          stoppedX offset inBand l (Function.update v i g) := by
        unfold stoppedX
        by_cases ha : Function.update v i g ∈ inBand l
        · have hb : Function.update v i g ∈ lossEvent l :=
            ⟨ha, (hu g).trans_le hv⟩
          rw [indicator_of_mem ha, indicator_of_mem hb]
        have hb : Function.update v i g ∉ lossEvent l := fun h => ha h.1
        rw [indicator_of_notMem hb, indicator_of_notMem ha]
      rw [ite_eq_left hv, stoppedV, fresh, dite_eq_left hl, stoppedV, fresh, dite_eq_left hl]
      exact integral_congr_ae (.of_forall fun g => congrArg (· ^ 2) (he g))
    have he (g) : stoppedX offset lossEvent l (Function.update v i g) = 0 := by
      have hb : Function.update v i g ∉ lossEvent l :=
        fun h => hv ((hu g).symm.trans_le h.2)
      exact indicator_of_notMem hb _
    rw [ite_eq_right hv, stoppedV, fresh, dite_eq_left hl]
    change (∫ g, stoppedX offset lossEvent l (Function.update v i g)^2 ∂standardPointLaw d) = 0
    simp only [he, zero_pow (by decide : (2:ℕ) ≠ 0), integral_zero]
  simp only [stoppedV, fresh, dite_eq_right hl, ite_self]

private lemma variance_eq {l : ℕ} (v : Sample d n) (hv : bracket l v ≤ 4) :
    total (stoppedV offset lossEvent) l v = bracket l v := by
  refine sum_congr rfl fun i hi => ?_
  rw [variance_step, ite_eq_left ((bracket_mono v (mem_range.mp hi)).trans hv)]

private lemma variance_bound (v : Sample d n) (l : ℕ) :
    total (stoppedV offset lossEvent) l v ≤ 4 := by
  induction l with
  | zero => simp [total]
  | succ l ih =>
    by_cases hv : bracket (l+1) v ≤ 4
    · exact (variance_eq v hv).trans_le hv
    rw [total, sum_range_succ, variance_step, ite_eq_right hv, add_zero]
    exact ih

private def lossRow (d n : ℕ) : Row (pilotLawMeasure d n) (pilotCount d n) 4 :=
  adapted_loss.row (Nat.sub_le _ _) (fun i _ v => variance_bound v i)

private lemma variance_gap : 0 < 4 - sigmaSq := by
  have hp : 4 / Real.pi^2 < 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  unfold sigmaSq
  linarith

private lemma variance_far {l : ℕ} {v : Sample d n} (hv : ¬ bracket l v ≤ 4) :
    4 - sigmaSq ≤ dist (bracket l v) sigmaSq := by
  rw [Real.dist_eq]
  exact (sub_le_sub_right (lt_of_not_ge hv).le _).trans (le_abs_self _)

variable (hm : CriticalScale m x)

include hm in
private lemma variance_exit :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ l < pilotCount d (m d), v ∉ lossEvent l}) atTop (𝓝 0) := by
  have ht := (band_exit hm).add (predictable_variance hm _ variance_gap)
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d => ?_) ht
  refine le_trans (measureReal_mono (fun v h => ?_) (measure_ne_top _ _)) (measureReal_union_le _ _)
  obtain ⟨l, hl, ha⟩ := h
  by_cases hab : v ∈ inBand l
  · exact .inr (variance_far (fun hb => ha ⟨hab, (bracket_mono v hl).trans hb⟩))
  exact .inl ⟨l, hl, hab⟩

include hm in
/-- Lemma 8.4 applied to the actual dimension losses. The extra variance
cutoff leaves the normalized sum unchanged with probability tending to one.
Paper: Companion Section 8.5. -/
theorem centered_loss_CLT :
    TendstoInDistribution
      (fun d => total (stoppedX offset lossEvent) (pilotCount d (m d)))
      atTop id (fun d => pilotLawMeasure d (m d)) (gaussianReal 0 sigmaSq.toNNReal) := by
  have h := stopped_errors hm (fun _ => lossEvent) (fun _ => adapted_loss)
    (fun _ _ _ _ ha => band_check ha.1)
  refine gaussian_limit (fun d => lossRow d (m d)) ?_ h.1 h.2
  intro ε hε
  rw [Real.coe_toNNReal _ sigmaSq_pos.le]
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d => measureReal_mono ?_)
    (predictable_variance hm _ (lt_min hε variance_gap))
  intro v ha
  change ε ≤ dist (total (stoppedV offset lossEvent) (pilotCount d (m d)) v) sigmaSq at ha
  by_cases he : bracket (pilotCount d (m d)) v ≤ 4
  · rw [variance_eq v he] at ha
    exact (min_le_left _ _).trans ha
  exact (min_le_right _ _).trans (variance_far he)

/-! ## Transfer from the centered sum to the surplus -/

open private phase_expectations_bound from Ellipsoid.CLT.pilot_concentration

/-- Slutsky's transfer for sample spaces that vary with the dimension. -/
private lemma comparison {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {X Y : ∀ d, Ω d → ℝ} (hX : ∀ d, Measurable (X d)) (hY : ∀ d, Measurable (Y d))
    (he : ∀ ε > 0, Tendsto (fun d => (P d).real
      {v | ε ≤ dist (X d v) (Y d v)}) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun d => charFun ((P d).map (X d)) t - charFun ((P d).map (Y d)) t)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  let ε := δ / 2 / (|t| + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have ht : |t| * ε ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  filter_upwards [(he ε hε).eventually_lt_const (show 0 < δ/4 by positivity)] with d hd
  rw [dist_zero_right, charFun_apply_real, charFun_apply_real,
    integral_map (hX d).aemeasurable (by fun_prop), integral_map (hY d).aemeasurable (by fun_prop)]
  have hb := phase_expectations_bound (P d) (hX d) (hY d) zero_lt_one hε t
  simp only [div_one, Complex.ofReal_mul, mul_one] at hb
  have hp : (P d).real {v | ε < |X d v - Y d v|} < δ / 4 := by
    refine lt_of_le_of_lt (measureReal_mono ?_) hd
    intro v h
    rw [mem_ofPred_eq, Real.dist_eq]
    exact le_of_lt h
  exact hb.trans_lt (by linarith only [ht, hp])

include hm in
/-- Restore the drift and discard the exceptional histories. This identifies
the law of the surplus, with the same displacement as the fitting window.
Paper: Proposition 1.2 (via Companion Section 8.5). -/
theorem surplus_of_centered_losses :
    TendstoInDistribution (fun d => pilotSurplusRV (d := d) (m := m d))
      atTop id (fun d => pilotLawMeasure d (m d)) (gaussianReal x sigmaSq.toNNReal) := by
  let Y := fun d (v : Sample d (m d)) =>
    x + total (stoppedX offset lossEvent) (pilotCount d (m d)) v
  have hy (d : ℕ) : Measurable (Y d) :=
    measurable_const.add (lossRow d (m d)).meas_total
  have hc := comparison (fun d => measurable_pilotSurplusRV d (m d)) hy
    (surplus_approximation hm (fun _ => lossEvent) (variance_exit hm))
  have hg := (centered_loss_CLT hm).continuous_comp (g := fun z => x + z)
    (by fun_prop)
  refine .of_tendsto_charFun (fun d => (measurable_pilotSurplusRV d (m d)).aemeasurable)
    measurable_id.aemeasurable fun t => ?_
  have ht := hg.tendsto_charFun t
  simp only [Function.comp_id, gaussianReal_map_const_add, zero_add] at ht
  rw [Measure.map_id]
  simpa only [Y, Function.comp_def, sub_add_cancel, zero_add] using (hc t).add ht

end EllipsoidFitting.CriticalCLT.PilotWidth
