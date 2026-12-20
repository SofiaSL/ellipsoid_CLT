import Ellipsoid.CLT.width_control

/-! # From cumulative row comparisons in probability to the stopped pilot CLT -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace EllipsoidFitting.CriticalCLT
open RowVariation PilotWidth

namespace PilotError

variable {d m : ℕ}

private theorem char_measurable (u : ℝ) (l : ℕ) :
    Measurable (energyChar (d := d) (m := m) u l) := by
  have h := (((measurable_prefixIntegrand d m l).const_mul (u / (d : ℝ))).complex_ofReal.mul_const
    Complex.I).cexp
  exact (h.stronglyMeasurable.integral_prod_right' (ν := rowNoiseLaw d)).measurable

private theorem conditioned (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i : Fin m) (u : ℝ) :
    frozenError v i.val u = ∫ g, energyChar u (i.val+1) (Function.update v i g) -
      rowMultiplier angularDrift u d * energyChar u i.val v ∂standardPointLaw d := by
  unfold frozenError
  apply integral_congr_ae
  refine .of_forall fun g => ?_
  dsimp only
  rw [rowLoss_eq hd]
  ring

theorem fresh_measurable (hd : 0 < d) (i : Fin m) (u : ℝ) :
    Measurable (fun v : Fin m → Fin d → ℝ => frozenError v i.val u) := by
  simp_rw [conditioned hd _ i]
  have h : Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
      energyChar u (i.val+1) (Function.update p.1 i p.2) -
        rowMultiplier angularDrift u d * energyChar u i.val p.1) :=
    ((char_measurable _ _).comp (by fun_prop :
      Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) => Function.update p.1 i p.2))).sub
        (measurable_const.mul ((char_measurable _ _).comp measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := standardPointLaw d)).measurable

private theorem same_prefix (l : ℕ) (v : Fin m → Fin d → ℝ)
    (i : Fin m) (hi : l ≤ i.val) (g : Fin d → ℝ) :
    prefixCone (Function.update v i g) l = prefixCone v l := by
  apply SetLike.ext
  intro x
  simp only [mem_prefixCone, InSectionCone]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by
      rw [Function.update_of_ne (show j ≠ i by intro e; subst j; omega)]

theorem fresh_update (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i k : Fin m)
    (hki : k.val ≤ i.val) (g : Fin d → ℝ) (u : ℝ) :
    frozenError (Function.update v i g) k.val u = frozenError v k.val u := by
  rw [frozenError_decomposition hd _ k, frozenError_decomposition hd _ k, same_prefix _ _ _ hki]

def total (u : ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) :=
  ∑ l ∈ Finset.range j, ‖frozenError v l u‖

theorem total_mono (u : ℝ) (v : Fin m → Fin d → ℝ) {i j : ℕ} (h : i ≤ j) :
    total u i v ≤ total u j v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => norm_nonneg _

def halt (u : ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) :=
  stop (fun k => total u (min (k+1) j)) j 1 v

theorem halt_measurable (hd : 0 < d) (u : ℝ) {j : ℕ} (hj : j ≤ m) :
    Measurable (halt (d := d) (m := m) u j) := by
  apply measurable_stop
  intro k
  refine Finset.measurable_sum _ fun l hl => ?_
  have h : l < m := (Finset.mem_range.mp hl).trans_le ((min_le_right _ _).trans hj)
  exact (fresh_measurable hd ⟨l,h⟩ u).norm

theorem before_halt (u : ℝ) {j l : ℕ} (hl : l < j) (v : Fin m → Fin d → ℝ) :
    l < halt u j v ↔ total u (l+1) v ≤ 1 := by
  rw [halt, alive]
  have hn (k) : 0 ≤ total u k v := Finset.sum_nonneg fun _ _ => norm_nonneg _
  simp_rw [abs_of_nonneg (hn _)]
  refine ⟨fun h => ?_, fun h => ⟨hl,fun i hi => (total_mono u v ?_).trans h⟩⟩
  · simpa only [min_eq_left (Nat.succ_le_of_lt hl)] using h.2 l le_rfl
  · omega

theorem halt_update (hd : 0 < d) (u : ℝ) {j : ℕ} (i : Fin m) (hi : i.val < j)
    (v : Fin m → Fin d → ℝ) (g : Fin d → ℝ) :
    i.val < halt u j (Function.update v i g) ↔ i.val < halt u j v := by
  rw [before_halt u hi, before_halt u hi]
  suffices total u (i.val+1) (Function.update v i g) = total u (i.val+1) v by rw [this]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he : k ≤ i.val := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact congrArg norm (fresh_update hd v i ⟨k,he.trans_lt i.isLt⟩ he g u)

theorem premature (u : ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) :
    halt u j v < j → 1 < total u j v := by
  intro h
  by_contra! hn
  exact (lt_irrefl _ ((before_halt u h v).mpr ((total_mono u v h).trans hn)))

private theorem pointwise (u : ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) :
    ∑ l ∈ Finset.range j, {v | l < halt u j v}.indicator
      (fun v => ‖frozenError v l u‖) v ≤ min 1 (total u j v) := by
  let n := min j (halt u j v)
  have he : (∑ l ∈ Finset.range j, {v | l < halt u j v}.indicator
      (fun v => ‖frozenError v l u‖) v) = total u n v := by
    have hr : Finset.range n = (Finset.range j).filter (· < halt u j v) := by
      ext i; simp [n, lt_min_iff]
    unfold total
    rw [hr, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp only [indicator, mem_ofPred_eq]
  rw [he]
  refine le_min ?_ (total_mono u v (min_le_left _ _))
  have hn : n ≤ j := min_le_left _ _
  have hh : n ≤ halt u j v := min_le_right _ _
  cases heq : n with
  | zero => simp [total]
  | succ k => exact (before_halt u (show k < j by omega) v).mp (by omega)

private theorem stopped_sum (hd : 0 < d) (u : ℝ) {j : ℕ} (hj : j ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    (∑ l ∈ Finset.range j, ‖∫ v in {v | l < halt u j v}, energyChar u (l+1) v -
      rowMultiplier angularDrift u d * energyChar u l v ∂pilotLawMeasure d m‖) ≤
      ε + (pilotLawMeasure d m).real {v | ε < total u j v} := by
  let μ := pilotLawMeasure d m
  let S (l : ℕ) := {v : Fin m → Fin d → ℝ | l < halt u j v}
  let D (l : ℕ) := (S l).indicator (fun v => frozenError v l u)
  have hs (l) : MeasurableSet (S l) :=
    measurableSet_lt measurable_const (halt_measurable hd u hj)
  have hi (l : ℕ) (hl : l ∈ Finset.range j) : Integrable (D l) μ := by
    have hlj := Finset.mem_range.mp hl
    let i : Fin m := ⟨l,hlj.trans_le hj⟩
    apply Integrable.of_bound (((fresh_measurable hd i u).indicator (hs l)).aestronglyMeasurable) 1
    refine .of_forall fun v => ?_
    by_cases hv : v ∈ S l
    · rw [indicator_of_mem hv]
      apply le_trans _ ((before_halt u hlj v).mp hv)
      exact Finset.single_le_sum (f := fun k => ‖frozenError v k u‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self l))
    · simp [hv]
  let A := {v : Fin m → Fin d → ℝ | ε < total u j v}
  have ha : MeasurableSet A :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun l hl =>
      (fresh_measurable hd ⟨l,(Finset.mem_range.mp hl).trans_le hj⟩ u).norm)
  have hind := (integrable_const (μ := μ) (1:ℝ)).indicator ha
  have hpt (v) : ∑ l ∈ Finset.range j, ‖D l v‖ ≤ ε + A.indicator (fun _ => (1:ℝ)) v := by
    have he (l : ℕ) : ‖D l v‖ = (S l).indicator (fun w => ‖frozenError w l u‖) v := by
      by_cases hv : v ∈ S l <;> simp [D, hv]
    simp_rw [he]
    apply (pointwise u j v).trans
    by_cases hv : v ∈ A
    · rw [indicator_of_mem hv]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left hε.le)
    · rw [indicator_of_notMem hv, add_zero]
      exact (min_le_right _ _).trans (le_of_not_gt hv)
  have hsum := integrable_finsetSum _ fun l hl => (hi l hl).norm
  have h := integral_mono hsum ((integrable_const ε).add hind) hpt
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ (fun l hl => (hi l hl).norm), integral_add (integrable_const _) hind,
    integral_indicator_const _ ha, integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one] at h
  refine le_trans (Finset.sum_le_sum fun l hl => ?_) h
  let i : Fin m := ⟨l,(Finset.mem_range.mp hl).trans_le hj⟩
  rw [stopped_step_eq hd i u (hs l) (halt_update hd u i (Finset.mem_range.mp hl)),
    ← integral_indicator (hs l)]
  exact norm_integral_le_integral_norm _

end PilotError

open PilotError

/-- A cumulative error bound in probability is enough, with no uniform
integrability requirement on the error along the exceptional histories. -/
theorem pilotStep_of_total {m : ℕ → ℕ}
    (h : ∀ u ε : ℝ, 0 < ε → Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε < total u (pilotCount d (m d)) v}) atTop (𝓝 0)) :
    PilotStepEstimate m := by
  intro u
  let τ := fun d => if 0 < d then (halt u (pilotCount d (m d)) :
    (Fin (m d) → Fin d → ℝ) → ℕ) else fun _ => 0
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro d
    unfold τ
    split
    · exact halt_measurable (by assumption) _ (Nat.sub_le _ _)
    · exact measurable_const
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h u 1 one_pos)
      (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    simp only [τ, ite_eq_left hd]
    exact measureReal_mono (fun v hv => premature u _ v hv)
  · apply tendsto_order.mpr
    refine ⟨fun b hb => .of_forall fun d => hb.trans_le
      (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun b hb => ?_⟩
    have hp := half_pos hb
    filter_upwards [(h u _ hp).eventually_lt_const hp, eventually_gt_atTop (0:ℕ)] with d he hd
    simp only [τ, ite_eq_left hd]
    exact lt_of_le_of_lt (stopped_sum hd u (j := pilotCount d (m d)) (Nat.sub_le _ _) hp)
      (by linarith only [he])

/-- Compare the rank-one cut and the Gaussian cut on the same pilot
cone. This estimate need only hold in probability over the original data.
Paper: Proposition 1.2 (alternative proof by characteristic functions). -/
def CumulativeComparison (m : ℕ → ℕ) : Prop :=
  ∀ u ε : ℝ, 0 < ε → Tendsto (fun d => (pilotLawMeasure d (m d)).real
    {v | ε < ∑ l ∈ Finset.range (pilotCount d (m d)),
      ‖comparisonError (prefixCone v l) u‖}) atTop (𝓝 0)

theorem frozen_total_of_local {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (hw : LocalMoments m) (hc : CumulativeComparison m) :
    ∀ u ε : ℝ, 0 < ε → Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε < total u (pilotCount d (m d)) v}) atTop (𝓝 0) := by
  intro u ε hε
  have hδ := half_pos hε
  have hsum := (width_control hm hw).add (hc u _ hδ)
  rw [zero_add] at hsum
  have ht : Tendsto (fun d : ℕ => (pilotCount d (m d) : ℝ) *
      ((3+2*|u|)*(2/(d:ℝ)^4))) atTop (𝓝 0) := by
    have hz : Tendsto (fun d : ℕ => ((d:ℝ)^2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    have he := (hm.pilotCount_div_sq.mul hz).mul_const ((3+2*|u|)*2)
    rw [mul_zero,zero_mul] at he
    exact he.congr' (.of_forall fun _ => by dsimp; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [above_atom hm,ht.eventually_lt_const hδ,eventually_gt_atTop (0:ℕ)]
    with d ha he hd
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro v hv
  by_cases h : stop offset (pilotCount d (m d)) (band d) v < pilotCount d (m d)
  · exact Or.inl h
  refine Or.inr ?_
  have hb : total u (pilotCount d (m d)) v ≤ ∑ l ∈ Finset.range (pilotCount d (m d)),
      (‖comparisonError (prefixCone v l) u‖ + (3+2*|u|)*(2/(d:ℝ)^4)) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Finset.mem_range.mp hl
    let i : Fin (m d) := ⟨l,hl'.trans_le (Nat.sub_le _ _)⟩
    have hbefore := (alive offset _ _ v l).mp (hl'.trans_le (not_lt.mp h))
    exact frozenError_bound hd v i u (ha l hl' v (hbefore.2 l le_rfl))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb
  change ε < total u (pilotCount d (m d)) v at hv
  simp only [mem_ofPred_eq]
  linarith only [hv,hb,he]

theorem pilotStep_of_local {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (hw : LocalMoments m) (hc : CumulativeComparison m) : PilotStepEstimate m :=
  pilotStep_of_total (frozen_total_of_local hm hw hc)

end EllipsoidFitting.CriticalCLT
