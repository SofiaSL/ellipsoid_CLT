import Ellipsoid.CLT.loss_drift
import Ellipsoid.CLT.shift_terminal

/-! # Stopping the centered losses and their predictable variance

Use the width band for the moment estimates. For the variance calculation,
also stop before the first row that would bring the predictable variance
above four or the accumulated comparison errors above one. Both decisions
can be made before revealing that row.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open CenteredLoss RowVariation
open private upper offset_bound from Ellipsoid.CLT.width_stop

variable {d n : ℕ} {m : ℕ → ℕ} {x : ℝ}

abbrev Sample (d n : ℕ) := Fin n → Fin d → ℝ

def inBand (i : ℕ) : Set (Sample d n) :=
  {v | i < stop offset (pilotCount d n) (band d) v}

theorem adapted_band : Adapted offset (inBand (d := d) (n := n)) where
  meas := offset_measurable
  bound i := ⟨upper d i, offset_bound i⟩
  past := offset_update
  measA _ := measurableSet_lt measurable_const
    (measurable_stop _ _ _ offset_measurable)
  pastA l v i hl g := by
    simp only [inBand, mem_ofPred_eq, alive]
    exact and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => by
      rw [offset_update k v i (hk.trans hl)]

lemma band_check {i : ℕ} {v : Sample d n} (h : v ∈ inBand i) : |offset i v| ≤ band d :=
  ((alive offset _ _ v i).mp h).2 i le_rfl

theorem band_exit (hm : CriticalScale m x) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ i < pilotCount d (m d), v ∉ inBand i}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d => measureReal_mono ?_)
    (width_control hm ((truncatedEstimate hm).moments hm))
  rintro v ⟨i,hi,h⟩
  exact (not_lt.mp h).trans_lt hi

/-- Predictable variance accumulated by the stopped, normalized losses.
Paper: Companion Proposition 8.3, diagonal case. -/
def bracket (i : ℕ) (v : Sample d n) := total (stoppedV offset inBand) i v

lemma bracket_nonneg (i : ℕ) (v : Sample d n) : 0 ≤ bracket i v :=
  sum_nonneg (s := range i) fun l _ => stoppedV_nonneg offset inBand l v

lemma bracket_mono (v : Sample d n) : Monotone (fun i => bracket i v) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => stoppedV_nonneg _ _ _ _

lemma bracket_meas (i : ℕ) : Measurable (bracket (d := d) (n := n) i) :=
  Finset.measurable_sum (range i) fun l _ => adapted_band.measV l

lemma bracket_update {k : ℕ} (v : Sample d n) (i : Fin n) (hk : k ≤ i.val+1) (g : Fin d → ℝ) :
    bracket k (Function.update v i g) = bracket k v :=
  sum_congr rfl fun _ hl => adapted_band.pastV _ v i
    (Nat.le_of_lt_succ ((mem_range.mp hl).trans_le hk)) g

lemma bracket_succ (l : ℕ) (v : Sample d n) :
    bracket (l+1) v = bracket l v + stoppedV offset inBand l v :=
  sum_range_succ _ _

def stepCost (l : ℕ) (v : Sample d n) :=
  ‖frozenError v l 1‖ + ‖frozenError v l 2‖ + |drift offset l v + 2 * angularDrift / d| / d

lemma stepCost_nonneg (l : ℕ) (v : Sample d n) : 0 ≤ stepCost l v := by unfold stepCost; positivity

def spent (i : ℕ) (v : Sample d n) := total stepCost i v

lemma spent_mono (v : Sample d n) : Monotone (fun i => spent i v) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => stepCost_nonneg _ _

lemma cost_meas (hd : 0 < d) {l : ℕ} (hl : l < n) :
    Measurable (stepCost (d := d) (n := n) l) := by
  have h := PilotError.fresh_measurable hd (⟨l,hl⟩ : Fin n)
  exact ((h 1).norm.add (h 2).norm).add (((adapted_band.meas_drift l).add_const _).abs.div_const _)

lemma spent_meas (hd : 0 < d) {i : ℕ} (hi : i ≤ n) :
    Measurable (spent (d := d) (n := n) i) :=
  Finset.measurable_sum _ fun _ hl => cost_meas hd ((mem_range.mp hl).trans_le hi)

lemma spent_update (hd : 0 < d) {k : ℕ} (v : Sample d n) (i : Fin n) (hk : k ≤ i.val+1)
    (g : Fin d → ℝ) : spent k (Function.update v i g) = spent k v := by
  unfold spent total
  refine sum_congr rfl fun l hl => ?_
  have h := Nat.le_of_lt_succ ((mem_range.mp hl).trans_le hk)
  have he := PilotError.fresh_update hd v i ⟨l,h.trans_lt i.isLt⟩ h g
  simp only [stepCost, he, adapted_band.past_drift l v i h g]

theorem spent_small (hm : CriticalScale m x) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε < spent (pilotCount d (m d)) v}) atTop (𝓝 0) := by
  have hw := (truncatedEstimate hm).moments hm
  have h := frozen_total_of_local hm hw
    (cumulative hm hw (localComparison hm (Shift.simultaneous hm)))
  have hp : 0 < ε / 3 := by positivity
  have ht := ((h 1 _ hp).add (h 2 _ hp)).add (loss_drift hm _ hp)
  rw [add_zero, add_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d =>
    le_trans ?_ (add_le_add (measureReal_union_le _ _) le_rfl)) ht
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro v hv
  simp only [mem_ofPred_eq, spent, total, stepCost, sum_add_distrib, ← Finset.sum_div] at hv
  simp only [mem_union, mem_ofPred_eq, PilotError.total]
  by_contra! hn
  linarith only [hv, hn.1.1, hn.1.2, hn.2]

open Classical in
def haltAt (v : Sample d n) : ℕ :=
  Nat.find (show ∃ k, v ∉ inBand k ∨ 1 < spent (k+1) v ∨ 4 < bracket (k+1) v from
    ⟨pilotCount d n, Or.inl (fun h => (lt_irrefl _ ((alive offset _ _ v _).mp h).1))⟩)

lemma active (v : Sample d n) (l : ℕ) :
    l < haltAt v ↔ v ∈ inBand l ∧ spent (l+1) v ≤ 1 ∧ bracket (l+1) v ≤ 4 := by
  classical
  unfold haltAt
  rw [Nat.lt_find_iff]
  simp only [not_or, not_not, not_lt]
  exact ⟨fun h => h l le_rfl, fun h i hi =>
    ⟨lt_of_le_of_lt hi h.1, (spent_mono v (Nat.succ_le_succ hi)).trans h.2.1,
      (bracket_mono v (Nat.succ_le_succ hi)).trans h.2.2⟩⟩

lemma halt_le (v : Sample d n) : haltAt v ≤ pilotCount d n :=
  le_of_not_gt fun h => (lt_irrefl _ ((alive offset _ _ v _).mp ((active _ _).mp h).1).1)

lemma halt_bounds (v : Sample d n) :
    spent (haltAt v) v ≤ 1 ∧ bracket (haltAt v) v ≤ 4 := by
  cases he : haltAt v with
  | zero => simp [spent, bracket, total]
  | succ i => exact ((active v i).mp (by omega)).2

lemma measurable_active (hd : 0 < d) (l : ℕ) :
    MeasurableSet {v : Sample d n | l < haltAt v} := by
  by_cases h : l < n
  · simp only [active, ofPred_and]
    exact (adapted_band.measA l).inter ((measurableSet_le (spent_meas hd h)
      measurable_const).inter (measurableSet_le (bracket_meas _) measurable_const))
  have he (v : Sample d n) : ¬ l < haltAt v :=
    fun hv => h (hv.trans_le ((halt_le v).trans (Nat.sub_le _ _)))
  simp [he]

lemma active_update (hd : 0 < d) (v : Sample d n) (i : Fin n) (g : Fin d → ℝ) :
    i.val < haltAt (Function.update v i g) ↔ i.val < haltAt v := by
  rw [active, active, adapted_band.pastA _ v i le_rfl,
    spent_update hd v i le_rfl, bracket_update v i le_rfl]

end EllipsoidFitting.CriticalCLT.PilotWidth
