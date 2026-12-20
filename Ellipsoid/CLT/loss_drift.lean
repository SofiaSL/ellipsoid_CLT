import Ellipsoid.CLT.joint_estimates
import Ellipsoid.CLT.joint_regular
import Ellipsoid.CLT.loss_row

/-! # The predictable drift and the centered losses

Refresh each incoming Gaussian row to compute its predictable effect on the
dimension. The absolute errors in the drift approximation sum to o(d) in
probability. Telescoping on survival leaves exactly the stopped centered losses
and the deterministic displacement, up to a term tending to zero in probability.
-/

noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth

open CenteredLoss
open Level.Joint (Routine capControl CapControl large rate rate_sum)
open private history_four from Ellipsoid.CLT.row_local

variable {d n : ℕ} {m : ℕ → ℕ} {x : ℝ}

private lemma drift_eq (hd : 4 < d) (v : Fin n → Fin d → ℝ) (i : Fin n) :
    drift offset i.val v = Level.Joint.Mean 4 (Level.cone 4 v i.val) := by
  have h4 : 4 < (d : ℝ) := by exact_mod_cast hd
  unfold drift fresh
  rw [dite_eq_left i.isLt]
  unfold Level.Joint.Mean
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [offset_update _ _ _ le_rfl, ← Level.Joint.level_increment h4 h4,
    history_four hd, history_four hd]

/-- The deterministic envelope for the absolute errors of the conditional means
at level four covers all rows of the first block on the regular histories.
Paper: Corollary 5.13. -/
theorem loss_drift_bound (hm : CriticalScale m x) :
    ∀ᶠ d in atTop, ∀ v : Fin (m d) → Fin d → ℝ, Routine 4 v →
      (∑ l ∈ Finset.range (pilotCount d (m d)), |drift offset l v + 2 * angularDrift / d|) / d
        ≤ 1300 / log d := by
  have hc := capControl 4
  unfold CapControl at hc
  filter_upwards [hc, large, Shift.terminal_range hm, eventually_small_sample hm,
    log_atTop.eventually_ge_atTop (10^20)] with d hcap hd hr hsmall hL
  intro v hv
  let j := pilotCount d (m d)
  have hj : j ≤ m d := Nat.sub_le _ _
  have hj' : (j : ℝ) ≤ m d := by exact_mod_cast hj
  have hsum := rate_sum hd (hj'.trans hsmall.1)
    ((Real.log_le_log (by positivity) (add_le_add_left hj' 1)).trans hsmall.2)
  have h4 : 4 < d := hd.dim
  have hp := hd.pos
  have hn := hd.hd
  have he : (∑ l ∈ Finset.range j, |drift offset l v + 2 * angularDrift / d|) ≤
      ∑ l ∈ Finset.range j, 100 * rate d j l := by
    refine Finset.sum_le_sum fun l hl => ?_
    have h := Finset.mem_range.mp hl
    have hx := hcap v ⟨hd,hL,hr.1,h⟩ (hv l h)
    rw [Level.Joint.bias, neg_mul, neg_div, sub_neg_eq_add] at hx
    rw [drift_eq h4 v ⟨l,h.trans_le hj⟩]
    exact hx
  rw [← Finset.mul_sum] at he
  refine (div_le_div_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left hsum
    (by norm_num))) (Nat.cast_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- After dividing by d, the absolute drift errors tend to zero in probability.
Paper: Corollary 5.13 and Equation (5.2). -/
theorem loss_drift (hm : CriticalScale m x) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε ≤ (∑ l ∈ Finset.range (pilotCount d (m d)),
        |drift offset l v + 2 * angularDrift / d|) / d}) atTop (𝓝 0) := by
  have hl : Tendsto (fun d : ℕ => 1300 / log d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
    (Level.Joint.routine hm (Level.Shift.bandEstimate 4 hm))
  filter_upwards [loss_drift_bound hm, hl.eventually_lt_const hε] with d hb he
  exact measureReal_mono (fun v hv hg => (not_le.mpr ((hb v hg).trans_lt he)) hv)

/-- On survival the first-block decomposition is an exact identity. The initial
offset is the cost of the cap, with a negative sign.
Paper: Lemma 7.1 and the proof of Proposition 1.2. -/
theorem surplus_decomposition (hr : lastBlockSize d ≤ n)
    (A : ℕ → Set (Fin n → Fin d → ℝ)) (v : Fin n → Fin d → ℝ)
    (ha : ∀ l < pilotCount d n, v ∈ A l) :
    pilotSurplusRV v =
      ((haarCenter d - (n : ℝ)) / d -
        2 * angularDrift * ((pilotCount d n : ℝ) / (d : ℝ)^2)) +
      total (stoppedX offset A) (pilotCount d n) v +
      offset 0 v / d +
      (∑ l ∈ Finset.range (pilotCount d n), (drift offset l v + 2 * angularDrift / d)) / d := by
  let j := pilotCount d n
  have ht : total (stoppedX offset A) j v =
      (offset j v - offset 0 v - ∑ l ∈ Finset.range j, drift offset l v) / d := by
    have hs : total (stoppedX offset A) j v = ∑ l ∈ Finset.range j,
        (offset (l+1) v - offset l v - drift offset l v) / d :=
      Finset.sum_congr rfl fun l hl => Set.indicator_of_mem (ha l (Finset.mem_range.mp hl)) _
    rw [hs, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun l => offset l v) j]
  rw [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    pilotSurplusRV, ← Spectral.pilot_dim,
    show offset j v = (prefixCone v j).dimension - (haarCenter d - j) from rfl]
  unfold Spectral.pilot j pilotCount
  rw [Nat.cast_sub hr]
  ring

private lemma approximation_bound {z t s x e f : ℝ} (he : z = s + t + e + f) :
    dist z (x+t) ≤ dist s x + |e| + |f| := by
  rw [Real.dist_eq, Real.dist_eq, he,
    show s + t + e + f - (x+t) = (s-x+e)+f by ring]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

/-- The surplus differs from the shifted sum of stopped centered losses by
a term tending to zero in probability, for any stop that reaches the reserve
with probability tending to one.
Paper: Section 7, proof of Proposition 1.2. -/
theorem surplus_approximation (hm : CriticalScale m x)
    (A : ∀ d, ℕ → Set (Fin (m d) → Fin d → ℝ))
    (hA : Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ l < pilotCount d (m d), v ∉ A d l}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε ≤ dist (pilotSurplusRV v)
        (x + total (stoppedX offset (A d)) (pilotCount d (m d)) v)}) atTop (𝓝 0) := by
  have hp : 0 < ε / 3 := by positivity
  have ht := hA.add (loss_drift hm _ hp)
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hm.eventually_lastBlockSize_le, prefixCone_initial_bound,
    (Metric.tendsto_nhds.mp hm.pilotSlack_limit) (ε / 3) hp,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hp] with d hr hcap hs hd
  refine le_trans (measureReal_mono (fun v hv => ?_) (measure_ne_top _ _)) (measureReal_union_le _ _)
  by_cases ha : ∀ l < pilotCount d (m d), v ∈ A d l
  · right
    let j := pilotCount d (m d)
    have ht := (show ε ≤ _ from hv).trans (approximation_bound (x := x)
      (surplus_decomposition hr (A d) v ha))
    have hi : |offset 0 v / d| < ε / 3 := by
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)) hd
      simpa [offset] using hcap v
    have hu : |(∑ l ∈ Finset.range j, (drift offset l v + 2 * angularDrift / d)) / d| ≤
        (∑ l ∈ Finset.range j, |drift offset l v + 2 * angularDrift / d|) / d := by
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    change ε / 3 ≤ (∑ l ∈ Finset.range j, |drift offset l v + 2 * angularDrift / d|) / d
    linarith only [ht, hs, hi, hu]
  · left
    push Not at ha
    exact ha

end EllipsoidFitting.CriticalCLT.PilotWidth
