import Ellipsoid.CLT.loss_telescope
import Ellipsoid.CLT.covariance_four
import Ellipsoid.CLT.loss_terminal

/-! # Diagonal covariance transport through the pilot cuts

For the level-four system the compensated covariance is uniformly close to
its initial value. We obtain the uniform estimate by applying the two probe
tests at the first deviation. At the last cut the probe variance vanishes
by Gaussian Poincaré, leaving the accumulated conditional variance.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open CenteredLoss CovarianceCut
open private target price_cutoff from Ellipsoid.CLT.loss_bracket
open private rescale_error from Ellipsoid.CLT.loss_endpoints
open private PilotError.same_prefix from Ellipsoid.CLT.adaptive

variable {d n : ℕ} {m : ℕ → ℕ} {x : ℝ}

section Crossing

private def deviation (k : ℕ) (v : Sample d n) := (testCF 1 k v).re - target

private lemma deviation_past (v : Sample d n) (i : Fin n) (g : Fin d → ℝ)
    (k : ℕ) (hk : k ≤ i.val) :
    deviation k (Function.update v i g) = deviation k v := by
  unfold deviation testCF price
  rw [bracket_update v i (by omega), PilotError.same_prefix _ _ i hk]

private def firstExit (b : ℝ) : Checkpoint d n where
  time v := min (haltAt v) (stop deviation (pilotCount d n) b v)
  le _ := min_le_left _ _
  meas := Checkpoint.last.meas.min (measurable_stop _ _ _
    (fun k => (testCF_meas 1 k).re.sub measurable_const))
  past v i g := by
    have hp : i.val < haltAt (Function.update v i g) ↔ i.val < haltAt v :=
      Checkpoint.last.past v i g
    rw [lt_min_iff, lt_min_iff, hp, alive, alive]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun k => forall_congr' fun hk => by rw [deviation_past v i g k hk]

private lemma firstExit_spec {b : ℝ} (v : Sample d n) (hv : pilotCount d n ≤ haltAt v)
    {k : ℕ} (hk : k ≤ pilotCount d n) (he : b < |deviation k v|) :
    b ≤ |deviation ((firstExit b).time v) v| := by
  let j := pilotCount d n
  let t := stop deviation j b v
  have ht : t ≤ k := le_of_not_gt fun h => he.not_ge (((alive _ _ _ _ _).mp h).2 k le_rfl)
  have hmin : (firstExit b).time v = t := min_eq_right (ht.trans (hk.trans hv))
  rw [hmin]
  rcases ht.eq_or_lt with rfl | h
  · exact he.le
  by_contra! hg
  apply lt_irrefl t
  apply (alive deviation j b v t).mpr
  refine ⟨h.trans_le hk, fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl | hi'
  · exact hg.le
  exact ((alive _ _ _ _ _).mp hi').2 _ le_rfl

private lemma uniform_test (hm : CriticalScale m x) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ k ≤ pilotCount d (m d), b < |deviation k v|}) atTop (𝓝 0) := by
  have h := fun τ : ∀ d, Checkpoint d (m d) =>
    testCF_concentration τ (testCF_transport τ hm)
  have ht := (halt_rare hm (h (fun _ => Checkpoint.last))).add (h (fun _ => firstExit b) b hb)
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d =>
    le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ht
  rintro v ⟨k,hk,he⟩
  exact or_iff_not_imp_left.mpr fun hv => firstExit_spec v (le_of_not_gt hv) hk he

end Crossing

/-! ## The conditional covariance and the predictable variance -/

/-- The diagonal process U at correlation one. The bracket already includes
the normalization by d².
Paper: Companion Proposition 8.3. -/
def diagonal (k : ℕ) (v : Sample d n) :=
  Covariance.transport four four inBand 1 k v

lemma diagonal_eq (hd : 0 < d) {k : ℕ} (hk : k ≤ n) (v : Sample d n) :
    diagonal k v = probeVariance (prefixCone v k) + bracket k v := by
  rw [diagonal, Covariance.transport, Covariance.unscaled, add_div, four_bracket hd hk,
    probeCov_diag, probeVariance]
  rfl

private lemma diagonal_error (hd : 0 < d) {k : ℕ} (hk : k ≤ n) (v : Sample d n) :
    |(testCF 1 k v).re - exp (-(diagonal k v / 2 + (k:ℝ) / (d:ℝ)^2))| ≤ 800 / d := by
  have h := (rescale_error k v).trans (probe_gaussian_bound (prefixCone v k) hd 1)
  have hr := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.ofReal_re, ← Real.exp_add, one_pow, mul_one,
    show -1 * price k v + -1 * probeVariance (prefixCone v k) / 2 =
      -(diagonal k v / 2 + (k:ℝ) / (d:ℝ)^2) by rw [diagonal_eq hd hk, price]; ring] at hr
  exact hr

/-- Uniformly through the reserve, the probe covariance plus the bracket
drops by two per row on the unscaled level. The initial limit for the
level-four cone is σ² + 1/2.
Paper: Companion Proposition 8.3. -/
theorem diagonal_transport (hm : CriticalScale m x) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ k ≤ pilotCount d (m d),
        ε ≤ |diagonal k v + 2 * ((k:ℝ) / (d:ℝ)^2) - (sigmaSq + 1/2)|}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hh⟩ := price_cutoff hε
  have hsmall : Tendsto (fun d : ℕ => 800 / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (uniform_test hm _ (half_pos hδ)) (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hsmall.eventually_lt_const (half_pos hδ), eventually_gt_atTop (0:ℕ)]
    with d hs hd
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨k,hk,hv⟩
  refine ⟨k,hk,?_⟩
  by_contra! he
  have hb : |exp (-(diagonal k v / 2 + (k:ℝ) / (d:ℝ)^2)) - target| < δ := by
    apply (abs_sub_le _ (testCF 1 k v).re _).trans_lt
    rw [abs_sub_comm _ (testCF 1 k v).re]
    unfold deviation at he
    linarith only [he, (diagonal_error hd (hk.trans (Nat.sub_le _ _)) v).trans_lt hs]
  have hu := abs_lt.mp (hh _ hb)
  exact hv.not_gt (abs_lt.mpr (by constructor <;> linarith))

/-- At the reserve, the bracket equals the initial probe variance
on scale d minus twice the limiting fraction of rows. Here ρ = 1/4.
Paper: Companion Proposition 8.3. -/
theorem four_variance_limit (hm : CriticalScale m x) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε ≤ |bracket (pilotCount d (m d)) v - (probeVariance (prefixCone v 0) - 1/2)|})
      atTop (𝓝 0) := by
  have h := (diagonal_transport hm (ε/4) (by positivity)).add
    (terminal_variance hm (ε/4) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [Metric.tendsto_nhds.mp hm.pilotCount_div_sq (ε/8) (by positivity),
    eventually_gt_atTop (0:ℕ)] with d hs hd
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro v hv
  simp only [mem_union, mem_ofPred_eq]
  by_contra! hn
  have hu := hn.1 _ le_rfl
  rw [diagonal_eq hd (show pilotCount d (m d) ≤ m d from Nat.sub_le _ _), abs_lt] at hu
  have h0 := hn.1 0 (Nat.zero_le _)
  simp only [diagonal_eq hd (Nat.zero_le _), bracket, total, Finset.range_zero,
    Finset.sum_empty, Nat.cast_zero, zero_div, mul_zero, add_zero, abs_lt] at h0
  rw [Real.dist_eq, abs_lt] at hs
  apply (show ε ≤ |bracket (pilotCount d (m d)) v -
    (probeVariance (prefixCone v 0) - 1/2)| from hv).not_gt
  rw [abs_lt]
  constructor <;> linarith only [h0, hu, hs, hn.2, probeVariance_nonneg
    (prefixCone v (pilotCount d (m d)))]

/-- The sum of conditional variances of the normalized centered losses
converges in probability to σ². At the reserve, C/d² vanishes and the
number of cuts divided by d² tends to 1/4.
Paper: Companion Proposition 8.3. -/
theorem predictable_variance (hm : CriticalScale m x) :
    ∀ ε > 0, Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε ≤ dist (bracket (pilotCount d (m d)) v) sigmaSq}) atTop (𝓝 0) := by
  intro ε hε
  have h := (four_variance_limit hm _ (half_pos hε)).add
    (diagonal_transport hm _ (half_pos hε))
  rw [add_zero] at h
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro v hv
  simp only [mem_union, mem_ofPred_eq]
  by_contra! hn
  have h0 := hn.2 0 (Nat.zero_le _)
  simp only [diagonal_eq hd (Nat.zero_le _), bracket, total, Finset.range_zero,
    Finset.sum_empty, Nat.cast_zero, zero_div, mul_zero, add_zero, abs_lt] at h0
  apply (show ε ≤ dist (bracket (pilotCount d (m d)) v) sigmaSq from hv).not_gt
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [h0, abs_lt.mp hn.1]

end EllipsoidFitting.CriticalCLT.PilotWidth
