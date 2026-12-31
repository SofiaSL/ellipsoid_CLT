import Ellipsoid.CLT.loss_frequency
import Ellipsoid.CLT.loss_moments_stopped

/-! # Controlling the extra stopping rules

At frequency one the test has magnitude at most exp(−V/2), where V
is the predictable variance paid so far. Its positive limiting value
therefore rules out reaching the variance cap early.
-/

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open CenteredLoss

variable {d n : ℕ} {m : ℕ → ℕ} {x : ℝ}

private def target := exp (-((sigmaSq + 1/2)/2))

private lemma separation : 0 < target - exp (-(3/2)) := by
  have hs : 4 / π^2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  rw [sub_pos, target, Real.exp_lt_exp, sigmaSq]
  linarith

private lemma test_bound (i : ℕ) (v : Sample d n) :
    (testCF 1 i v).re ≤ exp (-(bracket i v / 2)) := by
  refine (Complex.re_le_norm _).trans ?_
  rw [testCF, one_pow, neg_one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (exp_pos _).le]
  have h : ‖probeChar (prefixCone v i) 1‖ ≤ 1 := by
    unfold probeChar
    apply (norm_integral_le_integral_norm _).trans
    simp_rw [Complex.norm_exp_ofReal_mul_I]
    simp
  refine (mul_le_of_le_one_right (exp_pos _).le h).trans (exp_le_exp.mpr ?_)
  unfold price
  exact neg_le_neg (le_add_of_nonneg_right (by positivity))

private lemma large_bracket (v : Sample d n)
    (he : haltAt v < pilotCount d n)
    (hb : ∀ i < pilotCount d n, v ∈ inBand i)
    (hs : spent (pilotCount d n) v ≤ 1)
    (hv : ∀ i < pilotCount d n, stoppedV offset inBand i v < 1) :
    target - exp (-(3/2)) ≤ |(testCF 1 (haltAt v) v).re - target| := by
  have h : 4 < bracket (haltAt v + 1) v := by
    by_contra! hn
    exact (lt_irrefl _ <| (active v _).mpr ⟨hb _ he, (spent_mono v he).trans hs, hn⟩)
  rw [bracket_succ] at h
  have hu := (test_bound (haltAt v) v).trans
    (exp_le_exp.mpr (show -(bracket (haltAt v) v / 2) ≤ -(3/2) by
      linarith only [h, hv _ he]))
  exact le_trans (by linarith only [hu]) (neg_le_abs _)

variable (hm : CriticalScale m x)
    (h : ∀ ε > 0, Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε ≤ |(testCF 1 (haltAt v) v).re - exp (-((sigmaSq + 1/2)/2))|}) atTop (𝓝 0))

include hm h in
/-- The additional stopping rules have vanishing probability of firing.
The width rule and accumulated errors are controlled independently.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem halt_rare :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | haltAt v < pilotCount d (m d)}) atTop (𝓝 0) := by
  have hv := stoppedV_small hm (fun _ => inBand) (fun _ => adapted_band)
    (fun _ _ _ _ hv => band_check hv) 1 zero_lt_one
  have ht := ((band_exit hm).add (spent_small hm 1 zero_lt_one)).add
    (hv.add (h _ separation))
  simp only [add_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d =>
    le_trans ?_ (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))) ht
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro v he
  simp only [mem_union, mem_ofPred_eq]
  by_contra! hn
  exact hn.2.2.not_ge (large_bracket v he hn.1.1 hn.1.2 hn.2.1)

private lemma price_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : ℝ, |exp (-p) - target| < δ →
      |p - (sigmaSq + 1/2)/2| < ε/4 := by
  have hc : ContinuousAt log target := continuousAt_log (exp_pos _).ne'
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hc (ε/4) (by positivity)
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have he := hh (show dist (exp (-p)) target < δ from by rw [Real.dist_eq]; exact hp)
  simpa only [Real.dist_eq, target, log_exp, neg_sub_neg, abs_sub_comm ((sigmaSq + 1/2)/2)] using he

end EllipsoidFitting.CriticalCLT.PilotWidth
