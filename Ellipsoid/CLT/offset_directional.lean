import Ellipsoid.CLT.deficit_test
import Ellipsoid.CLT.offset_diameter

/-! # Reduction of directional exclusion to ordinary slice scores -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
attribute [local irreducible] ζ

variable {d n : ℕ} {m : ℕ → ℕ} {α : ℝ} {v : Cloud d n} {X : Mat d} {s D c : ℝ}

/-- Directional test with additive margins, without any size or cap constraint. -/
def ScoreTest (v : Cloud d n) (s D c : ℝ) : Prop :=
  ∃ (w : Fin n → ℝ) (Y : Mat d), InPilotSlice v (-s) Y ∧
    -(D + 3*c/2) ≤ sliceScore v w (-s) Y ∧
    (∀ X, InPilotSlice v 0 X → sliceScore v w 0 X ≤ -(D-c/2)) ∧
    (∀ X, InPilotSlice v (2*s) X → sliceScore v w (2*s) X ≤ -(D+7*c/2))

private theorem slice_calibration (hd : 0 < d) (hL : 64 ≤ log (d:ℝ))
    (ht : 2/5 ≤ traceCenter d) (hv : Localized v (pilotCount d n))
    {x : ℝ} (hx : |x| ≤ 1) (hX : InPilotSlice v x X) :
    sliceSize X ^ 2 ≤ 10 ∧ |traceCenter d * sliceSize X - 1| ≤ 3*ζ d := by
  have hl : 1 ≤ log (d:ℝ) := by linarith
  have hz : ζ d ≤ 1/64 := by
    rw [ζ,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [hL,le_self_pow₀ hl (by decide : (8000:ℕ) ≠ 0)]
  have hz0 : 0 ≤ ζ d := by unfold ζ; positivity
  have hn : sliceSize X = √(d:ℝ)*‖ofMat X‖ := by
    rw [sliceSize,Real.sqrt_mul (by positivity),← norm_sq_ofMat,Real.sqrt_sq (norm_nonneg _)]
  have h := hv.window (NearPilot.slice hx hX)
  rw [directionTrace_eq,toMat_ofMat,hX.2.1,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)] at h
  have h1 : (traceCenter d - ζ d)*sliceSize X ≤ 1 := by
    rw [hn]
    linarith only [h.1]
  have h2 : 1 ≤ (traceCenter d + ζ d)*sliceSize X := by
    rw [hn]
    linarith only [h.2]
  have hs := one_le_sliceSize X hX.2.1
  have hu : sliceSize X ≤ 3 := by nlinarith only [hs,ht,hz,h1]
  refine ⟨by nlinarith only [hs,hu],?_⟩
  have h3 := mul_le_mul_of_nonneg_left hu hz0
  exact abs_le.mpr ⟨by linarith only [h2,h3],by linarith only [h1,h3]⟩

private theorem center_eventually : ∀ᶠ d : ℕ in atTop, 2/5 ≤ traceCenter d := by
  refine traceCenter_limit.eventually (le_mem_nhds ?_)
  rw [lt_div_iff₀ (by positivity)]
  have hs : 13/10 ≤ √(2:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [hs,Real.pi_lt_four]

/-- Remaining probability estimate on unnormalized scores. -/
def ScoreEstimate (m : ℕ → ℕ) : Prop :=
  ∀ s : ℝ, s ≠ 0 → |s| ≤ 1/2 →
    let c := kappa/4*s^2
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | 400*c ≤ -pilotSurplusRV v ∧ ¬ ScoreTest v s (-pilotSurplusRV v) c})
      atTop (𝓝 0)

/-- A fit at level `t*s` gives a zero score there. Interpolate from the witness
at `-s` to this fit. When `t ≤ 2` the chord is too high at zero. Otherwise it
is too high at `2*s`. Paper: From three fixed levels to an unrestricted upper bound. -/
theorem ScoreTest.excludes (h : ScoreTest v s D c) (hc : 0 < c) (hD : 400*c ≤ D)
    {t : ℝ} (ht : 0 ≤ t) (fit : ∀ w, SlicePoint v w (t*s) 0) : False := by
  obtain ⟨w, Y, hY, hlo, hzero, htwo⟩ := h
  have hp : 0 < 1+t := by positivity
  have chord (r u : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t)
      (upper : ∀ X, InPilotSlice v (r*s) X → sliceScore v w (r*s) X ≤ u) :
      (t-r) * (-(D + 3*c/2)) ≤ u * (1+t) := by
    have ha : 0 ≤ (t-r)/(1+t) := div_nonneg (sub_nonneg.mpr hrt) hp.le
    have hb : 0 ≤ (1+r)/(1+t) := by positivity
    have hm := slicePoint_mix v w (y := sliceScore v w (-s) Y)
      ⟨Y, hY, rfl⟩ (fit w) ha hb (by field_simp; ring)
    rw [show (t-r)/(1+t)*(-s) + (1+r)/(1+t)*(t*s) = r*s by field_simp; ring,
        mul_zero, add_zero] at hm
    obtain ⟨X, hx, he⟩ := hm
    have hu := upper X hx
    rw [he, div_mul_eq_mul_div, div_le_iff₀ hp] at hu
    exact (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hrt)).trans hu
  rcases le_total t 2 with ht2 | ht2
  · have h0 := chord 0 (-(D-c/2)) le_rfl ht (by simpa using hzero)
    linarith only [h0, hc, hD, mul_le_mul_of_nonneg_left ht2 hc.le]
  · have h2 := chord 2 (-(D+7*c/2)) (by norm_num) ht2 htwo
    linarith only [h2, hc, hD, mul_nonneg ht hc.le]

/-- A single trace normalization works for both signs, even when the tests
choose different weights. Paper: Signed angular sharpness. -/
private theorem no_fit_of_scores (hd : 0 < d) (hn : 0 < n)
    {h : ℝ} (hh : 0 < h) (hc : 0 < c) (hD : 400*c ≤ D)
    (hp : ScoreTest v h D c) (hm : ScoreTest v (-h) D c) :
    ¬ HasEllipsoidFit v := by
  intro hv
  obtain ⟨x, hx⟩ := slicePoint_of_fit hd hn hv
  rcases le_total 0 x with ha | ha
  · apply hp.excludes hc hD (div_nonneg ha hh.le)
    rwa [div_mul_cancel₀ _ hh.ne']
  · apply hm.excludes hc hD (div_nonneg (neg_nonneg.mpr ha) hh.le)
    rwa [mul_neg, div_mul_cancel₀ _ hh.ne', neg_neg]

/-- The two signed score tests suffice for unrestricted exclusion.
Paper: From three fixed levels to an unrestricted upper bound. -/
theorem exclusion_of_scores (hm : CriticalScale m α)
    (ht : ScoreEstimate m) : PilotExclusion m := by
  intro ε hε
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), 400 * (kappa/4 * h^2) < ε :=
    (show Continuous (fun h : ℝ => 400 * (kappa/4 * h^2)) by fun_prop).continuousAt.continuousWithinAt.tendsto
      |>.eventually_lt_const (by simpa using hε)
  obtain ⟨h, he, hh, h1⟩ := (small.and (Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))).exists
  have hh' : |h| ≤ 1/2 := by rwa [abs_of_pos hh]
  have hp := ht h hh.ne' hh'
  have hn := ht (-h) (neg_ne_zero.mpr hh.ne') (by rwa [abs_neg])
  dsimp only at hp hn
  rw [neg_sq] at hn
  have hlim := hp.add hn
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hm.eventually_admissible] with d hd
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro v ⟨hv, hneg⟩
  have hD : 400 * (kappa/4 * h^2) ≤ -pilotSurplusRV v := by
    rw [← pilotSurplusRV_preimage_Ici hd.1] at hneg
    change ¬ -ε ≤ pilotSurplusRV v at hneg
    linarith
  by_cases hpos : ScoreTest v h (-pilotSurplusRV v) (kappa/4*h^2)
  · exact Or.inr ⟨hD, fun hneg' =>
      no_fit_of_scores hd.1 (hd.1.trans_le hd.2) hh
        (by have := kappa_pos; positivity) hD hpos hneg' hv⟩
  · exact Or.inl ⟨hD, hpos⟩

end EllipsoidFitting.CriticalCLT.Offset
