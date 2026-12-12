import roadmap.ellipsoid_clt_offset_diameter
import roadmap.ellipsoid_clt_deficit_test

/-!
# Reduction of directional exclusion to ordinary slice scores

Uniform trace localization makes every relevant trace-one witness have
the same size up to a deterministic error. The largest possible pilot
deficit times that error tends to zero. Rescaling the testing vector
therefore removes all witness sizes and the operator cap from the
three directional inequalities.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private large_log from roadmap.ellipsoid_clt_offset_pilot
attribute [local irreducible] ζ

variable {d n : ℕ} {m : ℕ → ℕ} {α : ℝ} {v : Cloud d n} {X : Mat d} {s D c : ℝ}

/-- Directional test with additive margins, without any size or cap constraint. -/
def ScoreTest (v : Cloud d n) (s D c : ℝ) : Prop :=
  ∃ (w : Fin n → ℝ) (Y : Mat d), InPilotSlice v (-s) Y ∧
    -(D + 3*c/2) ≤ sliceScore v w (-s) Y ∧
    (∀ X, InPilotSlice v 0 X → sliceScore v w 0 X ≤ -(D-c/2)) ∧
    (∀ X, InPilotSlice v (2*s) X → sliceScore v w (2*s) X ≤ -(D+7*c/2))

private theorem deficit_max (hd : 0 < d) (v : Cloud d n) :
    -pilotSurplusRV v ≤ log (d:ℝ)^1000 := by
  have hp : 0 ≤ pilotDimension v := integral_nonneg fun _ => (pilotEnergy_bounds _ _).1
  have h : (lastBlockSize d : ℝ) ≤ d*log (d:ℝ)^1000 :=
    Nat.floor_le (by positivity)
  rw [pilotSurplusRV,← neg_div,div_le_iff₀ (by positivity : (0:ℝ) < d)]
  linarith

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

private theorem score_error (hc : 0 < c) (hD : 400*c ≤ D)
    (hmax : D ≤ log (d:ℝ)^1000) (hL : 64 ≤ log (d:ℝ)) (hcL : 12/c ≤ log (d:ℝ))
    {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ D+3*c) (ht : |t-1| ≤ 3*ζ d) :
    |a*t - a| ≤ c/2 := by
  have hl : 1 ≤ log (d:ℝ) := by linarith
  have hh : 12 ≤ log (d:ℝ)^7000*c :=
    (div_le_iff₀ hc).mp (hcL.trans (le_self_pow₀ hl (by decide)))
  rw [show a*t-a = a*(t-1) by ring,abs_mul,abs_of_nonneg ha]
  refine (mul_le_mul (by linarith only [hc,hD,ha',hmax] : a ≤ 2*log (d:ℝ)^1000)
    ht (abs_nonneg _) (by positivity)).trans ?_
  rw [ζ]
  field_simp
  linarith only [hh]

private theorem score_scale (v : Cloud d n) (w : Fin n → ℝ) (a x : ℝ) (X : Mat d) :
    sliceScore v (a • w) x X = a*sliceScore v w x X := by
  simp only [sliceScore,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem ScoreTest.directional (h : ScoreTest v s D c) (hs : |s| ≤ 1/2)
    (hc : 0 < c) (hD : 400*c ≤ D) (hmax : D ≤ log (d:ℝ)^1000)
    (hd : 0 < d) (hL : 64 ≤ log (d:ℝ)) (hcL : 12/c ≤ log (d:ℝ))
    (ht : 2/5 ≤ traceCenter d) (hv : Localized v (pilotCount d n)) :
    DirectionalTest v s D c := by
  have ht' : 0 < traceCenter d := by linarith
  have hs' : |-s| ≤ 1 := by rw [abs_neg]; linarith
  have hs'' : |2*s| ≤ 1 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  obtain ⟨w,Y,hY,h1,h2,h3⟩ := h
  obtain ⟨hsize,hcal⟩ := slice_calibration hd hL ht hv hs' hY
  refine ⟨(traceCenter d)⁻¹ • w,Y,hY,hsize,?_,fun X hX => ?_,fun X hX => ?_⟩
  · have he := abs_le.mp (score_error hc hD hmax hL hcL (a := D+2*c)
      (by linarith only [hc,hD]) (by linarith only [hc]) hcal)
    rw [score_scale,le_inv_mul_iff₀ ht']
    linarith only [he.1,h1]
  · have he := abs_le.mp (score_error hc hD hmax hL hcL (a := D-c)
      (by linarith only [hc,hD]) (by linarith only [hc])
      (slice_calibration hd hL ht hv (by simp : |(0:ℝ)| ≤ 1) hX).2)
    rw [score_scale,inv_mul_le_iff₀ ht']
    linarith only [he.2,h2 X hX]
  · have he := abs_le.mp (score_error hc hD hmax hL hcL (a := D+3*c)
      (by linarith only [hc,hD]) le_rfl (slice_calibration hd hL ht hv hs'' hX).2)
    rw [score_scale,inv_mul_le_iff₀ ht']
    linarith only [he.2,h3 X hX]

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

/-- The three slice inequalities with purely additive margins suffice.
The law of the pilot surplus is not required.
Paper: From three fixed levels to an unrestricted upper bound, Section 3. -/
theorem directional_of_scores (hm : CriticalScale m α) (h : ScoreEstimate m) :
    DirectionalEstimate m := by
  intro s hs hs'
  let c := kappa/4*s^2
  have hc : 0 < c := by unfold c; have := kappa_pos; positivity
  have hl := (h s hs hs').add (pilot_localized hm)
  rw [zero_add] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [large_log 64,large_log (12/c),center_eventually,eventually_gt_atTop (0:ℕ)]
    with d hL hcL ht hd
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
  rintro v ⟨hD,htest⟩
  by_cases hv : Localized v (pilotCount d (m d))
  · exact Or.inl ⟨hD,fun hh => htest
      (ScoreTest.directional hh hs' hc hD (deficit_max hd v) hd hL hcL ht hv)⟩
  exact Or.inr hv

theorem exclusion_of_scores (hm : CriticalScale m α) (h : ScoreEstimate m) :
    PilotExclusion m :=
  pilotExclusion_of_directional hm (directional_of_scores hm h)

end EllipsoidFitting.CriticalCLT.Offset
