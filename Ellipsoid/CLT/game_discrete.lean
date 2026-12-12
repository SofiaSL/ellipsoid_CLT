import Ellipsoid.CLT.separator_soft_rows
import Ellipsoid.CLT.offset_rank_one

/-!
# Smoothing finite games in either order of play

The outer soft minimum underestimates its exact value, and the inner
soft maximum overestimates its exact value. Both errors are uniform in
the payoffs, so the same estimate holds after taking expectations.
-/

noncomputable section
open Real MeasureTheory
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset
open private smooth_le le_smooth from Ellipsoid.CLT.offset_smoothing

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- Minimum over the first player's choices of the second player's maximum. -/
def finiteValue (u : I → J → ℝ) := ⨅ i, ⨆ j, u i j

/-- The two signed bounds keep track of which player pays for each approximation.
Paper: One comparison for two orders of play, smoothing the extrema. -/
theorem smoothing_bounds {β : ℝ} (hβ : 0 < β) (u : I → J → ℝ) :
    finiteValue u - log (Fintype.card I)/β ≤ minmax β u ∧
    minmax β u ≤ finiteValue u + log (Fintype.card J)/β := by
  unfold minmax finiteValue
  constructor
  · refine le_smooth hβ _ fun i => (ciInf_le (Finite.bddBelow_range _) i).trans ?_
    rw [neg_beta]
    exact ciSup_le fun j => le_neg.mpr (smooth_le hβ (fun k => -u i k) j)
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun i => ?_
  have h := smooth_le hβ (fun k => smooth (-β) (u k)) i
  rw [neg_beta] at h
  have h' := le_smooth hβ (fun j => -u i j)
    (fun j => neg_le_neg (le_ciSup (Finite.bddAbove_range (u i)) j))
  linarith only [h,h']

/-- Uniform approximation of a finite game by its smooth min-max.
Paper: One comparison for two orders of play, equation (24). -/
theorem smoothing_error {β : ℝ} (hβ : 0 < β) (u : I → J → ℝ) :
    |finiteValue u - minmax β u| ≤ log (Fintype.card I * Fintype.card J : ℝ)/β := by
  obtain ⟨hl,hu⟩ := smoothing_bounds hβ u
  rw [Real.log_mul (by positivity) (by positivity),add_div,abs_sub_le_iff]
  exact ⟨by linarith only [hl,div_nonneg (log_natCast_nonneg (Fintype.card J)) hβ.le],
    by linarith only [hu,div_nonneg (log_natCast_nonneg (Fintype.card I)) hβ.le]⟩

/-- Smoothing before expectation costs the same uniform error. Only coordinate
integrability is needed, and the entries may be dependent.
Paper: One comparison for two orders of play, equation (24). -/
theorem expected_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) (u : Ω → I → J → ℝ)
    (hi : ∀ i j, Integrable (fun x => u x i j) μ) :
    (∫ x, finiteValue (u x) ∂μ) - log (Fintype.card I)/β ≤ (∫ x, minmax β (u x) ∂μ) ∧
    (∫ x, minmax β (u x) ∂μ) ≤ (∫ x, finiteValue (u x) ∂μ) + log (Fintype.card J)/β := by
  have hu : Integrable u μ := integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr (hi i)
  have hc : Continuous (fun v : I → J → ℝ => minmax β v) :=
    (smooth_contDiff β).continuous.comp (continuous_pi fun i =>
      (smooth_contDiff (-β)).continuous.comp (continuous_apply i))
  have hs : Integrable (fun x => minmax β (u x)) μ := by
    refine ((hu.norm.add (integrable_const (log (Fintype.card J)/β))).add
      (integrable_const (log (Fintype.card I)/β))).mono'
      (hc.measurable.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact minmax_abs hβ fun i j =>
      (le_of_eq (Real.norm_eq_abs _).symm).trans ((norm_le_pi_norm (u x i) j).trans
        (norm_le_pi_norm (u x) i))
  have hm : AEMeasurable (fun x => finiteValue (u x)) μ :=
    AEMeasurable.iInf (f:=fun i x => ⨆ j, u x i j) fun i =>
      AEMeasurable.iSup (f:=fun j x => u x i j) fun j => (hi i j).aemeasurable
  let C := log (Fintype.card I * Fintype.card J : ℝ)/β
  have hf : Integrable (fun x => finiteValue (u x)) μ := by
    refine (hs.norm.add (integrable_const C)).mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Pi.add_apply,← sub_le_iff_le_add',Real.norm_eq_abs,Real.norm_eq_abs]
    exact (abs_sub_abs_le_abs_sub _ _).trans (smoothing_error hβ (u x))
  constructor
  · have hl := integral_mono (hf.sub (integrable_const (log (Fintype.card I)/β))) hs
      (fun x => (smoothing_bounds hβ (u x)).1)
    simpa only [Pi.sub_apply,integral_sub hf (integrable_const _),integral_const,probReal_univ,one_smul] using hl
  have hr := integral_mono hs (hf.fun_add (integrable_const (log (Fintype.card J)/β)))
    (fun x => (smoothing_bounds hβ (u x)).2)
  simpa only [integral_add hf (integrable_const _),integral_const,probReal_univ,one_smul] using hr

/-- When comparing two games each side pays for only one extremum,
so the cardinality factor enters once for the entire comparison.
Paper: One comparison for two orders of play, equation (24). -/
theorem expected_comparison {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {β : ℝ} (hβ : 0 < β) (u : Ω → I → J → ℝ) (v : Ω' → I → J → ℝ)
    (hi : ∀ i j, Integrable (fun x => u x i j) μ)
    (hj : ∀ i j, Integrable (fun x => v x i j) ν) :
    |(∫ x, finiteValue (u x) ∂μ) - (∫ x, finiteValue (v x) ∂ν)| ≤
      log (Fintype.card I * Fintype.card J : ℝ)/β +
        |(∫ x, minmax β (u x) ∂μ) - (∫ x, minmax β (v x) ∂ν)| := by
  obtain ⟨hu,hu'⟩ := expected_bounds hβ u hi
  obtain ⟨hv,hv'⟩ := expected_bounds hβ v hj
  let gap := (∫ x, minmax β (u x) ∂μ) - (∫ x, minmax β (v x) ∂ν)
  rw [Real.log_mul (by positivity) (by positivity),add_div,abs_sub_le_iff]
  exact ⟨by linarith only [hu,hv',le_abs_self gap],
    by linarith only [hv,hu',neg_le_abs gap]⟩

end EllipsoidFitting.CriticalCLT.Separator.Soft
