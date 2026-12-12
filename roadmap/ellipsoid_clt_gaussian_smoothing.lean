import roadmap.ellipsoid_clt_threshold
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Weak convergence through one fixed Gaussian smoothing

Adding an independent standard Gaussian turns every closed half-line into a
continuity set. Convergence of the smoothed half-line probabilities recovers
weak convergence of the original laws by division of characteristic functions.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

/-- Conditioning on the second summand writes the CDF of a convolution as a
translated average of the first CDF. -/
theorem real_conv_Iic (μ κ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure κ] (x : ℝ) :
    (μ ∗ κ).real (Iic x) = ∫ y, μ.real (Iic (x - y)) ∂κ := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  let S : Set (ℝ × ℝ) := (fun p => p.1 + p.2) ⁻¹' Iic x
  have hS : MeasurableSet S := hm measurableSet_Iic
  have hsection (y : ℝ) : (fun z => (z, y)) ⁻¹' S = Iic (x - y) := by
    ext z
    change z + y ≤ x ↔ z ≤ x - y
    exact le_sub_iff_add_le.symm
  rw [measureReal_def, Measure.conv, Measure.map_apply hm
    measurableSet_Iic, Measure.prod_apply_symm hS, ← integral_toReal
      (measurable_measure_prodMk_right hS).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  simp only [hsection, measureReal_def]

private lemma gaussian_conv_singleton (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    ((μ : Measure ℝ) ∗ gaussianReal 0 1) {x} = 0 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  let S : Set (ℝ × ℝ) := (fun p => p.1 + p.2) ⁻¹' {x}
  have hS : MeasurableSet S := hm (measurableSet_singleton _)
  have hsection (y : ℝ) : Prod.mk y ⁻¹' S = {x - y} := by
    ext z
    change y + z = x ↔ z = x - y
    constructor <;> intro h <;> linarith
  rw [Measure.conv, Measure.map_apply hm (measurableSet_singleton _),
    Measure.prod_apply hS]
  simp only [hsection, measure_singleton, lintegral_zero]

/-- Weak convergence of real probability laws is equivalent to convergence of all
their CDFs after adding a single independent standard Gaussian at fixed variance.
The original limit law may have atoms. -/
theorem gaussian_smoothing_iff (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ) :
    Tendsto μ atTop (𝓝 ν) ↔ ∀ x : ℝ,
      Tendsto (fun n => ∫ y, (μ n : Measure ℝ).real (Iic (x - y)) ∂gaussianReal 0 1) atTop
        (𝓝 (∫ y, (ν : Measure ℝ).real (Iic (x - y)) ∂gaussianReal 0 1)) := by
  let κ := gaussianReal 0 1
  let smooth (ρ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
    ⟨(ρ : Measure ℝ) ∗ κ, inferInstance⟩
  have hchar (ρ : ProbabilityMeasure ℝ) (t : ℝ) :
      charFun (smooth ρ : Measure ℝ) t = charFun (ρ : Measure ℝ) t * charFun κ t :=
    charFun_conv t
  have hsmooth : Tendsto μ atTop (𝓝 ν) ↔ Tendsto (fun n => smooth (μ n)) atTop (𝓝 (smooth ν)) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun, ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    simp only [hchar]
    constructor
    · exact fun h t => (h t).mul_const _
    · intro h t
      have hne : charFun κ t ≠ 0 := by simp [κ, charFun_gaussianReal]
      simpa only [mul_div_cancel_right₀ _ hne] using (h t).div_const (charFun κ t)
  rw [hsmooth]
  simp_rw [← real_conv_Iic]
  change Tendsto (fun n => smooth (μ n)) atTop (𝓝 (smooth ν)) ↔ ∀ x : ℝ,
    Tendsto (fun n => (smooth (μ n) : Measure ℝ).real (Iic x)) atTop
      (𝓝 ((smooth ν : Measure ℝ).real (Iic x)))
  refine ⟨fun h x => ?_, tendsto_probabilityMeasure_of_Iic⟩
  have hb : (smooth ν : Measure ℝ) (frontier (Iic x)) = 0 :=
    measure_mono_null (frontier_Iic_subset x) (gaussian_conv_singleton ν x)
  exact (ENNReal.tendsto_toReal (measure_ne_top (smooth ν : Measure ℝ) (Iic x))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hb)

end EllipsoidFitting.CriticalCLT
