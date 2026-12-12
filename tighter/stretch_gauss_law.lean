import tighter.stretch_trace_moments
import tighter.features_gaussian
import tighter.lower_final

/-!
# A02's `frobGaussSample` equals the canonical Gaussian law `refFeatureSample` (worker A08)

Unconditional. `frobGaussPoint d = (stdGaussian (MatE d)).map gaussRow` and
`frobGaussSample d n = refFeatureSample d n`. So every hypothesis of `tighter/stretch_conditional`
stated with `frobGaussSample` is literally a statement about the canonical law (A04's
`designMeasure` / `featG`, used by A02's `upper_integrated` and A03's `refFeatureSample`).
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

theorem measurable_gaussRow (d : ℕ) : Measurable (gaussRow : MatE d → Mat d) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have h1 : Continuous fun x : MatE d => x (i, j) := by fun_prop
  have h2 : Continuous fun x : MatE d => x (j, i) := by fun_prop
  have : (fun x : MatE d => gaussRow x i j) =
      fun x => Real.sqrt (2 / (d : ℝ)) * ((1 / 2 : ℝ) * (x (i, j) + x (j, i))) := by
    funext x
    simp only [gaussRow, symPart, toMat, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  rw [this]
  exact (continuous_const.mul (continuous_const.mul (h1.add h2))).measurable

/-- **The reference row laws agree.** -/
theorem frobGaussPoint_eq_gaussRow (d : ℕ) :
    frobGaussPoint d = (stdGaussian (MatE d)).map gaussRow := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (measurable_gaussRow d) (by fun_prop),
    frobGaussPoint_eq]
  have hc := Measure.infinitePi_map_curry (ι := Fin d) (κ := Fin d) (X := ℝ)
    (fun _ _ => gaussianReal 0 1)
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at hc
  have hc' : (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1).map
        (MeasurableEquiv.curry (Fin d) (Fin d) ℝ) := by
    rw [hc]
    congr 1
    funext i
    exact (Measure.infinitePi_eq_pi _).symm
  rw [hc', Measure.map_map (measurable_frobGaussMap d) (MeasurableEquiv.measurable _)]
  congr 1

/-- **The reference sample laws agree.** -/
theorem frobGaussSample_eq_refFeatureSample (d n : ℕ) :
    frobGaussSample d n = refFeatureSample d n := by
  unfold frobGaussSample refFeatureSample designMeasure
  have hf : (fun X : Fin n → MatE d => featG X) = fun X i => gaussRow (X i) := rfl
  rw [hf, Measure.pi_map_pi (fun _ => (measurable_gaussRow d).aemeasurable)]
  congr 1
  funext i
  exact frobGaussPoint_eq_gaussRow d

end EllipsoidFitting.TighterWindow.Stretch
