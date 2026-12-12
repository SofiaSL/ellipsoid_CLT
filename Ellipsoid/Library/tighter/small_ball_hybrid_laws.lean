import Mathlib
import Ellipsoid.Library.graph.vertical.gaussian.linear_hilbert_moment
import Ellipsoid.Library.proof.radial.matrix_stein_moment_bound
import Ellipsoid.Library.tighter.comparison_anchor
import Ellipsoid.Library.tighter.features_regularity
import Ellipsoid.Library.tighter.gaussian_design
import Ellipsoid.Library.tighter.gordon_escape_tis
import Ellipsoid.Library.tighter.lower_exactifier
import Ellipsoid.Library.tighter.lower_hw
import Ellipsoid.Library.tighter.small_ball_opnorm

/-! # Hybrid small ball: the seed laws (worker A10) -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Hybrid.Laws

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Hybrid

theorem pi_map_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : ι ≃ κ) :
    (Measure.pi fun _ : κ => μ).map (fun y => y ∘ e) = Measure.pi fun _ : ι => μ := by
  have h := (measurePreserving_piCongrLeft (fun _ : ι => μ) e.symm).map_eq
  have hf : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm) :
      (κ → ℝ) → ι → ℝ) = fun y => y ∘ e := by
    funext y i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hf] at h
  exact h

theorem pi_map_curry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : ι × κ => μ).map (MeasurableEquiv.curry ι κ ℝ) =
      Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ := by
  have hc := Measure.infinitePi_map_curry (ι := ι) (κ := κ) (X := ℝ) (fun _ _ => μ)
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at hc
  rw [hc]
  congr 1
  funext i
  exact Measure.infinitePi_eq_pi _

theorem pi_stdGaussianPi_eq_map (d n : ℕ) :
    (Measure.pi fun _ : Fin n => stdGaussianPi d) =
      (stdGaussianPi (n * d)).map (fun y j k => y (finProdFinEquiv (j, k))) := by
  have hf : (fun (y : Fin (n * d) → ℝ) (j : Fin n) (k : Fin d) => y (finProdFinEquiv (j, k))) =
      MeasurableEquiv.curry (Fin n) (Fin d) ℝ ∘ (fun y => y ∘ finProdFinEquiv) := rfl
  rw [hf, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  unfold stdGaussianPi
  rw [pi_map_comp_equiv, pi_map_curry]

end EllipsoidFitting.TighterWindow.Hybrid.Laws
