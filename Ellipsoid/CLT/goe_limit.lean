import Ellipsoid.CLT.gaussian_ode
import Ellipsoid.CLT.goe_overlap
import Ellipsoid.CLT.overlap

/-! # The initial Gaussian energy law from spectral overlaps -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow GaussianPath

theorem initialEnergyCLT_of_overlap
    (hm : ∀ t : ℝ, Tendsto (fun d => ∫ p,
      |⟪goeGradient d (pos t p), goeGradient d p.1⟫ - 2 * GOE.posKernel (Real.cos t)|
        ∂pairLaw (MatE d)) atTop (𝓝 0)) : InitialEnergyCLT := by
  let K := fun t => 2 * GOE.posKernel (Real.cos t)
  have hk : Continuous K := continuous_const.mul GOE.continuous_posKernel_cos
  have he : ∀ᶠ d in atTop, Energy (goeProjectionFluctuation d) (goeGradient d) :=
    (eventually_gt_atTop 0).mono fun _ hd => goeProjection_energy hd
  have hv : mass K = sigmaSq + 1/2 := by
    unfold mass K sigmaSq
    simp_rw [← mul_assoc, mul_comm (Real.sin _) (2 : ℝ)]
    rw [GOE.integral_posKernel]
    ring
  have hc (d : ℕ) : Continuous (goeProjectionFluctuation d) :=
    ((continuous_coneSup.pow 2).sub continuous_const).div_const _
  apply initialEnergyCLT_iff_goe.mpr
  rw [tendstoInDistribution_iff_tendsto_charFun (fun d => (hc d).measurable.aemeasurable)
    measurable_id.aemeasurable, Measure.map_id]
  intro u
  refine char_limit he (by linarith [sigmaSq_pos]) (total_tendsto he hk hm) ?_ u
  filter_upwards [he] with d hd v
  rw [← hv]
  exact hd.mixed_error hk v

/-- Gaussian PSD energy fluctuations, including the initial cap.
Paper: Lemma 3.3 (stronger Gaussian limit for the initial energy). -/
theorem initialEnergyCLT : InitialEnergyCLT :=
  initialEnergyCLT_of_overlap goeGradient_overlap

end EllipsoidFitting.CriticalCLT
