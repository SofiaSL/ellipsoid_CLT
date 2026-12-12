import roadmap.ellipsoid_clt_gaussian_path

/-!
# The Gaussian law on a ray after rotation

Rotate the translated point and the new row so the translated point is
a scalar multiple of an independent probe. The component of the row
along a fixed vector then has an explicit shifted normal law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.GaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem projected_scalar (v : E) :
    (stdGaussian E).map (fun y => ⟪v,y⟫) =
      (gaussianReal 0 1).map (fun z => ‖v‖ * z) := by
  let L : StrongDual ℝ E := innerSL ℝ v
  change (stdGaussian E).map L = _
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, gaussianReal_map_const_mul, mul_zero, mul_one]
  have hl : ‖L‖ = ‖v‖ := by simp [L]
  rw [hl]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))

theorem projected_max (v : E) (t : ℝ) :
    (∫ y, max (⟪v,y⟫ - t*‖v‖^2) 0 ∂stdGaussian E) =
      ‖v‖ * ∫ z, max (z - t*‖v‖) 0 ∂gaussianReal 0 1 := by
  let f (r : ℝ) := max (r - t*‖v‖^2) 0
  have hf : Continuous f := by unfold f; fun_prop
  change (∫ y, f (⟪v,y⟫) ∂stdGaussian E) = _
  rw [← integral_map (show AEMeasurable (fun y => ⟪v,y⟫) (stdGaussian E) by fun_prop) hf.aestronglyMeasurable,
    projected_scalar, integral_map (by fun_prop) hf.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [f]
  rw [mul_max_of_nonneg _ _ (norm_nonneg v), mul_zero]
  congr 1
  ring

def rayScale (t : ℝ) := Real.sqrt (1+t^2)
def raySpin (t : ℝ) (p : E × E) :=
  ((rayScale t)⁻¹ • p.1 + (t/rayScale t) • p.2,
    (-(t/rayScale t)) • p.1 + (rayScale t)⁻¹ • p.2)

theorem rayScale_pos (t : ℝ) : 0 < rayScale t := by unfold rayScale; positivity
theorem rayScale_sq (t : ℝ) : rayScale t ^ 2 = 1+t^2 :=
  Real.sq_sqrt (by positivity)

theorem raySpin_preserving (t : ℝ) : MeasurePreserving (raySpin t) (pairLaw E) (pairLaw E) := by
  refine rotate_preserving _ _ ?_
  have h := rayScale_pos t
  field_simp
  linarith [rayScale_sq t]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem raySpin_eq (t : ℝ) (x y : E) :
    (raySpin t (x,y)).1 - t • (raySpin t (x,y)).2 = rayScale t • x ∧
    rayScale t • (raySpin t (x,y)).2 = y - t • x := by
  have h := rayScale_pos t
  have h₁ : (rayScale t)⁻¹ + t*(t/rayScale t) = rayScale t := by
    field_simp
    linarith [rayScale_sq t]
  constructor
  · simp only [raySpin, smul_add, smul_smul]
    linear_combination (norm := module) h₁ • x
  · simp only [raySpin, smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ h.ne',
      mul_inv_cancel₀ h.ne', one_smul]
    module

end EllipsoidFitting.CriticalCLT.GaussianPath
