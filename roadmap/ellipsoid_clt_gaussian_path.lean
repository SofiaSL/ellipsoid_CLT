import tighter.gaussian_rotation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Orthogonal interpolation of two independent Gaussian probes

Rotation preserves the product law and identifies the velocity as a fresh
standard Gaussian independent of the current point.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.GaussianPath
open TighterWindow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev pairLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  (stdGaussian E).prod (stdGaussian E)

theorem rotate_preserving (a b : ℝ) (h : a^2+b^2 = 1) :
    MeasurePreserving (fun p : E × E => (a • p.1 + b • p.2, (-b) • p.1 + a • p.2))
      (pairLaw E) (pairLaw E) := by
  let O : Matrix (Fin 2) (Fin 2) ℝ := !![a,b; -b,a]
  have hO : Oᵀ * O = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [O, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  have hr : MeasurePreserving (rotate O) (designMeasure E 2) (designMeasure E 2) :=
    ⟨measurable_rotate O, designMeasure_map_rotate O hO⟩
  have hp := measurePreserving_finTwoArrow (stdGaussian E)
  refine (hp.comp (hr.comp (hp.symm _))).congr (by fun_prop) ?_
  refine .of_forall fun p => ?_
  change (rotate O ![p.1,p.2] 0, rotate O ![p.1,p.2] 1) = _
  simp [rotate, O, Fin.sum_univ_two]

theorem mix_preserving (a b : ℝ) (h : a^2+b^2 = 1) :
    MeasurePreserving (fun p : E × E => a • p.1 + b • p.2) (pairLaw E) (stdGaussian E) :=
  measurePreserving_fst.comp (rotate_preserving a b h)

def pos (t : ℝ) (p : E × E) := Real.cos t • p.1 + Real.sin t • p.2
def vel (t : ℝ) (p : E × E) := (-Real.sin t) • p.1 + Real.cos t • p.2
def spin (t : ℝ) (p : E × E) := (pos t p, vel t p)

theorem spin_preserving (t : ℝ) : MeasurePreserving (spin t) (pairLaw E) (pairLaw E) :=
  rotate_preserving _ _ (Real.cos_sq_add_sin_sq t)

theorem pos_preserving (t : ℝ) : MeasurePreserving (pos t) (pairLaw E) (stdGaussian E) :=
  mix_preserving _ _ (Real.cos_sq_add_sin_sq t)

theorem vel_preserving (t : ℝ) : MeasurePreserving (vel t) (pairLaw E) (stdGaussian E) :=
  measurePreserving_snd.comp (spin_preserving t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pos_deriv (t : ℝ) (p : E × E) :
    HasDerivAt (fun t => pos t p) (vel t p) t :=
  ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem vel_deriv (t : ℝ) (p : E × E) :
    HasDerivAt (fun t => vel t p) (-pos t p) t := by
  rw [show -pos t p = (-Real.cos t) • p.1 + (-Real.sin t) • p.2 by unfold pos; module]
  exact
    (((Real.hasDerivAt_sin t).neg.smul_const p.1).add ((Real.hasDerivAt_cos t).smul_const p.2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unspin (t : ℝ) (p : E × E) : pos (-t) (spin t p) = p.1 := by
  simp only [pos, spin, vel, Real.cos_neg, Real.sin_neg, smul_add, smul_smul]
  linear_combination (norm := module) (Real.cos_sq_add_sin_sq t) • p.1

end EllipsoidFitting.CriticalCLT.GaussianPath
