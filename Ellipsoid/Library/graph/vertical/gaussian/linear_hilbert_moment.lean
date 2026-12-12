import Mathlib
import Ellipsoid.Library.graph.gaussian.centered_quadratic_moment

/-! # Linear hilbert moment -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical ENNReal NNReal
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianQuadratic

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianLinearHilbertMoment

noncomputable def iidGaussian (I : Type*) [Fintype I] (ν : ℝ≥0) : Measure (I → ℝ) :=
  Measure.pi fun _ : I => gaussianReal 0 ν

instance iidGaussian_probability (I : Type*) [Fintype I] (ν : ℝ≥0) :
    IsProbabilityMeasure (iidGaussian I ν) := by unfold iidGaussian; infer_instance

theorem integrable_iid_polynomial_eval {I : Type*} [Fintype I]
    (ν : ℝ≥0) (P : MvPolynomial I ℝ) :
    Integrable (fun z => MvPolynomial.eval z P) (iidGaussian I ν) := by
  have he : (fun z : I → ℝ => MvPolynomial.eval z P) =
      fun z => ∑ s ∈ P.support, P.coeff s * ∏ i, z i ^ s i := by
    funext z
    exact MvPolynomial.eval_eq' z P
  rw [he]
  refine integrable_finsetSum _ fun s _ => ?_
  exact (Integrable.fintype_prod
    (f := fun i (x : ℝ) => x ^ s i) (μ := fun _ : I => gaussianReal 0 ν)
    (fun i => gaussian_pow_integrable ν (s i))).const_mul _


end EllipsoidFitting.Graph.GaussianLinearHilbertMoment

end
