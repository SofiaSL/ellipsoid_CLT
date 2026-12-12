import graph.cactus
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Products of coordinate Hermite polynomials

The homogeneous Gaussian chaos of order D is the real span of products
whose coordinate Hermite degrees sum to D. -/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianMehler
variable {σ : Type*} [Fintype σ]

noncomputable def hermiteTensorPolynomial (d : ℕ) (n : σ→ℕ) : MvPolynomial σ ℝ :=
  ∏i : σ,aeval (MvPolynomial.X i) (sampleHermite d (n i))

omit [Fintype σ] in
theorem eval_aeval_X (x : σ→ℝ) (i : σ) (P : ℝ[X]) :
    MvPolynomial.eval x (aeval (MvPolynomial.X i : MvPolynomial σ ℝ) P)=P.eval (x i) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>simp only [map_add,eval_add,hP,hQ]
  | monomial n a =>rw [←C_mul_X_pow_eq_monomial];simp

theorem hermiteTensorPolynomial_eval (d : ℕ) (n : σ→ℕ) (x : σ→ℝ) :
    MvPolynomial.eval x (hermiteTensorPolynomial d n)=
      ∏i : σ,(sampleHermite d (n i)).eval (x i) := by
  unfold hermiteTensorPolynomial
  rw [map_prod]
  simp_rw [eval_aeval_X]

/-- The actual finite linear span of Hermite tensors of one total degree. -/
noncomputable def chaosSubmodule (d D : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) :=
  Submodule.span ℝ {P | ∃n : σ→ℕ,(∑i : σ,n i)=D ∧ P=hermiteTensorPolynomial d n}

theorem hermiteTensor_mem_chaosSubmodule (d : ℕ) (n : σ→ℕ) :
    hermiteTensorPolynomial d n∈chaosSubmodule d (∑i : σ,n i) :=
  Submodule.subset_span ⟨n,rfl,rfl⟩

end EllipsoidFitting.Graph.GaussianMehler
