import Mathlib
import Ellipsoid.Library.graph.offdiag.lift

/-! # Original source ibp -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianQuadratic

abbrev PolyMat (σ : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ)

noncomputable def evalPolyMatrix {σ : Type*} {n : ℕ} (z : σ → ℝ) : PolyMat σ n →ₐ[ℝ] Mat n :=
  (MvPolynomial.aeval z).mapMatrix

noncomputable def partialPolyMatrix {σ : Type*} {n : ℕ} (i : σ) :
    PolyMat σ n →ₗ[ℝ] PolyMat σ n :=
  (MvPolynomial.pderiv i).toLinearMap.mapMatrix

@[simp] theorem evalPolyMatrix_apply {σ : Type*} {n : ℕ} (z : σ → ℝ) (G : PolyMat σ n)
    (a b : Fin n) : evalPolyMatrix z G a b=MvPolynomial.eval z (G a b) := rfl

@[simp] theorem partialPolyMatrix_apply {σ : Type*} {n : ℕ} (i : σ) (G : PolyMat σ n)
    (a b : Fin n) : partialPolyMatrix i G a b=MvPolynomial.pderiv i (G a b) := rfl

theorem partialPolyMatrix_mul {σ : Type*} {n : ℕ} (i : σ) (G H : PolyMat σ n) :
    partialPolyMatrix i (G*H)=partialPolyMatrix i G*H+G*partialPolyMatrix i H := by
  apply Matrix.ext
  intro a b
  simp only [partialPolyMatrix_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,Derivation.leibniz,
    smul_eq_mul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

@[simp] theorem partialPolyMatrix_one {σ : Type*} {n : ℕ} (i : σ) :
    partialPolyMatrix i (1 : PolyMat σ n)=0 := by
  ext a b
  simp only [partialPolyMatrix_apply,Matrix.one_apply,Matrix.zero_apply]
  split_ifs <;> simp only [MvPolynomial.pderiv_one,map_zero]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

section

open Matrix Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP

variable {d m : ℕ}

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
