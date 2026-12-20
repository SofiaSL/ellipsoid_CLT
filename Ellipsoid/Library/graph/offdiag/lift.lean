import Mathlib
import Ellipsoid.Library.graph.product_gaussian_polynomial_ibp

/-! # Polynomial and quadratic form bounds for symmetric matrices -/

section

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem matrix_aeval_isSymm {d : ℕ} {Y : Mat d} (hY : Y.IsSymm) (p : ℝ[X]) :
    (aeval Y p).IsSymm := by
  change (aeval Y p)ᵀ = _
  rw [Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.transpose_smul, (hY.pow l).eq]

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem dotProduct_mulVec_self_le_l2_opNorm {m : ℕ} (A : Mat m) (w : Fin m→ℝ) :
    (A*ᵥw) ⬝ᵥ(A*ᵥw) ≤ ‖A‖^2*(w ⬝ᵥw):=by
  let x : EuclideanSpace ℝ (Fin m):=(EuclideanSpace.equiv (Fin m) ℝ).symm w
  have hn:=Matrix.l2_opNorm_mulVec A x
  change ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A*ᵥw)‖ ≤
    ‖A‖*‖(EuclideanSpace.equiv (Fin m) ℝ).symm w‖ at hn
  have hs:= (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hs
  change (∑ i,((A*ᵥw) i)^2) ≤ ‖A‖^2*(∑ i,(w i)^2) at hs
  simpa only [dotProduct,pow_two] using hs

end EllipsoidFitting.Graph.CompressedLiftGram

end

section

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem quadratic_sq_le_frobInner_self {d : ℕ} (M : Mat d) (x : Fin d→ℝ) :
    (x ⬝ᵥ(M*ᵥx))^2 ≤ frobInner M M*(x ⬝ᵥx)^2:=by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d×Fin d))
    (fun ij=>M ij.1 ij.2) (fun ij=>x ij.1*x ij.2)
  have hq : (∑ij : Fin d×Fin d,M ij.1 ij.2*(x ij.1*x ij.2))=x ⬝ᵥ(M*ᵥx):=by
    simp only [Fintype.sum_prod_type,dotProduct,Matrix.mulVec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hM : (∑ij : Fin d×Fin d,(M ij.1 ij.2)^2)=frobInner M M:=by
    simp only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two]
  have hx : (∑ij : Fin d×Fin d,(x ij.1*x ij.2)^2)=(x ⬝ᵥx)^2:=by
    rw [Fintype.sum_prod_type]
    calc
      _=∑i,x i^2*∑j,x j^2:=by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=(∑i,x i^2)^2:=by rw [←Finset.sum_mul];ring
      _=_:=by simp only [dotProduct,pow_two]
  simpa only [hq,hM,hx] using h

 theorem QFBound_of_frobInner_self_le {d : ℕ} {M : Mat d} {r : ℝ}
    (hM : M.IsSymm) (hr : 0 ≤ r) (hF : frobInner M M ≤ r^2) : QFBound M r:=by
  refine ⟨hM,fun x=>?_⟩
  have hx : 0 ≤ x ⬝ᵥx:=by simpa using dotProduct_star_self_nonneg x
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr hx)).mp
  calc
    _=(x ⬝ᵥ(M*ᵥx))^2:=sq_abs _
    _ ≤ frobInner M M*(x ⬝ᵥx)^2:=quadratic_sq_le_frobInner_self M x
    _ ≤ r^2*(x ⬝ᵥx)^2:=mul_le_mul_of_nonneg_right hF (sq_nonneg _)
    _=(r*(x ⬝ᵥx))^2:=(mul_pow _ _ _).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
