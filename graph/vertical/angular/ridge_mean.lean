import graph.vertical.angular.leverage_decomposition
import graph.vertical.triple_creation_occupied

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
variable {n : ℕ}

/-- The ridge inverse has an exact finite-dimensional trace deficit. -/
theorem ridgeInverse_mul_eq_one_sub {A : Mat n} (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0< lam) :
    (ridgeMatrix A lam)⁻¹*A=1-lam • (ridgeMatrix A lam)⁻¹ := by
  have hi:=Matrix.nonsing_inv_mul (ridgeMatrix A lam) (ridgeMatrix_isUnit_det hA hlam)
  unfold ridgeMatrix at hi ⊢
  rw [Matrix.mul_add,mul_smul_comm,Matrix.mul_one] at hi
  exact eq_sub_iff_add_eq.mpr hi

theorem ridgeInverse_trace_mul {A : Mat n} (hA : A.PosSemidef)
    {lam : ℝ} (hlam : 0< lam) :
    ((ridgeMatrix A lam)⁻¹*A).trace=(n : ℝ)-lam*((ridgeMatrix A lam)⁻¹).trace := by
  rw [ridgeInverse_mul_eq_one_sub hA hlam,Matrix.trace_sub,Matrix.trace_smul,
    Matrix.trace_one,Fintype.card_fin,smul_eq_mul]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open PhysicalColumnLeverage CompressedLiftGram
variable {d m : ℕ}

theorem sum_angularLeverage_ridge (v : Fin m→ Fin d→ℝ) {lam : ℝ} (hlam : 0< lam) :
    (∑ab∈angularCoordinatePairs d,
      angularLeverage v (ridgeMatrix (offdiagGram v) lam)⁻¹ ab.1 ab.2)=
        (m : ℝ)-lam*((ridgeMatrix (offdiagGram v) lam)⁻¹).trace := by
  rw [sum_angularLeverage,ridgeInverse_trace_mul (offdiagGram_posSemidef v) hlam]

theorem angularLeverageMean_ridge (v : Fin m→ Fin d→ℝ) {lam : ℝ} (hlam : 0< lam) :
    angularLeverageMean v (ridgeMatrix (offdiagGram v) lam)⁻¹=
      ((m : ℝ)-lam*((ridgeMatrix (offdiagGram v) lam)⁻¹).trace)/
        ((d : ℝ)*((d : ℝ)-1)) := by
  unfold angularLeverageMean
  rw [ridgeInverse_trace_mul (offdiagGram_posSemidef v) hlam]

theorem angularDiagonalLeverageKernel_ridge (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) {lam : ℝ} (hlam : 0< lam) :
    angularDiagonalLeverageKernel v (ridgeMatrix (offdiagGram v) lam)⁻¹=
      (2*((m : ℝ)-lam*((ridgeMatrix (offdiagGram v) lam)⁻¹).trace)/((d : ℝ)-1)) •
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)+
      angularLeverageFluctuation v (ridgeMatrix (offdiagGram v) lam)⁻¹ := by
  rw [angularDiagonalLeverageKernel_eq_trace_add_fluctuation hd,
    ridgeInverse_trace_mul (offdiagGram_posSemidef v) hlam]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
