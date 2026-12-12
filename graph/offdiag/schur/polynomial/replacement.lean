import linalg.duality
import graph.offdiag.terminal_raw_budget
import graph.offdiag.gram.window.moment_reduction

/-! A single polynomial in the genuine offdiagonal Gram suffices for the
centered compression. The replacement keeps its true endpoint H₂ factors
and its exact zero action on the scalar coordinate direction. -/
open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

noncomputable def traceFreeDiagonalSchurPolynomialKernel (v : Fin m→ Fin d→ℝ)
    (p : ℝ[X]) : Mat d:=
  (traceFreeDiagonalCoordinates v)ᵀ*aeval (offdiagGram v) p*traceFreeDiagonalCoordinates v

theorem traceFreeDiagonalSchurPolynomialKernel_isSymm (v : Fin m→ Fin d→ℝ) (p : ℝ[X]) :
    (traceFreeDiagonalSchurPolynomialKernel v p).IsSymm:=by
  change ((traceFreeDiagonalCoordinates v)ᵀ*aeval (offdiagGram v) p*
    traceFreeDiagonalCoordinates v)ᵀ=_
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    (offdiagGram_polynomial_isSymm v p).eq]
  simp only [traceFreeDiagonalSchurPolynomialKernel,Matrix.mul_assoc]

theorem traceFreeDiagonalSchurPolynomialKernel_mul_projector (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (p : ℝ[X]) :
    traceFreeDiagonalSchurPolynomialKernel v p*diagonalCoordinateProjector d=
      traceFreeDiagonalSchurPolynomialKernel v p:=by
  rw [traceFreeDiagonalSchurPolynomialKernel,Matrix.mul_assoc,
    traceFreeDiagonalCoordinates_mul_projector hd]

theorem projector_mul_traceFreeDiagonalSchurPolynomialKernel (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (p : ℝ[X]) :
    diagonalCoordinateProjector d*traceFreeDiagonalSchurPolynomialKernel v p=
      traceFreeDiagonalSchurPolynomialKernel v p:=by
  rw [traceFreeDiagonalSchurPolynomialKernel,←Matrix.mul_assoc,←Matrix.mul_assoc,
    projector_mul_traceFreeDiagonalCoordinates_transpose hd]

theorem traceFreeDiagonalSchurPolynomialKernel_mul_one (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (p : ℝ[X]) :
    traceFreeDiagonalSchurPolynomialKernel v p*ᵥ(1 : Fin d→ℝ)=0:=by
  rw [traceFreeDiagonalSchurPolynomialKernel,←Matrix.mulVec_mulVec,
    traceFreeDiagonalCoordinates_mul_one hd,Matrix.mulVec_zero]

theorem norm_traceFreeDiagonalSchurKernel_sub_polynomial_le (v : Fin m→ Fin d→ℝ) (p : ℝ[X]) :
    ‖traceFreeDiagonalSchurKernel v-traceFreeDiagonalSchurPolynomialKernel v p‖≤
      ‖traceFreeDiagonalCoordinates v‖^2*‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖:=by
  have he : traceFreeDiagonalSchurKernel v-traceFreeDiagonalSchurPolynomialKernel v p=
      (traceFreeDiagonalCoordinates v)ᵀ*((offdiagGram v)⁻¹-aeval (offdiagGram v) p)*
        traceFreeDiagonalCoordinates v:=by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    rfl
  rw [he]
  calc
    _≤(‖(traceFreeDiagonalCoordinates v)ᵀ‖*‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖)*
        ‖traceFreeDiagonalCoordinates v‖:=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _=‖traceFreeDiagonalCoordinates v‖^2*‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖:=by
      rw [realMatrix_l2_opNorm_transpose]
      ring

theorem norm_traceFreeDiagonalSchurKernel_sub_polynomial_le_of_centeredSquareGram
    (hd : d≠0) (v : Fin m→ Fin d→ℝ) (p : ℝ[X]) {R δ : ℝ}
    (hH : ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖≤ R)
    (hδ : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖≤δ) :
    ‖traceFreeDiagonalSchurKernel v-traceFreeDiagonalSchurPolynomialKernel v p‖≤ R*δ:=by
  have hC : ‖traceFreeDiagonalCoordinates v‖^2≤ R:=
    (pow_le_pow_left₀ (norm_nonneg _) (traceFreeDiagonalCoordinates_norm_le hd v) 2).trans
      ((realMatrix_l2_opNorm_transpose_mul_self _).symm.le.trans hH)
  have hR : 0≤ R:=(norm_nonneg _).trans hH
  exact (norm_traceFreeDiagonalSchurKernel_sub_polynomial_le v p).trans
    (mul_le_mul hC hδ (norm_nonneg _) hR)

theorem norm_traceFreeDiagonalCompression_centered_le_polynomial (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (p : ℝ[X]) {R δ : ℝ}
    (hH : ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖≤ R)
    (hδ : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖≤δ) :
    ‖traceFreeDiagonalCompression v-γ • diagonalCoordinateProjector d‖≤
      (1-γ)*(R*δ+‖traceFreeDiagonalSchurPolynomialKernel v p-
        (γ/(1-γ)) • diagonalCoordinateProjector d‖):=by
  apply (norm_traceFreeDiagonalCompression_centered_le_of_window hd v hγ hγ1 hG).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0≤1-γ)
  have he : traceFreeDiagonalSchurKernel v-(γ/(1-γ)) • diagonalCoordinateProjector d=
      (traceFreeDiagonalSchurKernel v-traceFreeDiagonalSchurPolynomialKernel v p)+
        (traceFreeDiagonalSchurPolynomialKernel v p-(γ/(1-γ)) • diagonalCoordinateProjector d):=by module
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_traceFreeDiagonalSchurKernel_sub_polynomial_le_of_centeredSquareGram hd v p hH hδ) le_rfl)
end EllipsoidFitting.Graph.CompressedLiftGram
