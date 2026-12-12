import graph.offdiag.projected.tracefree_schur_elimination

/-! Exact compression resolvent of the actual trace-free feature space.
The actual T inverse appears only in CᵀT⁻¹C; no MP upper window or
concentration for T or for this compression is asserted. -/
open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

noncomputable def traceFreeDiagonalCompression (v : Fin m→ Fin d→ℝ) : Mat d:=
  (traceFreeDiagonalCoordinates v)ᵀ*(traceFreeGram v)⁻¹*traceFreeDiagonalCoordinates v

theorem traceFreeGram_inverse_mul_diagonalCoordinates (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (hG : IsUnit (offdiagGram v).det)
    (hT : IsUnit (traceFreeGram v).det) :
    (traceFreeGram v)⁻¹*traceFreeDiagonalCoordinates v=
      (offdiagGram v)⁻¹*traceFreeDiagonalCoordinates v*(traceFreeDiagonalSchurGram v)⁻¹:=by
  have hA:=traceFreeDiagonalSchurGram_isUnit_det v
  have hi : traceFreeGram v*((offdiagGram v)⁻¹*traceFreeDiagonalCoordinates v)=
      traceFreeDiagonalCoordinates v*traceFreeDiagonalSchurGram v:=by
    rw [traceFreeGram_eq_offdiag_add_diagonal hd,
      traceFreeDiagonalFeatureGram_eq_coordinates_mul_transpose,Matrix.add_mul]
    rw [←Matrix.mul_assoc (offdiagGram v) (offdiagGram v)⁻¹,
      Matrix.mul_nonsing_inv _ hG,Matrix.one_mul]
    rw [traceFreeDiagonalSchurGram,Matrix.mul_add,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have h:=congrArg (fun Z : Matrix (Fin m) (Fin d) ℝ=>(traceFreeGram v)⁻¹*Z) hi
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hT,Matrix.one_mul] at h
  have hh:=congrArg (fun Z : Matrix (Fin m) (Fin d) ℝ=>Z*(traceFreeDiagonalSchurGram v)⁻¹) h
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hA,Matrix.mul_one] at hh
  simpa only [Matrix.mul_assoc] using hh.symm

theorem traceFreeDiagonalSchurGram_inv_eq_one_sub_compression (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (hG : IsUnit (offdiagGram v).det)
    (hT : IsUnit (traceFreeGram v).det) :
    (traceFreeDiagonalSchurGram v)⁻¹=1-traceFreeDiagonalCompression v:=by
  have hA:=traceFreeDiagonalSchurGram_isUnit_det v
  have hj : traceFreeDiagonalCompression v=
      ((traceFreeDiagonalCoordinates v)ᵀ*(offdiagGram v)⁻¹*traceFreeDiagonalCoordinates v)*
        (traceFreeDiagonalSchurGram v)⁻¹:=by
    rw [traceFreeDiagonalCompression,Matrix.mul_assoc,
      traceFreeGram_inverse_mul_diagonalCoordinates hd v hG hT]
    simp only [Matrix.mul_assoc]
  have he:=Matrix.mul_nonsing_inv (traceFreeDiagonalSchurGram v) hA
  change (1+(traceFreeDiagonalCoordinates v)ᵀ*(offdiagGram v)⁻¹*traceFreeDiagonalCoordinates v)*
    (traceFreeDiagonalSchurGram v)⁻¹=1 at he
  rw [Matrix.add_mul,Matrix.one_mul,←hj] at he
  linear_combination (norm := module) he

theorem traceFreeDiagonalSchurGram_inv_eq_one_sub_compression_of_window (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    (traceFreeDiagonalSchurGram v)⁻¹=1-traceFreeDiagonalCompression v:=
  traceFreeDiagonalSchurGram_inv_eq_one_sub_compression hd v
    (isUnit_det_of_mp_window hγ hγ1 hG)
    (traceFreeGram_inverse_of_offdiag_window hd v hγ hγ1 hG).1

theorem diagonalCoordinateProjector_mulVec_of_sum_zero (u : Fin d→ℝ) (hu : ∑a,u a=0) :
    diagonalCoordinateProjector d*ᵥu=u:=by
  ext a
  simp only [Matrix.mulVec,dotProduct,diagonalCoordinateProjector,traceFreeDiagonalWeight,
    sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,←Finset.mul_sum,hu,mul_zero,sub_zero]

theorem traceFreeSchurCoordinates_centered_compression (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (hG : IsUnit (offdiagGram v).det)
    (hT : IsUnit (traceFreeGram v).det) (w : Fin m→ℝ) (γ : ℝ) :
    traceFreeSchurCoordinates v w-
      (1-γ) • ((traceFreeDiagonalCoordinates v)ᵀ*ᵥw)=
        -((traceFreeDiagonalCompression v-γ • diagonalCoordinateProjector d)*ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ*ᵥw)):=by
  have hu:=diagonalCoordinateProjector_mulVec_of_sum_zero
    ((traceFreeDiagonalCoordinates v)ᵀ*ᵥw)
    (sum_traceFreeDiagonalCoordinates_transpose_mulVec hd v w)
  rw [traceFreeSchurCoordinates,
    traceFreeDiagonalSchurGram_inv_eq_one_sub_compression hd v hG hT,
    Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,hu]
  module
end EllipsoidFitting.Graph.CompressedLiftGram
