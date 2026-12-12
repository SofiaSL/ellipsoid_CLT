import graph.offdiag.schur.projected_deficit_decomposition

/-! # Exact trace-free Schur elimination of the actual projected diagonal

The small coordinate inverse acts only on the genuine trace-free feature
response. The remaining main matrix is an explicit trace-free diagonal minus
an actual offdiagonal lift. The scalar projected-identity term is retained
with its exact bracket, for arbitrary data-dependent sample coefficients.
No matrix-norm contraction or concentration assertion is introduced.
-/
open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

 theorem traceFreeDiagonalSchurGram_isUnit_det (v : Fin m → Fin d → ℝ) :
    IsUnit (traceFreeDiagonalSchurGram v).det:=
  isUnit_det_of_LoewnerLB (traceFreeDiagonalSchurGram_loewnerLB v) (by norm_num)

 theorem sum_traceFreeDiagonalCoordinates_transpose_mulVec (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (∑a,((traceFreeDiagonalCoordinates v)ᵀ*ᵥw) a)=0:=by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,traceFreeDiagonalCoordinates]
  calc
    (∑a,∑i,traceFreeDiagonalCoordinate v i a*w i)=
        ∑i,(∑a,traceFreeDiagonalCoordinate v i a)*w i:=by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _=0:=by simp only [sum_traceFreeDiagonalCoordinate hd,zero_mul,Finset.sum_const_zero]

noncomputable def traceFreeSchurCoordinates (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) : Fin d → ℝ:=
  (traceFreeDiagonalSchurGram v)⁻¹*ᵥ((traceFreeDiagonalCoordinates v)ᵀ*ᵥw)

noncomputable def traceFreeSchurSampleCorrection (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) : Fin m → ℝ:=
  (offdiagGram v)⁻¹*ᵥ(traceFreeDiagonalCoordinates v*ᵥtraceFreeSchurCoordinates v w)

noncomputable def traceFreeSchurResidual (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) : Mat d:=
  Matrix.diagonal (traceFreeSchurCoordinates v w)-offdiagLift v (traceFreeSchurSampleCorrection v w)

 theorem traceFreeSchur_coordinate_equation (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) :
    traceFreeSchurCoordinates v w+
      (traceFreeDiagonalCoordinates v)ᵀ*ᵥtraceFreeSchurSampleCorrection v w=
        (traceFreeDiagonalCoordinates v)ᵀ*ᵥw:=by
  have h : traceFreeDiagonalSchurGram v*ᵥtraceFreeSchurCoordinates v w=
      (traceFreeDiagonalCoordinates v)ᵀ*ᵥw:=by
    rw [traceFreeSchurCoordinates,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (traceFreeDiagonalSchurGram_isUnit_det v),Matrix.one_mulVec]
  simpa only [traceFreeDiagonalSchurGram,traceFreeSchurSampleCorrection,
    Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc] using h

 theorem traceFreeSchur_coordinates_sum (hd : d≠0) (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) : (∑a,traceFreeSchurCoordinates v w a)=0:=by
  have h:=congrArg (fun z : Fin d → ℝ=>∑a,z a) (traceFreeSchur_coordinate_equation v w)
  simp only [Pi.add_apply,Finset.sum_add_distrib,
    sum_traceFreeDiagonalCoordinates_transpose_mulVec hd,add_zero] at h
  exact h

 theorem traceFreeSchurResidual_constraint_zero (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det) (w : Fin m → ℝ) :
    constraintMap v (traceFreeSchurResidual v w)=0:=by
  have hsum:=traceFreeSchur_coordinates_sum hd v w
  have hF : diagonalFeatureCoordinates v*ᵥtraceFreeSchurCoordinates v w=
      traceFreeDiagonalCoordinates v*ᵥtraceFreeSchurCoordinates v w:=by
    ext i
    simp only [Matrix.mulVec,dotProduct,diagonalFeatureCoordinates,
      traceFreeDiagonalCoordinates,traceFreeDiagonalCoordinate,sub_mul,
      Finset.sum_sub_distrib,←Finset.mul_sum,hsum,mul_zero,sub_zero]
  have ht : offdiagGram v*ᵥtraceFreeSchurSampleCorrection v w=
      traceFreeDiagonalCoordinates v*ᵥtraceFreeSchurCoordinates v w:=by
    rw [traceFreeSchurSampleCorrection,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  rw [traceFreeSchurResidual,map_sub,constraintMap_diagonal_eq_features,
    constraintMap_offdiagLift,hF,ht,sub_self]

 theorem traceFreeSchurResidual_trace (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (traceFreeSchurResidual v w).trace=0:=by
  rw [traceFreeSchurResidual,Matrix.trace_sub,Matrix.trace_diagonal]
  have ht : (offdiagLift v (traceFreeSchurSampleCorrection v w)).trace=0:=by
    change (∑i,SeedAlgebra.seedOffDiag (liftMap v (traceFreeSchurSampleCorrection v w)) i i)=0
    simp only [SeedAlgebra.seedOffDiag,ite_true,Finset.sum_const_zero]
  rw [ht,sub_zero,traceFreeSchur_coordinates_sum hd]

/-- Exact projection removal, including the scalar correction forced by
actual sample norms. The coefficients may depend on the entire sample. -/
 theorem projPerp_traceFreeDiagonalLift_eq_schur (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    (hM : IsUnit (gramMatrix v).det) (w : Fin m → ℝ) :
    projPerp v (traceFreeDiagonalLift v w)=traceFreeSchurResidual v w-
      ((sampleNormVector v ⬝ᵥtraceFreeSchurSampleCorrection v w)/(d : ℝ)) •
        projPerp v (1 : Mat d):=by
  let t:=traceFreeSchurSampleCorrection v w
  let a:=(sampleNormVector v ⬝ᵥt)/(d : ℝ)
  have hdiag : traceFreeDiagonalLift v w=
      Matrix.diagonal (traceFreeSchurCoordinates v w)+traceFreeDiagonalLift v t:=by
    rw [traceFreeDiagonalLift_eq_diagonal_transpose,traceFreeDiagonalLift_eq_diagonal_transpose]
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.add_apply,Matrix.diagonal_apply_eq]
      exact (congrFun (traceFreeSchur_coordinate_equation v w) i).symm
    · simp [Matrix.add_apply,hij]
  have hparts : liftMap v t=offdiagLift v t+traceFreeDiagonalLift v t+a • (1 : Mat d):=by
    have h:=diagonalPart_liftMap_eq_traceFree v t
    change liftMap v t-offdiagLift v t=traceFreeDiagonalLift v t+a • (1 : Mat d) at h
    linear_combination (norm := module) h
  have hrestore : traceFreeDiagonalLift v w=traceFreeSchurResidual v w+liftMap v t-a • (1 : Mat d):=by
    dsimp only [traceFreeSchurResidual]
    change traceFreeDiagonalLift v w=
      (Matrix.diagonal (traceFreeSchurCoordinates v w)-offdiagLift v t)+liftMap v t-a • (1 : Mat d)
    linear_combination (norm := module) hdiag-hparts
  have hfixed : projPerp v (traceFreeSchurResidual v w)=traceFreeSchurResidual v w:=by
    rw [projPerp_apply,projS_apply,traceFreeSchurResidual_constraint_zero hd v hG,
      Matrix.mulVec_zero,map_zero,sub_zero]
  have hkill : projPerp v (liftMap v t)=0:=by
    rw [projPerp_apply,projS_liftMap v hM,sub_self]
  have h:=congrArg (projPerp v) hrestore
  rw [map_sub,map_add,map_smul,hfixed,hkill,add_zero] at h
  exact h

/-- The literal inverse-diagonal correction now has an explicit trace-free
main matrix and the exact projected-identity scalar bracket. -/
 theorem projectedOffdiagInverseDiagonal_eq_traceFree_schur (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    (hM : IsUnit (gramMatrix v).det) (H : Mat d) :
    projPerp v (offdiagInverseLiftDiagonal v H)=
      traceFreeSchurResidual v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)+
      ((sampleNormVector v ⬝ᵥ((offdiagGram v)⁻¹*ᵥconstraintMap v H)-
        sampleNormVector v ⬝ᵥtraceFreeSchurSampleCorrection v
          ((offdiagGram v)⁻¹*ᵥconstraintMap v H))/(d : ℝ)) •
        projPerp v (1 : Mat d):=by
  rw [projectedOffdiagInverseDiagonal_eq_traceFree,
    projPerp_traceFreeDiagonalLift_eq_schur hd v hG hM,sub_div]
  module

 theorem projectedOffdiagInverseDiagonal_eq_traceFree_schur_of_window (hd : d≠0)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (H : Mat d) :
    projPerp v (offdiagInverseLiftDiagonal v H)=
      traceFreeSchurResidual v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)+
      ((sampleNormVector v ⬝ᵥ((offdiagGram v)⁻¹*ᵥconstraintMap v H)-
        sampleNormVector v ⬝ᵥtraceFreeSchurSampleCorrection v
          ((offdiagGram v)⁻¹*ᵥconstraintMap v H))/(d : ℝ)) •
        projPerp v (1 : Mat d):=
  projectedOffdiagInverseDiagonal_eq_traceFree_schur hd v
    (isUnit_det_of_mp_window hγ hγ1 hG)
    (gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).1 H

end EllipsoidFitting.Graph.CompressedLiftGram
