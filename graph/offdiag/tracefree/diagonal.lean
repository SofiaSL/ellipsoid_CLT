import graph.offdiag.projected.diagonal
import graph.offdiag.inverse_projection_energy

/-!
# Diagonal

This module collects the following parts, each in its own section:

- `diagonal_channel`: The genuine traceless diagonal output channel
- `diagonal_matrix`: Literal centered diagonal matrix and its coordinate projector
-/

/-! ## `diagonal_channel` -/

section

/-! # The genuine traceless diagonal output channel

Hermite centering alone retains a scalar leading channel.  Centering each
sample by its actual squared norm gives a literal trace-zero diagonal,
while its scalar identity component is kept explicitly.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne

variable {d m : ℕ}

noncomputable def traceFreeDiagonalLift (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) : Mat d :=
  Matrix.diagonal (fun a=>∑i,w i*traceFreeDiagonalCoordinate v i a)

/-- This is a pathwise centering identity, valid also for coefficients
that depend on the entire actual sample. -/
theorem diagonalPart_liftMap_eq_traceFree (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) :
    diagonalPart (liftMap v w)=traceFreeDiagonalLift v w+
      ((sampleNormVector v ⬝ᵥ w)/(d : ℝ)) • (1 : Mat d) := by
  have hs (i : Fin m) : sampleNormVector v i=v i ⬝ᵥ v i := by
    rw [sampleNormVector_eq_constraint_one,constraintMap_apply,Matrix.one_mulVec]
  ext a b
  rw [diagonalPart_apply]
  by_cases hab : a=b
  · subst b
    simp only [ite_true,traceFreeDiagonalLift,Matrix.diagonal_apply_eq,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,
      liftMap_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,traceFreeDiagonalCoordinate,
      mul_sub,Finset.sum_sub_distrib,dotProduct,hs,Finset.sum_div]
    have hc : (∑ i,w i*(∑ j,v i j*v i j/(d : ℝ)))=
        ∑ i,(∑ j,v i j*v i j)*w i/(d : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_div]
      ring
    rw [hc]
    simp only [pow_two]
    ring
  · simp [hab,traceFreeDiagonalLift]

/-- The non-scalar output has exactly zero trace, before any averaging. -/
theorem trace_traceFreeDiagonalLift (hd : d≠0) (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) : (traceFreeDiagonalLift v w).trace=0 := by
  simp only [traceFreeDiagonalLift,Matrix.trace_diagonal]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,sum_traceFreeDiagonalCoordinate hd,mul_zero,
    Finset.sum_const_zero]

/-- The remaining vertical correction is the sum of these two genuine
projected channels; neither is discarded. -/
theorem projectedOffdiagInverseDiagonal_eq_traceFree
    (v : Fin m → Fin d → ℝ) (H : Mat d) :
    projPerp v (offdiagInverseLiftDiagonal v H)=
      projPerp v (traceFreeDiagonalLift v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))+
        ((sampleNormVector v ⬝ᵥ ((offdiagGram v)⁻¹*ᵥconstraintMap v H))/(d : ℝ)) •
          projPerp v (1 : Mat d) := by
  rw [offdiagInverseLiftDiagonal,diagonalPart_liftMap_eq_traceFree,map_add,map_smul]

theorem projectedOffdiagPolynomialDiagonal_eq_traceFree
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) (H : Mat d) :
    projPerp v (offdiagPolynomialLiftDiagonal v p H)=
      projPerp v (traceFreeDiagonalLift v ((aeval (offdiagGram v) p)*ᵥconstraintMap v H))+
        ((sampleNormVector v ⬝ᵥ ((aeval (offdiagGram v) p)*ᵥconstraintMap v H))/(d : ℝ)) •
          projPerp v (1 : Mat d) := by
  rw [offdiagPolynomialLiftDiagonal,diagonalPart_liftMap_eq_traceFree,map_add,map_smul]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `diagonal_matrix` -/

section

/-! # Literal centered diagonal matrix and its coordinate projector

The centered-square matrix is projected on the right onto the actual
sum-zero coordinate space. This is an exact orthogonal projector, so its
Euclidean operator norm costs no dimension factor.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne

variable {d m : ℕ}

noncomputable def centeredSquareCoordinates (v : Fin m → Fin d → ℝ) :
    Matrix (Fin m) (Fin d) ℝ := fun i a=>centeredSquareCoordinate v (i,a)

noncomputable def traceFreeDiagonalCoordinates (v : Fin m → Fin d → ℝ) :
    Matrix (Fin m) (Fin d) ℝ := fun i a=>traceFreeDiagonalCoordinate v i a

noncomputable def diagonalCoordinateProjector (d : ℕ) : Mat d :=
  fun a b=>traceFreeDiagonalWeight b a

theorem diagonalCoordinateProjector_isSymm (d : ℕ) :
    (diagonalCoordinateProjector d).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  simp only [diagonalCoordinateProjector,traceFreeDiagonalWeight]
  by_cases hab : a=b
  · subst b
    rfl
  · simp [hab,Ne.symm hab]

theorem diagonalCoordinateProjector_sq (hd : d≠0) :
    diagonalCoordinateProjector d*diagonalCoordinateProjector d=
      diagonalCoordinateProjector d := by
  ext a b
  change (∑c,traceFreeDiagonalWeight c a*traceFreeDiagonalWeight b c)=
    traceFreeDiagonalWeight b a
  have hs (c : Fin d) : traceFreeDiagonalWeight c a=traceFreeDiagonalWeight a c := by
    simp only [traceFreeDiagonalWeight]
    by_cases hac : a=c
    · subst c
      rfl
    · simp [hac,Ne.symm hac]
  simp_rw [hs]
  simpa only [traceFreeDiagonalWeight,eq_comm] using sum_traceFreeDiagonalWeight_mul hd a b

theorem diagonalCoordinateProjector_norm_le_one (hd : d≠0) :
    ‖diagonalCoordinateProjector d‖≤1 := by
  have hs : IsSelfAdjoint (diagonalCoordinateProjector d) :=
    (Matrix.isHermitian_iff_isSymm.mpr (diagonalCoordinateProjector_isSymm d)).isSelfAdjoint
  have hn:=hs.norm_mul_self
  rw [diagonalCoordinateProjector_sq hd] at hn
  nlinarith [norm_nonneg (diagonalCoordinateProjector d)]

/-- This is the actual matrix identity C=H₂(I-d⁻¹11ᵀ). -/
theorem traceFreeDiagonalCoordinates_eq_centered_mul_projector (hd : d≠0)
    (v : Fin m → Fin d → ℝ) :
    traceFreeDiagonalCoordinates v=centeredSquareCoordinates v*diagonalCoordinateProjector d := by
  ext i a
  change traceFreeDiagonalCoordinate v i a=
    ∑c,centeredSquareCoordinate v (i,c)*traceFreeDiagonalWeight a c
  rw [traceFreeDiagonalCoordinate_eq_weighted_centered_square hd]
  apply Finset.sum_congr rfl
  intro c _
  exact mul_comm _ _

theorem traceFreeDiagonalCoordinates_norm_le (hd : d≠0)
    (v : Fin m → Fin d → ℝ) :
    ‖traceFreeDiagonalCoordinates v‖≤‖centeredSquareCoordinates v‖ := by
  rw [traceFreeDiagonalCoordinates_eq_centered_mul_projector hd]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left
    (diagonalCoordinateProjector_norm_le_one hd) (norm_nonneg _)).trans_eq (mul_one _))

theorem traceFreeDiagonalCoordinates_mul_one (hd : d≠0)
    (v : Fin m → Fin d → ℝ) : traceFreeDiagonalCoordinates v*ᵥ(1 : Fin d → ℝ)=0 := by
  ext i
  simpa only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,Pi.zero_apply,
    traceFreeDiagonalCoordinates] using sum_traceFreeDiagonalCoordinate hd v i

/-- The only extra direction of the uncentered squared-coordinate matrix
is the actual sample-norm vector, with its precise d inverse coefficient. -/
theorem diagonalFeatureCoordinates_eq_traceFree_add_rankOne
    (v : Fin m → Fin d → ℝ) :
    diagonalFeatureCoordinates v=traceFreeDiagonalCoordinates v+
      (d : ℝ)⁻¹ • Matrix.vecMulVec (sampleNormVector v) (1 : Fin d → ℝ) := by
  have hs (i : Fin m) : sampleNormVector v i=v i ⬝ᵥv i := by
    rw [sampleNormVector_eq_constraint_one,constraintMap_apply,Matrix.one_mulVec]
  ext i a
  simp only [diagonalFeatureCoordinates,traceFreeDiagonalCoordinates,
    traceFreeDiagonalCoordinate,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,Pi.one_apply,mul_one,hs,div_eq_mul_inv]
  ring

theorem traceFreeDiagonalLift_eq_diagonal_transpose (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) :
    traceFreeDiagonalLift v w=Matrix.diagonal ((traceFreeDiagonalCoordinates v)ᵀ*ᵥw) := by
  ext a b
  simp only [traceFreeDiagonalLift,Matrix.diagonal_apply,Matrix.mulVec,
    Matrix.transpose_apply,traceFreeDiagonalCoordinates]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end EllipsoidFitting.Graph.CompressedLiftGram

end
