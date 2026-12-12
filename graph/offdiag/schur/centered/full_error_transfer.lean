import graph.offdiag.schur.full_error_lift_energy
import graph.offdiag.schur.tracefree_lift_energy

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

/-- The coefficient a=(1-gamma)^-1 cancels the actual centered resolvent
factor 1-gamma EXACTLY. This is a SAME-source vector identity, not a bound. -/
theorem traceFreeSchurFullCenteredError_coordinates_eq_inverse
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hT : IsUnit (traceFreeGram v).det)
    (w : Fin m  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) :
    (1-γ)⁻¹ • traceFreeSchurCoordinates v w-
        (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w=
      -((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ
        ((traceFreeDiagonalSchurKernel v-
            (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))) := by
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let A := traceFreeDiagonalSchurGram v
  let z := (traceFreeDiagonalSchurKernel v-
    (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ u
  let e := traceFreeSchurCoordinates v w-(1-γ) • u
  have ha : (1-γ)⁻¹*(1-γ)=1 := inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hγ))
  have he : e=-((1-γ) • (A⁻¹ *ᵥ z)) := by
    dsimp only [e,z,A,u]
    rw [traceFreeSchurCoordinates_centered_compression hd v hG hT w γ,
      traceFreeDiagonalCompression_centered_resolvent hd v hG hT γ hγ,
      Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  have hx : (1-γ)⁻¹ • traceFreeSchurCoordinates v w-u=(1-γ)⁻¹ • e := by
    dsimp only [e]
    rw [smul_sub,smul_smul,ha,one_smul]
  change (1-γ)⁻¹ • traceFreeSchurCoordinates v w-u=-(A⁻¹ *ᵥ z)
  rw [hx,he,smul_neg,smul_smul,ha,one_smul]

/-- Exact small-Schur energy of the FULL scaled centering error.
Unlike the unscaled main error, there is no surviving (1-gamma)^2 factor. -/
theorem traceFreeSchurFullCenteredError_energy_eq
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hT : IsUnit (traceFreeGram v).det)
    (w : Fin m  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) :
    let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
    let x := (1-γ)⁻¹ • traceFreeSchurCoordinates v w-u
    let z := (traceFreeDiagonalSchurKernel v-
      (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ u
    x ⬝ᵥ (traceFreeDiagonalSchurGram v *ᵥ x)=
      z ⬝ᵥ ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z) := by
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let x := (1-γ)⁻¹ • traceFreeSchurCoordinates v w-u
  let z := (traceFreeDiagonalSchurKernel v-
    (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ u
  let A := traceFreeDiagonalSchurGram v
  have hx : x=-(A⁻¹ *ᵥ z) :=
    traceFreeSchurFullCenteredError_coordinates_eq_inverse hd v hG hT w γ hγ
  have hAx : A *ᵥ x=-z := by
    rw [hx,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (traceFreeDiagonalSchurGram_isUnit_det v),Matrix.one_mulVec]
  change x ⬝ᵥ (A *ᵥ x)=z ⬝ᵥ (A⁻¹ *ᵥ z)
  rw [hAx,hx,neg_dotProduct,dotProduct_neg,neg_neg]
  exact dotProduct_comm _ _

/-- The actual inverse Schur matrix contracts the SAME joint energy.
No source norm or centered-kernel operator norm replaces z dot z. -/
theorem traceFreeSchurFullCenteredError_energy_le
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hT : IsUnit (traceFreeGram v).det)
    (w : Fin m  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) :
    let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
    let x := (1-γ)⁻¹ • traceFreeSchurCoordinates v w-u
    let z := (traceFreeDiagonalSchurKernel v-
      (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ u
    x ⬝ᵥ (traceFreeDiagonalSchurGram v *ᵥ x)  ≤  z ⬝ᵥ z := by
  dsimp only
  rw [traceFreeSchurFullCenteredError_energy_eq hd v hG hT w γ hγ]
  exact centeredMainLift_inverse_quadratic_le _ _

/-- Complete actual output error, INCLUDING its scalar projected-I
channel. The MP, H2 and projected-I events are actual finite-matrix events;
there is no quantitative premise on the source w or on a source family. -/
theorem traceFreeSchurFullErrorLift_centered_qfBound_z_energy
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m  →  Fin d  →  ℝ)
    {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64) (w : Fin m  →  ℝ) :
    QFBound
      (traceFreeSchurFullErrorLift v
        ((1-γ)⁻¹ • traceFreeSchurCoordinates v w-
          (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))
      (1281*Real.sqrt
        (((traceFreeDiagonalSchurKernel v-
            (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w)) ⬝ᵥ
        ((traceFreeDiagonalSchurKernel v-
            (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w)))) := by
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let x := (1-γ)⁻¹ • traceFreeSchurCoordinates v w-u
  let z := (traceFreeDiagonalSchurKernel v-
    (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ u
  have hd0 : d  ≠  0 := by omega
  have hGdet := isUnit_det_of_mp_window hγ0 hγ1 hG
  have hTdet := (traceFreeGram_inverse_of_offdiag_window hd0 v hγ0 hγ1 hG).1
  have he : x ⬝ᵥ (traceFreeDiagonalSchurGram v *ᵥ x)  ≤  z ⬝ᵥ z :=
    traceFreeSchurFullCenteredError_energy_le hd0 v hGdet hTdet w γ (by linarith)
  have hh := traceFreeSchurFullErrorLift_qfBound_energy hd hm v hγ0 hγ1 hG hH hPI x
  apply hh.mono
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (by norm_num)

/-- The surrogate's scalar-corrected residual is LITERALLY the full
error lift at the actual inverse B, including all projected-I terms. -/
theorem residualResponse_inverse_eq_fullErrorLift
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) :
    NonrootSourceSurrogate.residualResponse v (offdiagGram v)⁻¹ x=
      traceFreeSchurFullErrorLift v x := rfl

/-- Exact inverse-surrogate difference before any estimate. Every term,
including the forced scalar correction, is at the SAME original H. -/
theorem scaled_projectedInverse_sub_inverseSurrogate_eq_fullErrorLift
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (H : Mat d) (γ : ℝ) :
    (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H)-
      NonrootSourceSurrogate.sourceSurrogate v (1-γ)⁻¹ (offdiagGram v)⁻¹ H=
      traceFreeSchurFullErrorLift v
        ((1-γ)⁻¹ • traceFreeSchurCoordinates v
            ((offdiagGram v)⁻¹ *ᵥ constraintMap v H)-
          NonrootSourceSurrogate.sourceCoordinates v (offdiagGram v)⁻¹ H) := by
  rw [NonrootSourceSurrogate.scaled_projectedInverse_eq_surrogate_add_error
    hd v hG hM (1-γ)⁻¹ H]
  rw [residualResponse_inverse_eq_fullErrorLift]
  abel

/-- The genuine inverse-surrogate comparison has a single JOINT-energy
radius. No separate source-size and kernel-size estimates are multiplied. -/
theorem scaled_projectedInverse_sub_inverseSurrogate_qfBound_z_energy
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m  →  Fin d  →  ℝ)
    {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64) (H : Mat d) :
    QFBound
      ((1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H)-
        NonrootSourceSurrogate.sourceSurrogate v (1-γ)⁻¹ (offdiagGram v)⁻¹ H)
      (1281*Real.sqrt
        (((traceFreeDiagonalSchurKernel v-
            (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ
          (NonrootSourceSurrogate.sourceCoordinates v (offdiagGram v)⁻¹ H)) ⬝ᵥ
        ((traceFreeDiagonalSchurKernel v-
            (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ
          (NonrootSourceSurrogate.sourceCoordinates v (offdiagGram v)⁻¹ H)))) := by
  rw [scaled_projectedInverse_sub_inverseSurrogate_eq_fullErrorLift (by omega) v
    (isUnit_det_of_mp_window hγ0 hγ1 hG)
    (gramMatrix_inverse_of_offdiag_window v hγ0 hγ1 hG).1 H γ]
  exact traceFreeSchurFullErrorLift_centered_qfBound_z_energy hd hm v hγ0 hγ1 hG hH hPI
    ((offdiagGram v)⁻¹ *ᵥ constraintMap v H)

end EllipsoidFitting.Graph.CompressedLiftGram
