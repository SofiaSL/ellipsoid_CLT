import graph.offdiag.schur.tracefree_lift_energy

/-! # Centered coordinate Schur errors through the actual main output

The input is the actual trace-free response u=Ctf^T*w, and q is the
actual coordinate Schur solution. Diagonal and offdiagonal energies are
orthogonal. The output error therefore costs the centered Schur-kernel
norm times sqrt(u dot u), with no source-size or sample-energy premise.
The projected-identity scalar channel is retained separately.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

/-- The literal main output on a coordinate vector. -/
noncomputable def traceFreeSchurMainLift
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) : Mat d :=
  Matrix.diagonal x - offdiagInverseTraceFreeLift v x

private theorem centeredMainLift_sub_left (X Y Z : Mat d) :
    frobInner (X-Y) Z = frobInner X Z-frobInner Y Z := by
  rw [frobInner_comm, frobInner_sub_right, frobInner_comm Z X,
    frobInner_comm Z Y]

private theorem centeredMainLift_diagonal_zero
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) (a : Fin d) :
    offdiagInverseTraceFreeLift v x a a = 0 := by
  change SeedAlgebra.seedOffDiag
    (liftMap v ((offdiagGram v)⁻¹ *ᵥ (traceFreeDiagonalCoordinates v *ᵥ x))) a a = 0
  simp only [SeedAlgebra.seedOffDiag, ite_true]

private theorem centeredMainLift_diagonal_cross
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) :
    frobInner (Matrix.diagonal x) (offdiagInverseTraceFreeLift v x) = 0 := by
  simp only [frobInner_eq_sum, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq , Finset.mem_univ, ite_true,
    centeredMainLift_diagonal_zero, mul_zero, Finset.sum_const_zero]

private theorem centeredMainLift_diagonal_self (x : Fin d  →  ℝ) :
    frobInner (Matrix.diagonal x) (Matrix.diagonal x) = x ⬝ᵥ x := by
  simp only [frobInner_eq_sum, Matrix.diagonal_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq ,
    Finset.mem_univ, ite_true, dotProduct]

/-- Exact orthogonal energy, including singular actual Gram samples.
No sum-zero premise on x is needed for this energy identity. -/
theorem frobInner_traceFreeSchurMainLift_self
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) :
    frobInner (traceFreeSchurMainLift v x) (traceFreeSchurMainLift v x) =
      x ⬝ᵥ x + x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x) := by
  simp only [traceFreeSchurMainLift]
  rw [centeredMainLift_sub_left]
  simp only [frobInner_sub_right,
    frobInner_comm (offdiagInverseTraceFreeLift v x) (Matrix.diagonal x),
    centeredMainLift_diagonal_cross, centeredMainLift_diagonal_self,
    frobInner_offdiagInverseTraceFreeLift_self]
  ring

/-- The exact main-output energy is the quadratic form of the actual
small Schur matrix I+K. -/
theorem frobInner_traceFreeSchurMainLift_eq_schurGram
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) :
    frobInner (traceFreeSchurMainLift v x) (traceFreeSchurMainLift v x) =
      x ⬝ᵥ (traceFreeDiagonalSchurGram v *ᵥ x) := by
  rw [frobInner_traceFreeSchurMainLift_self]
  change x ⬝ᵥ x+x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x) =
    x ⬝ᵥ ((1+traceFreeDiagonalSchurKernel v) *ᵥ x)
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]

private theorem centeredMainLift_sub_smul
    (v : Fin m  →  Fin d  →  ℝ) (x y : Fin d  →  ℝ) (a : ℝ) :
    traceFreeSchurMainLift v (x-a • y) =
      traceFreeSchurMainLift v x-a • traceFreeSchurMainLift v y := by
  have hL : offdiagInverseTraceFreeLift v (x-a • y) =
      offdiagInverseTraceFreeLift v x-a • offdiagInverseTraceFreeLift v y := by
    unfold offdiagInverseTraceFreeLift
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, map_sub, map_smul]
  have hdiag : Matrix.diagonal (x-a • y) =
      Matrix.diagonal x-a • Matrix.diagonal y := by
    calc
      _ = Matrix.diagonal x-Matrix.diagonal (a • y) :=
        (Matrix.diagonal_sub x (a • y)).symm
      _ = _ := by rw [Matrix.diagonal_smul]
  unfold traceFreeSchurMainLift
  rw [hdiag,hL]
  module

/-- The actual Schur residual is exactly the main output at q. -/
theorem traceFreeSchurResidual_eq_mainLift
    (v : Fin m  →  Fin d  →  ℝ) (w : Fin m  →  ℝ) :
    traceFreeSchurResidual v w = traceFreeSchurMainLift v (traceFreeSchurCoordinates v w) := rfl

/-- The centered coordinate error identity uses the actual projector
membership u=Ctf^T*w, supplied by the strict compression identity. -/
theorem traceFreeSchurResidual_centered_main_eq
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hT : IsUnit (traceFreeGram v).det)
    (w : Fin m  →  ℝ) (γ : ℝ) :
    traceFreeSchurResidual v w-
      (1-γ) • traceFreeSchurMainLift v ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) =
      traceFreeSchurMainLift v
        (-((traceFreeDiagonalCompression v-γ • diagonalCoordinateProjector d) *ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))) := by
  rw [traceFreeSchurResidual_eq_mainLift,
    ← centeredMainLift_sub_smul,
    traceFreeSchurCoordinates_centered_compression hd v hG hT w γ]

/-- The actual error vector has the exact centered-K resolvent form.
The trace-free membership of Ctf^T*w is already derived in the frozen
coordinate identity; no arbitrary-vector projector premise is added. -/
theorem traceFreeSchurResidual_centered_main_resolvent_eq
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hT : IsUnit (traceFreeGram v).det)
    (w : Fin m  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) :
    traceFreeSchurResidual v w-
      (1-γ) • traceFreeSchurMainLift v ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) =
      traceFreeSchurMainLift v
        (-((1-γ) • ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ
          ((traceFreeDiagonalSchurKernel v-
              (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ
            ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))))) := by
  rw [traceFreeSchurResidual_centered_main_eq hd v hG hT w γ,
    traceFreeDiagonalCompression_centered_resolvent hd v hG hT γ hγ,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]

/-- The inverse small Schur matrix contracts its own quadratic form.
This is a deterministic consequence of the strict inverse norm bound,
not a source-vector or source-family estimate. -/
theorem centeredMainLift_inverse_quadratic_le
    (v : Fin m  →  Fin d  →  ℝ) (z : Fin d  →  ℝ) :
    z ⬝ᵥ ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z)  ≤  z ⬝ᵥ z := by
  have hz : 0  ≤  z ⬝ᵥ z := by
    simpa using dotProduct_star_self_nonneg z
  have hi := traceFreeDiagonalSchurGram_inverse_norm_le_one v
  have hy : ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z) ⬝ᵥ
      ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z)  ≤  z ⬝ᵥ z := by
    calc
      _  ≤  ‖(traceFreeDiagonalSchurGram v)⁻¹‖^2 * (z ⬝ᵥ z) :=
        dotProduct_mulVec_self_le_l2_opNorm _ z
      _  ≤  1^2 * (z ⬝ᵥ z) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hi 2) hz
      _ = _ := by ring
  have hcs : (z ⬝ᵥ ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z))^2  ≤ 
      (z ⬝ᵥ z) * (((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z) ⬝ᵥ
        ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z)) := by
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin d)) z ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z)
  have hs : (z ⬝ᵥ ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z))^2  ≤ 
      (z ⬝ᵥ z)^2 := by
    exact hcs.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hy hz)
  have ha : |z ⬝ᵥ ((traceFreeDiagonalSchurGram v)⁻¹ *ᵥ z)|  ≤  z ⬝ᵥ z := by
    apply (sq_le_sq₀ (abs_nonneg _) hz).mp
    simpa only [sq_abs] using hs
  exact (le_abs_self _).trans ha

/-- Strong joint-energy transfer. The actual source and the centered
Schur kernel remain in the SAME vector z=(K-beta P)*(Ctf^T*w). No separate
source or kernel norm estimate is used in this radius. -/
theorem traceFreeSchurResidual_centered_main_qfBound_z_energy
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hT : IsUnit (traceFreeGram v).det)
    (w : Fin m  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) :
    QFBound
      (traceFreeSchurResidual v w-
        (1-γ) • traceFreeSchurMainLift v ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))
      (|1-γ| * Real.sqrt
        (((traceFreeDiagonalSchurKernel v-
            (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w)) ⬝ᵥ
        ((traceFreeDiagonalSchurKernel v-
            (γ/(1-γ)) • diagonalCoordinateProjector d) *ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w)))) := by
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let A := traceFreeDiagonalSchurGram v
  let B := traceFreeDiagonalSchurKernel v-
    (γ/(1-γ)) • diagonalCoordinateProjector d
  let z := B *ᵥ u
  let e := traceFreeSchurCoordinates v w-(1-γ) • u
  have hz : 0  ≤  z ⬝ᵥ z := by
    simpa using dotProduct_star_self_nonneg z
  have he : e = -((1-γ) • (A⁻¹ *ᵥ z)) := by
    dsimp only [e,z,B,A,u]
    rw [traceFreeSchurCoordinates_centered_compression hd v hG hT w γ,
      traceFreeDiagonalCompression_centered_resolvent hd v hG hT γ hγ,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hAe : A *ᵥ e = -((1-γ) • z) := by
    rw [he, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (traceFreeDiagonalSchurGram_isUnit_det v),
      Matrix.one_mulVec]
  have henergy : frobInner (traceFreeSchurMainLift v e)
      (traceFreeSchurMainLift v e) =
        (1-γ)^2 * (z ⬝ᵥ (A⁻¹ *ᵥ z)) := by
    rw [frobInner_traceFreeSchurMainLift_eq_schurGram]
    change e ⬝ᵥ (A *ᵥ e) = _
    rw [hAe,he]
    simp only [neg_dotProduct, dotProduct_neg, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (A⁻¹ *ᵥ z) z]
    ring
  have hout : traceFreeSchurResidual v w-
      (1-γ) • traceFreeSchurMainLift v u = traceFreeSchurMainLift v e := by
    rw [traceFreeSchurResidual_eq_mainLift,
      ← centeredMainLift_sub_smul]
  rw [hout]
  apply QFBound_of_frobInner_self_le
    ((Matrix.isSymm_diagonal _).sub (offdiagLift_isSymm v _))
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  calc
    _ = (1-γ)^2 * (z ⬝ᵥ (A⁻¹ *ᵥ z)) := henergy
    _  ≤  (1-γ)^2 * (z ⬝ᵥ z) := mul_le_mul_of_nonneg_left
      (centeredMainLift_inverse_quadratic_le v z) (sq_nonneg _)
    _ = (|1-γ| * Real.sqrt (z ⬝ᵥ z))^2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hz]

/-- The separate operator/source-energy radius follows from the stronger
joint-energy theorem. The REAL response energy is not assumed bounded. -/
theorem traceFreeSchurResidual_centered_main_qfBound
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hT : IsUnit (traceFreeGram v).det)
    (w : Fin m  →  ℝ) (γ : ℝ) (hγ : γ  ≠  1) :
    QFBound
      (traceFreeSchurResidual v w-
        (1-γ) • traceFreeSchurMainLift v ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))
      ((|1-γ| * ‖traceFreeDiagonalSchurKernel v-
          (γ/(1-γ)) • diagonalCoordinateProjector d‖) *
        Real.sqrt (((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) ⬝ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))) := by
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let B := traceFreeDiagonalSchurKernel v-
    (γ/(1-γ)) • diagonalCoordinateProjector d
  let z := B *ᵥ u
  have hu : 0  ≤  u ⬝ᵥ u := by
    simpa using dotProduct_star_self_nonneg u
  have hz : 0  ≤  z ⬝ᵥ z := by
    simpa using dotProduct_star_self_nonneg z
  have hroot : Real.sqrt (z ⬝ᵥ z)  ≤  ‖B‖ * Real.sqrt (u ⬝ᵥ u) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt hz, mul_pow, Real.sq_sqrt hu]
    exact dotProduct_mulVec_self_le_l2_opNorm B u
  have hh := traceFreeSchurResidual_centered_main_qfBound_z_energy
    hd v hG hT w γ hγ
  apply hh.mono
  change |1-γ| * Real.sqrt (z ⬝ᵥ z)  ≤ 
    (|1-γ| * ‖B‖) * Real.sqrt (u ⬝ᵥ u)
  calc
    _  ≤  |1-γ| * (‖B‖ * Real.sqrt (u ⬝ᵥ u)) :=
      mul_le_mul_of_nonneg_left hroot (abs_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- On the genuine offdiagonal MP window all inverses above are actual
invertible matrices, and the denominator factor is the positive 1-gamma. -/
theorem traceFreeSchurResidual_centered_main_qfBound_of_window
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ) {γ : ℝ}
    (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (w : Fin m  →  ℝ) :
    QFBound
      (traceFreeSchurResidual v w-
        (1-γ) • traceFreeSchurMainLift v ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))
      (((1-γ) * ‖traceFreeDiagonalSchurKernel v-
          (γ/(1-γ)) • diagonalCoordinateProjector d‖) *
        Real.sqrt (((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) ⬝ᵥ
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w))) := by
  have hh := traceFreeSchurResidual_centered_main_qfBound hd v
    (isUnit_det_of_mp_window hγ hγ1 hG)
    (traceFreeGram_inverse_of_offdiag_window hd v hγ hγ1 hG).1 w γ (by linarith)
  simpa only [abs_of_nonneg (show 0  ≤  1-γ by linarith)] using hh

/-- The scalar projected-identity channel is retained EXACTLY. This
identity bounds neither its scalar coefficient nor a source family. -/
theorem projectedOffdiagInverseDiagonal_sub_centered_main_eq
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (H : Mat d) (γ : ℝ) :
    projPerp v (offdiagInverseLiftDiagonal v H)-
      (1-γ) • traceFreeSchurMainLift v
        ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ ((offdiagGram v)⁻¹ *ᵥ constraintMap v H)) =
      (traceFreeSchurResidual v ((offdiagGram v)⁻¹ *ᵥ constraintMap v H)-
        (1-γ) • traceFreeSchurMainLift v
          ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ ((offdiagGram v)⁻¹ *ᵥ constraintMap v H)))+
      ((sampleNormVector v ⬝ᵥ ((offdiagGram v)⁻¹ *ᵥ constraintMap v H)-
        sampleNormVector v ⬝ᵥ traceFreeSchurSampleCorrection v
          ((offdiagGram v)⁻¹ *ᵥ constraintMap v H))/(d : ℝ)) •
        projPerp v (1 : Mat d) := by
  rw [projectedOffdiagInverseDiagonal_eq_traceFree_schur hd v hG hM H]
  abel

end EllipsoidFitting.Graph.CompressedLiftGram
