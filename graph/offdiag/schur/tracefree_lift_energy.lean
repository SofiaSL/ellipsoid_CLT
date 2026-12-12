import graph.offdiag.projected.tracefree_schur_elimination
import graph.offdiag.tracefree.compression_resolvent
import Mathlib.LinearAlgebra.Matrix.ToLin
import graph.offdiag.terminal_raw_budget
import graph.offdiag.lift

/-!
# Tracefree lift energy

This module collects the following parts, each in its own section:

- `nonroot_polynomial_surrogate`
- `tracefree_lift_energy`: Exact energy of the genuine trace-free inverse lift
-/

/-! ## `nonroot_polynomial_surrogate` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.NonrootSourceSurrogate
open GramRankOne MPInverse
variable {d m : ℕ}

/-- The literal scalar projected-identity channel, with its true d divisor. -/
noncomputable def sourceScalar (v : Fin m → Fin d → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun w := (sampleNormVector v ⬝ᵥ w)/(d : ℝ)
  map_add' x y := by simp only [dotProduct_add,add_div]
  map_smul' a x := by simp only [dotProduct_smul,smul_eq_mul,mul_div_assoc,RingHom.id_apply]

@[simp] theorem sourceScalar_apply (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    sourceScalar v w=(sampleNormVector v ⬝ᵥ w)/(d : ℝ) := rfl

/-- Main trace-free lift response together with the exact scalar correction. -/
noncomputable def residualResponse (v : Fin m → Fin d → ℝ) (P : Mat m) :
    (Fin d → ℝ) →ₗ[ℝ] Mat d :=
  Matrix.diagonalLinearMap (Fin d) ℝ ℝ-
    (offdiagLift v).comp (P.mulVecLin.comp (traceFreeDiagonalCoordinates v).mulVecLin)-
    ((sourceScalar v).comp
      (P.mulVecLin.comp (traceFreeDiagonalCoordinates v).mulVecLin)).smulRight
        (projPerp v (1 : Mat d))

@[simp] theorem residualResponse_apply (v : Fin m → Fin d → ℝ) (P : Mat m) (x : Fin d → ℝ) :
    residualResponse v P x=Matrix.diagonal x-
      offdiagLift v (P*ᵥ(traceFreeDiagonalCoordinates v*ᵥx))-
      sourceScalar v (P*ᵥ(traceFreeDiagonalCoordinates v*ᵥx)) • projPerp v (1 : Mat d) := rfl

noncomputable def sourceSampleWeight (v : Fin m → Fin d → ℝ) (P : Mat m) :
    Mat d →ₗ[ℝ] (Fin m → ℝ) := P.mulVecLin.comp (constraintMap v)

noncomputable def sourceCoordinates (v : Fin m → Fin d → ℝ) (P : Mat m) :
    Mat d →ₗ[ℝ] (Fin d → ℝ) :=
  (traceFreeDiagonalCoordinates v)ᵀ.mulVecLin.comp (sourceSampleWeight v P)

@[simp] theorem sourceSampleWeight_apply (v : Fin m → Fin d → ℝ) (P : Mat m) (H : Mat d) :
    sourceSampleWeight v P H=P*ᵥconstraintMap v H := rfl

@[simp] theorem sourceCoordinates_apply (v : Fin m → Fin d → ℝ) (P : Mat m) (H : Mat d) :
    sourceCoordinates v P H=(traceFreeDiagonalCoordinates v)ᵀ*ᵥ(P*ᵥconstraintMap v H) := rfl

/-- Actual polynomial-surrogate source map. a is kept explicit; the comparison
uses exactly a=(1-gamma) inverse, never a changed polynomial cutoff. -/
noncomputable def sourceSurrogate (v : Fin m → Fin d → ℝ) (a : ℝ) (P : Mat m) :
    Mat d →ₗ[ℝ] Mat d :=
  (residualResponse v P).comp (sourceCoordinates v P)+
    (a • ((sourceScalar v).comp (sourceSampleWeight v P))).smulRight
      (projPerp v (1 : Mat d))

@[simp] theorem sourceSurrogate_apply (v : Fin m → Fin d → ℝ) (a : ℝ) (P : Mat m) (H : Mat d) :
    sourceSurrogate v a P H=residualResponse v P (sourceCoordinates v P H)+
      (a*sourceScalar v (P*ᵥconstraintMap v H)) • projPerp v (1 : Mat d) := rfl

/-- The source vector and the projected-identity scalar are both literal. -/
theorem sourceSurrogate_explicit (v : Fin m → Fin d → ℝ) (a : ℝ) (P : Mat m) (H : Mat d) :
    sourceSurrogate v a P H=
      Matrix.diagonal (sourceCoordinates v P H)-
        offdiagLift v (P*ᵥ(traceFreeDiagonalCoordinates v*ᵥsourceCoordinates v P H))+
      ((a*(sampleNormVector v ⬝ᵥ(P*ᵥconstraintMap v H))-
        sampleNormVector v ⬝ᵥ(P*ᵥ(traceFreeDiagonalCoordinates v*ᵥsourceCoordinates v P H)))/(d : ℝ)) •
          projPerp v (1 : Mat d) := by
  rw [sourceSurrogate_apply,residualResponse_apply]
  simp only [sourceScalar_apply,sub_div,mul_div_assoc,sub_smul]
  abel

/-- No original source coefficients are replaced or enlarged. -/
theorem sourceSurrogate_sum {I : Type*} (s : Finset I) (c : I → ℝ)
    (H : I → Mat d) (v : Fin m → Fin d → ℝ) (a : ℝ) (P : Mat m) :
    sourceSurrogate v a P (∑i∈s,c i • H i)=
      ∑i∈s,c i • sourceSurrogate v a P (H i) := by
  simp only [map_sum,map_smul]

/-- Exact true inverse correction, including the scalar channel. -/
theorem projectedInverse_eq_residualResponse (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    (hM : IsUnit (gramMatrix v).det) (H : Mat d) :
    projPerp v (offdiagInverseLiftDiagonal v H)=
      residualResponse v (offdiagGram v)⁻¹
        (traceFreeSchurCoordinates v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))+
      sourceScalar v ((offdiagGram v)⁻¹*ᵥconstraintMap v H) • projPerp v (1 : Mat d) := by
  rw [projectedOffdiagInverseDiagonal_eq_traceFree_schur hd v hG hM H]
  simp only [traceFreeSchurResidual,traceFreeSchurSampleCorrection,
    residualResponse_apply,sourceScalar_apply,sub_div,sub_smul]
  abel

/-- Exact centering error. No bound on its actual source vector is assumed. -/
theorem scaled_projectedInverse_eq_surrogate_add_error (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    (hM : IsUnit (gramMatrix v).det) (a : ℝ) (H : Mat d) :
    a • projPerp v (offdiagInverseLiftDiagonal v H)=
      sourceSurrogate v a (offdiagGram v)⁻¹ H+
      residualResponse v (offdiagGram v)⁻¹
        (a • traceFreeSchurCoordinates v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)-
          sourceCoordinates v (offdiagGram v)⁻¹ H) := by
  rw [projectedInverse_eq_residualResponse hd v hG hM H]
  simp only [sourceSurrogate_apply,map_sub,map_smul,smul_add,smul_smul]
  abel

/-- The Schur centering error is precisely the actual compression error
acting on the SAME source response. The source response is not dropped. -/
theorem schurCenteringError_eq_actual_compression (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    (hT : IsUnit (traceFreeGram v).det) (γ : ℝ) (hγ : γ ≠ 1) (H : Mat d) :
    (1-γ)⁻¹ • traceFreeSchurCoordinates v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)-
        sourceCoordinates v (offdiagGram v)⁻¹ H=
      -((1-γ)⁻¹ • ((traceFreeDiagonalCompression v-γ • diagonalCoordinateProjector d)*ᵥ
        sourceCoordinates v (offdiagGram v)⁻¹ H)) := by
  have hz : 1-γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have ha : (1-γ)⁻¹*(1-γ)=1 := inv_mul_cancel₀ hz
  have h:=congrArg (fun x : Fin d → ℝ=>(1-γ)⁻¹ • x)
    (traceFreeSchurCoordinates_centered_compression hd v hG hT
      ((offdiagGram v)⁻¹*ᵥconstraintMap v H) γ)
  simpa only [sourceCoordinates_apply,smul_sub,smul_smul,ha,one_smul,smul_neg] using h

private theorem sourceCoordinates_sub_operator (v : Fin m → Fin d → ℝ)
    (B P : Mat m) (H : Mat d) :
    sourceCoordinates v (B-P) H=sourceCoordinates v B H-sourceCoordinates v P H := by
  simp only [sourceCoordinates_apply,Matrix.sub_mulVec,Matrix.mulVec_sub]

private theorem residualResponse_sub_operator (v : Fin m → Fin d → ℝ)
    (B P : Mat m) (x : Fin d → ℝ) :
    residualResponse v B x-residualResponse v P x=
      -offdiagLift v ((B-P)*ᵥ(traceFreeDiagonalCoordinates v*ᵥx))-
        sourceScalar v ((B-P)*ᵥ(traceFreeDiagonalCoordinates v*ᵥx)) • projPerp v (1 : Mat d) := by
  simp only [residualResponse_apply,Matrix.sub_mulVec,map_sub,sub_smul]
  abel

/-- Exact inverse-minus-polynomial split for the source surrogate. Every
remaining operator factor is B-P; the scalar projected-identity term stays. -/
theorem sourceSurrogate_sub_operator (v : Fin m → Fin d → ℝ) (a : ℝ)
    (B P : Mat m) (H : Mat d) :
    sourceSurrogate v a B H-sourceSurrogate v a P H=
      residualResponse v B (sourceCoordinates v (B-P) H)-
        offdiagLift v ((B-P)*ᵥ(traceFreeDiagonalCoordinates v*ᵥsourceCoordinates v P H))+
      (a*sourceScalar v ((B-P)*ᵥconstraintMap v H)-
        sourceScalar v ((B-P)*ᵥ(traceFreeDiagonalCoordinates v*ᵥsourceCoordinates v P H))) •
          projPerp v (1 : Mat d) := by
  have hu : sourceCoordinates v B H=
      sourceCoordinates v (B-P) H+sourceCoordinates v P H := by
    rw [sourceCoordinates_sub_operator]
    abel
  have hE:=residualResponse_sub_operator v B P (sourceCoordinates v P H)
  have hs0 : sourceScalar v (B*ᵥconstraintMap v H)-sourceScalar v (P*ᵥconstraintMap v H)=
      sourceScalar v ((B-P)*ᵥconstraintMap v H) := by
    rw [←map_sub,←Matrix.sub_mulVec]
  have hs:=congrArg (fun t : ℝ=>(a*t) • projPerp v (1 : Mat d)) hs0
  simp only [mul_sub,sub_smul] at hs
  rw [sourceSurrogate_apply,sourceSurrogate_apply,hu,map_add]
  rw [sub_smul]
  linear_combination (norm := module) hE+hs

/-- The full actual inverse/P error contains the Schur centering error and
only genuine B-P source tails. This statement is algebraic for arbitrary P. -/
theorem scaled_projectedInverse_sub_surrogate (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    (hM : IsUnit (gramMatrix v).det) (a : ℝ) (P : Mat m) (H : Mat d) :
    a • projPerp v (offdiagInverseLiftDiagonal v H)-sourceSurrogate v a P H=
      residualResponse v (offdiagGram v)⁻¹
        (a • traceFreeSchurCoordinates v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)-
          sourceCoordinates v (offdiagGram v)⁻¹ H)+
      residualResponse v (offdiagGram v)⁻¹ (sourceCoordinates v ((offdiagGram v)⁻¹-P) H)-
      offdiagLift v (((offdiagGram v)⁻¹-P)*ᵥ
        (traceFreeDiagonalCoordinates v*ᵥsourceCoordinates v P H))+
      (a*sourceScalar v (((offdiagGram v)⁻¹-P)*ᵥconstraintMap v H)-
        sourceScalar v (((offdiagGram v)⁻¹-P)*ᵥ
          (traceFreeDiagonalCoordinates v*ᵥsourceCoordinates v P H))) • projPerp v (1 : Mat d) := by
  rw [scaled_projectedInverse_eq_surrogate_add_error hd v hG hM a H]
  calc
    _=(sourceSurrogate v a (offdiagGram v)⁻¹ H-sourceSurrogate v a P H)+
        residualResponse v (offdiagGram v)⁻¹
          (a • traceFreeSchurCoordinates v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)-
            sourceCoordinates v (offdiagGram v)⁻¹ H) := by abel
    _=_ := by rw [sourceSurrogate_sub_operator];abel

/-- The literal degree-L polynomial surrogate, with no cutoff replacement. -/
noncomputable def polynomialSourceSurrogate (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (p : ℝ[X]) : Mat d →ₗ[ℝ] Mat d :=
  sourceSurrogate v (1-γ)⁻¹ (aeval (offdiagGram v) p)

end EllipsoidFitting.Graph.CompressedLiftGram.NonrootSourceSurrogate

end

/-! ## `tracefree_lift_energy` -/

section

/-! # Exact energy of the genuine trace-free inverse lift

The output is the literal offdiagonal lift of Goff inverse times the
actual trace-free coordinate matrix. Its Frobenius square is exactly the
actual trace-free Schur-kernel quadratic form. The bounds retain the
Euclidean square of the actual input vector; no source-size estimate,
source-family count, or matrix-norm projection contraction is assumed.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {d m : ℕ}

/-- The actual inverse lift, with no Gaussian or source assumptions. -/
noncomputable def offdiagInverseTraceFreeLift
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ (traceFreeDiagonalCoordinates v *ᵥ x))

private theorem inverseTraceFreeLift_transpose_dot
    (C : Matrix (Fin m) (Fin d) ℝ) (x : Fin d  →  ℝ) (y : Fin m  →  ℝ) :
    (C *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Cᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- No scalar normalization is hidden: the right side is exactly
x^T (Ctf^T Goff^{-1} Ctf) x for the frozen actual feature definitions. -/
private theorem frobInner_offdiagInverseTraceFreeLift_self_of_isUnit
    (v : Fin m  →  Fin d  →  ℝ) (hG : IsUnit (offdiagGram v).det)
    (x : Fin d  →  ℝ) :
    frobInner (offdiagInverseTraceFreeLift v x)
      (offdiagInverseTraceFreeLift v x) =
      x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x) := by
  let y := traceFreeDiagonalCoordinates v *ᵥ x
  let w := (offdiagGram v)⁻¹ *ᵥ y
  have hGw : offdiagGram v *ᵥ w = y := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG,
      Matrix.one_mulVec]
  rw [offdiagInverseTraceFreeLift, frobInner_offdiagLift_self]
  change w ⬝ᵥ (offdiagGram v *ᵥ w) = _
  rw [hGw]
  calc
    w ⬝ᵥ y = y ⬝ᵥ w := dotProduct_comm _ _
    _ = x ⬝ᵥ ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) :=
      inverseTraceFreeLift_transpose_dot _ _ _
    _ = x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x) := by
      dsimp only [w, y, traceFreeDiagonalSchurKernel]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The identity is unconditional for the specified actual matrix inverse:
if the Gram determinant is not a unit, both actual inverse expressions are
zero. Thus even a spectral-window premise is unnecessary here. -/
theorem frobInner_offdiagInverseTraceFreeLift_self
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) :
    frobInner (offdiagInverseTraceFreeLift v x)
      (offdiagInverseTraceFreeLift v x) =
      x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x) := by
  by_cases hG : IsUnit (offdiagGram v).det
  · exact frobInner_offdiagInverseTraceFreeLift_self_of_isUnit v hG x
  · simp only [offdiagInverseTraceFreeLift, traceFreeDiagonalSchurKernel,
      Matrix.nonsing_inv_apply_not_isUnit _ hG, Matrix.zero_mulVec,
      map_zero, Matrix.mul_zero, Matrix.zero_mul, frobInner_zero_left,
      dotProduct_zero]

/-- Positivity follows from actual lift energy, including the zero vector
and empty coordinate/sample carriers. -/
theorem traceFreeDiagonalSchurKernel_quadratic_nonneg
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) :
    0  ≤  x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x) := by
  rw [← frobInner_offdiagInverseTraceFreeLift_self v x]
  exact frobInner_self_nonneg _

/-- The actual quadratic energy itself is a valid output radius. -/
theorem offdiagInverseTraceFreeLift_qfBound_quadratic
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) :
    QFBound (offdiagInverseTraceFreeLift v x)
      (Real.sqrt (x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x))) := by
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm v _)
    (Real.sqrt_nonneg _)
  change frobInner (offdiagInverseTraceFreeLift v x)
    (offdiagInverseTraceFreeLift v x) ≤ Real.sqrt (x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x))^2
  rw [frobInner_offdiagInverseTraceFreeLift_self v x,
    Real.sq_sqrt (traceFreeDiagonalSchurKernel_quadratic_nonneg v x)]

private theorem inverseTraceFreeLift_quadratic_le_norm
    (K : Mat d) (x : Fin d  →  ℝ) :
    x ⬝ᵥ (K *ᵥ x)  ≤  ‖K‖ * (x ⬝ᵥ x) := by
  have hx : 0  ≤  x ⬝ᵥ x := by
    simpa using dotProduct_star_self_nonneg x
  have hcs : (x ⬝ᵥ (K *ᵥ x)) ^ 2  ≤ 
      (x ⬝ᵥ x) * ((K *ᵥ x) ⬝ᵥ (K *ᵥ x)) := by
    simpa only [dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x (K *ᵥ x)
  have hm := mul_le_mul_of_nonneg_left
    (dotProduct_mulVec_self_le_l2_opNorm K x) hx
  have hs : (x ⬝ᵥ (K *ᵥ x)) ^ 2  ≤  (‖K‖ * (x ⬝ᵥ x)) ^ 2 := by
    calc
      _  ≤  (x ⬝ᵥ x) * ((K *ᵥ x) ⬝ᵥ (K *ᵥ x)) := hcs
      _  ≤  (x ⬝ᵥ x) * (‖K‖ ^ 2 * (x ⬝ᵥ x)) := hm
      _ = (‖K‖ * (x ⬝ᵥ x)) ^ 2 := by ring
  have ha : |x ⬝ᵥ (K *ᵥ x)|  ≤  ‖K‖ * (x ⬝ᵥ x) := by
    apply (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) hx)).mp
    simpa only [sq_abs] using hs
  exact (le_abs_self _).trans ha

/-- A genuine kernel operator radius controls the exact lift square. The
input vector is retained literally, rather than replaced by a size premise. -/
theorem offdiagInverseTraceFreeLift_frob_le_of_kernel_norm_le
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) {R : ℝ}
    (hR : ‖traceFreeDiagonalSchurKernel v‖  ≤  R) :
    frobInner (offdiagInverseTraceFreeLift v x)
      (offdiagInverseTraceFreeLift v x)  ≤  R * (x ⬝ᵥ x) := by
  rw [frobInner_offdiagInverseTraceFreeLift_self v x]
  apply (inverseTraceFreeLift_quadratic_le_norm _ x).trans
  exact mul_le_mul_of_nonneg_right hR
    (by simpa using dotProduct_star_self_nonneg x)

/-- This is source-free: the radius uses only the actual kernel operator
radius and the actual Euclidean energy x dot x. -/
theorem offdiagInverseTraceFreeLift_qfBound_of_kernel_norm_le
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) {R : ℝ}
    (hR : ‖traceFreeDiagonalSchurKernel v‖  ≤  R) :
    QFBound (offdiagInverseTraceFreeLift v x)
      (Real.sqrt R * Real.sqrt (x ⬝ᵥ x)) := by
  have hR0 : 0  ≤  R := (norm_nonneg _).trans hR
  have hx : 0  ≤  x ⬝ᵥ x := by
    simpa using dotProduct_star_self_nonneg x
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm v _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hR0, Real.sq_sqrt hx]
  exact offdiagInverseTraceFreeLift_frob_le_of_kernel_norm_le v x hR

/-- The norm of the actual Schur kernel is always an available radius;
no external radius assumption is needed for this specialization. -/
theorem offdiagInverseTraceFreeLift_qfBound_actual_kernel_norm
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) :
    QFBound (offdiagInverseTraceFreeLift v x)
      (Real.sqrt ‖traceFreeDiagonalSchurKernel v‖ * Real.sqrt (x ⬝ᵥ x)) :=
  offdiagInverseTraceFreeLift_qfBound_of_kernel_norm_le v x le_rfl

/-- In particular the transfer applies to an ACTUAL error vector x-y,
without a hypothesis estimating that vector or any underlying source. -/
theorem offdiagInverseTraceFreeLift_sub_qfBound_of_kernel_norm_le
    (v : Fin m  →  Fin d  →  ℝ) (x y : Fin d  →  ℝ) {R : ℝ}
    (hR : ‖traceFreeDiagonalSchurKernel v‖  ≤  R) :
    QFBound (offdiagInverseTraceFreeLift v x - offdiagInverseTraceFreeLift v y)
      (Real.sqrt R * Real.sqrt ((x-y) ⬝ᵥ (x-y))) := by
  have h := offdiagInverseTraceFreeLift_qfBound_of_kernel_norm_le v (x-y) hR
  simpa only [offdiagInverseTraceFreeLift, Matrix.mulVec_sub, map_sub] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end
