import linalg.duality
import graph.offdiag.schur.centered.full_error_transfer
import graph.offdiag.schur.tracefree_lift_energy
import graph.offdiag.schur.polynomial.replacement

/-!
# Polynomial

This module collects the following parts, each in its own section:

- `polynomial_source_energy`
- `polynomial_kernel_transfer`
-/

/-! ## `polynomial_source_energy` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse NonrootSourceSurrogate
variable {d m : ℕ}

private theorem sourceEnergy80_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

private theorem sourceEnergy80_add_le {n : ℕ} (x y : Fin n → ℝ) :
    (x+y) ⬝ᵥ (x+y) ≤ 2*(x ⬝ᵥ x)+2*(y ⬝ᵥ y) := by
  change (∑i : Fin n,(x i+y i)*(x i+y i)) ≤ _
  calc
    _ ≤ ∑i : Fin n,(2*(x i)^2+2*(y i)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [sq_nonneg (x i-y i)]
    _=_ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,dotProduct,pow_two]

/-- On the nonempty actual coordinate space a QF radius is nonnegative;
there is no extra source-radius assumption hidden in later square roots. -/
theorem sourceQF_radius_nonneg_of_dimension (hd : 0 < d) {H : Mat d} {R : ℝ}
    (hH : QFBound H R) : 0 ≤ R := by
  have hh : 0 ≤ R*((1 : Fin d → ℝ) ⬝ᵥ (1 : Fin d → ℝ)) :=
    (abs_nonneg _).trans (hH.2 (1 : Fin d → ℝ))
  have ho : ((1 : Fin d → ℝ) ⬝ᵥ (1 : Fin d → ℝ))=(d : ℝ) := by simp [dotProduct]
  rw [ho] at hh
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith

/-- The SAME original source H is queried at each actual sample vector.
No Frobenius or independent-source event is supplied. -/
theorem constraintMap_energy_le_source_radius_of_h2
    (hd : 2 ≤ d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) {H : Mat d} {Rsrc : ℝ}
    (hSource : QFBound H Rsrc) :
    (constraintMap v H) ⬝ᵥ (constraintMap v H) ≤ 4*(d : ℝ)^2*Rsrc^2 := by
  have hi (a : Fin m) : (constraintMap v H a)^2 ≤ Rsrc^2*(sampleNormVector v a)^2 := by
    have hs : sampleNormVector v a=(v a ⬝ᵥ v a) := by
      rw [sampleNormVector_eq_constraint_one,constraintMap_apply,Matrix.one_mulVec]
    have hb : |constraintMap v H a| ≤ Rsrc*sampleNormVector v a := by
      rw [hs]
      change |v a ⬝ᵥ (H *ᵥ v a)| ≤ Rsrc*(v a ⬝ᵥ v a)
      exact hSource.2 (v a)
    have hh := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hb)).mpr hb
    simpa only [sq_abs,mul_pow] using hh
  have hs := sampleNormVector_energy_le_four_dimension_sq_of_h2 hd hm v hH2
  calc
    _=∑a : Fin m,(constraintMap v H a)^2 := by simp only [dotProduct,pow_two]
    _ ≤ ∑a : Fin m,Rsrc^2*(sampleNormVector v a)^2 := Finset.sum_le_sum (fun a _=>hi a)
    _=Rsrc^2*(sampleNormVector v ⬝ᵥ sampleNormVector v) := by
      simp only [←Finset.mul_sum,dotProduct,pow_two]
    _ ≤ Rsrc^2*(4*(d : ℝ)^2) := mul_le_mul_of_nonneg_left hs (sq_nonneg Rsrc)
    _=_ := by ring

/-- Exact actual feature norm bound used by the source transfer. -/
theorem traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) :
    ‖(traceFreeDiagonalCoordinates v)ᵀ‖^2 ≤ 2 := by
  rw [realMatrix_l2_opNorm_transpose]
  calc
    _ ≤ ‖centeredSquareCoordinates v‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (traceFreeDiagonalCoordinates_norm_le hd v) 2
    _=‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖ :=
      (realMatrix_l2_opNorm_transpose_mul_self _).symm
    _ ≤ 2 := hH2

/-- Matrix subtraction is transported through the SAME actual H source
and Ctf transpose. No inverse action is inserted as an oracle. -/
theorem sourceCoordinates_sub_eq_actual_mulVec
    (v : Fin m → Fin d → ℝ) (P Q : Mat m) (H : Mat d) :
    sourceCoordinates v P H-sourceCoordinates v Q H=
      (traceFreeDiagonalCoordinates v)ᵀ *ᵥ ((P-Q) *ᵥ constraintMap v H) := by
  simp only [sourceCoordinates_apply,Matrix.sub_mulVec,Matrix.mulVec_sub]

/-- Quantitative deterministic transfer at arbitrary actual matrices P,Q.
The factor8 is 2 from Ctf and4 from the sample-norm/source energy. -/
theorem sourceCoordinates_sub_energy_le_of_h2
    (hd : 2 ≤ d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    {H : Mat d} {Rsrc δ : ℝ} (hSource : QFBound H Rsrc)
    (P Q : Mat m) (hPQ : ‖P-Q‖ ≤ δ) :
    (sourceCoordinates v P H-sourceCoordinates v Q H) ⬝ᵥ
      (sourceCoordinates v P H-sourceCoordinates v Q H) ≤ 8*(d : ℝ)^2*Rsrc^2*δ^2 := by
  let h := constraintMap v H
  let z := (P-Q) *ᵥ h
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hPQ
  have hh := constraintMap_energy_le_source_radius_of_h2 hd hm v hH2 hSource
  have hC := traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 (by omega) v hH2
  have hz : z ⬝ᵥ z ≤ δ^2*(4*(d : ℝ)^2*Rsrc^2) := by
    calc
      _ ≤ ‖P-Q‖^2*(h ⬝ᵥ h) := dotProduct_mulVec_self_le_l2_opNorm _ _
      _ ≤ δ^2*(4*(d : ℝ)^2*Rsrc^2) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hPQ 2) hh
          (sourceEnergy80_nonneg h) (sq_nonneg δ)
  rw [sourceCoordinates_sub_eq_actual_mulVec]
  change ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ z) ⬝ᵥ
    ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ z) ≤ _
  calc
    _ ≤ ‖(traceFreeDiagonalCoordinates v)ᵀ‖^2*(z ⬝ᵥ z) :=
      rectangular_mulVec_energy_le_l2_opNorm _ _
    _ ≤ 2*(δ^2*(4*(d : ℝ)^2*Rsrc^2)) :=
      mul_le_mul hC hz (sourceEnergy80_nonneg z) (by norm_num)
    _=_ := by ring

/-- The approximation is the LITERAL matrix polynomial p(Goff). Its
source response is the same polynomial source vector counted by the
original proper-H family; no changed degree or source appears here. -/
theorem sourceCoordinates_inverse_sub_polynomial_energy_le
    (hd : 2 ≤ d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    {H : Mat d} {Rsrc δ : ℝ} (hSource : QFBound H Rsrc) (p : ℝ[X])
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖ ≤ δ) :
    (sourceCoordinates v (offdiagGram v)⁻¹ H-sourceCoordinates v (aeval (offdiagGram v) p) H) ⬝ᵥ
      (sourceCoordinates v (offdiagGram v)⁻¹ H-sourceCoordinates v (aeval (offdiagGram v) p) H) ≤ 
      8*(d : ℝ)^2*Rsrc^2*δ^2 :=
  sourceCoordinates_sub_energy_le_of_h2 hd hm v hH2 hSource _ _ hApprox

/-- The source-energy event has radius Ru ≥ 0. All other nonnegativities
are DERIVED from actual norm/QF events. The estimate is uniform in p. -/
theorem sourceCoordinates_inverse_energy_le_of_polynomial
    (hd : 2 ≤ d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    {H : Mat d} {Rsrc Ru δ : ℝ} (hSource : QFBound H Rsrc) (hRu : 0 ≤ Ru) (p : ℝ[X])
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖ ≤ δ)
    (hPoly : sourceCoordinates v (aeval (offdiagGram v) p) H ⬝ᵥ
      sourceCoordinates v (aeval (offdiagGram v) p) H ≤ Ru^2) :
    sourceCoordinates v (offdiagGram v)⁻¹ H ⬝ᵥ sourceCoordinates v (offdiagGram v)⁻¹ H ≤ 
      (2*Ru+4*(d : ℝ)*Rsrc*δ)^2 := by
  let uB := sourceCoordinates v (offdiagGram v)⁻¹ H
  let uP := sourceCoordinates v (aeval (offdiagGram v) p) H
  have hR := sourceQF_radius_nonneg_of_dimension (by omega) hSource
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hApprox
  have he := sourceCoordinates_inverse_sub_polynomial_energy_le hd hm v hH2 hSource p hApprox
  have hsum := sourceEnergy80_add_le uP (uB-uP)
  have hadd : uP+(uB-uP)=uB := by
    ext i
    change uP i+(uB i-uP i)=uB i
    ring
  rw [hadd] at hsum
  have henergy : uB ⬝ᵥ uB ≤ 2*Ru^2+16*(d : ℝ)^2*Rsrc^2*δ^2 := by
    calc
      _ ≤ 2*(uP ⬝ᵥ uP)+2*((uB-uP) ⬝ᵥ (uB-uP)) := hsum
      _ ≤ 2*Ru^2+2*(8*(d : ℝ)^2*Rsrc^2*δ^2) :=
        add_le_add (mul_le_mul_of_nonneg_left hPoly (by norm_num))
          (mul_le_mul_of_nonneg_left he (by norm_num))
      _=_ := by ring
  change uB ⬝ᵥ uB ≤ _
  have hcross : 0 ≤ Ru*((d : ℝ)*Rsrc*δ) := by positivity
  nlinarith [sq_nonneg Ru]

theorem sourceCoordinates_inverse_sqrt_energy_le_of_polynomial
    (hd : 2 ≤ d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    {H : Mat d} {Rsrc Ru δ : ℝ} (hSource : QFBound H Rsrc) (hRu : 0 ≤ Ru) (p : ℝ[X])
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖ ≤ δ)
    (hPoly : sourceCoordinates v (aeval (offdiagGram v) p) H ⬝ᵥ
      sourceCoordinates v (aeval (offdiagGram v) p) H ≤ Ru^2) :
    Real.sqrt (sourceCoordinates v (offdiagGram v)⁻¹ H ⬝ᵥ
      sourceCoordinates v (offdiagGram v)⁻¹ H) ≤ 2*Ru+4*(d : ℝ)*Rsrc*δ := by
  have hR := sourceQF_radius_nonneg_of_dimension (by omega) hSource
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hApprox
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    sourceCoordinates_inverse_energy_le_of_polynomial hd hm v hH2 hSource hRu p hApprox hPoly⟩

/-- Actual inverse-surrogate comparison INCLUDING the PI scalar channel.
Only the source ENERGY is transferred from p(Goff); the polynomial and
inverse surrogates are not falsely identified. The final radius has no
external RH factor and no source-family/count assumption. -/
theorem scaled_projectedInverse_sub_inverseSurrogate_qfBound_of_polynomial_source_energy
    (hd : 2 ≤ d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64)
    {H : Mat d} {Rsrc Ru δ Rk : ℝ} (hSource : QFBound H Rsrc) (hRu : 0 ≤ Ru) (p : ℝ[X])
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖ ≤ δ)
    (hPoly : sourceCoordinates v (aeval (offdiagGram v) p) H ⬝ᵥ
      sourceCoordinates v (aeval (offdiagGram v) p) H ≤ Ru^2)
    (hK : ‖traceFreeDiagonalSchurKernel v-(γ/(1-γ)) • diagonalCoordinateProjector d‖ ≤ Rk) :
    QFBound
      ((1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H)-
        sourceSurrogate v (1-γ)⁻¹ (offdiagGram v)⁻¹ H)
      (1281*Rk*(2*Ru+4*(d : ℝ)*Rsrc*δ)) := by
  let uB := sourceCoordinates v (offdiagGram v)⁻¹ H
  let K := traceFreeDiagonalSchurKernel v-(γ/(1-γ)) • diagonalCoordinateProjector d
  let U := 2*Ru+4*(d : ℝ)*Rsrc*δ
  have hR := sourceQF_radius_nonneg_of_dimension (by omega) hSource
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hApprox
  have hRk : 0 ≤ Rk := (norm_nonneg _).trans hK
  have hU0 : 0 ≤ U := by dsimp only [U];positivity
  have hu : uB ⬝ᵥ uB ≤ U^2 :=
    sourceCoordinates_inverse_energy_le_of_polynomial hd hm v hH2 hSource hRu p hApprox hPoly
  have hz : (K *ᵥ uB) ⬝ᵥ (K *ᵥ uB) ≤ (Rk*U)^2 := by
    calc
      _ ≤ ‖K‖^2*(uB ⬝ᵥ uB) := dotProduct_mulVec_self_le_l2_opNorm _ _
      _ ≤ Rk^2*U^2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hK 2) hu
        (sourceEnergy80_nonneg uB) (sq_nonneg Rk)
      _=_ := (mul_pow _ _ _).symm
  have hsqrt : Real.sqrt ((K *ᵥ uB) ⬝ᵥ (K *ᵥ uB)) ≤ Rk*U :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hRk hU0,hz⟩
  have hfull := scaled_projectedInverse_sub_inverseSurrogate_qfBound_z_energy
    hd hm v hγ0 hγ1 hG hH2 hPI H
  apply hfull.mono
  change 1281*Real.sqrt ((K *ᵥ uB) ⬝ᵥ (K *ᵥ uB)) ≤ 1281*Rk*U
  exact (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 1281)).trans_eq (by ring)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `polynomial_kernel_transfer` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

/-- The genuine inverse and polynomial kernels use the SAME tracefree
feature matrix on both sides of the literal sample-space error. -/
theorem traceFreeDiagonalSchurKernel_sub_polynomial_eq_actual_product
    (v : Fin m  →  Fin d  →  ℝ) (p : ℝ[X]) :
    traceFreeDiagonalSchurKernel v-traceFreeDiagonalSchurPolynomialKernel v p=
      (traceFreeDiagonalCoordinates v)ᵀ*
        ((offdiagGram v)⁻¹-aeval (offdiagGram v) p)*traceFreeDiagonalCoordinates v := by
  rw [Matrix.mul_sub,Matrix.sub_mul]
  rfl

/-- The actual H2 event supplies the factor2. Neither an assumed feature
norm nor a scalar replacement of the polynomial kernel is used. -/
theorem norm_traceFreeDiagonalSchurKernel_sub_polynomial_le_two_delta_of_h2
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ) (p : ℝ[X]) {δ : ℝ}
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖  ≤  δ) :
    ‖traceFreeDiagonalSchurKernel v-traceFreeDiagonalSchurPolynomialKernel v p‖  ≤  2*δ := by
  have hH : ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖  ≤  2 := hH2
  exact norm_traceFreeDiagonalSchurKernel_sub_polynomial_le_of_centeredSquareGram
    hd v p hH hApprox

/-- The center is the SAME deterministic gamma/(1-gamma) projector in
both actual kernels; the only replacement cost is the true norm error. -/
theorem norm_traceFreeDiagonalSchurKernel_centered_le_of_polynomial_h2
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ) (p : ℝ[X]) (γ : ℝ) {δ Rk : ℝ}
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖  ≤  δ)
    (hKpoly : ‖traceFreeDiagonalSchurPolynomialKernel v p-
      (γ/(1-γ)) • diagonalCoordinateProjector d‖  ≤  Rk) :
    ‖traceFreeDiagonalSchurKernel v-(γ/(1-γ)) • diagonalCoordinateProjector d‖  ≤  Rk+2*δ := by
  have he : traceFreeDiagonalSchurKernel v-(γ/(1-γ)) • diagonalCoordinateProjector d=
      (traceFreeDiagonalSchurKernel v-traceFreeDiagonalSchurPolynomialKernel v p)+
        (traceFreeDiagonalSchurPolynomialKernel v p-
          (γ/(1-γ)) • diagonalCoordinateProjector d) := by abel
  rw [he]
  calc
    _  ≤  ‖traceFreeDiagonalSchurKernel v-traceFreeDiagonalSchurPolynomialKernel v p‖+
        ‖traceFreeDiagonalSchurPolynomialKernel v p-
          (γ/(1-γ)) • diagonalCoordinateProjector d‖ := norm_add_le _ _
    _  ≤  2*δ+Rk := add_le_add
      (norm_traceFreeDiagonalSchurKernel_sub_polynomial_le_two_delta_of_h2 hd v p hH2 hApprox) hKpoly
    _ = _ := add_comm _ _

end EllipsoidFitting.Graph.CompressedLiftGram

end
