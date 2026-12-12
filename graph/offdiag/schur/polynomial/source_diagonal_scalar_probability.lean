import graph.projected.identity_source_feedback_all_prefix_probability
import graph.offdiag.schur.original.source
import graph.offdiag.schur.scalar.prefix_probability

/-!
# Source diagonal scalar probability

This module collects the following parts, each in its own section:

- `feedback_tail`: Exact polynomial/true-inverse feedback split and an actual H2 tail. The original source energy has no trace-order factor in this estimate.
- `source_diagonal_scalar_bound`: The actual polynomial source diagonal and projected-identity channels. The retained lift remains literal on the LEFT of the final bound.
- `source_diagonal_scalar_probability`
-/

/-! ## `feedback_tail` -/

section

/-! Exact polynomial/true-inverse feedback split and an actual H2 tail.
The original source energy has no trace-order factor in this estimate. -/
open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.ProjectedIdentityFeedback
open GramRankOne CompressedLiftGram MPInverse NonrootSourceSurrogate SourceSchurBudget
open ProperRecursion
open SourceEnergy.Probability SourceEnergy.Combination
open VerticalRootPairGramWick.FreeInterval
variable {d m : ℕ}

/-- The outer inverse in the proved feedback statistic stays literal.
Only its difference from the actual polynomial is in the second term. -/
theorem polynomialFeedback_eq_inverse_add_tail
    (v : Fin m → Fin d → ℝ) (p : Polynomial ℝ) (u : Fin d → ℝ) :
    sourceScalar v ((aeval (offdiagGram v) p)*ᵥ(traceFreeDiagonalCoordinates v*ᵥu))=
      identityFeedbackScalar v u+
        sourceScalar v ((aeval (offdiagGram v) p-(offdiagGram v)⁻¹)*ᵥ
          (traceFreeDiagonalCoordinates v*ᵥu)) := by
  change sourceScalar v ((aeval (offdiagGram v) p)*ᵥ(traceFreeDiagonalCoordinates v*ᵥu))=
    sourceScalar v ((offdiagGram v)⁻¹*ᵥ(traceFreeDiagonalCoordinates v*ᵥu))+
      sourceScalar v ((aeval (offdiagGram v) p-(offdiagGram v)⁻¹)*ᵥ
        (traceFreeDiagonalCoordinates v*ᵥu))
  rw [Matrix.sub_mulVec,map_sub]
  ring

/-- Finite Cauchy on the SAME sample. The H2 event supplies both the
sample-norm and feature energies; no extra norm or source premise occurs.
The zero-energy case is included without division by B. -/
theorem polynomialFeedback_tail_abs_le_of_h2
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2) {B δ : ℝ} (hB : 0  ≤  B)
    (p : Polynomial ℝ) (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖  ≤  δ)
    (u : Fin d → ℝ) (hEnergy : u ⬝ᵥ u  ≤  9*B^2) :
    |sourceScalar v ((aeval (offdiagGram v) p-(offdiagGram v)⁻¹)*ᵥ
      (traceFreeDiagonalCoordinates v*ᵥu))|  ≤  9*δ*B := by
  let C := traceFreeDiagonalCoordinates v
  let D := aeval (offdiagGram v) p-(offdiagGram v)⁻¹
  let w := D*ᵥ(C*ᵥu)
  have hδ : 0  ≤  δ := (norm_nonneg _).trans hApprox
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hD : ‖D‖  ≤  δ := by simpa only [D,norm_sub_rev] using hApprox
  have ht : Cᴴ=Cᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial]
  have hn : ‖Cᵀ‖=‖C‖ := by
    simpa only [ht] using Matrix.l2_opNorm_conjTranspose C
  have hC : ‖C‖^2  ≤  2 := by
    have hh := traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2
      (by omega : d ≠ 0) v hH2
    change ‖Cᵀ‖^2  ≤  2 at hh
    rwa [hn] at hh
  have hu0 : 0  ≤  u ⬝ᵥ u := by simpa using dotProduct_star_self_nonneg u
  have hCu0 : 0  ≤  (C*ᵥu) ⬝ᵥ (C*ᵥu) := by
    simpa using dotProduct_star_self_nonneg (C*ᵥu)
  have hCu : (C*ᵥu) ⬝ᵥ (C*ᵥu)  ≤  18*B^2 := by
    calc
      _  ≤  ‖C‖^2*(u ⬝ᵥ u) := rectangular_mulVec_energy_le_l2_opNorm C u
      _  ≤  2*(9*B^2) := mul_le_mul hC hEnergy hu0 (by norm_num)
      _ = _ := by ring
  have hw : w ⬝ᵥ w  ≤  18*δ^2*B^2 := by
    calc
      _  ≤  ‖D‖^2*((C*ᵥu) ⬝ᵥ (C*ᵥu)) := dotProduct_mulVec_self_le_l2_opNorm D (C*ᵥu)
      _  ≤  δ^2*(18*B^2) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD 2) hCu hCu0 (sq_nonneg δ)
      _ = _ := by ring
  have hw0 : 0  ≤  w ⬝ᵥ w := by simpa using dotProduct_star_self_nonneg w
  have hs := sampleNormVector_energy_le_four_dimension_sq_of_h2 hd hm v hH2
  have hcs : (sampleNormVector v ⬝ᵥ w)^2  ≤ 
      (sampleNormVector v ⬝ᵥ sampleNormVector v)*(w ⬝ᵥ w) := by
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin m)) (sampleNormVector v) w
  have hnum : (sampleNormVector v ⬝ᵥ w)^2  ≤  (9*δ*B)^2*(d : ℝ)^2 := by
    calc
      _  ≤  (4*(d : ℝ)^2)*(18*δ^2*B^2) :=
        hcs.trans (mul_le_mul hs hw hw0 (by positivity))
      _ = 72*((d : ℝ)*δ*B)^2 := by ring
      _  ≤  81*((d : ℝ)*δ*B)^2 :=
        mul_le_mul_of_nonneg_right (by norm_num : (72 : ℝ)  ≤  81) (sq_nonneg _)
      _ = _ := by ring
  have hsq : (sourceScalar v w)^2  ≤  (9*δ*B)^2 := by
    rw [sourceScalar_apply,div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hdR)).mpr hnum
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : (0 : ℝ)  ≤  9*δ*B)).mp
  simpa only [sq_abs] using hsq

/-- The complete polynomial feedback retains the inverse statistic and
the actual approximation tail, before taking their absolute values. -/
theorem polynomialFeedback_abs_le_inverse_add_tail_of_h2
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2) {B δ : ℝ} (hB : 0  ≤  B)
    (p : Polynomial ℝ) (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖  ≤  δ)
    (u : Fin d → ℝ) (hEnergy : u ⬝ᵥ u  ≤  9*B^2) :
    |sourceScalar v ((aeval (offdiagGram v) p)*ᵥ(traceFreeDiagonalCoordinates v*ᵥu))|  ≤ 
      |identityFeedbackScalar v u|+9*δ*B := by
  rw [polynomialFeedback_eq_inverse_add_tail]
  exact (abs_add_le _ _).trans (add_le_add (le_refl _)
    (polynomialFeedback_tail_abs_le_of_h2 hd hm v hH2 hB p hApprox u hEnergy))

/-- At the literal T-2, the actual inverse-square error is funded at the
ORIGINAL graph budget. The source-energy radius has no extra q factor. -/
theorem polynomialFeedback_sub_two_tail_abs_le_original_noise
    (d m N Dv q : ℕ) (hd : 2  ≤  d) (hm : m  ≤  d^2) (hq : 0 < q)
    (H : FramedCombination) {A : ℝ} (hA : 0  ≤  A)
    (v : Fin m → Fin d → ℝ) (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2)
    (κ γ : ℝ)
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v)
      (mpInversePolynomial γ (mpLongInverseCap κ d N-2))‖  ≤  ((d : ℝ)⁻¹)^2)
    (hEnergy : combinationEnergy H (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v  ≤ 
      9*(originalSourceEnergyRadius A Dv)^2) :
    let p := mpInversePolynomial γ (mpLongInverseCap κ d N-2)
    |sourceScalar v ((aeval (offdiagGram v) p-(offdiagGram v)⁻¹)*ᵥ
      (traceFreeDiagonalCoordinates v*ᵥcombinationVector H p v))|  ≤ 
        (9*SourceEnergy.FourthScalar.sourceRadiusConstant)*rawRootPairOriginalNoise d q N Dv A := by
  let p := mpInversePolynomial γ (mpLongInverseCap κ d N-2)
  let B := originalSourceEnergyRadius A Dv
  let s := (d : ℝ)^(-1/2 : ℝ)
  have hB : 0  ≤  B := originalSourceEnergyRadius_nonneg hA Dv
  have hb : 0  ≤  originalSourceBase A Dv := originalSourceBase_nonneg hA Dv
  have hc : 0  ≤  SourceEnergy.FourthScalar.sourceRadiusConstant := by
    unfold SourceEnergy.FourthScalar.sourceRadiusConstant
    positivity
  have hs : 0  ≤  s := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hqR : (1 : ℝ)  ≤  q := by exact_mod_cast (by omega : 1  ≤  q)
  have hq2 : (1 : ℝ)  ≤  (q : ℝ)^2 := by nlinarith only [hqR]
  have ht := polynomialFeedback_tail_abs_le_of_h2 hd hm v hH2 hB p hApprox
    (combinationVector H p v) hEnergy
  have hsmall := inverse_square_satisfies_source_transfer_scale d (by omega : 1  ≤  d)
  have hbs := originalSourceEnergyRadius_le_sourceBase hA Dv
  change _  ≤  (9*SourceEnergy.FourthScalar.sourceRadiusConstant)*rawRootPairOriginalNoise d q N Dv A
  calc
    _  ≤  9*((d : ℝ)⁻¹)^2*B := ht
    _  ≤  9*s*(SourceEnergy.FourthScalar.sourceRadiusConstant*originalSourceBase A Dv) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsmall.2.1 (by norm_num)) hbs hB
        (by positivity)
    _ = (9*SourceEnergy.FourthScalar.sourceRadiusConstant)*(s*originalSourceBase A Dv) := by ring
    _  ≤  (9*SourceEnergy.FourthScalar.sourceRadiusConstant)*
        ((q : ℝ)^2*s*originalSourceBase A Dv) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [one_mul,mul_assoc] using
        mul_le_mul_of_nonneg_right hq2 (mul_nonneg hs hb)
    _  ≤  _ := mul_le_mul_of_nonneg_left
      (originalSourceBase_q_square_dimension_le_target d N Dv q hA) (by positivity)

end EllipsoidFitting.Graph.ProjectedIdentityFeedback

end

/-! ## `source_diagonal_scalar_bound` -/

section

/-! The actual polynomial source diagonal and projected-identity channels.
The retained lift remains literal on the LEFT of the final bound. -/
open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget
open GramRankOne MPInverse ProperRecursion NonrootSourceSurrogate ProjectedIdentityFeedback
open SourceEnergy.Probability SourceEnergy.Combination
open VerticalRootPairGramWick.FreeInterval
variable {d m : ℕ}

noncomputable def polynomialSourceDiagonalScalarConstant : ℝ :=
  4*SourceCoordinate.Scalar.sourceRadiusConstant+
    64*(16*SourceCoordinate.Scalar.sourceRadiusConstant+
      originalIdentityFeedbackConstant+9*SourceEnergy.FourthScalar.sourceRadiusConstant)

theorem polynomialSourceDiagonalScalarConstant_pos :
    0 < polynomialSourceDiagonalScalarConstant := by
  have hc := SourceCoordinate.Scalar.sourceRadiusConstant_pos
  have hf := originalIdentityFeedbackConstant_pos
  unfold polynomialSourceDiagonalScalarConstant SourceEnergy.FourthScalar.sourceRadiusConstant
  positivity

theorem polynomialSourceDiagonalScalarConstant_nonneg :
    0  ≤  polynomialSourceDiagonalScalarConstant :=
  polynomialSourceDiagonalScalarConstant_pos.le

/-- All input events query the SAME original H at the LITERAL T-2.
The inverse feedback and the polynomial feedback are related by the
actual H2 approximation tail. No whole-lift estimate is asserted. -/
theorem polynomialSource_diagonal_scalar_qfBound_of_good_events
    (d m N Dv q : ℕ) (hd : 2  ≤  d) (hm : m  ≤  d^2) (hq : 0 < q)
    (H : FramedCombination) {A κ γ : ℝ} (hA : 0  ≤  A)
    (v : Fin m → Fin d → ℝ) (_hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64)
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v)
      (mpInversePolynomial γ (mpLongInverseCap κ d N-2))‖  ≤  ((d : ℝ)⁻¹)^2)
    (hEnergy : combinationEnergy H (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v  ≤ 
      9*(originalSourceEnergyRadius A Dv)^2)
    (hScalar : |SourceScalar.Combination.normalizedNoneScalar H
      (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v|  ≤ 
        4*SourceScalar.Combination.scalarMomentRadius d q Dv A)
    (hCoord : QFBound (SourceCoordinate.Combination.coordinateDiagonal H
      (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v)
        (4*SourceScalar.Combination.scalarMomentRadius d q Dv A))
    (hFeedback : |identityFeedbackScalar v (combinationVector H
      (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v)|  ≤ 
        originalIdentityFeedbackConstant*rawRootPairOriginalNoise d q N Dv A) :
    let p := mpInversePolynomial γ (mpLongInverseCap κ d N-2)
    QFBound (polynomialSourceSurrogate v γ p (evaluateFramed v H)+
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥ
        (traceFreeDiagonalCoordinates v*ᵥcombinationVector H p v)))
      (polynomialSourceDiagonalScalarConstant*rawRootPairOriginalNoise d q N Dv A) := by
  let p := mpInversePolynomial γ (mpLongInverseCap κ d N-2)
  let P := aeval (offdiagGram v) p
  let C := traceFreeDiagonalCoordinates v
  let u := combinationVector H p v
  let a := (1-γ)⁻¹
  let S := SourceScalar.Combination.normalizedNoneScalar H p v
  let F := sourceScalar v (P*ᵥ(C*ᵥu))
  let sig := a*S-F
  let r := SourceScalar.Combination.scalarMomentRadius d q Dv A
  let e := rawRootPairOriginalNoise d q N Dv A
  have hr : r  ≤  SourceCoordinate.Scalar.sourceRadiusConstant*e :=
    SourceScalar.Probability.scalarMomentRadius_le_original_noise d N Dv q hA
  have ha : |a|  ≤  4 := by
    have ha0 : 0  ≤  a := inv_nonneg.mpr (by linarith : 0  ≤  1-γ)
    rw [abs_of_nonneg ha0]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1/4)
      (by linarith : (1/4 : ℝ)  ≤  1-γ)
    norm_num at hi
    exact hi
  have hS : |S|  ≤  4*r := hScalar
  have haS : |a*S|  ≤  (16*SourceCoordinate.Scalar.sourceRadiusConstant)*e := by
    calc
      _ = |a| *|S| := abs_mul _ _
      _  ≤  4*(4*r) := mul_le_mul ha hS (abs_nonneg _) (by norm_num)
      _ = 16*r := by ring
      _  ≤  16*(SourceCoordinate.Scalar.sourceRadiusConstant*e) :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring
  have ht := polynomialFeedback_sub_two_tail_abs_le_original_noise
    d m N Dv q hd hm hq H hA v hH2 κ γ hApprox hEnergy
  have hF : |F|  ≤  originalIdentityFeedbackConstant*e+
      (9*SourceEnergy.FourthScalar.sourceRadiusConstant)*e := by
    have he := polynomialFeedback_eq_inverse_add_tail v p u
    change F=identityFeedbackScalar v u+
      sourceScalar v ((P-(offdiagGram v)⁻¹)*ᵥ(C*ᵥu)) at he
    calc
      _ = |identityFeedbackScalar v u+
          sourceScalar v ((P-(offdiagGram v)⁻¹)*ᵥ(C*ᵥu))| := congrArg abs he
      _  ≤  |identityFeedbackScalar v u|+
          |sourceScalar v ((P-(offdiagGram v)⁻¹)*ᵥ(C*ᵥu))| := abs_add_le _ _
      _  ≤  _ := add_le_add hFeedback ht
  have hsig : |sig|  ≤  (16*SourceCoordinate.Scalar.sourceRadiusConstant+
      originalIdentityFeedbackConstant+9*SourceEnergy.FourthScalar.sourceRadiusConstant)*e := by
    calc
      _  ≤  |a*S|+|F| := by
        simpa only [sig,sub_zero,zero_sub,abs_neg] using (abs_sub_le (a*S) 0 F)
      _  ≤  (16*SourceCoordinate.Scalar.sourceRadiusConstant)*e+
          (originalIdentityFeedbackConstant*e+
            (9*SourceEnergy.FourthScalar.sourceRadiusConstant)*e) := add_le_add haS hF
      _ = _ := by ring
  have hdiag : QFBound (Matrix.diagonal u)
      ((4*SourceCoordinate.Scalar.sourceRadiusConstant)*e) := by
    apply hCoord.mono
    change 4*r  ≤  (4*SourceCoordinate.Scalar.sourceRadiusConstant)*e
    exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ)  ≤  4)).trans_eq (by ring)
  have hscalar : QFBound (sig • projPerp v (1 : Mat d))
      (64*((16*SourceCoordinate.Scalar.sourceRadiusConstant+
        originalIdentityFeedbackConstant+9*SourceEnergy.FourthScalar.sourceRadiusConstant)*e)) := by
    apply (hPI.smul sig).mono
    exact (mul_le_mul_of_nonneg_right hsig (by norm_num : (0 : ℝ)  ≤  64)).trans_eq (by ring)
  have hsource : sourceScalar v (P*ᵥconstraintMap v (evaluateFramed v H))=S := by
    change (sampleNormVector v ⬝ᵥ (P*ᵥconstraintMap v (evaluateFramed v H)))/(d : ℝ)=
      (d : ℝ)⁻¹*(sampleNormVector v ⬝ᵥ (P*ᵥconstraintMap v (evaluateFramed v H)))
    simp only [div_eq_mul_inv]
    ring
  have hsig_eq :
      (a*(sampleNormVector v ⬝ᵥ (P*ᵥconstraintMap v (evaluateFramed v H)))-
        sampleNormVector v ⬝ᵥ (P*ᵥ(C*ᵥu)))/(d : ℝ)=sig := by
    dsimp only [sig,F]
    rw [←hsource]
    simp only [sourceScalar_apply,sub_div,mul_div_assoc]
  have heq : polynomialSourceSurrogate v γ p (evaluateFramed v H)+
      offdiagLift v (P*ᵥ(C*ᵥu))=
      Matrix.diagonal u+sig • projPerp v (1 : Mat d) := by
    change sourceSurrogate v a P (evaluateFramed v H)+offdiagLift v (P*ᵥ(C*ᵥu))=_
    rw [sourceSurrogate_explicit]
    change (Matrix.diagonal u-offdiagLift v (P*ᵥ(C*ᵥu))+
      ((a*(sampleNormVector v ⬝ᵥ (P*ᵥconstraintMap v (evaluateFramed v H)))-
        sampleNormVector v ⬝ᵥ (P*ᵥ(C*ᵥu)))/(d : ℝ)) • projPerp v (1 : Mat d))+
      offdiagLift v (P*ᵥ(C*ᵥu))=_
    rw [hsig_eq]
    abel
  change QFBound (polynomialSourceSurrogate v γ p (evaluateFramed v H)+
    offdiagLift v (P*ᵥ(C*ᵥu))) (polynomialSourceDiagonalScalarConstant*e)
  rw [heq]
  apply (hdiag.add hscalar).mono
  exact le_of_eq (by unfold polynomialSourceDiagonalScalarConstant;ring)

end EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget

end

/-! ## `source_diagonal_scalar_probability` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget
open GramRankOne MPInverse ProperRecursion OriginalEstimatesProof Quantitative
open NonrootSourceSurrogate SourceEnergy.Probability SourceEnergy.Combination
open ProjectedIdentityFeedback VerticalRootPairGramWick.FreeInterval

/-- The SAME source response and polynomial appear on both sides of the
retained lift. Its whole norm is not discarded in the scalar estimate. -/
noncomputable def polynomialSourceRetainedLift {d m : ℕ} (H : FramedCombination)
    (p : Polynomial ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((aeval (offdiagGram v) p)*ᵥ
    (traceFreeDiagonalCoordinates v*ᵥcombinationVector H p v))

/-- A real joint bound for the complete diagonal and PI channels, with
the actual retained lift present and the true fixed T-2 energy radius.
The scalar/coordinate prefix union and feedback prefix union are already
funded; this proof adds only ONE fixed energy event. -/
theorem eventually_polynomialSource_diagonal_scalar_failure_le
    (ε κ : ℝ) (hκ : 1280  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧ ‖H2Covariance.h2Gram v‖  ≤  2 ∧
        QFBound (projPerp v (1 : Mat d)) 64 ∧ ¬QFBound
          (polynomialSourceSurrogate v γ
              (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) (evaluateFramed v H)+
            polynomialSourceRetainedLift H
              (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v)
          (polynomialSourceDiagonalScalarConstant*
            rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A)}  ≤ 
        ENNReal.ofReal (131/(4096*(d : ℝ)^2)) := by
  have hκ0 : 0  ≤  κ := by linarith
  filter_upwards [SourceScalar.Probability.eventually_original_scalar_coordinate_prefix_failure_le ε κ hκ0,
    eventually_combination_inverseEnergy_failure_le κ hκ0,
    eventually_originalSource_identityFeedback_all_prefix_failure_le ε κ hκ0,
    eventually_inverse_sub_two_norm_le_inverse_square κ hκ,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (2 : ℕ)]
    with d hpairFail henergyFail hfeedbackFail happ ho hd H N Dv A hH hsize hL1 hbudget
  intro m γ hm hcal hγ0 hγ1
  let T:=mpLongInverseCap κ d N
  let L:=T-2
  let p:=mpInversePolynomial γ L
  let q:=sharpenedTraceOrder ε d
  let B:=originalSourceEnergyRadius A Dv
  let r:=4*SourceScalar.Combination.scalarMomentRadius d q Dv A
  let noise:=rawRootPairOriginalNoise d q N Dv A
  let E : Set (Fin m → Fin d → ℝ):={v | ∃M  ≤  T,
    r < |SourceScalar.Combination.normalizedNoneScalar H (mpInversePolynomial γ M) v| ∨
    ¬QFBound (SourceCoordinate.Combination.coordinateDiagonal H (mpInversePolynomial γ M) v) r}
  let F : Set (Fin m → Fin d → ℝ):={v | 9*B^2 < combinationEnergy H p v}
  let J : Set (Fin m → Fin d → ℝ):={v |
    QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
    ‖H2Covariance.h2Gram v‖  ≤  2 ∧ ∃M  ≤  T,
      originalIdentityFeedbackConstant*noise <
        |identityFeedbackScalar v (combinationVector H (mpInversePolynomial γ M) v)|}
  have hA : 0  ≤  A:=(finiteCoefficientL1_nonneg H).trans hL1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0:=hdpos.ne'
  have hmBound : m  ≤  d^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2  ≤  1 := by linarith only [hcal,hγ1]
    have hh:=(div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    have hmr : (m : ℝ)  ≤  (d : ℝ)^2 := by simpa only [one_mul] using hh
    exact_mod_cast hmr
  have hL : L  ≤  mpLongInverseCap κ d N:=Nat.sub_le _ _
  have hE : gaussianSample d m E  ≤  ENNReal.ofReal (1/(2048*(d : ℝ)^2)):=
    hpairFail H N Dv A hH hsize hL1 hbudget m γ hm hcal hγ0 hγ1
  have hF : gaussianSample d m F  ≤  ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096):=
    henergyFail H N Dv L A hH hsize hL1 hbudget hL m γ hm hcal hγ0 hγ1
  have hJ : gaussianSample d m J  ≤  ENNReal.ofReal (1/(32*(d : ℝ)^2)):=
    hfeedbackFail H N Dv A hH hsize hL1 hbudget m γ hm hcal hγ0 hγ1
  have hsub : {v : Fin m → Fin d → ℝ |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖  ≤  2 ∧ QFBound (projPerp v (1 : Mat d)) 64 ∧
      ¬QFBound (polynomialSourceSurrogate v γ p (evaluateFramed v H)+
        polynomialSourceRetainedLift H p v) (polynomialSourceDiagonalScalarConstant*noise)} ⊆
      E ∪ (F ∪ J) := by
    rintro v ⟨hG,hH2,hPI,hbad⟩
    by_cases he : v∈E
    · exact Or.inl he
    · by_cases hf : v∈F
      · exact Or.inr (Or.inl hf)
      · by_cases hj : v∈J
        · exact Or.inr (Or.inr hj)
        · have hs : |SourceScalar.Combination.normalizedNoneScalar H p v|  ≤  r := by
            apply le_of_not_gt
            intro hh
            exact he ⟨L,hL,Or.inl hh⟩
          have hc : QFBound (SourceCoordinate.Combination.coordinateDiagonal H p v) r := by
            by_contra hh
            exact he ⟨L,hL,Or.inr hh⟩
          have hen : combinationEnergy H p v  ≤  9*B^2:=le_of_not_gt hf
          have hfb : |identityFeedbackScalar v (combinationVector H p v)|  ≤ 
              originalIdentityFeedbackConstant*noise := by
            apply le_of_not_gt
            intro hh
            exact hj ⟨hG,hH2,L,hL,hh⟩
          have hh:=polynomialSource_diagonal_scalar_qfBound_of_good_events
            (A:=A) (κ:=κ) (γ:=γ) d m N Dv q hd hmBound ho.2.1 H hA v hγ0 hγ1 hH2 hPI
            (happ m N γ v hγ0 hγ1 hG) hen hs hc hfb
          exfalso
          apply hbad
          simpa only [polynomialSourceRetainedLift,combinationVector] using hh
  calc
    _  ≤  _ := (measure_mono hsub).trans (measure_union_le _ _)
    _  ≤  ENNReal.ofReal (1/(2048*(d : ℝ)^2))+
        (ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096)+ENNReal.ofReal (1/(32*(d : ℝ)^2))) :=
      add_le_add hE ((measure_union_le _ _).trans (add_le_add hF hJ))
    _ = _ := by
      rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ)  ≤  (d : ℝ)^(-2 : ℤ)/4096) (by positivity),
        ←ENNReal.ofReal_add (by positivity : (0 : ℝ)  ≤  1/(2048*(d : ℝ)^2)) (by positivity)]
      congr 1
      rw [_root_.zpow_neg,_root_.zpow_ofNat]
      field_simp [hd0]
      ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget

end
