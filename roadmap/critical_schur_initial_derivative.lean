import roadmap.critical_schur_native_self
import roadmap.critical_schur_normal_occupied
import graph.vertical.initial.derivative.source_moment
import graph.original.estimates

open MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  VerticalLongNormalOccupied GaussianPolynomialEnergy MPInsertion.GaussianIBP
  VerticalRootPairWick.OriginalSourceOpening RemainingScaffold.FreshQuadraticGate
open private evaluated_occupied_shape from roadmap.critical_schur_normal_occupied

/-- Exact single-row quadratic representation of the initial occupied coefficient. -/
theorem occupied_weight_as_deleted_quadratic {d n : ℕ} (τ : FramedShape) (v : Fin (n+1)→ Fin d→ℝ)
    (r : Fin (n+1)) :
    sourceOccupiedSampleWeight τ v r =
      constraintMap v (τ.toShape.matrix v-τ.toShape.matrix (deleteRow r v)) r := by
  rw [←sourceOccupiedPolynomial_eval,←sourceConstraintRow_occupied,sourceConstraintRow_eval]
  exact congrArg (fun A : Mat d => constraintMap v A r) (Matrix.ext (fun i j => evaluated_occupied_shape τ r v i j))

/-- The two signed components of the initial occupied forcing add to the literal
self-measurement of the matrix increment on deletion of the measured row. -/
theorem initial_derivative_coordinate {d n : ℕ} (H : FramedCombination) (v : Fin (n+1)→ Fin d→ℝ) (r : Fin (n+1)) :
    sourceDerivativeInitialCoordinates H v r =
      signedNormalOccupiedSampleWeight H v r -
      v r ⬝ᵥ ((evaluateFramed v H-evaluateFramed (deleteRow r v) H) *ᵥ v r) := by
  have he (τ : FramedShape) : constraintMap v (τ.toShape.matrix v-τ.toShape.matrix (deleteRow r v)) r =
      normalOccupiedSampleWeight τ v r+sourceDerivativeWeight τ v r := by
    rw [←occupied_weight_as_deleted_quadratic,sourceOccupiedWeight_eq_normal_add_derivatives]
    rfl
  have hsum : constraintMap v (evaluateFramed v H-evaluateFramed (deleteRow r v) H) =
      ∑τ∈H.support, H τ • constraintMap v (τ.toShape.matrix v-τ.toShape.matrix (deleteRow r v)) := by
    simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,map_sub,map_sum,map_smul,
      smul_sub,Finset.sum_sub_distrib]
  change sourceDerivativeInitialCoordinates H v r =
    signedNormalOccupiedSampleWeight H v r-constraintMap v (evaluateFramed v H-evaluateFramed (deleteRow r v) H) r
  simp only [hsum,Finset.sum_apply,Pi.smul_apply,he,sourceDerivativeInitialCoordinates,Pi.neg_apply,
    signedNormalWeight_eq_sum,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  abel

private theorem native_row_quad_poly {d n : ℕ} (H : FramedCombination) (i : Fin (n+1)) :
    IsPolyFn (fun v : Fin (n+1)→ Fin d→ℝ => v i ⬝ᵥ ((evaluateFramed v H-evaluateFramed (deleteRow i v) H) *ᵥ v i)) := by
  have hx (j k : Fin d) : IsPolyFn (fun v : Fin (n+1)→ Fin d→ℝ => (evaluateFramed v H-evaluateFramed (deleteRow i v) H) j k) := by
    obtain ⟨p,hp⟩ := evaluateFramed_isPolyFn (d:=d) (m:=n) H j k
    have hz : IsPolyFn fun v : Fin (n+1)→ Fin d→ℝ => evaluateFramed (deleteRow i v) H j k := by
      refine ⟨MvPolynomial.rename (fun z : Fin n × Fin d => (i.succAbove z.1,z.2)) p,fun v => ?_⟩
      rw [hp,MvPolynomial.eval_rename];rfl
    change IsPolyFn (fun v : Fin (n+1)→ Fin d→ℝ => evaluateFramed v H j k-evaluateFramed (deleteRow i v) H j k)
    simpa only [neg_one_mul,sub_eq_add_neg] using (evaluateFramed_isPolyFn H j k).add (hz.smul (-1))
  dsimp only [dotProduct,Matrix.mulVec]
  exact IsPolyFn.sum Finset.univ fun j _ => (IsPolyFn.coord i j).mul (IsPolyFn.sum Finset.univ fun k _ => (hx j k).mul (IsPolyFn.coord i k))

/-- The real initial derivative vector has bounded total second moment under
the calibrated deletion estimate, with all terms on one Gaussian sample. -/
theorem initial_derivative_vector_second {d n : ℕ} (hd : 0< d) (K : ℕ) (f : DerivationTree→₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let D (r : Fin (n+1)) (v : Fin (n+1)→ Fin d→ℝ) := evaluateFramed v H-evaluateFramed (deleteRow r v) H
    (∀r,(∫v,frobInner (D r v) (D r v) ∂gaussianSample d (n+1)) ≤ 4800000000*d/((n+1:ℕ):ℝ)) →
    (∫v,sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v ∂gaussianSample d (n+1))
       ≤ 2707200000000 := by
  intro H D hc
  let P (r : Fin (n+1)) (v : Fin (n+1)→ Fin d→ℝ) := v r ⬝ᵥ (D r v *ᵥ v r)
  let N (r : Fin (n+1)) (v : Fin (n+1)→ Fin d→ℝ) := signedNormalOccupiedSampleWeight H v r
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hH := properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients K) (12*K+2) f hf
  have hrow := fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ)
  have hq (r : Fin (n+1)) : (∫v,(P r v)^2 ∂gaussianSample d (n+1)) ≤ 1209600000000/((n+1:ℕ):ℝ) := by
    apply (mul_le_mul_iff_right₀ hd').mp
    apply (ChainEnergy.native_self_quadratic_joint hd r f K).trans
    exact (mul_le_mul_of_nonneg_left (hc r) (by norm_num : (0:ℝ)≤252)).trans_eq (by ring)
  have hsum : (∫v,∑r,(P r v)^2 ∂gaussianSample d (n+1)) ≤ 1209600000000 := by
    rw [integral_finsetSum _ fun r _ => ((native_row_quad_poly H r).pow 2).integrable]
    exact (Finset.sum_le_sum (s:=Finset.univ) fun r _ => hq r).trans_eq (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp)
  have hnorm := normal_occupied_vector_second hd H hrow hc
  have hF : Integrable (fun v : Fin (n+1)→ Fin d→ℝ => ∑r,(P r v)^2) (gaussianSample d (n+1)) :=
    integrable_finsetSum _ fun r _=>((native_row_quad_poly H r).pow 2).integrable
  let NS (v : Fin (n+1)→ Fin d→ℝ) := signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v
  have hN : Integrable NS (gaussianSample d (n+1)) := by simpa only [pow_one] using integrable_signedNormalOccupied_energy_pow (d:=d) (m:=n+1) H 1
  apply (integral_mono_of_nonneg (.of_forall fun v => vector_energy_nonneg (sourceDerivativeInitialCoordinates H v))
    ((hN.add hF).const_mul 2) ?_).trans
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hN hF]
    have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
    have hsmall : 144000000000/(d:ℝ)≤144000000000 := div_le_self (by norm_num) hd1
    change (∫v,NS v ∂gaussianSample d (n+1))≤_ at hnorm
    linarith only [hnorm.trans hsmall,hsum]
  · refine .of_forall fun v => ?_
    change (∑r,sourceDerivativeInitialCoordinates H v r * sourceDerivativeInitialCoordinates H v r) ≤
      2*((∑r,N r v*N r v)+∑r,(P r v)^2)
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [initial_derivative_coordinate]
    change (N r v-P r v)*(N r v-P r v)≤_
    nlinarith [sq_nonneg (N r v+P r v)]

end EllipsoidFitting.Roadmap.VerticalPolynomial
