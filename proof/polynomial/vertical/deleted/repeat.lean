import proof.polynomial.vertical.schur.kernel_step
import proof.polynomial.vertical.column.response
import proof.polynomial.vertical.deleted.zeroth_witness
import proof.polynomial.vertical.rsc.lead_transport
import proof.polynomial.vertical.leading

/-!
# Repeat

This module collects the following parts, each in its own section:

- `transport`: A common Gram polynomial for the coupled off-diagonal correction
- `zeroth`: The actual zeroth outer Jacobi term of the row-deleted inverse is small
- `coordinate_energy`: The genuine deleted coordinates have polynomial total squared energy
- `repeat`: The repeated-test contribution in the first outer Gram mode
-/

/-! ## `transport` -/

section

/-! # A common Gram polynomial for the coupled off-diagonal correction -/
open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect VerticalLongNormalOccupied InitialSourceDerivative
  CompressedLiftGram PolynomialDiagonal ProjectedIdentityRotation GramRankOne MPInverse
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def deletedWeight {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun r => MvPolynomial.eval (fun x => v x.1 x.2) (signedDeletedCoordinates H (T d) r)

theorem deleted_polynomial_difference {d m : ℕ} (hd : 1≤ d) (hm : m≤ d^2) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {γ R : ℝ} (hγ : 1/4≤γ) (hu : γ≤3/4)
    (hG : feedbackWindow γ v) (p : ℝ[X]) (hp : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖ ≤ ((d:ℝ)⁻¹)^2)
    (hR : 0≤ R) (hz : ∀r,|deletedWeight H v r|≤3*R) :
    QFBound (coordinateInverse v (signedDeletedCoordinates H (T d)) -
      offdiagLift v (aeval (offdiagGram v) p *ᵥ deletedWeight H v)) ((6/(d:ℝ))*R) := by
  let E := (offdiagGram v)⁻¹-aeval (offdiagGram v) p
  let z := deletedWeight H v
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hz0 : 0≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  have hz2 : z ⬝ᵥ z ≤ (d:ℝ)^2*(3*R)^2 := by
    change (∑r, z r*z r)≤_
    calc
      _ ≤ ∑ _ : Fin m, (3*R)^2 := Finset.sum_le_sum fun r _ => by
        simpa only [←sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hz r) 2
      _ ≤ _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];gcongr;exact_mod_cast hm
  have he : coordinateInverse v (signedDeletedCoordinates H (T d)) -
      offdiagLift v (aeval (offdiagGram v) p *ᵥ deletedWeight H v)= offdiagLift v (E *ᵥ z) := by
    change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ z)-_=_
    rw [←map_sub,Matrix.sub_mulVec]
  rw [he]
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm _ _) (by positivity)
  apply (offdiagLift_mulVec_frob_le_of_mp_window v hγ hu hG E z).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by norm_num)) hz2 hz0 (by positivity)).trans_eq
  field_simp
  ring

theorem deleted_polynomial_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hz : DeletedCoordinateEstimate m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := horizontalSource c d
      let p := verticalDiagonalPolynomial (d:=d) (aspect d (m d))
      QFBound (coordinateInverse v (signedDeletedCoordinates H (T d)) -
        offdiagLift v (aeval (offdiagGram v) p *ᵥ deletedWeight H v)) ((6/(d:ℝ))*finiteForcingRadius d)) := by
  apply ((feedback_source_gates c ha hc hv).and hz).mono
  filter_upwards [ha.aspect_range,SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),
    eventually_ge_atTop (1:ℕ),feedback_dimensions ha] with d hg hp hd hdim v h
  exact deleted_polynomial_difference hd hdim.2.1 _ v hg.1 hg.2 h.1.1 _
    (by simpa only [verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (m d) 0 _ v hg.1 hg.2 h.1.1)
    (by unfold finiteForcingRadius;positivity) h.2

/-- The leading Schur response and the propagated row-deleted field at the original sample. -/
noncomputable def verticalPolynomialConstraint {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let a := (1-γ)⁻¹
  let p := verticalDiagonalPolynomial (d:=d) γ
  let P := aeval (offdiagGram v) p
  let u := directTrialPin H γ v
  let z := deletedWeight H v
  a • verticalTraceFreePart ((1-γ) • trialSchurResponse v p u - offdiagLift v ((P-1) *ᵥ z))

theorem leading_sub_polynomial {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    let a := (1-γ)⁻¹
    let p := verticalDiagonalPolynomial (d:=d) γ
    verticalLeadingConstraintRemainder v γ H-verticalPolynomialConstraint v γ H =
      verticalTraceFreePart (leadingDerivativeReceiver H v -
        a • (coordinateInverse v (signedDeletedCoordinates H (T d)) -
          offdiagLift v (aeval (offdiagGram v) p *ᵥ deletedWeight H v)) -
        a • offdiagLift v (deletedWeight H v) +
        a • (diagonal (trialCoordinates v γ p (directSourceWeight H p v))-restoredTrialDiagonal v γ H) +
        a • (trialSchurResponse v p (trialCoordinates v γ p (directSourceWeight H p v))-
          (1-γ) • trialSchurResponse v p (directTrialPin H γ v))) -
      (a*propagatedCreationMean H v p) • traceFreeIdentity v := by
  intro a p
  unfold verticalLeadingConstraintRemainder verticalPolynomialConstraint
  have hId : verticalTraceFreePart (projPerp v (1:Mat d))=traceFreeIdentity v := rfl
  have hs (b : ℝ) (X : Mat d) : verticalTraceFreePart (b • X)=b • verticalTraceFreePart X := by
    simp only [verticalTraceFreePart,Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc]
  rw [←hs,←verticalTraceFreePart_sub,←hId,←hs,←verticalTraceFreePart_sub]
  congr 1
  simp only [trialWeights,trialSchurResponse,Matrix.sub_mulVec,Matrix.one_mulVec,map_sub,
    smul_sub,smul_add,smul_smul]
  dsimp only [a,p]
  module

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `zeroth` -/

section

/-! # The actual zeroth outer Jacobi term of the row-deleted inverse is small -/
open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.RadialCoefficientTransfer VerticalLongNormalOccupied
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem deleted_zeroth_difference_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : RowStat d (m d)) =>
      ‖zerothDifference (horizontalSource c d) (T d) v‖≤ finiteForcingRadius d) := by
  obtain ⟨A,hA,hE⟩ := zeroth_difference_witness_energy c ha hc hv
  have hlim := (polynomialDegree.pow_div_dimension 52 (t:=1/2) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [←Real.sqrt_eq_rpow] at hlim
  have hrate := hlim.const_mul A
  rw [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [hE,polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hE hk
  let X := zerothDifference (m:=m d) (d:=d) (horizontalSource c d) (T d)
  let ρ := finiteForcingRadius d
  have hk0 : 0<(K d:ℝ) := by exact_mod_cast (by omega : 0< K d)
  have hρ : 0<ρ := by change 0<1/(K d:ℝ)^4;positivity
  have hi := integrable_polynomial_matrix_norm_pow X (difference_poly _ _) 2
  apply ((hi.div_const (ρ^2)).measure_le_integral (.of_forall fun v => div_nonneg (sq_nonneg _) (sq_nonneg ρ)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hE (sq_nonneg ρ)).trans_eq
    change (A*(K d:ℝ)^44/Real.sqrt d)/(1/(K d:ℝ)^4)^2=A*((K d:ℝ)^52/Real.sqrt d)
    field_simp
  · intro v hv
    change ¬‖X v‖≤ρ at hv
    exact (one_le_div (sq_pos_of_pos hρ)).mpr (pow_le_pow_left₀ hρ.le (lt_of_not_ge hv).le 2)

/-- On the original Gaussian sample the identity term of the Gram polynomial
applied to all true row-deleted measurements has radius two times K⁻⁴. -/
theorem deleted_zeroth_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : RowStat d (m d)) =>
      QFBound (offdiagLift v (deletedWeight (horizontalSource c d) v)) (2*finiteForcingRadius d)) := by
  have hC : GaussianSampleGood (fun d (v : RowStat d (m d)) => QFBound
    (signedCreatedField (horizontalSource c d) v (T d)) (finiteForcingRadius d)) := signed_created_probability c ha hc hv
  apply ((deleted_zeroth_difference_probability c ha hc hv).and hC).mono
  filter_upwards [ha.aspect_range] with d hg v h
  let H := horizontalSource c d
  let X := rawDeletedLift H (T d) v
  let C := signedCreatedField H v (T d)
  let γ := aspect d (m d)
  have hγ : 0≤γ := by dsimp only [γ,aspect];positivity
  have hu : γ≤1 := hg.2.trans (by norm_num)
  have hR : 0≤ finiteForcingRadius d := by unfold finiteForcingRadius;positivity
  have hD : QFBound (X-γ • C) (finiteForcingRadius d) :=
    qfBound_of_symmetric_operatorNorm ((offdiagLift_isSymm v _).sub ((signedCreated_symm _ _ _).smul γ)) h.1
  have hS := hD.add (h.2.smul γ)
  change QFBound X _
  have hX : X-γ • C+γ • C=X := sub_add_cancel _ _
  rw [←hX]
  apply hS.mono
  rw [abs_of_nonneg hγ]
  linarith only [mul_le_mul_of_nonneg_right hu hR]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `coordinate_energy` -/

section

/-! # The genuine deleted coordinates have polynomial total squared energy -/
open Matrix MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion FreshQuadraticGate OriginalEstimatesProof MPInsertion.GaussianIBP
  GaussianMehler Quantitative.polynomialWitness
variable {d n : ℕ}

theorem deleted_coordinate_square_sum (H : FramedCombination) (hH : H∈horizontalSpace) (L : ℕ) :
    let Y := fun w : RowStat d n => evalPolyMatrix (fun x => w x.1 x.2) (signedExclusivePolynomial H L)
    let z := fun v : RowStat d (n+1) => fun r => MvPolynomial.eval (fun x => v x.1 x.2) (signedDeletedCoordinates H L r)
    (∫v,∑r,(z v r)^2 ∂gaussianSample d (n+1)) =
      ((n+1:ℝ)*(2/(d:ℝ)^2))*(∫w,frobInner (Y w) (Y w) ∂gaussianSample d n) := by
  intro Y z
  have py : polyEntries Y := fun _ _ => ⟨_,fun _ => rfl⟩
  have hz (r : Fin (n+1)) := (show IsPolyFn (fun v => z v r) from ⟨_,fun _ => rfl⟩).pow 2
  have he (r : Fin (n+1)) (v : RowStat d (n+1)) : z v r=freshQuadratic Y r v := signed_deleted_eval H L v r
  have hs (w) : (Y w).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [Y,evalPolyMatrix_apply,signedExclusivePolynomial,exclusiveStemPolynomial,exclusiveSource,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,map_sum,map_add,MvPolynomial.smul_eval]
    simp only [add_comm]
  have ht (w) : (Y w).trace=0 := by
    simp only [Y,Matrix.trace,Matrix.diag,evalPolyMatrix_apply,signed_exclusive_diag _ hH,map_zero,Finset.sum_const_zero]
  rw [integral_finsetSum _ (fun r _ => (hz r).integrable)]
  have hM (r : Fin (n+1)) := deleted_quadratic_energy Y (continuous_polynomial_matrix Y py).measurable hs ht r
    (show Integrable (fun v => (freshQuadratic Y r v)^2) _ from by simpa only [←he] using (hz r).integrable)
  simp_rw [he,hM]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,mul_assoc]

theorem signed_as_weighted (H : FramedCombination) (T : ℕ) :
    signedExclusivePolynomial (d:=d) (m:=n) H T=weightedExclusivePolynomial (fun j _ => -(-1:ℝ)^j) H T := by
  simp only [signedExclusivePolynomial,exclusiveStemPolynomial,weightedExclusivePolynomial,Finset.smul_sum]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold.VerticalLong.SingleHitDefect
  MPInsertion.GaussianIBP
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem deleted_vector_witness_energy {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d)) (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,(∫v : RowStat d (m d),∑r,(deletedWeight (horizontalSource c d) v r)^2
      ∂gaussianSample d (m d)) ≤ A*(K d:ℝ)^44 := by
  obtain ⟨A,hA,hE⟩ := weighted_exclusive_witness_energy c ha hc hv
  refine ⟨A,hA,?_⟩
  filter_upwards [hE,ha.aspect_range,hc] with d he hg h1
  let V := 3*((12*K d+2)*polynomialWitness.size d)+1
  let W := (V+T d+2:ℝ)
  let H := horizontalSource c d
  have hH : H∈horizontalSpace :=
    properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  have hbound (n : ℕ) (hn : n ≤ m d) := he n hn (fun j _ => -(-1:ℝ)^j) (by
    intro j _ s _
    simp only [abs_neg,abs_pow,abs_one,one_pow]
    change 1≤4*W
    dsimp only [W]
    linarith only [Nat.cast_nonneg (α:=ℝ) V,Nat.cast_nonneg (α:=ℝ) (T d)])
  generalize hmd : m d=M at hg hbound ⊢
  cases M with
  | zero => simp;positivity
  | succ n =>
    have h := deleted_coordinate_square_sum (d:=d) (n:=n) H hH (T d)
    have hγ : (n+1:ℝ)*(2/(d:ℝ)^2)≤1 := by
      unfold aspect at hg
      push_cast at hg
      rw [←mul_div_assoc,mul_comm (n+1:ℝ) 2]
      exact hg.2.trans (by norm_num)
    apply h.le.trans
    apply mul_le_of_le_one_left (integral_nonneg fun _ => frobInner_self_nonneg _) hγ |>.trans
    simpa only [signed_as_weighted] using hbound n (Nat.le_succ n)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `repeat` -/

section

/-! # The repeated-test contribution in the first outer Gram mode -/
open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold.VerticalLong.SingleHitDefect
  CompressedLiftGram MPInsertion.GaussianIBP
local notation "K" => polynomialDegree

theorem deleted_vector_energy_good {m : ℕ → ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d)) (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : RowStat d (m d)) => ∑r,(deletedWeight (horizontalSource c d) v r)^2≤(d:ℝ)^(1/3:ℝ)) := by
  obtain ⟨A,hA,hE⟩ := deleted_vector_witness_energy c ha hc hv
  have ht := (polynomialDegree.pow_div_dimension 44 (t:=1/3) (by norm_num)).trans_tendsto (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hr := ht.const_mul A
  rw [mul_zero] at hr
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr)
  filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with d hE hd
  let u := (d:ℝ)^(1/3:ℝ)
  let z := deletedWeight (m:=m d) (d:=d) (horizontalSource c d)
  have hu : 0< u := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have hz (r : Fin (m d)) : IsPolyFn (fun v => z v r) := ⟨_,fun _ => rfl⟩
  have hi := integrable_finsetSum Finset.univ (fun r _ => ((hz r).pow 2).integrable)
  apply ((hi.div_const u).measure_le_integral (.of_forall fun v => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hu.le) ?_).trans
  · rw [integral_div]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hE hu.le).trans_eq (by ring))
  · intro v h
    exact (one_le_div hu).mpr (lt_of_not_ge h).le

noncomputable def deletedRepeat {d m : ℕ} (H : FramedCombination) (v : RowStat d m) : Mat d :=
  offdiagLift v (fun r => offdiagGram v r r*deletedWeight H v r)

theorem repeat_sub_identity {d m : ℕ} (H : FramedCombination) (v : RowStat d m) :
    deletedRepeat H v-offdiagLift v (deletedWeight H v)=
      offdiagLift v (fun r => (offdiagGram v r r-1)*deletedWeight H v r) := by
  rw [deletedRepeat,←map_sub]
  congr 1
  funext r
  simp only [Pi.sub_apply,sub_mul,one_mul]

theorem deleted_repeat_difference_probability {m : ℕ → ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d)) (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : RowStat d (m d)) => QFBound (deletedRepeat (horizontalSource c d) v-
      offdiagLift v (deletedWeight (horizontalSource c d) v)) (finiteForcingRadius d)) := by
  have hw : GaussianSampleGood (fun d (v : RowStat d (m d)) => feedbackWindow (aspect d (m d)) v) :=
    (feedback_source_gates c ha hc hv).mono (.of_forall fun _ _ h => h.1)
  have hr := (polynomialDegree.pow_div_dimension 8 (t:=1/3) (by norm_num)).trans_tendsto (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  apply ((hw.and (self_gram_diagonal_good ha)).and (deleted_vector_energy_good c ha hc hv)).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    hr.eventually_le_const (by norm_num : (0:ℝ)<1/100)] with d hg hd hk hsmall v h
  let H := horizontalSource c d
  let z := deletedWeight H v
  let u := (d:ℝ)^(1/3:ℝ)
  have hu : 0< u := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have hk0 : 0<(K d:ℝ) := by exact_mod_cast (by omega : 0< K d)
  rw [repeat_sub_identity]
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm v _) (by unfold finiteForcingRadius;positivity)
  apply (offdiagLift_frob_le_of_mp_window v hg.1 hg.2 h.1.1 _).trans
  have hz (r : Fin (m d)) : ((offdiagGram v r r-1)*z r)^2≤(5*u⁻¹)^2*(z r)^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.1.2 r) 2
  simp only [dotProduct,←pow_two]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => hz r)) (by norm_num : (0:ℝ)≤4)).trans
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)) (by norm_num : (0:ℝ)≤4)).trans
  change 4*((5*u⁻¹)^2*u) ≤ (1/(K d:ℝ)^4)^2
  change (K d:ℝ)^8 / u ≤ 1/100 at hsmall
  have hh := (div_le_iff₀ hu).mp hsmall
  field_simp
  linarith only [hh]

/-- The term in G whose outer row repeats the measured row is small
before applying any additional Gram power. -/
theorem deleted_repeat_probability {m : ℕ → ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d)) (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : RowStat d (m d)) => QFBound (deletedRepeat (horizontalSource c d) v) (3*finiteForcingRadius d)) := by
  apply ((deleted_repeat_difference_probability c ha hc hv).and (deleted_zeroth_probability c ha hc hv)).mono
  apply Filter.Eventually.of_forall
  intro d v h
  have hh := h.1.add h.2
  rw [sub_add_cancel] at hh
  exact hh.mono (by linarith)

end EllipsoidFitting.Quantitative.polynomialWitness

end
