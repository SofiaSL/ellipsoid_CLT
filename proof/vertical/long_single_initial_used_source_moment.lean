import proof.vertical.long_single_initial_inverse_reduction
import proof.vertical.long_single
import graph.radial.gaussian
import proof.vertical.long_single_initial_root_moment
import graph.vertical.fresh.coordinate
import proof.vertical.long_single_initial_split_mp_norm
import proof.vertical.initial_used_column
import graph.vertical.used.boundary_source_transport
import graph.vertical.used.boundary

/-!
# Long single initial used source moment

This module collects the following parts, each in its own section:

- `long_single_initial_radial_correction`
- `long_single_initial_signed_ward`
- `long_single_initial_used_response`
- `long_single_initial_used_source`
- `long_single_initial_used_source_moment`
-/

/-! ## `long_single_initial_radial_correction` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion VerticalLongNormalOccupied CompressedLiftGram
  MPInsertion.GaussianIBP RadialGaussianStein
variable {d m : ℕ}

/-- The actual correction left after the centered fresh radial field is
removed from the initial inverse residual. The source derivative, literal
used-column response, and true inverse insertion retain their joint signs. -/
noncomputable def initialInverseCorrection (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹*ᵥsourceDerivativeInitialCoordinates H v)-
    (∑r : Fin m,(∑τ∈H.support,H τ*(2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
      rootInitialUsedColumnCoordinates τ v r) • inverseCoordinateReceiver v r)+
    offdiagLift v ((offdiagGram v)⁻¹*ᵥ
      ((traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*ᵥ
        ((offdiagGram v)⁻¹*ᵥconstraintMap v (evaluateFramed v H))))

/-- Exact decomposition into the averaged fresh radial field and one
combined correction. No MP, source bound, or invertibility gate is needed. -/
theorem initialInverseResidual_eq_radial_add_correction (hd : d ≠ 0)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    initialInverseResidual H v =
      (∑r : Fin m,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r)+
        initialInverseCorrection H v := by
  simp only [initialInverseResidual, initialJointCoordinates, Matrix.mulVec_add, map_add]
  rw [root_inverse_response_eq_radial_sum_sub_used hd H v]
  simp only [initialInverseCorrection, sqRadius]
  abel

/-- Bounds on the full radial field and the combined correction directly
bound the actual initial inverse residual, without estimating its three
correction terms separately. -/
theorem qfBound_initialInverseResidual_of_radial_and_correction (hd : d ≠ 0)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {R S : ℝ}
    (hRadial : QFBound
      (∑r : Fin m,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r) R)
    (hCorrection : QFBound (initialInverseCorrection H v) S) :
    QFBound (initialInverseResidual H v) (R+S) := by
  rw [initialInverseResidual_eq_radial_add_correction hd H v]
  exact hRadial.add hCorrection

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `long_single_initial_signed_ward` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  MPInsertion.GaussianIBP WrapTelescope
variable {d m : ℕ}

/-- The wrapped source and original source stay in one signed polynomial. -/
noncomputable def initialSignedSourcePolynomial (H : FramedCombination) :
    Fin d × Fin d → SamplePoly d m := fun ij =>
  framedPolynomial d m (sourceMap H (some 0)) ij.1 ij.2 -
    framedPolynomial d m H ij.1 ij.2

theorem initialDerivativeCoordinatesPolynomial_sub
    (K J : Fin d × Fin d → SamplePoly d m) (r : Fin m) :
    initialDerivativeCoordinatesPolynomial (fun ij => K ij-J ij) r =
      initialDerivativeCoordinatesPolynomial K r-initialDerivativeCoordinatesPolynomial J r := by
  simp only [initialDerivativeCoordinatesPolynomial, map_sub]
  simp_rw [show ∀a b c e : SamplePoly d m, (a-b)+(c-e)=(a+c)-(b+e) by
    intro a b c e; abel]
  rw [Finset.sum_sub_distrib, smul_sub]

/-- Both actual coordinate terms are one creation derivative, before
applying the sample-dependent receiver. -/
theorem initialJointCoordinates_eq_signed_creation_eval (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    initialJointCoordinates H v r = MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (initialDerivativeCoordinatesPolynomial (initialSignedSourcePolynomial H) r) := by
  change initialJointCoordinates H v r = MvPolynomial.eval (fun rc => v rc.1 rc.2)
    (initialDerivativeCoordinatesPolynomial (fun ij =>
      framedPolynomial d m (sourceMap H (some 0)) ij.1 ij.2-
        framedPolynomial d m H ij.1 ij.2) r)
  rw [initialDerivativeCoordinatesPolynomial_sub,map_sub]
  simp only [initialJointCoordinates,Pi.add_apply,
    sourceDerivativeInitialCoordinates_eq_creation_eval H hH v r,
    rootSingleCombinedInitialCoordinates_eq_creation_eval H v r]
  ring

/-- The creation operator moves onto the complete test. This is a global
Gaussian identity and has no spectral-event restriction. -/
theorem expectation_initialDerivativeCoordinatesPolynomial_mul
    (K : Fin d × Fin d → SamplePoly d m) (r : Fin m) (Q : SamplePoly d m) :
    expectation d m (initialDerivativeCoordinatesPolynomial K r*Q) =
      ((d : ℝ)⁻¹)^2 * ∑ij : Fin d × Fin d,
        (expectation d m (MvPolynomial.pderiv (r,ij.2) (K ij)*
          MvPolynomial.pderiv (r,ij.1) Q)+
        expectation d m (MvPolynomial.pderiv (r,ij.1) (K ij)*
          MvPolynomial.pderiv (r,ij.2) Q)) := by
  have hc (i : Fin m × Fin d) (P Q : SamplePoly d m) :
      expectation d m (creationOperator d i P*Q)=
        (d : ℝ)⁻¹*expectation d m (P*MvPolynomial.pderiv i Q) :=
    expectation_creation_mul i P Q
  simp only [initialDerivativeCoordinatesPolynomial,smul_mul_assoc,Finset.sum_mul,
    add_mul,map_smul,map_sum,map_add,smul_eq_mul,hc,←mul_add,←Finset.mul_sum]
  ring

/-- Exact signed initial Ward identity for arbitrary sample-dependent
polynomial receivers. Every derivative acts on the whole receiver/test. -/
theorem integral_initialJointCoordinates_mul_polynomial
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (R : Fin m → SamplePoly d m) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,
      (∑r : Fin m,initialJointCoordinates H v r *
        MvPolynomial.eval (fun rc => v rc.1 rc.2) (R r))*
        MvPolynomial.eval (fun rc => v rc.1 rc.2) Q ∂gaussianSample d m) =
      ((d : ℝ)⁻¹)^2 * ∑r : Fin m,∑ij : Fin d × Fin d,
        (expectation d m (MvPolynomial.pderiv (r,ij.2) (initialSignedSourcePolynomial H ij)*
          MvPolynomial.pderiv (r,ij.1) (R r*Q))+
        expectation d m (MvPolynomial.pderiv (r,ij.1) (initialSignedSourcePolynomial H ij)*
          MvPolynomial.pderiv (r,ij.2) (R r*Q))) := by
  have he : (∫v : Fin m → Fin d → ℝ,
      (∑r : Fin m,initialJointCoordinates H v r *
        MvPolynomial.eval (fun rc => v rc.1 rc.2) (R r))*
        MvPolynomial.eval (fun rc => v rc.1 rc.2) Q ∂gaussianSample d m) =
      expectation d m (∑r : Fin m,
        initialDerivativeCoordinatesPolynomial (initialSignedSourcePolynomial H) r*(R r*Q)) := by
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [initialJointCoordinates_eq_signed_creation_eval H hH,map_sum,map_mul,
      Finset.sum_mul,mul_assoc]
  rw [he,map_sum]
  simp only [expectation_initialDerivativeCoordinatesPolynomial_mul,Finset.mul_sum]

/-- The actual sample-coordinate receiver of an offdiagonal output entry.
It includes the full finite matrix polynomial, with its constant mode. -/
noncomputable def initialCoordinateReceiverPolynomial (p : ℝ[X])
    (ij : Fin d × Fin d) (r : Fin m) : SamplePoly d m :=
  if ij.1=ij.2 then 0 else ∑s : Fin m,
    MvPolynomial.X (s,ij.1)*MvPolynomial.X (s,ij.2)*
      (aeval (offdiagGramPolynomial d m) p) s r

theorem offdiagLift_polynomial_eq_coordinate_receivers (p : ℝ[X])
    (v : Fin m → Fin d → ℝ) (c : Fin m → ℝ) (ij : Fin d × Fin d) :
    CompressedLiftGram.offdiagLift v ((aeval (CompressedLiftGram.offdiagGram v) p)*ᵥc)
      ij.1 ij.2 = ∑r : Fin m,c r*MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (initialCoordinateReceiverPolynomial p ij r) := by
  have he (s r : Fin m) :
      MvPolynomial.eval (fun rc => v rc.1 rc.2) ((aeval (offdiagGramPolynomial d m) p) s r)=
        (aeval (CompressedLiftGram.offdiagGram v) p) s r := by
    have hh := congrArg (fun G : Mat m => G s r)
      (eval_aeval_matrix (offdiagGramPolynomial d m) (fun rc => v rc.1 rc.2) p)
    simpa only [evalPolyMatrix_apply,offdiagGramPolynomial_eval] using hh
  by_cases hij : ij.1=ij.2
  · simp only [CompressedLiftGram.offdiagLift_apply,SeedAlgebra.seedOffDiag,hij,ite_true,
      initialCoordinateReceiverPolynomial,map_zero,mul_zero,Finset.sum_const_zero]
  · simp only [CompressedLiftGram.offdiagLift_apply,SeedAlgebra.seedOffDiag,ite_eq_right hij,
      liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,
      initialCoordinateReceiverPolynomial,map_sum,map_mul,MvPolynomial.eval_X,he,
      Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    ring

/-- The literal common initial prefix has the signed creation Ward above.
The test includes the actual receiver before differentiation. -/
theorem integral_actual_initialPrefix_eq_signed_creation_ward
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (p : ℝ[X])
    (ij : Fin d × Fin d) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,
      aeval (offdiagLiftConstraint v) p
        (sourceDerivativeInitial H v+rootSingleCombinedInitial H v) ij.1 ij.2 *
        MvPolynomial.eval (fun rc => v rc.1 rc.2) Q ∂gaussianSample d m) =
      ((d : ℝ)⁻¹)^2 * ∑r : Fin m,∑ab : Fin d × Fin d,
        (expectation d m (MvPolynomial.pderiv (r,ab.2) (initialSignedSourcePolynomial H ab)*
          MvPolynomial.pderiv (r,ab.1) (initialCoordinateReceiverPolynomial p ij r*Q))+
        expectation d m (MvPolynomial.pderiv (r,ab.1) (initialSignedSourcePolynomial H ab)*
          MvPolynomial.pderiv (r,ab.2) (initialCoordinateReceiverPolynomial p ij r*Q))) := by
  have hpoint (v : Fin m → Fin d → ℝ) :
      aeval (offdiagLiftConstraint v) p
        (sourceDerivativeInitial H v+rootSingleCombinedInitial H v) ij.1 ij.2 =
      ∑r : Fin m,initialJointCoordinates H v r*MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (initialCoordinateReceiverPolynomial p ij r) := by
    rw [initialJointPrefix_eq_offdiagLift,offdiagLift_polynomial_eq_coordinate_receivers]
    rfl
  simp_rw [hpoint]
  exact integral_initialJointCoordinates_mul_polynomial H hH
    (initialCoordinateReceiverPolynomial p ij) Q

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `long_single_initial_used_response` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion VerticalLongNormalOccupied CompressedLiftGram
  MPInsertion.GaussianIBP RadialCoefficientTransfer FreshQuadraticGate
variable {d m : ℕ}

/-- The exact occupied-column coordinates in the initial root, including
the original signed source and natural finite-exclusion factor. -/
noncomputable def initialUsedColumnCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ := fun r =>
  ∑τ∈H.support, H τ * initialRootExclusionWeight d τ *
    rootInitialUsedColumnCoordinates τ v r

noncomputable def initialUsedColumnResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹*ᵥinitialUsedColumnCoordinates H v)

theorem initialUsedColumnResponse_eq_receiver_sum (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    initialUsedColumnResponse H v =
      ∑r : Fin m, (∑τ∈H.support,
        H τ*(2*((d-(τ.interior+2)-1 : ℕ) : ℝ)/(d : ℝ))*
          rootInitialUsedColumnCoordinates τ v r) • inverseCoordinateReceiver v r := by
  rw [initialUsedColumnResponse, ←sum_smul_inverseCoordinateReceiver_eq_lift]
  rfl

theorem initialUsedColumnCoordinates_zero (v : Fin m → Fin d → ℝ) :
    initialUsedColumnCoordinates 0 v = 0 := by
  ext r
  simp [initialUsedColumnCoordinates]

theorem initialUsedColumnResponse_zero (v : Fin m → Fin d → ℝ) :
    initialUsedColumnResponse 0 v = 0 := by
  simp [initialUsedColumnResponse, initialUsedColumnCoordinates_zero]

/-- This is the physical derivative/insertion pair, before subtracting the
literal used-column response. Neither summand is asserted small separately. -/
noncomputable def initialDerivativeInsertion (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹*ᵥsourceDerivativeInitialCoordinates H v) +
    offdiagLift v ((offdiagGram v)⁻¹*ᵥ
      ((traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*ᵥ
        ((offdiagGram v)⁻¹*ᵥconstraintMap v (evaluateFramed v H))))

theorem initialInverseCorrection_eq_derivativeInsertion_sub_used
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    initialInverseCorrection H v =
      initialDerivativeInsertion H v - initialUsedColumnResponse H v := by
  rw [initialUsedColumnResponse_eq_receiver_sum]
  simp only [initialInverseCorrection, initialDerivativeInsertion]
  abel

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `long_single_initial_used_source` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HomogeneousSourceSlices VerticalLongNormalOccupied HorizontalSourceMoments
  FreshBoundaryCovariance FreshBoundaryUsedRows GaussianPolynomialEnergy GaussianMehler
  MPInsertion.GaussianIBP UsedBoundaryMoments FreshQuadraticGate InitialInsertion
variable {d m Dv T : ℕ}

theorem initialRootWeightedSource_squareSlice_isSymm
    (H : FramedCombination) (hH : H∈horizontalSpace) (n : ℕ)
    (v : Fin m → Fin d → ℝ) :
    (evaluateFramed v (framedSquareSlice (initialRootWeightedSource d H) n)).IsSymm := by
  rw [framedSquareSlice_eq_weightedSourceCombination,initialRootWeightedSource,
    weightedSourceCombination_compose,evaluate_weightedSourceCombination]
  apply weightedHorizontalEvaluation_isSymm v _ ?_ H hH
  intro ν μ e
  have hs := Fintype.card_congr e.square
  simp only [Fintype.card_fin] at hs
  change ν.squares=μ.squares at hs
  rw [hs,initialRootExclusionWeight_transposeIso d ν μ e]

/-- The source polynomial is evaluated with its original signed coefficients,
including the exact finite-capacity weight, before any moment bound. -/
theorem usedColumnConstraintPolynomial_eval_weighted
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2)
      (usedColumnConstraintPolynomial r
        (framedPolynomial d m (initialRootWeightedSource d H)))=
      initialUsedColumnCoordinates H v r := by
  have hlin : framedPolynomial d m (initialRootWeightedSource d H)=
      ∑τ∈H.support,(initialRootExclusionWeight d τ*H τ) • τ.toShape.matrixPolynomial d m := by
    simp only [initialRootWeightedSource,weightedSourceCombination,framedPolynomial,
      map_sum,Finsupp.linearCombination_single]
  rw [hlin,map_sum]
  simp only [map_smul,map_sum,MvPolynomial.smul_eval,initialUsedColumnCoordinates]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [usedColumnConstraintPolynomial_eval_source τ
    (InitialWrapHermite.degreeFourRows_of_horizontalShape (horizontalSpace_support hH τ hτ))
    (InitialRootedWick.horizontal_source_regularColumns (horizontalSpace_support hH τ hτ))]
  ring

theorem initialUsedColumnCoordinates_isPolyFn
    (H : FramedCombination) (hH : H∈horizontalSpace) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>initialUsedColumnCoordinates H v r) :=
  ⟨usedColumnConstraintPolynomial r
      (framedPolynomial d m (initialRootWeightedSource d H)),
    fun v=>(usedColumnConstraintPolynomial_eval_weighted H hH v r).symm⟩

theorem initialUsedColumnCoordinates_energy_integrable
    (H : FramedCombination) (hH : H∈horizontalSpace) (q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ=>
      (initialUsedColumnCoordinates H v ⬝ᵥ initialUsedColumnCoordinates H v)^q)
      (gaussianSample d m) := by
  apply IsPolyFn.integrable
  apply IsPolyFn.pow
  exact IsPolyFn.sum Finset.univ (fun r _=>
    (initialUsedColumnCoordinates_isPolyFn H hH r).mul
      (initialUsedColumnCoordinates_isPolyFn H hH r))

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end

/-! ## `long_single_initial_used_source_moment` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HomogeneousSourceSlices VerticalLongNormalOccupied
  FreshBoundaryCovariance FreshBoundaryUsedRows GaussianPolynomialEnergy GaussianMehler
  MPInsertion.GaussianIBP UsedBoundaryMoments FreshQuadraticGate InitialInsertion
  VerticalLong.SingleHitDefect DoubleHitMoments
variable {d m Dv T : ℕ}

private theorem used_source_diagonal_zero (H : FramedCombination) (i : Fin d) :
    framedPolynomial d m H i i=0 := framedPolynomial_diagonal_zero H i

theorem usedColumnMomentNumerator_slice_le {n : ℕ} (hn : n≤ Dv) :
    usedColumnMomentNumerator (4*n) ≤ ((2 : ℝ)^64*(Dv+2 : ℝ)^5)^2 := by
  let W : ℝ := Dv+2
  have hW : 1≤ W := by dsimp [W]; linarith [Nat.cast_nonneg Dv (α:=ℝ)]
  have h4 : (4*n+4 : ℝ)≤4*W := by
    have hnR : (n : ℝ)≤ Dv := by exact_mod_cast hn
    dsimp [W]
    linarith
  have h1 : (4*n+1 : ℝ)≤4*W := by linarith
  have hbase : 512*(4*n+1 : ℝ)^2+1≤8193*W^2 := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤4*n+1) h1 2
    nlinarith [sq_nonneg W]
  change _≤((2 : ℝ)^64*W^5)^2
  unfold usedColumnMomentNumerator freshRowMomentConstant columnOccupancyMomentConstant
  push_cast
  calc
    _≤(2 : ℝ)^40*(4*W)^4*(4*(8193*W^2))*(36*(8193*W^2)^2) := by gcongr
    _≤_ := by
      ring_nf
      gcongr
      norm_num

private theorem usedColumn_polynomial_energy_integrable (H : FramedCombination) :
    Integrable (fun v : Fin m → Fin d → ℝ=>
      (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (usedColumnConstraintPolynomial r (framedPolynomial d m H)))^2)^16)
      (gaussianSample d m) := by
  apply (integrable_eval
    (hilbertEnergyPolynomial (fun r=>usedColumnConstraintPolynomial r
      (framedPolynomial d m H))^16)).congr
  exact Filter.Eventually.of_forall (fun v=>by
    simp only [map_pow,hilbertEnergyPolynomial,map_sum])

theorem integral_usedColumn_squareSlice_sixteen_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hgrammar : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsymm : ∀(n : ℕ) (v : Fin m → Fin d → ℝ),
      (evaluateFramed v (framedSquareSlice H n)).IsSymm)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2)
    (n : ℕ) (hn : n≤ Dv) :
    (∫v : Fin m → Fin d → ℝ,
      (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (usedColumnConstraintPolynomial r
          (framedPolynomial d m (framedSquareSlice H n)) ))^2)^16
        ∂gaussianSample d m)≤
      ((2 : ℝ)^66*(Dv+2 : ℝ)^5*(A*4^Dv))^32/(d : ℝ)^15 := by
  by_cases hn0 : n=0
  · subst n
    rw [VerticalLong.DoubleHit.framedSquareSlice_zero_of_horizontal_support H hgrammar]
    simp only [framedPolynomial,map_zero,Finset.sum_const_zero,
      zero_pow (by decide : 2≠0),zero_pow (by decide : 16≠0),integral_zero]
    positivity
  let G := framedSquareSlice H n
  let B : ℝ := (2 : ℝ)^64*(Dv+2 : ℝ)^5
  let F : ℝ := A*4^Dv
  have hG : ∀τ∈G.support,ProperHorizontalShape τ :=
    fun τ hτ=>hgrammar τ (framedSquareSlice_support_subset H n hτ)
  have hK (i j : Fin d) : framedPolynomial d m G i j∈chaosSubmodule d (4*n) :=
    framedPolynomial_squareSlice_mem_chaos H hgrammar n d m i j
  have hfresh := singleMaskLinear_framed_derivative_zero (d:=d) (m:=m) G
    (fun τ hτ=>InitialWrapHermite.degreeFourRows_of_horizontalShape (hG τ hτ))
    (fun τ hτ=>InitialRootedWick.horizontal_source_regularColumns (hG τ hτ))
  have hh := usedColumnConstraintPolynomial_moment_sixteen_le hd (4*n) (by omega)
    (framedPolynomial d m G) hK hfresh (used_source_diagonal_zero G)
  have hs := integral_sourceMap_frob16_of_support_le hd G hG (hsymm n)
    (fun τ hτ=>hsize τ (framedSquareSlice_support_subset H n hτ)) hA
    ((framedSquareSlice_l1_le H n).trans hL1) hγ hγ1 hcal hsmall none (by simp)
  have hs' : expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d×Fin d=>framedPolynomial d m G ij.1 ij.2)^16)≤
      (d : ℝ)^17*(4*F)^32 := by
    simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
      map_pow,map_sum,Fintype.sum_prod_type,sourceMap_none,framedPolynomial_eval,
      frobInner_eq_sum,pow_two,map_mul,F] using hs
  have hp : 0≤((m : ℝ)*usedColumnMomentNumerator (4*n)/(d : ℝ)^4)^16 := by positivity
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hs' hp)
  have hnum : usedColumnMomentNumerator (4*n)≤ B^2 := usedColumnMomentNumerator_slice_le hn
  have hnum0 : 0≤ usedColumnMomentNumerator (4*n) := by
    unfold usedColumnMomentNumerator freshRowMomentConstant columnOccupancyMomentConstant
    positivity
  have hcoef : (m : ℝ)*usedColumnMomentNumerator (4*n)/(d : ℝ)^4≤
      (d : ℝ)^2*B^2/(d : ℝ)^4 := by gcongr
  have hfinal := hh'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hcoef 16)
    (by positivity : 0≤(d : ℝ)^17*(4*F)^32))
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have he : (((d : ℝ)^2*B^2/(d : ℝ)^4)^16)*((d : ℝ)^17*(4*F)^32)=
      ((2 : ℝ)^66*(Dv+2 : ℝ)^5*(A*4^Dv))^32/(d : ℝ)^15 := by
    dsimp only [B,F]
    field_simp [hdR]
    ring
  rw [he] at hfinal
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,
    map_pow,map_sum,G] using hfinal

theorem integral_usedColumn_sixteen_of_support_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) (hgrammar : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsymm : ∀(n : ℕ) (v : Fin m → Fin d → ℝ),
      (evaluateFramed v (framedSquareSlice H n)).IsSymm)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m → Fin d → ℝ,
      (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (usedColumnConstraintPolynomial r (framedPolynomial d m H)))^2)^16
        ∂gaussianSample d m)≤
      ((2 : ℝ)^66*(Dv+2 : ℝ)^6*(A*4^Dv))^32/(d : ℝ)^15 := by
  let R : ℝ := (2 : ℝ)^66*(Dv+2 : ℝ)^5*(A*4^Dv)
  let P (G : FramedCombination) (r : Fin m) : SamplePoly d m :=
    usedColumnConstraintPolynomial r (framedPolynomial d m G)
  have hS : ∀τ∈H.support,τ.squares≤ Dv := by
    intro τ hτ
    have hv:=hsize τ hτ
    change τ.squares+(τ.interior+2)≤ Dv at hv
    omega
  have hsum (r : Fin m) : P H r=∑n∈Finset.range (Dv+1),P (framedSquareSlice H n) r := by
    have hh:=congrArg (fun G=>usedColumnConstraintPolynomial r (framedPolynomial d m G))
      (sum_framedSquareSlice H Dv hS)
    simpa only [framedPolynomial,map_sum,P] using hh.symm
  have hi (n : ℕ) (_ : n∈Finset.range (Dv+1)) :=
    usedColumn_polynomial_energy_integrable (d:=d) (m:=m) (framedSquareSlice H n)
  have hmom (n : ℕ) (hn : n∈Finset.range (Dv+1)) :
      (∫v : Fin m → Fin d → ℝ,
        (∑r : Fin m,(MvPolynomial.eval (fun rc=>v rc.1 rc.2)
          (P (framedSquareSlice H n) r))^2)^16 ∂gaussianSample d m)≤
        (1/(d : ℝ)^15)*R^32 := by
    simpa only [P,R,one_div,mul_comm,div_eq_mul_inv,mul_one,one_mul] using
      integral_usedColumn_squareSlice_sixteen_le hd hm H hgrammar hsymm hsize
        hA hL1 hγ hγ1 hcal hsmall n (by have hh:=Finset.mem_range.mp hn;omega)
  have hh:=integral_hilbert_sum_sixteen_le (gaussianSample d m) (Finset.range (Dv+1))
    (fun n v (r : Fin m)=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (framedSquareSlice H n) r))
    (1/(d : ℝ)^15) R hi hmom
  have he (v : Fin m → Fin d → ℝ) (r : Fin m) :
      (∑n∈Finset.range (Dv+1),MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (P (framedSquareSlice H n) r))=
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P H r) := by rw [hsum,map_sum]
  simp_rw [he] at hh
  apply hh.trans
  simp only [Finset.card_range,Nat.cast_add,Nat.cast_one,R]
  simp only [div_eq_mul_inv,one_mul]
  rw [mul_comm _ ((d : ℝ)^15)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _≤(Dv+2 : ℝ)*((2 : ℝ)^66*(Dv+2 : ℝ)^5*(A*4^Dv)) := by gcongr;norm_num
    _=_ := by ring

-- This proof exceeds Lean's default recursion depth.
set_option maxRecDepth 10000 in
theorem integral_initialUsedColumnCoordinates_sixteen_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (H : FramedCombination) {A γ : ℝ} (hH : HorizontalBudget H Dv A)
    (hA : 0≤ A) (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m → Fin d → ℝ,
      (initialUsedColumnCoordinates H v ⬝ᵥ initialUsedColumnCoordinates H v)^16
        ∂gaussianSample d m)≤
      ((2 : ℝ)^67*(Dv+2 : ℝ)^6*(A*4^Dv))^32/(d : ℝ)^15 := by
  have hh:=integral_usedColumn_sixteen_of_support_le hd hm (initialRootWeightedSource d H)
    (fun τ hτ=>horizontalSpace_support hH.1 τ (initialRootWeightedSource_support d H hτ))
    (initialRootWeightedSource_squareSlice_isSymm H hH.1)
    (fun τ hτ=>hH.2.1 τ (initialRootWeightedSource_support d H hτ))
    (mul_nonneg (by norm_num) hA) (initialRootWeightedSource_l1_le d H hH.2.2)
    hγ hγ1 hcal hsmall
  simp_rw [usedColumnConstraintPolynomial_eval_weighted H hH.1] at hh
  convert hh using 1
  · simp only [dotProduct,pow_two]
  · congr 2
    ring

theorem eventually_initialUsedColumnCoordinates_moment_le :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → 0≤γ → γ≤3/4 →
      (∫v : Fin m → Fin d → ℝ,
        (initialUsedColumnCoordinates H v ⬝ᵥ initialUsedColumnCoordinates H v)^16
          ∂gaussianSample d m)≤
        ((2 : ℝ)^67*(Dv+2 : ℝ)^6*(A*4^Dv))^32/(d : ℝ)^15 := by
  filter_upwards [eventually_usedRowsBoundary_metadata 0 (by norm_num)]
    with d hmeta H N Dv A hH hA hbudget m γ hcal hγ hγ1
  obtain ⟨hd,_,hsmall,_⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hm : (m : ℝ)≤(d : ℝ)^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2≤1 := by linarith only [hcal,hγ1]
    simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr
  exact integral_initialUsedColumnCoordinates_sixteen_le hd hm H hH hA hγ hγ1 hcal hsmall

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end
