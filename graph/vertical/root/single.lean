import graph.vertical.newest_root_derivative
import graph.vertical.triple_creation_occupied
import graph.vertical.root.pair.single.response
import graph.vertical.other.collision
import graph.vertical.root.selected_prefix_probability
import graph.vertical.source.boundary_derivatives

/-!
# Single

This module collects the following parts, each in its own section:

- `forcing`
- `combined_forcing`
- `initial_ward`
-/

/-! ## `forcing` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open MPInverse HorizontalMPEvolution VerticalLongFiniteCoefficients MPForcedRecurrence
  WrapTelescope VerticalRootPairGramWick.Selected

variable {d m : ℕ}

noncomputable def rootSingleForcingResponse (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive 0
    (fun r => -rootSingleBoundaryCollision (FramedShape.stem r τ) v)) T

noncomputable def rawPrimitivePrefixPolynomial (γ : ℝ) (T : ℕ) : ℝ[X] :=
  ∑j ∈ Finset.range (T+1), rawMPPrimitivePolynomial γ j

theorem root_stem_succ (τ : FramedShape) (n : ℕ) :
    FramedShape.stem (n+1) τ = FramedShape.stem n τ.wrap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FramedShape.stem (n+1) τ).wrap = (FramedShape.stem n τ.wrap).wrap
    rw [ih]

theorem rootSingle_direct_response_succ (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (M : ℕ) :
    (∑r ∈ Finset.range (M+2), (-1 : ℝ)^r •
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (M+1-r))
        (rootSingleBoundaryCollision (FramedShape.stem r τ) v)) =
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (M+1))
        (rootSingleBoundaryCollision τ v) -
      selectedRawResponse τ singleBoundarySelector γ M v := by
  rw [selectedRawResponse_single_eq]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (-1 : ℝ)^r •
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (M-r))
      (rootSingleBoundaryCollision (FramedShape.stem r τ.wrap) v)) (M+1)]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, one_smul, show FramedShape.stem 0 τ=τ from rfl]
  have ht (r : ℕ) : (-1 : ℝ)^(r+1) •
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (M+1-(r+1)))
        (rootSingleBoundaryCollision (FramedShape.stem (r+1) τ) v) =
      -((-1 : ℝ)^r • aeval (offdiagLiftConstraint v)
        (rawMPPrimitivePolynomial γ (M-r))
          (rootSingleBoundaryCollision (FramedShape.stem r τ.wrap) v)) := by
    rw [root_stem_succ, Nat.add_sub_add_right, pow_succ, mul_neg_one, neg_smul]
  simp_rw [ht]
  rw [Finset.sum_neg_distrib]
  abel

/-- The actual newest-root derivative response has a separate initial
source term and a prefix of the controlled selected wrapped-stem responses.
The prefix is literal: replacing it by one response would change the cutoff. -/
theorem rootSingleForcingResponse_eq_selected_prefix (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    rootSingleForcingResponse τ v γ (N+2) =
      aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (N+1))
        (rootSingleBoundaryCollision τ v) -
      ∑M ∈ Finset.range (N+1), selectedRawResponse τ singleBoundarySelector γ M v := by
  have hp := polynomial_forcing_response_eq_raw_prefix (offdiagLiftConstraint v)
    (rawMPPrimitivePolynomial γ)
    (fun r => rootSingleBoundaryCollision (FramedShape.stem r τ) v) (N+1)
  change rootSingleForcingResponse τ v γ (N+2) = _ at hp
  have hz : (∑r ∈ Finset.range 1, (-1 : ℝ)^r •
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (0-r))
        (rootSingleBoundaryCollision (FramedShape.stem r τ) v)) =
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ 0)
        (rootSingleBoundaryCollision τ v) := by
    rw [Finset.sum_range_one]
    simp only [Nat.sub_zero, pow_zero, one_smul, FramedShape.stem]
  rw [hp, Finset.sum_range_succ']
  rw [hz]
  simp_rw [rootSingle_direct_response_succ]
  rw [Finset.sum_sub_distrib]
  have hinit : (∑j ∈ Finset.range (N+1),
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (j+1))
        (rootSingleBoundaryCollision τ v)) +
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ 0)
        (rootSingleBoundaryCollision τ v) =
      aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (N+1))
        (rootSingleBoundaryCollision τ v) := by
    rw [rawPrimitivePrefixPolynomial]
    simp only [map_sum, LinearMap.sum_apply]
    exact (Finset.sum_range_succ' (fun j =>
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ j)
        (rootSingleBoundaryCollision τ v)) (N+1)).symm
  rw [←hinit]
  abel

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `combined_forcing` -/

section

open Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram MPInverse HorizontalMPEvolution
  VerticalLongFiniteCoefficients MPForcedRecurrence WrapTelescope
  VerticalRootPairGramWick.Selected VerticalRootPairGramWick.FixedSourceWalk
  OriginalEstimatesProof Quantitative
variable {d m : ℕ}

 theorem rootSingleCombinedForcing_eq_sum (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    rootSingleCombinedForcing H v n =
      ∑τ∈H.support, H τ • (-rootSingleBoundaryCollision (FramedShape.stem n τ) v) := by
  cases n with
  | zero => simp only [rootSingleCombinedForcing, FramedShape.stem, smul_neg, Finset.sum_neg_distrib]
  | succ n => simp only [rootSingleCombinedForcing, root_stem_succ, smul_neg,
      Finset.sum_neg_distrib]

/-- The actual combined primitive is the original signed coefficient
sum of the individual primitives, including the initial zero value. -/
 theorem rootSingleCombined_primitive_eq_sum (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    forcingPrimitive 0 (rootSingleCombinedForcing H v) n =
      ∑τ∈H.support, H τ • forcingPrimitive 0
        (fun r => -rootSingleBoundaryCollision (FramedShape.stem r τ) v) n := by
  induction n with
  | zero => simp only [forcingPrimitive_zero, smul_zero, Finset.sum_const_zero]
  | succ n ih =>
    simp only [forcingPrimitive_succ, ih, rootSingleCombinedForcing_eq_sum,
      smul_sub, Finset.sum_sub_distrib]

/-- Original coefficients commute with the actual lifted polynomial
convolution; no collision branch is identified by a dimension surrogate. -/
 theorem rootSingleCombinedRawResponse_eq_sum (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    rootSingleCombinedRawResponse H v γ T =
      ∑τ∈H.support, H τ • rootSingleForcingResponse τ v γ T := by
  simp only [rootSingleCombinedRawResponse, rootSingleForcingResponse, rawPrimitiveConvolution,
    rootSingleCombined_primitive_eq_sum, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

/-- The old, unwrapped original source contribution stays explicit. -/
noncomputable def rootSingleCombinedInitial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑τ∈H.support, H τ • rootSingleBoundaryCollision τ v

noncomputable def rootSingleCombinedInitialPrefix (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) : Mat d :=
  aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (N+1))
    (rootSingleCombinedInitial H v)

/-- Exact combined-source forcing identity with the true N+2/N cutoff
alignment. The uncontrolled initial contribution has not been absorbed. -/
 theorem rootSingleCombinedRawResponse_eq_initial_sub_prefix (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    rootSingleCombinedRawResponse H v γ (N+2) =
      rootSingleCombinedInitialPrefix H v γ N -
        selectedRawPrefix H singleBoundarySelector γ N v := by
  rw [rootSingleCombinedRawResponse_eq_sum]
  simp_rw [rootSingleForcingResponse_eq_selected_prefix]
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [rootSingleCombinedInitialPrefix, rootSingleCombinedInitial, map_sum, map_smul]
  · simp only [selectedRawPrefix, selectedRawCombination, Finset.smul_sum]
    exact Finset.sum_comm

 theorem rootSingleCombinedRawResponse_sub_initial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    rootSingleCombinedRawResponse H v γ (N+2) - rootSingleCombinedInitialPrefix H v γ N =
      -selectedRawPrefix H singleBoundarySelector γ N v := by
  rw [rootSingleCombinedRawResponse_eq_initial_sub_prefix]
  abel

/-- Every later root-single forcing term, with its full actual primitive
prefix, is small at the original source budget. The separate initial
source contribution remains displayed in the matrix difference. -/
 theorem eventually_rootSingleCombinedRawResponse_sub_initial_failure_le
    (ε κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv L : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      L ≤ mpLongInverseCap κ d N →
      ∀ (m : ℕ) (γ : ℝ), 0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound
        (rootSingleCombinedRawResponse H v γ (L+2) - rootSingleCombinedInitialPrefix H v γ L)
        ((4*rawRootPairGaussianTraceRadius*rootPrefixFundingConstant κ)*
          (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A + tailEnvelope (63/64) N))} ≤
        ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
  filter_upwards [eventually_selectedRawPrefix_failure_le ε κ hκ singleBoundarySelector
    singleBoundarySelector_abs_le_one]
    with d hs H N Dv L A hH hA hbudget hL m γ hm hcal hγ hγ1
  refine (measure_mono ?_).trans (hs H N Dv L A hH hA hbudget hL m γ hm hcal hγ hγ1)
  intro v hv
  simp only [Set.mem_ofPred_eq, rootSingleCombinedRawResponse_sub_initial] at hv ⊢
  intro hgood
  exact hv hgood.neg

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `initial_ward` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
variable {d m : ℕ}

/-- The old source and its two endpoint coordinates. The marked root row
is fresh from every original source row. -/
noncomputable def rootSingleBasePolynomial (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d) : SamplePoly d m :=
  MvPolynomial.X (S 0,C 2)*MvPolynomial.X (S 0,C 3)*
    sourceLabelPolynomial τ (Fin.Embedding.tail S) (Fin.Embedding.tail (Fin.Embedding.tail C))

 theorem rootSingleBasePolynomial_pderiv_zero (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d)
    (a : Fin (τ.interior+4)) (ha : a.val < 2) :
    MvPolynomial.pderiv (S 0,C a) (rootSingleBasePolynomial τ S C)=0 := by
  have h2 : (S 0,C a) ≠ (S 0,C 2) := by
    intro h
    have hc := congrArg Fin.val (C.injective (congrArg Prod.snd h))
    have hh : (2 : Fin (τ.interior+4)).val=2 := by simp
    rw [hh] at hc
    omega
  have h3 : (S 0,C a) ≠ (S 0,C 3) := by
    intro h
    have hc := congrArg Fin.val (C.injective (congrArg Prod.snd h))
    have hh : (3 : Fin (τ.interior+4)).val=3 := by simp
    rw [hh] at hc
    omega
  have hs := sourceLabelPolynomial_pderiv_fresh τ (Fin.Embedding.tail S)
    (Fin.Embedding.tail (Fin.Embedding.tail C)) (S 0) (C a) (root_notMem_tail τ S)
  simp only [rootSingleBasePolynomial, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_of_ne h2.symm, MvPolynomial.pderiv_X_of_ne h3.symm, hs,
    zero_mul, mul_zero, add_zero]

private theorem rootSingleBase_creation_twice (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d)
    (a : Fin (τ.interior+4)) (ha : a.val < 2) :
    gaussianCreation (S 0,C a) (gaussianCreation (S 0,C a) (rootSingleBasePolynomial τ S C)) =
      ((MvPolynomial.X (S 0,C a))^2-MvPolynomial.C (d : ℝ)⁻¹)*
        rootSingleBasePolynomial τ S C := by
  have hp := rootSingleBasePolynomial_pderiv_zero τ S C a ha
  simp only [gaussianCreation, hp, smul_zero, sub_zero, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_self, one_mul, mul_zero, add_zero,
    MvPolynomial.smul_eq_C_mul, pow_two]
  ring

noncomputable def rootSingleMarkPolynomial (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d) : SamplePoly d m :=
  (d : ℝ)⁻¹ •
    (gaussianCreation (S 0,C 0) (gaussianCreation (S 0,C 0) (rootSingleBasePolynomial τ S C))+
      gaussianCreation (S 0,C 1) (gaussianCreation (S 0,C 1) (rootSingleBasePolynomial τ S C)))

noncomputable def rootSingleInitialPolynomial (τ : FramedShape) (i j : Fin d) : SamplePoly d m :=
  if i=j then 0 else
    ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
      MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*rootSingleMarkPolynomial τ S C

 theorem rootSingleMarkPolynomial_eval (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleMarkPolynomial τ S C) =
      ((d : ℝ)⁻¹*((sampleHermite d 2).eval (v (S 0) (C 0))+
        (sampleHermite d 2).eval (v (S 0) (C 1)))) *
        v (S 0) (C 2)*v (S 0) (C 3)*
          τ.toShape.labelingWeight v (Fin.Embedding.tail S)
            (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  rw [rootSingleMarkPolynomial,
    rootSingleBase_creation_twice τ S C 0 (by simp),
    rootSingleBase_creation_twice τ S C 1 (by simp)]
  simp only [MvPolynomial.smul_eval, map_add, map_mul, map_sub, map_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_C, rootSingleBasePolynomial,
    sourceLabelPolynomial_eval, sampleHermite_two, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring_nf
  ac_rfl

/-- Exact evaluation at the original sample; this is the actual literal
newest-root single-Hermite matrix from the collision split. -/
 theorem rootSingleInitialPolynomial_eval (τ : FramedShape) (i j : Fin d)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2) (rootSingleInitialPolynomial τ i j) =
      rootSingleBoundaryCollision τ v i j := by
  by_cases hij : i=j
  · simp [rootSingleInitialPolynomial, rootSingleBoundaryCollision, hij]
  · simp only [rootSingleInitialPolynomial, rootSingleBoundaryCollision, ite_eq_right hij,
      map_sum, map_mul, MvPolynomial.eval_X, rootSingleMarkPolynomial_eval]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro C _
    ring

/-- The two fresh H2 marks transfer to TWO test derivatives. The outer
entry factors stay INSIDE that derivative, retaining all boundary contacts
and every derivative of the actual response or other moment copies. -/
 theorem expectation_rootSingleInitialPolynomial_mul (τ : FramedShape) (i j : Fin d)
    (Q : SamplePoly d m) :
    expectation d m (rootSingleInitialPolynomial τ i j*Q) =
      if i=j then 0 else (d : ℝ)⁻¹^3 *
        ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
          (expectation d m (rootSingleBasePolynomial τ S C *
            MvPolynomial.pderiv (S 0,C 0) (MvPolynomial.pderiv (S 0,C 0)
              (MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*Q)))+
          expectation d m (rootSingleBasePolynomial τ S C *
            MvPolynomial.pderiv (S 0,C 1) (MvPolynomial.pderiv (S 0,C 1)
              (MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*Q)))) := by
  by_cases hij : i=j
  · simp only [rootSingleInitialPolynomial, hij, ite_true, zero_mul, map_zero]
  · simp only [rootSingleInitialPolynomial, ite_eq_right hij, Finset.sum_mul, map_sum,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro C _
    have hp : (MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*rootSingleMarkPolynomial τ S C)*Q =
        rootSingleMarkPolynomial τ S C * (MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*Q) := by ring
    rw [hp, rootSingleMarkPolynomial, smul_mul_assoc, map_smul, add_mul, map_add,
      expectation_creation_twice_mul, expectation_creation_twice_mul]
    simp only [smul_eq_mul]
    ring

 theorem integral_rootSingleBoundaryCollision_mul_test (τ : FramedShape) (i j : Fin d)
    (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ, rootSingleBoundaryCollision τ v i j *
      MvPolynomial.eval (fun rc => v rc.1 rc.2) Q ∂gaussianSample d m) =
      if i=j then 0 else (d : ℝ)⁻¹^3 *
        ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
          (expectation d m (rootSingleBasePolynomial τ S C *
            MvPolynomial.pderiv (S 0,C 0) (MvPolynomial.pderiv (S 0,C 0)
              (MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*Q)))+
          expectation d m (rootSingleBasePolynomial τ S C *
            MvPolynomial.pderiv (S 0,C 1) (MvPolynomial.pderiv (S 0,C 1)
              (MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*Q)))) := by
  calc
    _ = expectation d m (rootSingleInitialPolynomial τ i j*Q) := by
      simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_mul, rootSingleInitialPolynomial_eval]
    _ = _ := expectation_rootSingleInitialPolynomial_mul τ i j Q

/-- The whole signed original H is kept inside the actual initial matrix.
The test may contain that same source and every other response copy. -/
 theorem integral_rootSingleCombinedInitial_mul_test (H : FramedCombination) (i j : Fin d)
    (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ, rootSingleCombinedInitial H v i j *
      MvPolynomial.eval (fun rc => v rc.1 rc.2) Q ∂gaussianSample d m) =
      ∑τ∈H.support, H τ * (if i=j then 0 else (d : ℝ)⁻¹^3 *
        ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
          (expectation d m (rootSingleBasePolynomial τ S C *
            MvPolynomial.pderiv (S 0,C 0) (MvPolynomial.pderiv (S 0,C 0)
              (MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*Q)))+
          expectation d m (rootSingleBasePolynomial τ S C *
            MvPolynomial.pderiv (S 0,C 1) (MvPolynomial.pderiv (S 0,C 1)
              (MvPolynomial.X (S 0,i)*MvPolynomial.X (S 0,j)*Q))))) := by
  let P : SamplePoly d m := ∑τ∈H.support, H τ • rootSingleInitialPolynomial τ i j
  have hP (v : Fin m → Fin d → ℝ) :
      MvPolynomial.eval (fun rc => v rc.1 rc.2) P = rootSingleCombinedInitial H v i j := by
    simp only [P, map_sum, MvPolynomial.smul_eval, rootSingleInitialPolynomial_eval,
      rootSingleCombinedInitial, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = expectation d m (P*Q) := by
      simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_mul, hP]
    _ = _ := by
      simp only [P, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
        expectation_rootSingleInitialPolynomial_mul]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
