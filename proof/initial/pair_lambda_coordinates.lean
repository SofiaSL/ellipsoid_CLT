import proof.initial.pair_beta_d0_remainder_family
import graph.vertical.newest_root_derivative
import proof.vertical.long_single_created
import graph.horizontal.initial_collision_decomposition
import graph.vertical.finite.coefficient_initial
import proof.wrap_traversal
import proof.vertical.long_double_decomposition
import proof.vertical.long_single_initial_root_moment
import graph.vertical.fresh.boundary_unrestricted_response
import proof.lambda.leading_split

/-!
# Pair lambda coordinates

This module collects the following parts, each in its own section:

- `pair_closure`: Exact source closure of the alternating initial stem
- `pair_collision_bridge`: The actual fresh collision field and the signed created family
- `pair_finite_exclusion`: The exact finite-exclusion fields in D2/D3. At depth zero, symmetry comes from the horizontal span and transpose-invariant weights, never from symmetry of an individual source shape.
- `pair_fresh_tail_moment`: Actual fresh coordinates at every source depth. The tested sample row is deleted before its quadratic moment is taken. The proper stem's geometric factor is retained; no independence of the inverse re
- `pair_lambda_coordinates`: The exact positive-depth mixed term is a lift on the fresh root of `zLead`. Its finite excluded-coordinate coefficient is retained with natural subtraction. The depth-zero source derivative is a separ
-/

/-! ## `pair_closure` -/

section

/-!
# Exact source closure of the alternating initial stem

The occupied-coordinate opening is done before any estimate or graph-family
classification. At a positive stem depth, the mixed derivative is the literal
two single-Hermite root marks plus the exact root-pair return. The returns
telescope against the fresh lifts, retaining their finite exclusion defects.
-/

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion WrapTelescope
  VerticalLongNormalOccupied VerticalRepeatedRowSplit VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening MPInsertion.GaussianIBP
  SeedFirstWrapContractions HorizontalSpaceSupport

variable {d m : ℕ}

/-- The genuine fresh coordinates give precisely the original fresh lift. -/
theorem offdiagLift_sourceFresh_eq_freshRowLift (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (sourceFreshSampleWeight τ v) = freshRowLift τ v := by
  rw [← rootPairFreshSampleWeight_eq_sourceFresh, rootPairFreshSampleWeight_lift]

/-- Source-level closure before the newest-root return is extracted. -/
theorem offdiagLiftConstraint_eq_source_closure (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (τ.toShape.matrix v) =
      offdiagLift v (sourceDerivativeWeight τ v) +
        offdiagLift v (normalOccupiedSampleWeight τ v) +
        offdiagLift v (sourceFreshSampleWeight τ v) := by
  have h := freshRowLift_add_repeated τ v
  change freshRowLift τ v + repeatedSampleCollision τ v =
    offdiagLiftConstraint v (τ.toShape.matrix v) at h
  rw [repeatedSample_eq_normal_add_derivatives,
    ← offdiagLift_sourceFresh_eq_freshRowLift] at h
  rw [← h]
  abel

/-- Positive-depth closure with the two mixed single-Hermite marks and
the literal finite root-pair return separated. -/
theorem offdiagLiftConstraint_wrap_eq_source_closure (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (τ.wrap.toShape.matrix v) =
      rootSingleBoundaryCollision τ v +
        offdiagLift v (normalOccupiedSampleWeight τ.wrap v) +
        offdiagLift v (sourceFreshSampleWeight τ.wrap v) +
        rootPairCoefficient τ d • offdiagLift v (sourceFreshSampleWeight τ v) := by
  have hD := wrapped_derivative_sub_rootPair_eq_single τ v
  rw [← offdiagLift_sourceFresh_eq_freshRowLift] at hD
  rw [offdiagLiftConstraint_eq_source_closure]
  linear_combination (norm := module) hD

/-- The actual normal, twice-created old-row contribution at each depth. -/
noncomputable def initialNormalStemField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  ∑ τ ∈ H.support, H τ •
    offdiagLift v (normalOccupiedSampleWeight (FramedShape.stem j τ) v)

/-- The mixed contribution: the actual source derivative at zero, and the
two literal single-Hermite marks on the newest root at positive depth.
For proper horizontal sources the initial mixed Hessian is exactly zero. -/
noncomputable def initialMixedStemField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d
  | 0 => ∑ τ ∈ H.support, H τ • offdiagLift v (sourceDerivativeWeight τ v)
  | j + 1 => ∑ τ ∈ H.support, H τ •
      rootSingleBoundaryCollision (FramedShape.stem j τ) v

/-- The exact root-pair return at the preceding stem. -/
noncomputable def initialRootPairReturnField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  ∑ τ ∈ H.support, H τ •
    (rootPairCoefficient (FramedShape.stem j τ) d •
      offdiagLift v (sourceFreshSampleWeight (FramedShape.stem j τ) v))

/-- The finite coordinate-exclusion defect, with its exact coefficient.
No replacement of the root-pair coefficient by one is made. -/
noncomputable def initialRootPairExclusionField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  ∑ τ ∈ H.support, H τ •
    ((1 - rootPairCoefficient (FramedShape.stem j τ) d) •
      offdiagLift v (sourceFreshSampleWeight (FramedShape.stem j τ) v))

theorem initialRootPairExclusionField_eq (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    initialRootPairExclusionField H v j =
      offdiagLift v (initialFreshStemCoordinates H v j) -
        initialRootPairReturnField H v j := by
  simp only [initialRootPairExclusionField, initialFreshStemCoordinates,
    initialRootPairReturnField, sub_smul, one_smul, smul_sub,
    Finset.sum_sub_distrib, map_sum, map_smul]

/-- Sign alignment with the original derivative-insertion interface. -/
theorem initialMixedStemField_zero_eq (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    initialMixedStemField H v 0 =
      -offdiagLift v (sourceDerivativeInitialCoordinates H v) := by
  simp only [initialMixedStemField, sourceDerivativeInitialCoordinates,
    map_neg, neg_neg, map_sum, map_smul]

/-- On an original proper source, the initial term is a genuine single
gradient contraction; the same-row mixed Hessian vanishes identically. -/
theorem sourceDerivativeWeight_eq_single_of_proper (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    sourceDerivativeWeight τ v r = (d : ℝ)⁻¹ *
      MvPolynomial.eval (fun p => v p.1 p.2)
        (sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m)) := by
  simp only [sourceDerivativeWeight,
    proper_source_matrix_mixed_boundary_hessian_zero τ hτ, map_zero, mul_zero, sub_zero]

theorem offdiagLiftConstraint_initialStem_zero (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (initialStemField H v 0) =
      initialMixedStemField H v 0 + initialNormalStemField H v 0 +
        offdiagLift v (initialFreshStemCoordinates H v 0) := by
  simp only [initialStemField, initialMixedStemField, initialNormalStemField,
    initialFreshStemCoordinates, FramedShape.stem, map_sum, map_smul,
    offdiagLiftConstraint_eq_source_closure, smul_add, Finset.sum_add_distrib]

theorem offdiagLiftConstraint_initialStem_succ (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    offdiagLiftConstraint v (initialStemField H v (j + 1)) =
      initialMixedStemField H v (j + 1) + initialNormalStemField H v (j + 1) +
        offdiagLift v (initialFreshStemCoordinates H v (j + 1)) +
        offdiagLift v (initialFreshStemCoordinates H v j) -
        initialRootPairExclusionField H v j := by
  rw [initialRootPairExclusionField_eq]
  have h : offdiagLiftConstraint v (initialStemField H v (j + 1)) =
      initialMixedStemField H v (j + 1) + initialNormalStemField H v (j + 1) +
        offdiagLift v (initialFreshStemCoordinates H v (j + 1)) +
        initialRootPairReturnField H v j := by
    simp only [initialStemField, initialMixedStemField, initialNormalStemField,
      initialFreshStemCoordinates, initialRootPairReturnField, FramedShape.stem,
      map_sum, map_smul, offdiagLiftConstraint_wrap_eq_source_closure,
      smul_add, Finset.sum_add_distrib]
  rw [h]
  abel

/-- Finite closure telescope, retaining the final fresh vector. All its
premises are algebraic recurrence identities, discharged below by the actual
source opening at zero and by the exact newest-root contraction at successors. -/
private theorem alternating_closure_telescope
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] V) (Y D N F Q : ℕ → V)
    (hzero : P (Y 0) = D 0 + N 0 + F 0)
    (hsucc : ∀ j, P (Y (j + 1)) = D (j + 1) + N (j + 1) + F (j + 1) + F j - Q j)
    (K : ℕ) :
    P (∑ j ∈ Finset.range (K + 1), (-1 : ℝ)^j • Y j) =
      (∑ j ∈ Finset.range (K + 1), (-1 : ℝ)^j • D j) +
        (∑ j ∈ Finset.range (K + 1), (-1 : ℝ)^j • N j) +
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j • Q j) +
        (-1 : ℝ)^K • F K := by
  induction K with
  | zero =>
    simpa only [zero_add, Finset.sum_range_one, Finset.sum_range_zero,
      pow_zero, one_smul, add_zero] using hzero
  | succ K ih =>
    have hY := Finset.sum_range_succ (fun j => (-1 : ℝ)^j • Y j) (K + 1)
    have hD := Finset.sum_range_succ (fun j => (-1 : ℝ)^j • D j) (K + 1)
    have hN := Finset.sum_range_succ (fun j => (-1 : ℝ)^j • N j) (K + 1)
    have hQ := Finset.sum_range_succ (fun j => (-1 : ℝ)^j • Q j) K
    rw [hY, map_add, map_smul, ih, hsucc K, hD, hN, hQ]
    simp only [pow_succ]
    module

/-- D3 at the original signed source, with no size, dimension, spectral,
or symmetry hypotheses. It holds also at cap zero. The only remainder from
the root return is its literal finite exclusion defect. -/
theorem offdiagLiftConstraint_initial_stem_closure (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) :
    offdiagLiftConstraint v (alternatingSeries (initialStemField H v) K) =
      alternatingSeries (initialMixedStemField H v) K +
        alternatingSeries (initialNormalStemField H v) K +
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j • initialRootPairExclusionField H v j) +
        (-1 : ℝ)^K • offdiagLift v (initialFreshStemCoordinates H v K) := by
  exact alternating_closure_telescope (offdiagLiftConstraint v)
    (initialStemField H v) (initialMixedStemField H v) (initialNormalStemField H v)
    (fun j => offdiagLift v (initialFreshStemCoordinates H v j))
    (initialRootPairExclusionField H v)
    (offdiagLiftConstraint_initialStem_zero H v)
    (offdiagLiftConstraint_initialStem_succ H v) K

/-- The complete source-level D3 identity under the true inverse insertion.
Quantitative estimates and graph-family attribution enter only afterwards. -/
theorem inverseInsertionReceiver_initial_stem_closure (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det) (K : ℕ) :
    inverseInsertionReceiver v (alternatingSeries (initialStemField H v) K) =
      offdiagReceiver v (traceFreeInsertion v
        (offdiagReceiver v (offdiagReceiver v
          (alternatingSeries (initialMixedStemField H v) K +
            alternatingSeries (initialNormalStemField H v) K +
            (∑ j ∈ Finset.range K, (-1 : ℝ)^j • initialRootPairExclusionField H v j) +
            (-1 : ℝ)^K • offdiagLift v (initialFreshStemCoordinates H v K))))) := by
  rw [inverseInsertionReceiver_eq_double_receiver_liftConstraint v hG,
    offdiagLiftConstraint_initial_stem_closure]

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_collision_bridge` -/

section

/-!
# The actual fresh collision field and the signed created family

The inclusion-exclusion subtraction of the double hit is retained literally.
The created family represents the negative signed stem polynomial, so its
contribution to the collision field has a minus sign. No inverse, spectral,
dimension or source-reversal hypothesis is used in this algebraic identity.
-/

open Matrix
open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram ProperRecursion PatternExpansion HorizontalSpaceSupport
open RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.SingleHitDefect
open MPInsertion.GaussianIBP VerticalRepeatedRowSplit VerticalRootPairWick.OriginalSourceOpening

variable {d m : ℕ}

theorem freshLift_collision_eq_created (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) :
    offdiagLift v (sourceFreshSampleWeight τ v) - τ.wrap.toShape.matrix v -
        boundaryPairLeadingMatrix τ v =
      evalPolyMatrix (fun rc => v rc.1 rc.2)
        (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) +
        (boundaryPairLeadingMatrix τ v - freshDoubleCollision τ v) := by
  rw [offdiagLift_sourceFresh_eq_freshRowLift, freshRowLift_eq_wrap_add_fresh,
    freshSampleCoordinateCollision_eq_single_add_single_sub_double,
    jointCreatedOperator_source_eval τ hrow hcol]
  abel

theorem initialFreshStemCollision_eq_created (H : FramedCombination)
    (hrow : ∀ τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀ τ ∈ H.support, τ.RegularColumns) (v : Fin m → Fin d → ℝ) (j : ℕ) :
    initialFreshStemCollision H v j = -principalCreatedSource H v j +
      ∑ τ ∈ H.support, H τ • (boundaryPairLeadingMatrix (FramedShape.stem j τ) v -
        freshDoubleCollision (FramedShape.stem j τ) v) := by
  have hf : initialFreshStemCollision H v j =
      ∑ τ ∈ H.support, H τ •
        (offdiagLift v (sourceFreshSampleWeight (FramedShape.stem j τ) v) -
          (FramedShape.stem j τ).wrap.toShape.matrix v -
          boundaryPairLeadingMatrix (FramedShape.stem j τ) v) := by
    simp only [initialFreshStemCollision, initialFreshStemCoordinates, initialStemField,
      initialBoundaryStemField, FramedShape.stem, map_sum, map_smul,
      smul_sub, Finset.sum_sub_distrib]
  have hp : -principalCreatedSource H v j =
      ∑ τ ∈ H.support, H τ • evalPolyMatrix (fun rc => v rc.1 rc.2)
        (jointCreatedOperator ((FramedShape.stem j τ).toShape.matrixPolynomial d m)) := by
    simp only [principalCreatedSource, stemSourcePolynomial, map_neg, map_sum, map_smul, neg_neg]
  rw [hf, hp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun τ hτ => ?_)
  rw [freshLift_collision_eq_created _ (FramedShape.stem_degreeFourRows j (hrow τ hτ))
    (FramedShape.stem_regularColumns j (hcol τ hτ)), smul_add]

/-- The exact rho-five source identity at `K = T + 1`, on the original horizontal space. -/
theorem initialFreshStemCollision_signed_eq_created (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (T : ℕ) :
    (∑ j ∈ Finset.range (T + 1), (-1 : ℝ)^j • initialFreshStemCollision H v j) =
      -familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0 +
        ∑ j ∈ Finset.range (T + 1), (-1 : ℝ)^j •
          (∑ τ ∈ H.support, H τ • (boundaryPairLeadingMatrix (FramedShape.stem j τ) v -
            freshDoubleCollision (FramedShape.stem j τ) v)) := by
  have hgrammar := horizontalSpace_support hH
  have hrow : ∀ τ ∈ H.support, τ.DegreeFourRows :=
    fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hgrammar τ hτ)
  have hcol : ∀ τ ∈ H.support, τ.RegularColumns :=
    fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (hgrammar τ hτ)
  have hf : familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0 =
      ∑ j ∈ Finset.range (T + 1), (-1 : ℝ)^j • principalCreatedSource H v j := by
    rw [familyWrap_signedCreated_eq_actual H T hrow hcol,
      sum_principalCreatedSource_eq_jointCreated_finite_signed_stem]
  simp_rw [initialFreshStemCollision_eq_created H hrow hcol, smul_add, smul_neg]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hf]

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_finite_exclusion` -/

section

/-! The exact finite-exclusion fields in D2/D3. At depth zero, symmetry comes
from the horizontal span and transpose-invariant weights, never from symmetry
of an individual source shape. -/

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.BetaInsertion

open ProperRecursion HorizontalSourceMoments OriginalEstimatesProof
  MPInsertion.GaussianIBP VerticalRepeatedRowSplit

variable {d m : ℕ}

/-- A weight depending on the stem's square count preserves the symmetry of
the actual signed source. This also covers depth zero. -/
theorem squareWeighted_initialStem_isSymm (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ)
    (j : ℕ) (w : ℕ → ℝ) :
    (∑ τ ∈ H.support, H τ • (w (FramedShape.stem j τ).squares •
      (FramedShape.stem j τ).toShape.matrix v)).IsSymm := by
  cases j with
  | zero =>
    have hw : ∀ ν μ : FramedShape,
        BipartiteShape.Iso ν.toShape.transpose μ.toShape → w ν.squares = w μ.squares := by
      intro ν μ e
      have hs := Fintype.card_congr e.square
      simp only [Fintype.card_fin] at hs
      change ν.squares = μ.squares at hs
      rw [hs]
    simpa only [FramedShape.stem, weightedHorizontalEvaluation,
      Finsupp.linearCombination_apply, Finsupp.sum] using
      weightedHorizontalEvaluation_isSymm v (fun τ => w τ.squares) hw H hH
  | succ j =>
    apply Matrix.IsSymm.ext
    intro a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro τ _
    have hs := FramedShape.matrix_isSymm
      (FramedShape.wrap_boundarySymmetric (FramedShape.stem j τ)) v
    rw [show (FramedShape.stem (j + 1) τ).toShape.matrix v a b =
        (FramedShape.stem (j + 1) τ).toShape.matrix v b a from (hs.apply a b).symm]

/-- Both source orientations in the literal boundary matrix combine only
after the signed source has been summed. -/
theorem initialBoundaryStemField_eq_squareWeighted (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) (j : ℕ) :
    initialBoundaryStemField H v j =
      ∑ τ ∈ H.support, H τ •
        ((2 * (((m - (FramedShape.stem j τ).squares : ℕ) : ℝ) / (d : ℝ)^2)) •
          (FramedShape.stem j τ).toShape.matrix v) := by
  let Z : Mat d := ∑ τ ∈ H.support, H τ •
    (((((m - (FramedShape.stem j τ).squares : ℕ) : ℝ) / (d : ℝ)^2)) •
      (FramedShape.stem j τ).toShape.matrix v)
  have hZ : Z.IsSymm := squareWeighted_initialStem_isSymm H hH v j
    (fun s => ((m - s : ℕ) : ℝ) / (d : ℝ)^2)
  have he : initialBoundaryStemField H v j = Z + Zᵀ := by
    simp only [initialBoundaryStemField, boundaryPairLeadingMatrix, Z, smul_add,
      Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_add_distrib]
  rw [he, hZ.eq]
  dsimp [Z]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  module

/-- The discrepancy is exactly the square-count correction `2*sq/d²`.
The finite sample capacity premise is discharged eventually from the original
logarithmic source budget and calibration; it is not a source symmetry premise. -/
theorem initialBoundaryStemDiscrepancy_eq_squareWeighted
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (j : ℕ)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2)
    (hroom : ∀ τ ∈ H.support, (FramedShape.stem j τ).squares ≤ m) :
    initialBoundaryStemDiscrepancy H v γ j =
      ∑ τ ∈ H.support, H τ •
        ((2 * ((FramedShape.stem j τ).squares : ℝ) / (d : ℝ)^2) •
          (FramedShape.stem j τ).toShape.matrix v) := by
  rw [initialBoundaryStemDiscrepancy, initialBoundaryStemField_eq_squareWeighted H hH]
  simp only [initialStemField, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro τ hτ
  have hc : γ - 2 * (((m - (FramedShape.stem j τ).squares : ℕ) : ℝ) / (d : ℝ)^2) =
      2 * ((FramedShape.stem j τ).squares : ℝ) / (d : ℝ)^2 := by
    rw [Nat.cast_sub (hroom τ hτ), sub_div]
    linear_combination -2 * hcal
  rw [← hc]
  module

theorem initialBoundaryStemDiscrepancy_coefficient_abs_le
    {τ : FramedShape} {Dv j : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv) :
    |2 * ((FramedShape.stem j τ).squares : ℝ) / (d : ℝ)^2| ≤
      2 * (Dv + j : ℝ) / (d : ℝ)^2 := by
  rw [abs_of_nonneg (by positivity)]
  have hs : τ.squares ≤ Dv := by
    change τ.squares + (τ.interior + 2) ≤ Dv at hsize
    omega
  have hj : (FramedShape.stem j τ).squares ≤ Dv + j := by
    rw [FramedShape.stem_squares]
    omega
  have hjR : ((FramedShape.stem j τ).squares : ℝ) ≤ Dv + j := by exact_mod_cast hj
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hjR (by norm_num)) (sq_nonneg _)

/-- The D3 root-return defect costs only a linear source/cap factor divided
by dimension, with the actual finite falling-factorial coefficient retained. -/
theorem initialRootPairExclusion_coefficient_abs_le
    {τ : FramedShape} {Dv j : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv)
    (hroom : Dv + 2 * j + 3 ≤ d) :
    |1 - rootPairCoefficient (FramedShape.stem j τ) d| ≤
      (2 * (Dv + 2 * j : ℝ) + 1) / d := by
  have hc : τ.interior + 2 ≤ Dv := by
    change τ.squares + (τ.interior + 2) ≤ Dv at hsize
    omega
  have hj : (FramedShape.stem j τ).interior + 2 ≤ Dv + 2 * j := by
    rw [FramedShape.stem_interior]
    omega
  have hd : (FramedShape.stem j τ).interior + 3 ≤ d := by omega
  rw [abs_of_nonneg (sub_nonneg.mpr (rootPairCoefficient_le_one _ hd))]
  apply (one_sub_rootPairCoefficient_le _ hd).trans
  have hjR : (((FramedShape.stem j τ).interior + 2 : ℕ) : ℝ) ≤ Dv + 2 * j := by
    exact_mod_cast hj
  exact div_le_div_of_nonneg_right (by linarith only [hjR]) (Nat.cast_nonneg d)

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_fresh_tail_moment` -/

section

/-! Actual fresh coordinates at every source depth. The tested sample row is
deleted before its quadratic moment is taken. The proper stem's geometric
factor is retained; no independence of the inverse receiver is asserted. -/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HorizontalStemExpansion HorizontalSourceMoments
  VerticalLongNormalOccupied UsedBoundaryMoments VerticalLongFiniteCoefficients
  CompressedLiftGram MiddleMomentTools HorizontalMPEvolution
  FreshBoundaryCovariance RemainingScaffold.FreshQuadraticGate VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening

variable {d m n Dv : ℕ}

/-- Push forward the original signed coefficients before taking any moment. -/
noncomputable def initialFreshStemSource (H : FramedCombination) (j : ℕ) :
    FramedCombination := Finsupp.mapDomain (FramedShape.stem j) H

@[simp] theorem initialFreshStemSource_zero (H : FramedCombination) :
    initialFreshStemSource H 0 = H := Finsupp.mapDomain_id

theorem initialFreshStemSource_succ (H : FramedCombination) (j : ℕ) :
    initialFreshStemSource H (j + 1) = sourceMap H (some j) := by
  unfold initialFreshStemSource sourceMap
  congr 1
  funext τ
  exact VerticalLongNormalOccupied.root_stem_succ τ j

theorem evaluate_initialFreshStemSource (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    evaluateFramed v (initialFreshStemSource H j) = initialStemField H v j := by
  rw [initialFreshStemSource, evaluateFramed, Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, initialStemField]

theorem initialFreshStemCoordinates_eq_actualFreshCoefficient
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (j : ℕ) (r : Fin m) :
    initialFreshStemCoordinates H v j r =
      actualFreshCoefficient (initialFreshStemSource H j) v r := by
  change _ = (Finsupp.linearCombination ℝ
    (fun τ => rootPairFreshSampleWeight τ v r)) (initialFreshStemSource H j)
  rw [initialFreshStemSource, Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply,
    rootPairFreshSampleWeight_eq_sourceFresh, initialFreshStemCoordinates,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem initialFreshStemSource_isSymm (H : FramedCombination)
    (hgrammar : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀ v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    (evaluateFramed v (initialFreshStemSource H j)).IsSymm := by
  cases j with
  | zero => simpa only [initialFreshStemSource_zero] using hsymm v
  | succ j =>
    rw [initialFreshStemSource_succ, evaluate_sourceMap_some,
      ← evaluate_horizontalStemExpansion_of_support H hgrammar v j]
    exact evaluate_isSymm _ v

/-- The existing geometric trace bound at 128 copies, retaining every added
stem edge. The original source alone pays `4^Dv`; the depth has no growing base. -/
theorem integral_initialFreshStemSource_norm128_le
    (hd : 0 < d) (H : FramedCombination)
    (hgrammar : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀ v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2) (j : ℕ)
    (hsmall : (2 * (fixedWordCoreBase (128 * (Dv + j + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ, ‖evaluateFramed v (initialFreshStemSource H j)‖^128
      ∂gaussianSample d m) ≤ (d : ℝ) * (4 * (A * 4^Dv) * (7 / 8 : ℝ)^j)^128 := by
  cases j with
  | zero =>
    simpa only [initialFreshStemSource_zero, sourceMap_none, pow_zero, mul_one, Nat.add_zero] using
      integral_sourceMap_norm128_of_support_le (T := 0) hd H hgrammar hsymm hsize
        hA hL1 hγ hγ1 hcal hsmall none (by simp)
  | succ j =>
    let f := horizontalStemExpansion H j
    have hcost : ∀ t ∈ f.support, t.cost ≤ Dv + j + 1 := by
      intro t ht
      have hv := horizontalStemExpansion_support_vertexCount_of_support H hgrammar Dv j hsize t ht
      rw [Cactus.encode_vertexCount] at hv
      omega
    have hsm : (2 * (fixedWordCoreBase (128 * (Dv + j + 1)) : ℝ)) / d ≤ 1 / 2 := by
      apply le_trans _ hsmall
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      exact_mod_cast Nat.mul_le_mul_left 2
        (fixedWordCoreBase_mono (by omega : 128 * (Dv + j + 1) ≤ 128 * (Dv + (j + 1) + 2)))
    have hmass := horizontalStemExpansion_geometric_mass_le H j hL1
    have ht := geometric_proper_trace_moment (by decide : 0 < 128) hd f
      (horizontalStemExpansion_support_proper H j) hcost hcal hγ hγ1 hsm
    have hn : (∫ v : Fin m → Fin d → ℝ, ‖evaluate v f‖^128 ∂gaussianSample d m) ≤
        (d : ℝ) * (4 * A * (7 / 8 : ℝ)^(j + 1))^128 := by
      apply (integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) 128))
        (evaluate_trace_pow_integrable f 128) (Filter.Eventually.of_forall (fun v =>
          (by have h := norm_even_le_symmetric_trace (q := 64) (evaluate_isSymm f v) (by norm_num); rwa [show 2 * 64 = 128 by norm_num] at h)))).trans
      apply (le_abs_self _).trans (ht.trans _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      apply pow_le_pow_left₀ (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 4)
    have he (v : Fin m → Fin d → ℝ) :
        evaluateFramed v (initialFreshStemSource H (j + 1)) = evaluate v f := by
      rw [initialFreshStemSource_succ, evaluate_sourceMap_some]
      exact (evaluate_horizontalStemExpansion_of_support H hgrammar v j).symm
    simp_rw [he]
    apply hn.trans
    gcongr
    exact le_mul_of_one_le_right hA (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))

/-- All coordinates of the actual fresh stem are controlled under the full
sample law. The source moment is taken under the smaller, deleted-row law. -/
theorem initialFreshStemCoordinates_max_failure_le
    (hd : 0 < d) (H : FramedCombination)
    (hgrammar : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀ v : Fin n → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ1 : γ ≤ 3 / 4) (hcal : (n + 1 : ℝ) / (d : ℝ)^2 = γ / 2)
    (j : ℕ)
    (hsmall : (2 * (fixedWordCoreBase (128 * (Dv + j + 2)) : ℝ)) / d ≤ 1 / 2) :
    gaussianSample d (n + 1) {v | ∃ r,
      8192 * ((A * 4^Dv) * (7 / 8 : ℝ)^j) * (d : ℝ)^(-7 / 16 : ℝ) <
        |initialFreshStemCoordinates H v j r|} ≤ ENNReal.ofReal (1 / (d : ℝ)^5) := by
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hL1)
    simp [hHz, hAz, initialFreshStemCoordinates]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let γ' : ℝ := 2 * ((n : ℝ) / (d : ℝ)^2)
  have hγ' : 0 ≤ γ' := by dsimp [γ']; positivity
  have hγ'1 : γ' ≤ 3 / 4 := by
    have hn : (n : ℝ) / (d : ℝ)^2 ≤ (n + 1 : ℝ) / (d : ℝ)^2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [hcal] at hn
    dsimp [γ']
    linarith only [hn, hγ1]
  have hcal' : (n : ℝ) / (d : ℝ)^2 = γ' / 2 := by dsimp [γ']; ring
  have hm : (n + 1 : ℝ) ≤ (d : ℝ)^2 := by
    apply (div_le_one (sq_pos_of_pos hdR)).mp
    rw [hcal]
    linarith only [hγ1]
  let G := initialFreshStemSource H j
  have hmoment := integral_initialFreshStemSource_norm128_le hd H hgrammar hsymm hsize
    hA hL1 hγ' hγ'1 hcal' j hsmall
  have hmoment' : (∫ v : Fin n → Fin d → ℝ, ‖evaluateFramed v G‖^128 ∂gaussianSample d n) ≤
      (d : ℝ) * (4 * ((A * 4^Dv) * (7 / 8 : ℝ)^j))^128 := by
    simpa only [G, mul_assoc] using hmoment
  have hh := freshQuadratic_max_failure_le hd
    (fun v : Fin n → Fin d → ℝ => evaluateFramed v G) (evaluateFramed_measurable G)
    (fun v => initialFreshStemSource_isSymm H hgrammar hsymm v j)
    (fun v => VerticalMPCollision.evaluateFramed_trace_eq_zero v G)
    (integrable_polynomial_matrix_norm_pow _ (evaluateFramed_isPolyFn G) 128)
    (show 0 < (A * 4^Dv) * (7 / 8 : ℝ)^j by positivity) hmoment' hm
  simpa only [initialFreshStemCoordinates_eq_actualFreshCoefficient, actualFreshCoefficient,
    signedRootPairFresh_eq_deleted_quadratic, G] using hh

theorem initialFreshStemCoordinates_max_failure_le_of_support
    (hd : 0 < d) (H : FramedCombination)
    (hgrammar : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀ (n : ℕ) (v : Fin n → Fin d → ℝ), (evaluateFramed v H).IsSymm)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ1 : γ ≤ 3 / 4) (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2)
    (j : ℕ)
    (hsmall : (2 * (fixedWordCoreBase (128 * (Dv + j + 2)) : ℝ)) / d ≤ 1 / 2) :
    gaussianSample d m {v | ∃ r,
      8192 * ((A * 4^Dv) * (7 / 8 : ℝ)^j) * (d : ℝ)^(-7 / 16 : ℝ) <
        |initialFreshStemCoordinates H v j r|} ≤ ENNReal.ofReal (1 / (d : ℝ)^5) := by
  cases m with
  | zero => simp
  | succ n =>
    exact initialFreshStemCoordinates_max_failure_le hd H hgrammar (hsymm n) hsize
      hA hL1 hγ1 (by simpa only [Nat.cast_add, Nat.cast_one] using hcal) j hsmall

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_lambda_coordinates` -/

section

/-! The exact positive-depth mixed term is a lift on the fresh root of `zLead`.
Its finite excluded-coordinate coefficient is retained with natural subtraction.
The depth-zero source derivative is a separate term. -/

open Matrix Polynomial
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion CompressedLiftGram VerticalLongNormalOccupied
  MPInsertion.GaussianIBP ProperRecursion

variable {d m : ℕ}

noncomputable def initialLambdaCoefficient (τ : FramedShape) (d : ℕ) : ℝ :=
  2 * ((d - (τ.interior + 2) - 1 : ℕ) : ℝ) / (d : ℝ)

theorem rootInitialOldBase_eval (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (S : Fin (τ.squares + 1) ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d) :
    rootInitialOldBase τ v S c =
      v (S 0) (c 0) * v (S 0) (c 1) *
        τ.toShape.labelingWeight v (Fin.Embedding.tail S) c := by
  simp only [rootInitialOldBase, rootInitialOldBasePolynomial, map_mul,
    MvPolynomial.eval_X, sourceLabelPolynomial_eval]

theorem sum_zLead_labelingWeight_eq_fresh_hermite (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares + 1) ↪ Fin m) :
    (∑ C : Fin (τ.interior + 2 + 1) ↪ Fin d,
      (zLead τ.toShape).labelingWeight v S C) =
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        (∑ a : ↥(Set.range c)ᶜ, (sampleHermite d 2).eval (v (S 0) a.val)) *
          rootInitialOldBase τ v S c := by
  have hLR : τ.toShape.left ≠ τ.toShape.right := by
    change (0 : Fin (τ.interior + 2)) ≠ 1
    norm_num
  let G : Fin d → (Fin (τ.interior + 2) ↪ Fin d) → ℝ := fun a c =>
    (sampleHermite d 2).eval (v (S 0) a) * rootInitialOldBase τ v S c
  have he (C : Fin (τ.interior + 2 + 1) ↪ Fin d) :
      (zLead τ.toShape).labelingWeight v S C = G (C 0) (Fin.Embedding.tail C) := by
    rw [zLead_labelingWeight τ.toShape hLR]
    dsimp only [G]
    rw [rootInitialOldBase_eval]
    change (sampleHermite d 2).eval (v (S 0) (C 0)) *
      v (S 0) (C (Fin.succ 0)) * v (S 0) (C (Fin.succ 1)) *
      τ.toShape.labelingWeight v (Fin.Embedding.tail S) (Fin.Embedding.tail C) =
      (sampleHermite d 2).eval (v (S 0) (C 0)) *
        (v (S 0) (C (Fin.succ 0)) * v (S 0) (C (Fin.succ 1)) *
          τ.toShape.labelingWeight v (Fin.Embedding.tail S) (Fin.Embedding.tail C))
    ring
  simp_rw [he]
  rw [sum_cons_eq_compl]
  simp only [G, ← Finset.sum_mul]

/-- The finite coefficient includes both orientations of the original pair of
fresh marks; this statement is valid even when the label pool is empty. -/
theorem rootSingleInitialCoordinates_eq_rootedLiftCoordinates (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootSingleInitialCoordinates τ v =
      initialLambdaCoefficient τ d • rootedLiftCoordinates (zLead τ.toShape) 0 v := by
  rw [rootSingleInitialCoordinates_eq_fresh_hermite]
  funext r
  simp only [rootInitialFreshHermiteCoordinates, rootedLiftCoordinates,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, initialLambdaCoefficient]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : S 0 = r
  · simp only [hS, ite_true]
    erw [ite_eq_left hS]
    erw [sum_zLead_labelingWeight_eq_fresh_hermite τ v S]
    rw [hS, Finset.mul_sum]
  · simp only [hS, ite_false]
    erw [ite_eq_right hS, mul_zero]

theorem rootSingleBoundaryCollision_eq_rootedLift (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootSingleBoundaryCollision τ v =
      initialLambdaCoefficient τ d • rootedLift (zLead τ.toShape) 0 v := by
  rw [rootSingleBoundaryCollision_eq_offdiagLift,
    rootSingleInitialCoordinates_eq_rootedLiftCoordinates, map_smul]
  rfl

/-- Only positive depths use the newest-root lambda family. -/
theorem initialMixedStemField_succ_eq_rootedLift (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    initialMixedStemField H v (j + 1) =
      ∑ τ ∈ H.support, (H τ * initialLambdaCoefficient (FramedShape.stem j τ) d) •
        rootedLift (zLead (FramedShape.stem j τ).toShape) 0 v := by
  simp only [initialMixedStemField, rootSingleBoundaryCollision_eq_rootedLift, mul_smul]

end EllipsoidFitting.Graph.BetaInsertion

end
