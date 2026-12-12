import proof.initial.pair
import proof.beta.insertion_transport
import graph.vertical.full.fresh
import graph.offdiag.schur.original.root_receiver_alphabet
import proof.beta.insertion_lift
import proof.beta.insertion_lift_parity
import proof.initial.pair_beta_geometry
import proof.horizontal_source
import proof.beta.insertion_beta
import proof.beta.insertion_lift_transfer
import proof.vertical.long_single_created
import proof.beta.insertion_leading_polynomial

/-!
# Pair beta d0 remainder family

This module collects the following parts, each in its own section:

- `pair_stem_form`: Exact first-order stem decomposition of the true inverse insertion
- `pair_beta_remainder_algebra`: Exact beta and remainder fields in the actual fresh-stem insertion
- `pair_beta_remainder_family`: Actual AT-rest family of the original signed horizontal source
- `pair_beta_d0_remainder_family`: Actual old-output fresh-D0 remainder in rho3
-/

/-! ## `pair_stem_form` -/

section

/-!
# Exact first-order stem decomposition of the true inverse insertion

This is D2 at the actual sample and actual inverse. The collision residual and
boundary discrepancy retain their exact signed fields; no estimate or symmetry
of individual source shapes is assumed. Their quantitative bounds are separate.
-/

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel InitialPairSequence ProperRecursion
  MPInsertion.GaussianIBP VerticalRootPairWick.OriginalSourceOpening

variable {d m : ℕ}

/-- D2 for an arbitrary matrix sequence and actual fresh sample-coordinate
sources. The exact source and boundary residuals remain explicit. -/
theorem inverseInsertionReceiver_stem_decomposition
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    (γ : ℝ) (Y : ℕ → Mat d) (f : ℕ → Fin m → ℝ) (B : ℕ → Mat d) (K : ℕ) :
    inverseInsertionReceiver v (Y 0) =
      (1 - γ) • inverseInsertionReceiver v (alternatingSeries Y K) +
        offdiagReceiver v (∑ j ∈ Finset.range K, (-1 : ℝ)^j •
          offdiagLift v ((traceFreeDiagonalCoordinates v *
            (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ f j)) -
        inverseInsertionReceiver v (∑ j ∈ Finset.range K, (-1 : ℝ)^j •
          (offdiagLift v (f j) - Y (j + 1) - B j)) +
        (γ * (-1 : ℝ)^K) • inverseInsertionReceiver v (Y K) +
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j •
          inverseInsertionReceiver v (γ • Y j - B j)) := by
  have h := linearMap_firstOrder_decomposition (inverseInsertionReceiverLinearMap v)
    γ Y (fun j => offdiagLift v (f j)) B K
  simp only [inverseInsertionReceiverLinearMap_apply] at h
  have hs : (∑ j ∈ Finset.range K, (-1 : ℝ)^j •
      inverseInsertionReceiver v (offdiagLift v (f j))) =
      offdiagReceiver v (∑ j ∈ Finset.range K, (-1 : ℝ)^j •
        offdiagLift v ((traceFreeDiagonalCoordinates v *
          (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ f j)) := by
    obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
    have hm := (map_sum R (fun j => (-1 : ℝ)^j • offdiagLift v
      ((traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ f j))
      (Finset.range K)).symm
    simp only [map_smul] at hm
    simpa only [hR, inverseInsertionReceiver_offdiagLift v hG] using hm
  rw [hs] at h
  simpa only [alternatingSeries] using h

/-- The original signed source with its literal `j` added stems. -/
noncomputable def initialStemField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  ∑ τ ∈ H.support, H τ • (FramedShape.stem j τ).toShape.matrix v

/-- The actual fresh sample coordinates of the signed stem source. -/
noncomputable def initialFreshStemCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Fin m → ℝ :=
  ∑ τ ∈ H.support, H τ • sourceFreshSampleWeight (FramedShape.stem j τ) v

/-- Both orientations and the natural finite sample-exclusion coefficient
are retained in the boundary field. -/
noncomputable def initialBoundaryStemField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  ∑ τ ∈ H.support, H τ • boundaryPairLeadingMatrix (FramedShape.stem j τ) v

/-- Exact collision residual before any centered-family identification. -/
noncomputable def initialFreshStemCollision (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) : Mat d :=
  offdiagLift v (initialFreshStemCoordinates H v j) - initialStemField H v (j + 1) -
    initialBoundaryStemField H v j

/-- Exact boundary discrepancy, including both orientations of each source.
Its reduction to a square-count coefficient uses the horizontal-span identities. -/
noncomputable def initialBoundaryStemDiscrepancy (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (j : ℕ) : Mat d :=
  γ • initialStemField H v j - initialBoundaryStemField H v j

/-- The finite actual beta source, before its leading/remainder expansion. -/
noncomputable def initialBetaSource (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  ∑ j ∈ Finset.range K, (-1 : ℝ)^j • offdiagLift v
    ((traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ
      initialFreshStemCoordinates H v j)

theorem initialStemField_zero (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    initialStemField H v 0 = evaluateFramed v H := by
  simp only [initialStemField, FramedShape.stem, evaluateFramed,
    Finsupp.linearCombination_apply, Finsupp.sum]

/-- D2 instantiated on the actual original signed stems and true inverse.
It is valid at every finite cap, including zero, without a source symmetry assumption. -/
theorem inverseInsertionReceiver_initial_stem_decomposition
    (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (K : ℕ) :
    inverseInsertionReceiver v (evaluateFramed v H) =
      (1 - γ) • inverseInsertionReceiver v (alternatingSeries (initialStemField H v) K) +
        offdiagReceiver v (initialBetaSource H v K) -
        inverseInsertionReceiver v (∑ j ∈ Finset.range K,
          (-1 : ℝ)^j • initialFreshStemCollision H v j) +
        (γ * (-1 : ℝ)^K) • inverseInsertionReceiver v (initialStemField H v K) +
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j •
          inverseInsertionReceiver v (initialBoundaryStemDiscrepancy H v γ j)) := by
  simpa only [initialStemField_zero, initialBetaSource, initialFreshStemCollision,
    initialBoundaryStemDiscrepancy] using
    inverseInsertionReceiver_stem_decomposition v hG γ (initialStemField H v)
      (initialFreshStemCoordinates H v) (initialBoundaryStemField H v) K

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_remainder_algebra` -/

section

/-! # Exact beta and remainder fields in the actual fresh-stem insertion

The first remainder is AT applied to the leading diagonal shape, with its beta
pattern removed. The second is AT applied to the old-output fresh-D0 remainder.
Every coefficient, including the trace-projector factor, remains literal.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord CompressedLiftGram
open HorizontalSpaceSupport OriginalEstimatesProof ProperRecursion MPInsertion.GaussianIBP
  VerticalRootPairWick.OriginalSourceOpening

variable {d m : ℕ}

noncomputable def diagonalLiftLinearMap (v : Fin m → Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] Mat d :=
  (offdiagLift v).comp (Matrix.mulVecLin (traceFreeDiagonalCoordinates v))

@[simp] theorem diagonalLiftLinearMap_apply (v : Fin m → Fin d → ℝ) (z : Fin d → ℝ) :
    diagonalLiftLinearMap v z = diagonalLift v z := rfl

noncomputable def matrixDiagonalLinearMap (d : ℕ) : Mat d →ₗ[ℝ] (Fin d → ℝ) where
  toFun X i := X i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem matrixDiagonalLinearMap_diagonal (z : Fin d → ℝ) :
    matrixDiagonalLinearMap d (Matrix.diagonal z) = z := by
  ext i
  change Matrix.diagonal z i i = z i
  simp

@[simp] theorem matrixDiagonalLinearMap_shape (σ : BipartiteShape)
    (v : Fin m → Fin d → ℝ) : matrixDiagonalLinearMap d (σ.matrix v) = shapeDiagonal σ v := rfl

/-- All non-beta terms of the second insertion, before any probability bound. -/
noncomputable def atRestMatrix (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ t : ATRestTerm σ, atCoeff σ d m t.1.1 t.1.2.1 t.1.2.2 •
    (atShape σ t.1.1 t.1.2.1 t.1.2.2).matrix v

theorem atRestMatrix_eq_erase (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) :
    atRestMatrix σ v = ∑ π ∈ Finset.univ.erase (betaPattern σ),
      ∑ β : Fin 3, ∑ b : Fin 2 → Bool,
        atCoeff σ d m π β b • (atShape σ π β b).matrix v := by
  unfold atRestMatrix
  rw [← Finset.sum_subtype (Finset.univ.filter (fun t : ATTerm σ => t.1 ≠ betaPattern σ))
    (fun _ => by simp)
    (fun t => atCoeff σ d m t.1 t.2.1 t.2.2 • (atShape σ t.1 t.2.1 t.2.2).matrix v),
    Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  have hs : Finset.univ.erase (betaPattern σ) =
      Finset.univ.filter (fun π : ATPattern σ => π ≠ betaPattern σ) := by
    ext π
    simp
  rw [hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases hπ : π = betaPattern σ <;> simp [hπ]

theorem sum_betaPattern_terms (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (v : Fin m → Fin d → ℝ) :
    (∑ β : Fin 3, ∑ b : Fin 2 → Bool,
      atCoeff σ d m (betaPattern σ) β b • (atShape σ (betaPattern σ) β b).matrix v) =
      (1 - 1 / (d : ℝ)) • (betaRaw σ).matrix v := by
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · rw [Finset.sum_eq_single (fun _ : Fin 2 => true)]
    · rw [atCoeff_betaPattern σ hσ, atShape_betaPattern,
        ← betaRaw_matrix_eq_betaShape σ hσ]
    · intro b _ hb
      have hz : atCoeff σ d m (betaPattern σ) 0 b = 0 := by
        by_contra hc
        exact hb (at_beta_choices σ 0 b hc).2
      simp [hz]
    · simp
  · intro β _ hβ
    apply Finset.sum_eq_zero
    intro b _
    have hz : atCoeff σ d m (betaPattern σ) β b = 0 := by
      by_contra hc
      exact hβ (at_beta_choices σ β b hc).1
    simp [hz]
  · simp

/-- Exact beta-plus-rest decomposition, with the original projector coefficient. -/
theorem diagonalLift_eq_beta_add_rest (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (hdiag : σ.left = σ.right)
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    diagonalLift v (shapeDiagonal σ v) =
      (1 - 1 / (d : ℝ)) • (betaRaw σ).matrix v + atRestMatrix σ v := by
  rw [diagonalLift_eq_terms σ hdiag hd v, atRestMatrix_eq_erase]
  rw [← sum_betaPattern_terms σ hσ v]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ (betaPattern σ))).symm

theorem atRestMatrix_isSymm (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    (atRestMatrix σ v).IsSymm := by
  have he : atRestMatrix σ v = diagonalLift v (shapeDiagonal σ v) -
      (1 - 1 / (d : ℝ)) • (betaRaw σ).matrix v := by
    rw [diagonalLift_eq_beta_add_rest σ hσ hdiag hd v]
    module
  rw [he]
  exact (offdiagLift_isSymm v _).sub ((betaRaw_matrix_isSymm σ v).smul _)

theorem atRestMatrix_offDiag (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdiag : σ.left = σ.right) (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (atRestMatrix σ v) = atRestMatrix σ v := by
  have he : atRestMatrix σ v = diagonalLift v (shapeDiagonal σ v) -
      (1 - 1 / (d : ℝ)) • (betaRaw σ).matrix v := by
    rw [diagonalLift_eq_beta_add_rest σ hσ hdiag hd v]
    module
  rw [he, map_sub, map_smul, offdiagProjection_matrix _ (betaRaw_left_ne_right σ)]
  congr 1
  exact offdiagProjection_idempotent _

/-- The fresh D0 remainder consists precisely of the old-output patterns. -/
noncomputable def freshD0RestMatrix (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ x : Fin σ.circles, d0Matrix σ (none, some x) v

noncomputable def freshD0RestCoordinates (σ : BipartiteShape)
    (v : Fin m → Fin d → ℝ) : Fin d → ℝ := matrixDiagonalLinearMap d (freshD0RestMatrix σ v)

theorem freshClosureCoordinates_eq_lead_add_rest (σ : BipartiteShape)
    (hLR : σ.left ≠ σ.right) (v : Fin m → Fin d → ℝ) :
    (centeredSquareCoordinates v)ᵀ *ᵥ freshConstraintCoordinates σ v =
      shapeDiagonal (zLead σ) v + freshD0RestCoordinates σ v := by
  have h := congrArg (matrixDiagonalLinearMap d)
    (fresh_diagonal_closure_eq_lead_add_rest σ hLR v)
  simpa only [map_add, matrixDiagonalLinearMap_diagonal, matrixDiagonalLinearMap_shape,
    freshD0RestCoordinates, freshD0RestMatrix] using h

/-- The two remainder fields of the literal fresh constraint insertion. -/
theorem freshBeta_eq_lead_add_rests (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hLR : σ.left ≠ σ.right) (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    offdiagLift v ((traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ
      freshConstraintCoordinates σ v) =
      (1 - 1 / (d : ℝ)) • (initialBetaShape σ).matrix v + atRestMatrix (zLead σ) v +
        diagonalLift v (freshD0RestCoordinates σ v) := by
  rw [traceFreeDiagonalCoordinates_mul_transpose, ← Matrix.mulVec_mulVec]
  change diagonalLift v ((centeredSquareCoordinates v)ᵀ *ᵥ freshConstraintCoordinates σ v) = _
  rw [freshClosureCoordinates_eq_lead_add_rest σ hLR v]
  change diagonalLiftLinearMap v (shapeDiagonal (zLead σ) v + freshD0RestCoordinates σ v) = _
  rw [map_add, diagonalLiftLinearMap_apply, diagonalLiftLinearMap_apply,
    diagonalLift_eq_beta_add_rest (zLead σ) (zLead_admissible σ hσ)
      (zLead_left_eq_right σ) hd v]
  rfl

theorem freshConstraintCoordinates_toShape (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshConstraintCoordinates τ.toShape v = sourceFreshSampleWeight τ v := by
  ext r
  unfold freshConstraintCoordinates sourceFreshSampleWeight sourceColumnScalar
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : r ∉ Set.range s
  · simp only [ite_eq_left hs]
    erw [ite_eq_left hs]
    apply Finset.sum_congr
    · congr
    · intros
      rfl
  · simp only [ite_eq_right hs, Finset.sum_const_zero]
    erw [ite_eq_right hs]

/-- The actual leading beta field, indexed by the original signed source. -/
noncomputable def initialBetaLeadField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  (1 - 1 / (d : ℝ)) • ∑ j ∈ Finset.range K, (-1 : ℝ)^j •
    (∑ τ ∈ H.support, H τ • (initialBetaStem τ j).matrix v)

noncomputable def initialBetaATRestField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  ∑ j ∈ Finset.range K, (-1 : ℝ)^j •
    (∑ τ ∈ H.support, H τ • atRestMatrix (zLead (FramedShape.stem j τ).toShape) v)

noncomputable def initialBetaD0RestField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  ∑ j ∈ Finset.range K, (-1 : ℝ)^j •
    (∑ τ ∈ H.support, H τ • freshD0RestMatrix (FramedShape.stem j τ).toShape v)

/-- Actual D2 beta source: its static and precisely the two fields in rho3. -/
theorem initialBetaSource_eq_lead_add_rests (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, HorizontalSpaceSupport.ProperHorizontalShape τ) (K : ℕ)
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    initialBetaSource H v K = initialBetaLeadField H v K + initialBetaATRestField H v K +
      diagonalLift v (matrixDiagonalLinearMap d (initialBetaD0RestField H v K)) := by
  have hterm (τ : FramedShape) (hτ : τ ∈ H.support) (j : ℕ) :=
    freshBeta_eq_lead_add_rests (FramedShape.stem j τ).toShape
      (FramedShape.admissible_stem j (HorizontalSpaceSupport.ProperHorizontalShape.admissible
        (hH τ hτ)))
      (by exact Fin.zero_ne_one) hd v
  simp only [initialBetaSource, initialFreshStemCoordinates, Matrix.mulVec_sum,
    Matrix.mulVec_smul, map_sum, map_smul]
  simp_rw [← freshConstraintCoordinates_toShape]
  simp only [initialBetaLeadField, initialBetaATRestField, initialBetaD0RestField]
  change _ = _ + _ + diagonalLiftLinearMap v
    (matrixDiagonalLinearMap d (∑ j ∈ Finset.range K, (-1 : ℝ)^j •
      ∑ τ ∈ H.support, H τ • freshD0RestMatrix (FramedShape.stem j τ).toShape v))
  simp only [map_sum, map_smul, diagonalLiftLinearMap_apply]
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [hterm τ hτ j]
  simp only [smul_add, smul_smul, initialBetaStem, initialBetaShape,
    freshD0RestCoordinates ]
  module

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_remainder_family` -/

section

/-! # Actual AT-rest family of the original signed horizontal source -/

open Matrix
open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
open HorizontalSpaceSupport OriginalEstimatesProof ProperRecursion
open CompressedLiftGram

variable {d m : ℕ}

theorem initialZLeadStem_activeDegree_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) : ∀ x, activeDegree (zLead (FramedShape.stem j τ).toShape) x ≤ 7 :=
  (zLeadClosureIso _ (FramedShape.admissible_stem j hτ.admissible)).activeDegree_le
    (d0Shape_activeDegree_le _ (horizontalStem_activeDegree_le hτ j) _ _ _)

theorem initialZLeadStem_index_le {τ : FramedShape} (hτ : ProperHorizontalShape τ) (j : ℕ) :
    ∀ s c, (zLead (FramedShape.stem j τ).toShape).index s c ≤ 2 := by
  have hI : ∀ s c, (FramedShape.stem j τ).toShape.index s c ≤ 2 :=
    fun s c => FramedShape.stem_boundedIndex j hτ.boundedIndex s.val c.val
  simpa only [max_self] using zLead_index_le _ hI

theorem initialZLeadStem_vertexCount (τ : FramedShape) (j : ℕ) :
    (zLead (FramedShape.stem j τ).toShape).vertexCount = τ.toShape.vertexCount + 3 * j + 2 := by
  simp only [vertexCount  , FramedShape.toShape_squares,
    FramedShape.toShape_circles, FramedShape.stem_squares, FramedShape.stem_interior]
  omega

theorem initialZLeadStem_evenParity {τ : FramedShape} (hτ : ProperHorizontalShape τ) (j : ℕ) :
    EvenRows (zLead (FramedShape.stem j τ).toShape) ∧
      ∀ c, ∑ s, ((zLead (FramedShape.stem j τ).toShape).index s c : ZMod 2) = 0 := by
  obtain ⟨hr, hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity hτ
  obtain ⟨hrj, hcj⟩ := boundaryParity_stem τ hr hc j
  exact ⟨zLead_evenRows _ hrj, zLead_columnParity _ hcj⟩

noncomputable def initialZLeadStemTraversal {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) : Traversal (zLead (FramedShape.stem j τ).toShape) :=
  zLeadTraversal _ (FramedShape.admissible_stem j hτ.admissible) (stemTraversal τ hτ.traversal j)

theorem initialZLeadStemTraversal_roots_card_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : (initialZLeadStemTraversal hτ j).roots.card ≤ 7 := by
  have h1 := zLeadTraversal_roots_card_le _ (FramedShape.admissible_stem j hτ.admissible)
    (stemTraversal τ hτ.traversal j)
  have h2 := stemTraversal_roots_card_le τ hτ.traversal j
  rw [hτ.traversal_roots_card] at h2
  change (zLeadTraversal _ _ _).roots.card ≤ _
  omega

noncomputable def initialZLeadStemWeights {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) : BranchWeights (initialZLeadStemTraversal hτ j) :=
  zLeadWeights (FramedShape.admissible_stem j hτ.admissible) (hτ.stemWeights j)
    (horizontalStem_activeDegree_le hτ j)

def initialZLeadBranchConstant : ℕ := 12^2 * (Nat.factorial 7)^4

theorem initialZLeadStemWeights_factor_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : ℕ) : (initialZLeadStemWeights hτ j).factor ≤
      initialZLeadBranchConstant * 12^τ.toShape.vertexCount := by
  calc (initialZLeadStemWeights hτ j).factor
      ≤ (hτ.stemWeights j).factor * (Nat.factorial 7)^4 :=
        zLeadWeights_factor_le _ _ (horizontalStem_activeDegree_le hτ j)
    _ ≤ 12^(τ.toShape.vertexCount + 2) * (Nat.factorial 7)^4 :=
        Nat.mul_le_mul_right _ (hτ.stemWeights_factor_le j)
    _ = _ := by rw [pow_add]; unfold initialZLeadBranchConstant; ring

noncomputable def initialZLeadFamilyShape (H : FramedCombination) (T : ℕ)
    (p : InitialBetaIndex H T) : BipartiteShape := zLead (FramedShape.stem p.1.val p.2.val).toShape

noncomputable def initialBetaSourceCoefficient (H : FramedCombination) (T : ℕ)
    (p : InitialBetaIndex H T) : ℝ := (-1 : ℝ)^p.1.val * H p.2.val

abbrev InitialBetaATRestIndex (H : FramedCombination) (T : ℕ) :=
  ATRestFamily (initialZLeadFamilyShape H T)

noncomputable def initialBetaATRestShape (H : FramedCombination) (T : ℕ)
    (p : InitialBetaATRestIndex H T) : BipartiteShape :=
  atShape (initialZLeadFamilyShape H T p.1) p.2.1.1 p.2.1.2.1 p.2.1.2.2

noncomputable def initialBetaATRestCoefficient (H : FramedCombination) (T d m : ℕ)
    (p : InitialBetaATRestIndex H T) : ℝ := initialBetaSourceCoefficient H T p.1 *
  atCoeff (initialZLeadFamilyShape H T p.1) d m p.2.1.1 p.2.1.2.1 p.2.1.2.2

theorem initialBetaATRestShape_metadata (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaATRestIndex H T) :
    (∀ x, activeDegree (initialBetaATRestShape H T p) x ≤ 10) ∧
      (∀ s c, (initialBetaATRestShape H T p).index s c ≤ 6) ∧
      (initialBetaATRestShape H T p).vertexCount ≤ p.1.2.val.toShape.vertexCount + 3 * T + 6 := by
  have hτ := hH p.1.2.val p.1.2.property
  refine ⟨atShape_activeDegree_le _ (initialZLeadStem_activeDegree_le hτ p.1.1.val) _ _ _,
    atShape_index_le_unconditional _ (initialZLeadStem_index_le hτ p.1.1.val) _ _ _, ?_⟩
  have hs := atShape_size_le (initialZLeadFamilyShape H T p.1) p.2.1.1 p.2.1.2.1 p.2.1.2.2
  have hv := initialZLeadStem_vertexCount p.1.2.val p.1.1.val
  have hj := p.1.1.isLt
  change (atShape _ _ _ _).squares + (atShape _ _ _ _).circles ≤ _
  change (initialZLeadFamilyShape H T p.1).squares +
    (initialZLeadFamilyShape H T p.1).circles = _ at hv
  omega

theorem initialBetaATRestShape_admissible (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaATRestIndex H T)
    (hc : initialBetaATRestCoefficient H T d m p ≠ 0) :
    GeometricWord.Admissible (initialBetaATRestShape H T p) := by
  obtain ⟨hr, hp⟩ := initialZLeadStem_evenParity (hH p.1.2.val p.1.2.property) p.1.1.val
  exact admissible_atShape _ hr hp _ _ _ (right_ne_zero_of_mul hc)

noncomputable def initialBetaATRestTraversal (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaATRestIndex H T) :
    Traversal (initialBetaATRestShape H T p) :=
  atTraversal _ (initialZLeadStemTraversal (hH p.1.2.val p.1.2.property) p.1.1.val)
    p.2.1.1 p.2.1.2.1 p.2.1.2.2

theorem initialBetaATRestTraversal_roots_card_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaATRestIndex H T) :
    (initialBetaATRestTraversal H hH T p).roots.card ≤ 15 := by
  have h1 := atTraversal_roots_card_le _
    (initialZLeadStemTraversal (hH p.1.2.val p.1.2.property) p.1.1.val)
    p.2.1.1 p.2.1.2.1 p.2.1.2.2
  have h2 := initialZLeadStemTraversal_roots_card_le (hH p.1.2.val p.1.2.property) p.1.1.val
  change (atTraversal _ _ _ _ _).roots.card ≤ _
  omega

noncomputable def initialBetaATRestWeights (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaATRestIndex H T) :
    BranchWeights (initialBetaATRestTraversal H hH T p) :=
  atWeights (initialZLeadStemWeights (hH p.1.2.val p.1.2.property) p.1.1.val)
    (initialZLeadStem_activeDegree_le (hH p.1.2.val p.1.2.property) p.1.1.val)
    p.2.1.1 p.2.1.2.1 p.2.1.2.2

def initialBetaATRestBranchConstant : ℕ := initialZLeadBranchConstant * (Nat.factorial 10)^4

theorem initialBetaATRestWeights_factor_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaATRestIndex H T) :
    (initialBetaATRestWeights H hH T p).factor ≤
      initialBetaATRestBranchConstant * 12^p.1.2.val.toShape.vertexCount := by
  have hτ := hH p.1.2.val p.1.2.property
  calc (initialBetaATRestWeights H hH T p).factor
      ≤ (initialZLeadStemWeights hτ p.1.1.val).factor * (Nat.factorial 10)^4 :=
        atWeights_factor_le _ (initialZLeadStem_activeDegree_le hτ p.1.1.val) _ _ _
    _ ≤ (initialZLeadBranchConstant * 12^p.1.2.val.toShape.vertexCount) * (Nat.factorial 10)^4 :=
        Nat.mul_le_mul_right _ (initialZLeadStemWeights_factor_le hτ p.1.1.val)
    _ = _ := by unfold initialBetaATRestBranchConstant; ring

/-- The finite family is the literal AT-rest field in the exact decomposition. -/
theorem initialBetaATRest_combination (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    (∑ p : InitialBetaATRestIndex H T, initialBetaATRestCoefficient H T d m p •
      (initialBetaATRestShape H T p).matrix v) = initialBetaATRestField H v (T + 1) := by
  rw [Fintype.sum_sigma]
  simp only [initialBetaATRestCoefficient, initialBetaATRestShape,
    ← Finset.smul_sum, mul_smul]
  change (∑ p : InitialBetaIndex H T,
    initialBetaSourceCoefficient H T p • atRestMatrix (initialZLeadFamilyShape H T p) v) = _
  rw [Fintype.sum_prod_type]
  simp only [initialBetaSourceCoefficient, initialZLeadFamilyShape, mul_smul,
    ← Finset.smul_sum]
  unfold initialBetaATRestField
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl)
    (fun τ => H τ • atRestMatrix (zLead (FramedShape.stem j.val τ).toShape) v)]

theorem initialBetaLeadField_eq_family (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    initialBetaLeadField H v (T + 1) = initialBetaFamilySequence H T d v 0 :=
  (initialBetaFamilySequence_zero H T v).symm

theorem initialBetaATRestField_isSymm (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (K : ℕ)
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) : (initialBetaATRestField H v K).IsSymm := by
  change (initialBetaATRestField H v K)ᵀ = _
  simp only [initialBetaATRestField, Matrix.transpose_sum, Matrix.transpose_smul]
  apply Finset.sum_congr rfl
  intro j _
  refine congrArg (((-1 : ℝ)^j) • ·) ?_
  apply Finset.sum_congr rfl
  intro τ hτ
  refine congrArg ((H τ) • ·) ?_
  exact (atRestMatrix_isSymm _
    (zLead_admissible _ (FramedShape.admissible_stem j (hH τ hτ).admissible))
    (zLead_left_eq_right _) hd v).eq

theorem initialBetaATRestField_offDiag (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (K : ℕ)
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (initialBetaATRestField H v K) = initialBetaATRestField H v K := by
  simp only [initialBetaATRestField, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  refine congrArg (((-1 : ℝ)^j) • ·) ?_
  apply Finset.sum_congr rfl
  intro τ hτ
  refine congrArg ((H τ) • ·) ?_
  exact atRestMatrix_offDiag _
    (zLead_admissible _ (FramedShape.admissible_stem j (hH τ hτ).admissible))
    (zLead_left_eq_right _) hd v

@[simp] theorem initialBetaATRestField_zero (K : ℕ) (v : Fin m → Fin d → ℝ) :
    initialBetaATRestField 0 v K = 0 := by simp [initialBetaATRestField]

@[simp] theorem initialBetaD0RestField_zero (K : ℕ) (v : Fin m → Fin d → ℝ) :
    initialBetaD0RestField 0 v K = 0 := by simp [initialBetaD0RestField]

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_d0_remainder_family` -/

section

/-! # Actual old-output fresh-D0 remainder in rho3 -/

open Matrix
open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
open HorizontalSpaceSupport OriginalEstimatesProof ProperRecursion

variable {d m : ℕ}

noncomputable def initialStemFamilyShape (H : FramedCombination) (T : ℕ)
    (p : InitialBetaIndex H T) : BipartiteShape := (FramedShape.stem p.1.val p.2.val).toShape

abbrev FreshD0RestTerm (σ : BipartiteShape) := Fin σ.circles × Fin 3 × (Fin 2 → Bool)

abbrev InitialBetaD0RestIndex (H : FramedCombination) (T : ℕ) :=
  Σ p : InitialBetaIndex H T, FreshD0RestTerm (initialStemFamilyShape H T p)

noncomputable def initialBetaD0RestShape (H : FramedCombination) (T : ℕ)
    (p : InitialBetaD0RestIndex H T) : BipartiteShape :=
  d0Shape (initialStemFamilyShape H T p.1) (none, some p.2.1) p.2.2.1 p.2.2.2

noncomputable def initialBetaD0RestLocalCoefficient (H : FramedCombination) (T d m : ℕ)
    (p : InitialBetaD0RestIndex H T) : ℝ :=
  d0Coeff (initialStemFamilyShape H T p.1) d m (none, some p.2.1) p.2.2.1 p.2.2.2

noncomputable def initialBetaD0RestCoefficient (H : FramedCombination) (T d m : ℕ)
    (p : InitialBetaD0RestIndex H T) : ℝ :=
  initialBetaSourceCoefficient H T p.1 * initialBetaD0RestLocalCoefficient H T d m p

theorem initialStemFamilyShape_vertexCount (H : FramedCombination) (T : ℕ)
    (p : InitialBetaIndex H T) :
    (initialStemFamilyShape H T p).vertexCount = p.2.val.toShape.vertexCount + 3 * p.1.val := by
  simp only [initialStemFamilyShape, vertexCount, FramedShape.toShape_squares,
    FramedShape.toShape_circles, FramedShape.stem_squares, FramedShape.stem_interior]
  omega

theorem initialBetaD0RestShape_metadata (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaD0RestIndex H T) :
    (∀ x, activeDegree (initialBetaD0RestShape H T p) x ≤ 7) ∧
      (∀ s c, (initialBetaD0RestShape H T p).index s c ≤ 5) ∧
      (initialBetaD0RestShape H T p).vertexCount ≤ p.1.2.val.toShape.vertexCount + 3 * T + 2 := by
  have hτ := hH p.1.2.val p.1.2.property
  have hI : ∀ s c, (initialStemFamilyShape H T p.1).index s c ≤ 2 :=
    fun s c => FramedShape.stem_boundedIndex p.1.1.val hτ.boundedIndex s.val c.val
  refine ⟨d0Shape_activeDegree_le _ (horizontalStem_activeDegree_le hτ p.1.1.val) _ _ _,
    d0Shape_index_le _ (by exact Fin.zero_ne_one) hI _ _ _, ?_⟩
  have hs := d0Shape_size_le (initialStemFamilyShape H T p.1)
    (none, some p.2.1) p.2.2.1 p.2.2.2
  have hv := initialStemFamilyShape_vertexCount H T p.1
  have hj := p.1.1.isLt
  change (d0Shape _ _ _ _).squares + (d0Shape _ _ _ _).circles ≤ _
  refine hs.trans ?_
  change (initialStemFamilyShape H T p.1).vertexCount + 2 ≤ _
  rw [hv]
  omega

theorem initialBetaD0RestShape_admissible (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaD0RestIndex H T)
    (hc : initialBetaD0RestCoefficient H T d m p ≠ 0) :
    GeometricWord.Admissible (initialBetaD0RestShape H T p) :=
  d0Fresh_admissible _ (FramedShape.admissible_stem p.1.1.val
    (hH p.1.2.val p.1.2.property).admissible) _ _ _ (right_ne_zero_of_mul hc)

theorem initialBetaD0RestShape_left_eq_right (H : FramedCombination) (T : ℕ)
    (p : InitialBetaD0RestIndex H T) :
    (initialBetaD0RestShape H T p).left = (initialBetaD0RestShape H T p).right :=
  d0Shape_left_eq_right _ _ _ _

noncomputable def initialBetaD0RestTraversal (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaD0RestIndex H T) :
    Traversal (initialBetaD0RestShape H T p) :=
  d0Traversal _ (stemTraversal p.1.2.val (hH p.1.2.val p.1.2.property).traversal p.1.1.val)
    (none, some p.2.1) p.2.2.1 p.2.2.2

theorem initialBetaD0RestTraversal_roots_card_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaD0RestIndex H T) :
    (initialBetaD0RestTraversal H hH T p).roots.card ≤ 7 := by
  have hτ := hH p.1.2.val p.1.2.property
  have h1 := d0Traversal_roots_card_le _ (stemTraversal p.1.2.val hτ.traversal p.1.1.val)
    (none, some p.2.1) p.2.2.1 p.2.2.2
  have h2 := stemTraversal_roots_card_le p.1.2.val hτ.traversal p.1.1.val
  rw [hτ.traversal_roots_card] at h2
  change (d0Traversal _ _ _ _ _).roots.card ≤ _
  omega

noncomputable def initialBetaD0RestWeights (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaD0RestIndex H T) :
    BranchWeights (initialBetaD0RestTraversal H hH T p) :=
  d0Weights ((hH p.1.2.val p.1.2.property).stemWeights p.1.1.val)
    (none, some p.2.1) p.2.2.1 p.2.2.2 (initialBetaD0RestShape_metadata H hH T p).1

theorem initialBetaD0RestWeights_factor_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaD0RestIndex H T) :
    (initialBetaD0RestWeights H hH T p).factor ≤
      initialZLeadBranchConstant * 12^p.1.2.val.toShape.vertexCount := by
  have hτ := hH p.1.2.val p.1.2.property
  calc (initialBetaD0RestWeights H hH T p).factor
      ≤ (hτ.stemWeights p.1.1.val).factor * (Nat.factorial 7)^4 :=
        d0Weights_factor_le _ _ _ _ (initialBetaD0RestShape_metadata H hH T p).1
    _ ≤ 12^(p.1.2.val.toShape.vertexCount + 2) * (Nat.factorial 7)^4 :=
        Nat.mul_le_mul_right _ (hτ.stemWeights_factor_le p.1.1.val)
    _ = _ := by rw [pow_add]; unfold initialZLeadBranchConstant; ring

/-- Patternwise form of the existing exact D0 Hermite expansion. -/
theorem d0Matrix_eq_terms (σ : BipartiteShape) (π : D0Pattern σ)
    (v : Fin m → Fin d → ℝ) :
    d0Matrix σ π v = ∑ β : Fin 3, ∑ b : Fin 2 → Bool,
      d0Coeff σ d m π β b • (d0Shape σ π β b).matrix v := by
  rw [d0Matrix, h2dmatrix_eq_terms]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => ?_
  show (_ : ℝ) • (d0Raw σ π β b).matrix v = _
  rw [matrix_eq_prune (d0Raw σ π β b) v, smul_smul]
  rfl

theorem initialBetaD0Rest_combination (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    (∑ p : InitialBetaD0RestIndex H T, initialBetaD0RestCoefficient H T d m p •
      (initialBetaD0RestShape H T p).matrix v) = initialBetaD0RestField H v (T + 1) := by
  rw [Fintype.sum_sigma]
  simp only [initialBetaD0RestCoefficient, initialBetaD0RestLocalCoefficient,
    initialBetaD0RestShape, mul_smul, ← Finset.smul_sum, Fintype.sum_prod_type,
    ← d0Matrix_eq_terms]
  simp only [initialBetaSourceCoefficient, initialStemFamilyShape, mul_smul,
    ← Finset.smul_sum]
  unfold initialBetaD0RestField freshD0RestMatrix
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl)
    (fun τ => H τ • ∑ x : Fin (FramedShape.stem j.val τ).toShape.circles,
      d0Matrix (FramedShape.stem j.val τ).toShape (none, some x) v)]

theorem initialBetaD0Rest_combination_isSymm (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    (∑ p : InitialBetaD0RestIndex H T, initialBetaD0RestCoefficient H T d m p •
      (initialBetaD0RestShape H T p).matrix v).IsSymm := by
  change (∑ p : InitialBetaD0RestIndex H T, initialBetaD0RestCoefficient H T d m p •
    (initialBetaD0RestShape H T p).matrix v)ᵀ = _
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.transpose_smul]
  congr 1
  exact (matrix_isSymm_of_index_left_eq _ (fun s => by
    rw [initialBetaD0RestShape_left_eq_right]) v).eq

end EllipsoidFitting.Graph.BetaInsertion

end
