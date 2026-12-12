import graph.seed.first_wrap_contractions
import graph.exact_horizontal_chain_labels
import graph.fresh_boundary_pair_contractions
import graph.centered.semicircle_trace_copies
import graph.semicircle.recurrence

/-!
# Mp collision recurrence

This module collects the following parts, each in its own section:

- `repeated_row_split`: The actual repeated row in a general vertical wrap
- `mp_collision_recurrence`: Exact compensated one-wrap and MP graph recurrences
-/

/-! ## `repeated_row_split` -/

section

/-!
# The actual repeated row in a general vertical wrap

Injectivity makes the repeated old sample row unique.  When the old graph is
itself wrapped, separate its root from every nonroot row.  The root contributes
one literal pair contraction; the rest is retained without an estimate.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalRepeatedRowSplit

open WrapProductBridge PairLinearization SeedFirstWrapContractions

/-- Reindex by the unique old row carrying the repeated sample label. -/
theorem sum_repeated_sample_labels {n m : ℕ} (s : Fin n ↪ Fin m)
    (F : Fin m → ℝ) :
    (∑ a : Fin m, if a ∈ Set.range s then F a else 0) =
      ∑ b : Fin n, F (s b) := by
  rw [← Finset.sum_filter]
  have hrange : Finset.univ.filter (fun a => a ∈ Set.range s) =
      Finset.univ.map s := by
    ext a
    simp [Set.mem_range]
  rw [hrange, Finset.sum_map]

/-- All repeated rows, before selecting the previous root. -/
theorem repeatedSampleCollision_apply_of_ne (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    repeatedSampleCollision τ v i j =
      ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          ∑ b : Fin τ.squares, interaction τ v (s b) s c i j := by
  simp only [repeatedSampleCollision, ite_eq_right hij]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact sum_repeated_sample_labels s _

noncomputable def rootRepeatedSampleCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ S : Fin (τ.squares + 1) ↪ Fin m,
      ∑ C : Fin (τ.interior + 4) ↪ Fin d,
        interaction τ.wrap v (S 0) S C i j

noncomputable def nonrootRepeatedSampleCollision (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ S : Fin (τ.squares + 1) ↪ Fin m,
      ∑ C : Fin (τ.interior + 4) ↪ Fin d,
        ∑ b : Fin τ.squares, interaction τ.wrap v (S b.succ) S C i j

/-- The previous root and every deeper row form a disjoint exhaustive split. -/
theorem repeated_wrap_eq_root_add_nonroot (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    repeatedSampleCollision τ.wrap v =
      rootRepeatedSampleCollision τ v + nonrootRepeatedSampleCollision τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [repeatedSampleCollision, rootRepeatedSampleCollision,
      nonrootRepeatedSampleCollision, Matrix.add_apply, ite_true, add_zero]
  · rw [repeatedSampleCollision_apply_of_ne τ.wrap v i j hij]
    simp only [rootRepeatedSampleCollision, nonrootRepeatedSampleCollision,
      Matrix.add_apply, ite_eq_right hij]
    change (∑ S : Fin (τ.squares + 1) ↪ Fin m,
      ∑ C : Fin (τ.interior + 4) ↪ Fin d,
        ∑ b : Fin (τ.squares + 1), interaction τ.wrap v (S b) S C i j) =
      (∑ S : Fin (τ.squares + 1) ↪ Fin m,
        ∑ C : Fin (τ.interior + 4) ↪ Fin d,
          interaction τ.wrap v (S 0) S C i j) +
      ∑ S : Fin (τ.squares + 1) ↪ Fin m,
        ∑ C : Fin (τ.interior + 4) ↪ Fin d,
          ∑ b : Fin τ.squares, interaction τ.wrap v (S b.succ) S C i j
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    exact Fin.sum_univ_succ (fun b : Fin (τ.squares + 1) =>
      interaction τ.wrap v (S b) S C i j)

/-- The two old boundary coordinates are exactly the squared edge pair. -/
theorem root_repeated_interaction (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (S : Fin (τ.squares + 1) ↪ Fin m)
    (C : Fin (τ.interior + 4) ↪ Fin d) (i j : Fin d) :
    interaction τ.wrap v (S 0) S C i j =
      v (S 0) i * v (S 0) j *
        ((v (S 0) (C 0)) ^ 2 * (v (S 0) (C 1)) ^ 2) *
        v (S 0) (C 2) * v (S 0) (C 3) *
        τ.toShape.labelingWeight v (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  unfold interaction
  rw [wrap_labelingWeight]
  change v (S 0) i * v (S 0) j * v (S 0) (C 0) * v (S 0) (C 1) *
      (v (S 0) (C 0) * v (S 0) (C 1) * v (S 0) (C 2) * v (S 0) (C 3) *
        τ.toShape.labelingWeight v (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C))) = _
  ring

noncomputable def rootPairRemainder (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ S : Fin (τ.squares + 1) ↪ Fin m,
      ∑ C : Fin (τ.interior + 4) ↪ Fin d,
        v (S 0) i * v (S 0) j *
          pairRemainder d (v (S 0) (C 0)) (v (S 0) (C 1)) *
          v (S 0) (C 2) * v (S 0) (C 3) *
          τ.toShape.labelingWeight v (Fin.Embedding.tail S)
            (Fin.Embedding.tail (Fin.Embedding.tail C))

noncomputable def freshRowLift (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ S : Fin (τ.squares + 1) ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        interaction τ v (S 0) (Fin.Embedding.tail S) c i j

/-- The exact finite count of the two coordinate labels removed at the root. -/
noncomputable def rootPairCoefficient (τ : FramedShape) (d : ℕ) : ℝ :=
  ((d - (τ.interior + 2)).descFactorial 2 : ℝ) / (d : ℝ) ^ 2

private def skipTwo (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨fun u => u.succ.succ, fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)⟩

/-- The root contraction retains its exact finite exclusion count, in every
sample size and dimension (including an empty labeling space). -/
theorem rootRepeatedSampleCollision_eq (τ : FramedShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) :
    rootRepeatedSampleCollision τ v =
      rootPairCoefficient τ d • freshRowLift τ v + rootPairRemainder τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [rootRepeatedSampleCollision, freshRowLift, rootPairRemainder,
      Matrix.add_apply, Matrix.smul_apply, ite_true, smul_zero, add_zero]
  · simp only [rootRepeatedSampleCollision, freshRowLift, rootPairRemainder,
      Matrix.add_apply, Matrix.smul_apply, ite_eq_right hij, smul_eq_mul]
    have hrow (S : Fin (τ.squares + 1) ↪ Fin m) :
        (∑ C : Fin (τ.interior + 4) ↪ Fin d,
          interaction τ.wrap v (S 0) S C i j) =
        rootPairCoefficient τ d *
          (∑ c : Fin (τ.interior + 2) ↪ Fin d,
            interaction τ v (S 0) (Fin.Embedding.tail S) c i j) +
        ∑ C : Fin (τ.interior + 4) ↪ Fin d,
          v (S 0) i * v (S 0) j *
            pairRemainder d (v (S 0) (C 0)) (v (S 0) (C 1)) *
            v (S 0) (C 2) * v (S 0) (C 3) *
            τ.toShape.labelingWeight v (Fin.Embedding.tail S)
              (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
      have hext := sum_embeddings_restrict (skipTwo (τ.interior + 2))
        (fun c : Fin (τ.interior + 2) ↪ Fin d =>
          interaction τ v (S 0) (Fin.Embedding.tail S) c i j)
      simp only [Fintype.card_fin, Nat.add_sub_cancel_left] at hext
      have hsplit (C : Fin (τ.interior + 4) ↪ Fin d) :
          interaction τ.wrap v (S 0) S C i j =
            (1 / (d : ℝ) ^ 2) *
              interaction τ v (S 0) (Fin.Embedding.tail S)
                (Fin.Embedding.tail (Fin.Embedding.tail C)) i j +
            v (S 0) i * v (S 0) j *
              pairRemainder d (v (S 0) (C 0)) (v (S 0) (C 1)) *
              v (S 0) (C 2) * v (S 0) (C 3) *
              τ.toShape.labelingWeight v (Fin.Embedding.tail S)
                (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
        rw [root_repeated_interaction, pair_square]
        unfold interaction
        change v (S 0) i * v (S 0) j *
            (1 / (d : ℝ) ^ 2 + pairRemainder d (v (S 0) (C 0)) (v (S 0) (C 1))) *
            v (S 0) (C 2) * v (S 0) (C 3) *
            τ.toShape.labelingWeight v (Fin.Embedding.tail S)
              (Fin.Embedding.tail (Fin.Embedding.tail C)) = _
        rw [show (Fin.Embedding.tail (Fin.Embedding.tail C)) τ.toShape.left = C 2 from rfl,
          show (Fin.Embedding.tail (Fin.Embedding.tail C)) τ.toShape.right = C 3 from rfl]
        ring_nf
        rfl
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have htail :
          (∑ C : Fin (τ.interior + 4) ↪ Fin d,
            interaction τ v (S 0) (Fin.Embedding.tail S)
              (Fin.Embedding.tail (Fin.Embedding.tail C)) i j) =
          ((d - (τ.interior + 2)).descFactorial 2 : ℝ) *
            ∑ c : Fin (τ.interior + 2) ↪ Fin d,
              interaction τ v (S 0) (Fin.Embedding.tail S) c i j := by
        have hcomp (C : Fin (τ.interior + 4) ↪ Fin d) :
            (skipTwo (τ.interior + 2)).trans C =
              Fin.Embedding.tail (Fin.Embedding.tail C) := by
          apply Function.Embedding.ext
          intro u
          rfl
        simpa only [hcomp] using hext
      rw [htail]
      unfold rootPairCoefficient
      ring
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]

end EllipsoidFitting.Graph.VerticalRepeatedRowSplit

end

/-! ## `mp_collision_recurrence` -/

section

/-! # Exact compensated one-wrap and MP graph recurrences

The defects below retain the actual repeated-row branch, both higher Hermite
boundary remainders, all other fresh-coordinate collisions, and the exact
used-row count. No norm bound on a defect is an input to these identities.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalMPCollision
open WrapProductBridge WrapTelescope SeedFirstWrapContractions FreshBoundaryPairContractions
  ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

/-- Leading γ/2 from each of the two boundary orientations is removed only
after the literal fresh-row count has been retained. -/
noncomputable def compensatedWrapCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  repeatedSampleCollision τ v+boundaryPairRemainder τ v+otherFreshCoordinateCollision τ v-
    ((τ.squares : ℝ)/(d : ℝ)^2) • (τ.toShape.matrix v+(τ.toShape.matrix v).transpose)

/-- An exact initial graph lift, including both orientations of an arbitrary
framed source. The higher-order collisions remain literal finite sums. -/
theorem wrap_eq_compensated (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hm : τ.squares ≤ m) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    τ.wrap.toShape.matrix v=offdiagLiftConstraint v (τ.toShape.matrix v)-
      (γ/2) • (τ.toShape.matrix v+(τ.toShape.matrix v).transpose)-compensatedWrapCollision τ v := by
  rw [wrap_matrix_eq_offdiag_lift_constraint_sub,wrapCollision_eq_repeated_add_fresh,
    freshCoordinateCollision_eq_pair_add_other,boundaryPairCollision_eq_calibrated τ v γ hm hcal]
  unfold compensatedWrapCollision
  rw [sub_smul]
  change offdiagLiftConstraint v (τ.toShape.matrix v)-_=_
  abel

/-- The genuine MP defect after the leading root return and the preceding
vertical level are removed jointly. Bounding this requires the actual root
contraction and non-root collision count, rather than a bound on raw collision. -/
noncomputable def mpWrapCollision (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) : Mat d :=
  compensatedWrapCollision τ.wrap v-τ.wrap.toShape.matrix v-γ • τ.toShape.matrix v

/-- The actual wrapped graph has the shifted MP recurrence, with its entire
concrete defect retained. This is valid for every input shape. -/
theorem wrap_wrap_eq_mp_recurrence (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hm : τ.wrap.squares ≤ m) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    τ.wrap.wrap.toShape.matrix v=
      offdiagLiftConstraint v (τ.wrap.toShape.matrix v)-(1+γ) • τ.wrap.toShape.matrix v-
        γ • τ.toShape.matrix v-mpWrapCollision τ v γ := by
  have h := wrap_eq_compensated τ.wrap v γ hm hcal
  have hs : (τ.wrap.toShape.matrix v).transpose=τ.wrap.toShape.matrix v :=
    (BipartiteShape.matrix_isSymm _ (τ.wrap.transposeIso (FramedShape.wrap_boundarySymmetric τ)) v).eq
  rw [hs] at h
  rw [h]
  unfold mpWrapCollision
  module

/-- Every finite framed input has exactly zero trace. -/
theorem evaluateFramed_trace_eq_zero (v : Fin m → Fin d → ℝ) (H : FramedCombination) :
    (evaluateFramed v H).trace=0 := by
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro τ _
  have ht : (τ.toShape.matrix v).trace=0 := by
    simp only [Matrix.trace,Matrix.diag,FramedShape.matrix_diag_eq_zero,Finset.sum_const_zero]
  rw [ht,mul_zero]

/-- The complete horizontal operations and their span give symmetric actual
inputs, even though a single oriented chain need not be boundary symmetric. -/
theorem evaluateFramed_horizontalSpace_isSymm (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) : (evaluateFramed v H).IsSymm := by
  apply Submodule.span_induction (p := fun H _ => (evaluateFramed v H).IsSymm) ?_ ?_ ?_ ?_ hH
  · rintro H ⟨f,j,_,_,rfl⟩
    exact evaluateFramed_horizontal_isSymm f j v
  · simpa only [map_zero] using (Matrix.isSymm_zero : (0 : Mat d).IsSymm)
  · intro H G _ _ hH hG
    rw [map_add]
    exact hH.add hG
  · intro c H _ hH
    rw [map_smul]
    exact hH.smul c

/-- The centered Gram lift is the actual one-wrap operator on every finite
framed graph input. This retains all diagonal leakage for later iterations. -/
theorem offdiag_centered_product_evaluateFramed (v : Fin m → Fin d → ℝ) (H : FramedCombination) :
    SeedAlgebra.seedOffDiag (CenteredGramLift.centeredLift v
      (CenteredGramLift.centeredConstraint v (evaluateFramed v H)))=
      offdiagLiftConstraint v (evaluateFramed v H) :=
  CenteredGramLift.offdiag_centered_product_of_trace_zero v _ (evaluateFramed_trace_eq_zero v H)

end EllipsoidFitting.Graph.VerticalMPCollision

end
