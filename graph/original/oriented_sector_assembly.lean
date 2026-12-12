import graph.original.transposed_label_sums
import graph.overlap.reflection_steps
import graph.actual.local_middle_support
import graph.original.sector_relation_filter

/-!
# Oriented sector assembly

This module collects the following parts, each in its own section:

- `encoded_transpose_sums`: Transposed actual copies remain literal encoded derivation-tree words
- `oriented_sector_assembly`: Exact arbitrary-orientation local collision assembly
-/

/-! ## `encoded_transpose_sums` -/

section

/-!
# Transposed actual copies remain literal encoded derivation-tree words

Each transposed original factor is relabeled by the concrete boundary
symmetry of its encoded tree. Thus the reversed CC* word uses the same
`Cactus.encode` shapes as the reference count, rather than generic transposed
shapes. Arbitrary joint scalar filters and original marked groups are retained.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open HorizontalChainMoments

noncomputable def graphLabelsAlongIso {σ τ : BipartiteShape}
    (e : BipartiteShape.Iso σ τ) (d m : ℕ) : GraphLabels τ d m ≃ GraphLabels σ d m where
  toFun U := (e.square.toEmbedding.trans U.1,e.circle.toEmbedding.trans U.2)
  invFun U := (e.square.symm.toEmbedding.trans U.1,e.circle.symm.toEmbedding.trans U.2)
  left_inv U := by
    apply Prod.ext <;> apply Function.Embedding.ext <;> intro a <;> simp
  right_inv U := by
    apply Prod.ext <;> apply Function.Embedding.ext <;> intro a <;> simp

noncomputable def originalLabelsAlongIso {K d m : ℕ}
    {σ τ : Fin K → BipartiteShape} (e : ∀ i,BipartiteShape.Iso (σ i) (τ i)) :
    OriginalFactorLabels τ d m ≃ OriginalFactorLabels σ d m :=
  Equiv.piCongrRight (fun i => graphLabelsAlongIso (e i) d m)

/-- The isomorphism preserves the literal ordered matrix-unit product. -/
theorem originalUnitWord_alongIso {K d m : ℕ}
    {σ τ : Fin K → BipartiteShape} (e : ∀ i,BipartiteShape.Iso (σ i) (τ i))
    (U : OriginalFactorLabels τ d m) :
    originalUnitWord σ ((originalLabelsAlongIso e) U)=originalUnitWord τ U := by
  apply congrArg (fun f : Fin K → Mat d => (List.ofFn f).prod)
  funext i
  change Matrix.single ((U i).2 ((e i).circle (σ i).left))
    ((U i).2 ((e i).circle (σ i).right)) (1 : ℝ)=_
  rw [(e i).left,(e i).right]

theorem originalCopyWeight_alongIso {K d m : ℕ}
    {σ τ : Fin K → BipartiteShape} (e : ∀ i,BipartiteShape.Iso (σ i) (τ i))
    (U : OriginalFactorLabels τ d m) {G : Type*} (group : Fin K → G) (g : G)
    (v : Fin m → Fin d → ℝ) :
    originalCopyWeight ((originalLabelsAlongIso e) U) group g v=
      originalCopyWeight U group g v := by
  unfold originalCopyWeight
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  exact HorizontalJoin.labelingWeight_eq_of_labels (e i) v
    ((e i).square.toEmbedding.trans (U i).1)
    ((e i).circle.toEmbedding.trans (U i).2) (U i).1 (U i).2
    (fun _ => rfl) (fun _ => rfl)

theorem originalPartiallyCenteredProduct_alongIso {K d m : ℕ}
    {σ τ : Fin K → BipartiteShape} (e : ∀ i,BipartiteShape.Iso (σ i) (τ i))
    (U : OriginalFactorLabels τ d m) {G : Type*} [Fintype G]
    (group : Fin K → G) (marked : Finset G) (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct ((originalLabelsAlongIso e) U) group marked v=
      originalPartiallyCenteredProduct U group marked v := by
  simp only [originalPartiallyCenteredProduct,originalCopyWeight_alongIso]

/-- The actual complete original label bijection for a transposed copy. -/
noncomputable def encodedReverseLabelEquiv {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) :
    OriginalFactorLabels (CorePhysical.Shapes ts) d m ≃
      OriginalFactorLabels (CorePhysical.Shapes (TraceReflection.reverseTrees ts)) d m :=
  (transposedOriginalLabelEquiv (CorePhysical.Shapes ts)).trans
    (originalLabelsAlongIso (TraceReflection.mirrorIso ts))

theorem originalUnitWord_transpose_encoded {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree)
    (U : OriginalFactorLabels (CorePhysical.Shapes ts) d m) :
    (originalUnitWord (CorePhysical.Shapes ts) U).transpose=
      originalUnitWord (CorePhysical.Shapes (TraceReflection.reverseTrees ts))
        ((encodedReverseLabelEquiv ts) U) := by
  rw [originalUnitWord_transpose]
  exact (originalUnitWord_alongIso (TraceReflection.mirrorIso ts) _).symm

/-- This is an actual encoded-tree sum, so it is directly an input to the
original reference/Wick count. Every joint sector scalar is preserved. -/
theorem transpose_sum_original_encoded_units {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree)
    (Φ : OriginalFactorLabels (CorePhysical.Shapes ts) d m → ℝ) :
    (∑ U : OriginalFactorLabels (CorePhysical.Shapes ts) d m,
      Φ U • originalUnitWord (CorePhysical.Shapes ts) U).transpose=
      ∑ R : OriginalFactorLabels
          (CorePhysical.Shapes (TraceReflection.reverseTrees ts)) d m,
        Φ ((encodedReverseLabelEquiv ts).symm R) •
          originalUnitWord (CorePhysical.Shapes (TraceReflection.reverseTrees ts)) R := by
  rw [Matrix.transpose_sum]
  apply Fintype.sum_equiv (encodedReverseLabelEquiv ts)
  intro U
  rw [Equiv.symm_apply_apply,Matrix.transpose_smul,originalUnitWord_transpose_encoded]

theorem originalCopyWeight_encoded_reverse {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree)
    (U : OriginalFactorLabels (CorePhysical.Shapes ts) d m)
    {G : Type*} (group : Fin K → G) (g : G) (v : Fin m → Fin d → ℝ) :
    originalCopyWeight ((encodedReverseLabelEquiv ts) U) (fun i => group i.rev) g v=
      originalCopyWeight U group g v := by
  have hiso := originalCopyWeight_alongIso (TraceReflection.mirrorIso ts)
    (transposedOriginalLabels (CorePhysical.Shapes ts) U) (fun i => group i.rev) g v
  calc
    _ = originalCopyWeight (transposedOriginalLabels (CorePhysical.Shapes ts) U)
        (fun i => group i.rev) g v := by
      convert hiso using 1 <;> rfl
    _ = originalCopyWeight U group g v := by
      unfold originalCopyWeight
      apply Fintype.prod_equiv Fin.revPerm
      intro i
      rfl

/-- Marked groups transport with the original positions; no group is lost
or replaced by an averaged residual copy on a transposed CC* factor. -/
theorem originalPartiallyCenteredProduct_encoded_reverse {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree)
    (U : OriginalFactorLabels (CorePhysical.Shapes ts) d m)
    {G : Type*} [Fintype G] (group : Fin K → G) (marked : Finset G)
    (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct ((encodedReverseLabelEquiv ts) U)
      (fun i => group i.rev) marked v=originalPartiallyCenteredProduct U group marked v := by
  simp only [originalPartiallyCenteredProduct,originalCopyWeight_encoded_reverse]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `oriented_sector_assembly` -/

section

/-!
# Exact arbitrary-orientation local collision assembly

An explicit genuine graph isomorphism relabels each oriented original factor
into the final encoded word. It is structural data only; no expansion,
compatibility, centering, or moment identity is supplied as a premise.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open HorizontalChainMoments

def orientedShapes {K : ℕ} (τ : Fin K → BipartiteShape) (flip : Bool) (i : Fin K) :=
  if flip then (τ i.rev).transpose else τ i

def orientedGroup {K : ℕ} {G : Type*} (group : Fin K → G) (flip : Bool) (i : Fin K) :=
  if flip then group i.rev else group i

def orientedMatrix {d : ℕ} (M : Mat d) (flip : Bool) : Mat d :=
  if flip then M.transpose else M

noncomputable def orientedLabelEquiv {K d m : ℕ} (τ : Fin K → BipartiteShape) (flip : Bool) :
    OriginalFactorLabels τ d m ≃ OriginalFactorLabels (orientedShapes τ flip) d m := by
  cases flip
  · exact Equiv.refl _
  · exact transposedOriginalLabelEquiv τ

noncomputable def orientedSquareEquiv {K : ℕ} (τ : Fin K → BipartiteShape) (flip : Bool) :
    SquareOccurrence τ ≃ SquareOccurrence (orientedShapes τ flip) := by
  cases flip
  · exact Equiv.refl _
  · exact (reindexSquareOccurrence τ Fin.revPerm).symm

noncomputable def orientedCircleEquiv {K : ℕ} (τ : Fin K → BipartiteShape) (flip : Bool) :
    CircleOccurrence τ ≃ CircleOccurrence (orientedShapes τ flip) := by
  cases flip
  · exact Equiv.refl _
  · exact (reindexCircleOccurrence τ Fin.revPerm).symm

noncomputable def originalSquareValue {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (U : OriginalFactorLabels τ d m) (a : SquareOccurrence τ) : Fin m := (U a.1).1 a.2

noncomputable def originalCircleValue {K d m : ℕ} {τ : Fin K → BipartiteShape}
    (U : OriginalFactorLabels τ d m) (a : CircleOccurrence τ) : Fin d := (U a.1).2 a.2

theorem orientedLabelEquiv_inverse_square {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (flip : Bool) (R : OriginalFactorLabels (orientedShapes τ flip) d m)
    (a : SquareOccurrence τ) :
    originalSquareValue ((orientedLabelEquiv τ flip).symm R) a=
      originalSquareValue R ((orientedSquareEquiv τ flip) a) := by
  obtain ⟨U,rfl⟩ := (orientedLabelEquiv τ flip).surjective R
  rw [Equiv.symm_apply_apply]
  cases flip
  · rfl
  · exact (congrArg (originalSquareValue U)
      ((reindexSquareOccurrence τ Fin.revPerm).apply_symm_apply a)).symm

theorem orientedLabelEquiv_inverse_circle {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (flip : Bool) (R : OriginalFactorLabels (orientedShapes τ flip) d m)
    (a : CircleOccurrence τ) :
    originalCircleValue ((orientedLabelEquiv τ flip).symm R) a=
      originalCircleValue R ((orientedCircleEquiv τ flip) a) := by
  obtain ⟨U,rfl⟩ := (orientedLabelEquiv τ flip).surjective R
  rw [Equiv.symm_apply_apply]
  cases flip
  · rfl
  · exact (congrArg (originalCircleValue U)
      ((reindexCircleOccurrence τ Fin.revPerm).apply_symm_apply a)).symm

theorem originalCopyWeight_oriented {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (flip : Bool) (U : OriginalFactorLabels τ d m) {G : Type*}
    (group : Fin K → G) (g : G) (v : Fin m → Fin d → ℝ) :
    originalCopyWeight ((orientedLabelEquiv τ flip) U) (orientedGroup group flip) g v=
      originalCopyWeight U group g v := by
  cases flip
  · rfl
  · change originalCopyWeight (transposedOriginalLabels τ U) (fun i => group i.rev) g v=_
    unfold originalCopyWeight
    apply Fintype.prod_equiv Fin.revPerm
    intro i
    rfl

theorem originalPartiallyCenteredProduct_oriented {K d m : ℕ}
    (τ : Fin K → BipartiteShape) (flip : Bool) (U : OriginalFactorLabels τ d m)
    {G : Type*} [Fintype G] (group : Fin K → G) (marked : Finset G)
    (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct ((orientedLabelEquiv τ flip) U)
      (orientedGroup group flip) marked v=originalPartiallyCenteredProduct U group marked v := by
  simp only [originalPartiallyCenteredProduct,originalCopyWeight_oriented]

/-- Exact isomorphism/reversal transport of an arbitrary complete local scalar. -/
theorem oriented_sum_original_units_alongIso {K d m : ℕ}
    (τ ρ : Fin K → BipartiteShape) (flip : Bool)
    (e : ∀ i,BipartiteShape.Iso (orientedShapes τ flip i) (ρ i))
    (Φ : OriginalFactorLabels τ d m → ℝ) :
    orientedMatrix (∑ U : OriginalFactorLabels τ d m,Φ U • originalUnitWord τ U) flip=
      ∑ R : OriginalFactorLabels ρ d m,
        Φ ((orientedLabelEquiv τ flip).symm ((originalLabelsAlongIso e) R)) •
          originalUnitWord ρ R := by
  classical
  have hfirst : orientedMatrix
        (∑ U : OriginalFactorLabels τ d m,Φ U • originalUnitWord τ U) flip=
      ∑ V : OriginalFactorLabels (orientedShapes τ flip) d m,
        Φ ((orientedLabelEquiv τ flip).symm V) • originalUnitWord _ V := by
    cases flip
    · rfl
    · exact transpose_sum_original_units τ Φ
  rw [hfirst]
  apply Fintype.sum_equiv (originalLabelsAlongIso e).symm
  intro V
  rw [Equiv.apply_symm_apply]
  rw [← originalUnitWord_alongIso e ((originalLabelsAlongIso e).symm V),Equiv.apply_symm_apply]

theorem originalPartiallyCenteredProduct_unorient_alongIso {K d m : ℕ}
    (τ ρ : Fin K → BipartiteShape) (flip : Bool)
    (e : ∀ i,BipartiteShape.Iso (orientedShapes τ flip i) (ρ i))
    (R : OriginalFactorLabels ρ d m) {G : Type*} [Fintype G]
    (group : Fin K → G) (marked : Finset G) (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct
      ((orientedLabelEquiv τ flip).symm ((originalLabelsAlongIso e) R)) group marked v=
      originalPartiallyCenteredProduct R (orientedGroup group flip) marked v := by
  let V := (orientedLabelEquiv τ flip).symm ((originalLabelsAlongIso e) R)
  have h := originalPartiallyCenteredProduct_oriented τ flip V group marked v
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans (originalPartiallyCenteredProduct_alongIso e R _ marked v)

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape OriginalEstimatesProof

/-- Defined actual sectors, including actual CC* transpose copies, in the
marked-unit form of any explicitly isomorphic final original encoded word. -/
theorem oriented_headCollisionSectorMatrix_eq_marked_units
    {n d m : ℕ} (σ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (hμ : ∀ a b,(τ 0).toShape.index a b ≤ 2) (centered flip : Bool)
    (ρ : Fin (n+2) → BipartiteShape)
    (e : ∀ i,Iso (orientedShapes (headOriginalShapes σ τ) flip i) (ρ i))
    (v : Fin m → Fin d → ℝ) :
    orientedMatrix (headCollisionSectorMatrix σ τ centered v) flip=
      ∑ U : OriginalFactorLabels ρ d m,
        (if originalHeadSector σ τ centered
            ((orientedLabelEquiv (headOriginalShapes σ τ) flip).symm
              ((originalLabelsAlongIso e) U)) then
          originalPartiallyCenteredProduct U (orientedGroup headPairGroup flip)
            (if centered then {none} else ∅) v
        else 0) • originalUnitWord ρ U := by
  rw [headCollisionSectorMatrix_eq_original_marked_units σ τ hμ,
    oriented_sum_original_units_alongIso (headOriginalShapes σ τ) ρ flip e]
  simp_rw [originalPartiallyCenteredProduct_unorient_alongIso]

end EllipsoidFitting.Graph.HorizontalJoin

end
