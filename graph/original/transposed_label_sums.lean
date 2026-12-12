import graph.original.interval_kernel
import graph.horizontal.terminal_norm

/-!
# Transposed label sums

This module collects the following parts, each in its own section:

- `pair_chain_scalar_atoms`: Compensated source/chain scalars retain their original matrix units
- `pair_chain_full_label_sums`: Full original-label sums for each actual compensated local sector
- `transposed_unit_words`: Literal transposed original-factor words
- `transposed_label_sums`: Exact full original-label sums for transposed collision copies
-/

/-! ## `pair_chain_scalar_atoms` -/

section

/-!
# Compensated source/chain scalars retain their original matrix units

Unlike the ordinary atom identity this statement permits an arbitrary scalar
of the actual glued labeling. It therefore applies to the literal centered
matched square while keeping its tail, as well as to the nonbacktracking
sector, before the copies are concatenated.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainMoments
  HorizontalChainLabelsExact OriginalEstimatesProof

noncomputable def PairLabeling.scalarAtom {σ ρ : FramedShape} {d m : ℕ}
    (L : PairLabeling σ ρ d m) (x : ℝ) : Mat d :=
  x • Matrix.single (L.leftCircle σ.toShape.left) (L.rightCircle ρ.toShape.right) 1

theorem PairLabeling.scalarAtom_apply {σ ρ : FramedShape} {d m : ℕ}
    (L : PairLabeling σ ρ d m) (x : ℝ) (i j : Fin d) :
    L.scalarAtom x i j=L.entryOf x i j := by
  simp [PairLabeling.scalarAtom,PairLabeling.entryOf,Matrix.single,eq_comm]

noncomputable def sourceTailOriginalLabels {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) (R : SourceTailLabels σ τ d m) :
    OriginalFactorLabels (Fin.cons σ.toShape (fun i => (τ i).toShape)) d m :=
  Fin.cases R.1 R.2

/-- All internal original matrix indices are glued literally by the chain. -/
theorem chain_originalUnitWord {n d m : ℕ} (τ : Fin (n+1) → FramedShape)
    (T : GraphLabels (chain (List.ofFn τ)).toShape d m) :
    originalUnitWord (fun i => (τ i).toShape) (restrictChainLabels τ T)=
      Matrix.single (T.2 (chain (List.ofFn τ)).toShape.left)
        (T.2 (chain (List.ofFn τ)).toShape.right) (1 : ℝ) := by
  have hb : ∀ i : Fin n,
      (restrictChainLabels τ T i.castSucc).2 (τ i.castSucc).toShape.right=
        (restrictChainLabels τ T i.succ).2 (τ i.succ).toShape.left := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n => exact chainCircleLabels_consecutive n τ T.2
  unfold originalUnitWord
  rw [matrixUnits_product,ite_eq_left hb]
  rw [show (restrictChainLabels τ T 0).2 (τ 0).toShape.left=
    T.2 (chain (List.ofFn τ)).toShape.left from congrArg T.2 (actual_zero_left n τ)]
  rw [show (restrictChainLabels τ T (Fin.last n)).2 (τ (Fin.last n)).toShape.right=
    T.2 (chain (List.ofFn τ)).toShape.right from congrArg T.2 (actual_last_right n τ)]

/-- The scalar can contain the exact centered matched-square polynomial;
its actual source and tail matrix units still multiply to the original atom. -/
theorem PairLabeling.scalarAtom_eq_originalUnitWord {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape)
    (L : PairLabeling σ (chain (List.ofFn τ)) d m) (x : ℝ) :
    L.scalarAtom x=x • originalUnitWord (Fin.cons σ.toShape (fun i => (τ i).toShape))
      (sourceTailOriginalLabels σ τ
        ((L.leftSquare,L.leftCircle),restrictChainLabels τ (L.rightSquare,L.rightCircle))) := by
  have hunit : originalUnitWord (Fin.cons σ.toShape (fun i => (τ i).toShape))
      (sourceTailOriginalLabels σ τ
        ((L.leftSquare,L.leftCircle),restrictChainLabels τ (L.rightSquare,L.rightCircle)))=
      Matrix.single (L.leftCircle σ.toShape.left) (L.leftCircle σ.toShape.right) (1 : ℝ) *
        originalUnitWord (fun i => (τ i).toShape)
          (restrictChainLabels τ (L.rightSquare,L.rightCircle)) := by
    unfold sourceTailOriginalLabels originalUnitWord
    rw [List.ofFn_succ,List.prod_cons]
    rfl
  rw [hunit,chain_originalUnitWord,L.glue,Matrix.single_mul_single_same]
  simp only [mul_one,PairLabeling.scalarAtom]

/-- Any actual compensated-sector atom sum is reindexed by all individual
original factors, with its exact actual scalar and filter transported. -/
theorem sum_pairChain_scalarAtoms_eq_original_units {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape)
    (sector : PairLabeling σ (chain (List.ofFn τ)) d m → Prop)
    (F : PairLabeling σ (chain (List.ofFn τ)) d m → ℝ) :
    (∑ L : PairLabeling σ (chain (List.ofFn τ)) d m,
      if sector L then L.scalarAtom (F L) else 0)=
    ∑ R : {R : SourceTailLabels σ τ d m // SourceTailCompatible τ R},
      if sector ((sourceTailLabelingEquiv σ τ).symm R) then
        F ((sourceTailLabelingEquiv σ τ).symm R) •
          originalUnitWord (Fin.cons σ.toShape (fun i => (τ i).toShape))
            (sourceTailOriginalLabels σ τ R.val) else 0 := by
  apply Fintype.sum_equiv (sourceTailLabelingEquiv σ τ)
  intro L
  rw [Equiv.symm_apply_apply]
  change (if sector L then L.scalarAtom (F L) else 0)=
    if sector L then F L • originalUnitWord (Fin.cons σ.toShape (fun i => (τ i).toShape))
      (sourceTailOriginalLabels σ τ
        ((L.leftSquare,L.leftCircle),restrictChainLabels τ (L.rightSquare,L.rightCircle))) else 0
  rw [L.scalarAtom_eq_originalUnitWord σ τ]

/-- The two terminal random sectors are literally sums of these original
unit atoms. Coincident outer indices are included. -/
theorem nonbacktrackCollisionMatrix_eq_scalar_atoms {d m : ℕ} (σ τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    nonbacktrackCollisionMatrix σ τ v=
      ∑ L : PairLabeling σ τ d m,
        if ¬L.Fresh ∧ ¬L.Backtracks then L.scalarAtom (L.weight v) else 0 := by
  ext i j
  simp only [nonbacktrackCollisionMatrix,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro L _
  split_ifs <;> simp only [PairLabeling.scalarAtom_apply,Matrix.zero_apply]
  rfl

theorem centeredBacktrackMatrix_eq_scalar_atoms {d m : ℕ} (σ τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    centeredBacktrackMatrix σ τ v=
      ∑ L : PairLabeling σ τ d m,
        if L.Backtracks then L.scalarAtom (L.backtrackCentered v) else 0 := by
  ext i j
  simp only [centeredBacktrackMatrix,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro L _
  split_ifs <;> simp only [PairLabeling.scalarAtom_apply,Matrix.zero_apply]

/-- The longer-tail sectors keep their actual compensated polynomials;
the tail is not integrated out. -/
theorem nonbacktrackFirstCollisionMatrix_eq_scalar_atoms {d m : ℕ}
    (σ τ ρ : FramedShape) (v : Fin m → Fin d → ℝ) :
    nonbacktrackFirstCollisionMatrix σ τ ρ v=
      ∑ L : PairLabeling σ (join τ ρ) d m,
        if ¬L.Fresh ∧ ¬L.BacktracksFirst then L.scalarAtom (L.weight v) else 0 := by
  ext i j
  simp only [nonbacktrackFirstCollisionMatrix,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro L _
  split_ifs <;> simp only [PairLabeling.scalarAtom_apply,Matrix.zero_apply]
  rfl

theorem centeredBacktrackFirstMatrix_eq_scalar_atoms {d m : ℕ}
    (σ τ ρ : FramedShape) (v : Fin m → Fin d → ℝ) :
    centeredBacktrackFirstMatrix σ τ ρ v=
      ∑ L : PairLabeling σ (join τ ρ) d m,
        if L.BacktracksFirst then L.scalarAtom (L.backtrackFirstCentered v) else 0 := by
  ext i j
  simp only [centeredBacktrackFirstMatrix,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro L _
  split_ifs <;> simp only [PairLabeling.scalarAtom_apply,Matrix.zero_apply]

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `pair_chain_full_label_sums` -/

section

/-!
# Full original-label sums for each actual compensated local sector

The injective chain kernel and actual PairLabeling sector appear as literal
zero/one restrictions in a sum over every original factor-label tuple. This
is the local input required by uniform original-word trace assembly.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainMoments OriginalEstimatesProof

noncomputable def sourceTailOriginalLabelEquiv {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) :
    SourceTailLabels σ τ d m ≃
      OriginalFactorLabels (Fin.cons σ.toShape (fun i => (τ i).toShape)) d m where
  toFun R := sourceTailOriginalLabels σ τ R
  invFun U := (U 0,fun i => U i.succ)
  left_inv R := by
    apply Prod.ext
    · rfl
    · funext i
      rfl
  right_inv U := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

noncomputable def originalPairSectorScalar {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape)
    (sector : PairLabeling σ (chain (List.ofFn τ)) d m → Prop)
    (F : PairLabeling σ (chain (List.ofFn τ)) d m → ℝ)
    (U : OriginalFactorLabels (Fin.cons σ.toShape (fun i => (τ i).toShape)) d m) : ℝ :=
  let R := (sourceTailOriginalLabelEquiv σ τ).symm U
  if h : SourceTailCompatible τ R then
    if sector ((sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩) then
      F ((sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩) else 0
  else 0

/-- The exact actual local sector, including its compensated scalar, is a
full original-label sum with its injective-chain restriction retained. -/
theorem sum_pairChain_scalarAtoms_eq_full_original_units {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape)
    (sector : PairLabeling σ (chain (List.ofFn τ)) d m → Prop)
    (F : PairLabeling σ (chain (List.ofFn τ)) d m → ℝ) :
    (∑ L : PairLabeling σ (chain (List.ofFn τ)) d m,
      if sector L then L.scalarAtom (F L) else 0)=
    ∑ U : OriginalFactorLabels (Fin.cons σ.toShape (fun i => (τ i).toShape)) d m,
      originalPairSectorScalar σ τ sector F U •
        originalUnitWord (Fin.cons σ.toShape (fun i => (τ i).toShape)) U := by
  rw [sum_pairChain_scalarAtoms_eq_original_units]
  let G (R : SourceTailLabels σ τ d m) : Mat d :=
    if h : SourceTailCompatible τ R then
      (if sector ((sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩) then
        F ((sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩) else 0) •
          originalUnitWord (Fin.cons σ.toShape (fun i => (τ i).toShape))
            (sourceTailOriginalLabels σ τ R)
    else 0
  calc
    _ = ∑ R : {R : SourceTailLabels σ τ d m // SourceTailCompatible τ R},G R.val := by
      apply Finset.sum_congr rfl
      intro R _
      simp only [G,dite_eq_left R.property]
      split_ifs <;> simp only [zero_smul]
    _ = ∑ R : SourceTailLabels σ τ d m,
        if SourceTailCompatible τ R then G R else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (SourceTailCompatible τ))
        (p := SourceTailCompatible τ)
        (by intro R; simp only [Finset.mem_filter,Finset.mem_univ,true_and]) G).symm
    _ = ∑ R : SourceTailLabels σ τ d m,G R := by
      apply Finset.sum_congr rfl
      intro R _
      by_cases h : SourceTailCompatible τ R <;> simp only [G,h,dite_eq_left,dite_false,ite_true,ite_false]
    _ = _ := by
      apply Fintype.sum_equiv (sourceTailOriginalLabelEquiv σ τ)
      intro R
      simp only [originalPairSectorScalar,Equiv.symm_apply_apply]
      change G R=(if h : SourceTailCompatible τ R then
        if sector ((sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩) then
          F ((sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩) else 0 else 0) •
            originalUnitWord (Fin.cons σ.toShape (fun i => (τ i).toShape))
              (sourceTailOriginalLabels σ τ R)
      by_cases h : SourceTailCompatible τ R <;> simp only [G,h,dite_eq_left,dite_false,zero_smul]

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `transposed_unit_words` -/

section

/-!
# Literal transposed original-factor words

A transposed collision copy reverses its original factors and transposes
every original shape. This keeps the source and its matched first factor
at their actual positions in a CC* moment.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

def transposedOriginalShapes {K : ℕ} (τ : Fin K → BipartiteShape) (i : Fin K) :
    BipartiteShape := (τ i.rev).transpose

def transposedOriginalLabels {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (L : OriginalFactorLabels τ d m) (i : Fin K) :
    HorizontalChainMoments.GraphLabels (transposedOriginalShapes τ i) d m := L i.rev

/-- Reversal is proved at the level of ordered lists, before taking any
trace or expectation. -/
theorem ofFn_rev_eq_reverse {K : ℕ} {α : Type*} (f : Fin K → α) :
    List.ofFn (fun i => f i.rev)=(List.ofFn f).reverse := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.ofFn_succ' (fun i : Fin (K+1) => f i.rev),List.ofFn_succ]
    simp only [Fin.rev_castSucc,Fin.rev_last,List.reverse_cons]
    have htail : (List.ofFn (fun i : Fin K => f i.rev.succ))=
        (List.ofFn (fun i : Fin K => f i.succ)).reverse := ih (fun i => f i.succ)
    rw [htail,List.concat_eq_append]

/-- Each original matrix unit is transposed and the original word is
reversed, so all actual intermediate indices are preserved. -/
theorem originalUnitWord_transpose {K d m : ℕ}
    (τ : Fin K → BipartiteShape) (L : OriginalFactorLabels τ d m) :
    (originalUnitWord τ L).transpose=
      originalUnitWord (transposedOriginalShapes τ) (transposedOriginalLabels τ L) := by
  change ((List.ofFn (fun i => Matrix.single
    ((L i).2 (τ i).left) ((L i).2 (τ i).right) (1 : ℝ))).prod).transpose=
    (List.ofFn (fun i => Matrix.single
      ((L i.rev).2 (τ i.rev).right) ((L i.rev).2 (τ i.rev).left) (1 : ℝ))).prod
  rw [Matrix.transpose_list_prod]
  rw [List.map_ofFn]
  rw [← ofFn_rev_eq_reverse]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact Matrix.transpose_single _ _ _

/-- The compensated scalar is unchanged by transposition; the original
factor word alone changes its actual orientation. -/
theorem scalar_originalUnitWord_transpose {K d m : ℕ}
    (τ : Fin K → BipartiteShape) (L : OriginalFactorLabels τ d m) (x : ℝ) :
    (x • originalUnitWord τ L).transpose=
      x • originalUnitWord (transposedOriginalShapes τ) (transposedOriginalLabels τ L) := by
  rw [Matrix.transpose_smul,originalUnitWord_transpose]

/-- In particular, an actual source/chain compensated atom has a literal
reversed original-factor realization for its CC* partner. -/
theorem HorizontalJoin.PairLabeling.scalarAtom_transpose_original_units
    {n d m : ℕ} (σ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (L : HorizontalJoin.PairLabeling σ (FramedShape.chain (List.ofFn τ)) d m) (x : ℝ) :
    (L.scalarAtom x).transpose=
      x • originalUnitWord
        (transposedOriginalShapes (Fin.cons σ.toShape (fun i => (τ i).toShape)))
        (transposedOriginalLabels _ (HorizontalJoin.sourceTailOriginalLabels σ τ
          ((L.leftSquare,L.leftCircle),HorizontalChainMoments.restrictChainLabels τ
            (L.rightSquare,L.rightCircle)))) := by
  rw [L.scalarAtom_eq_originalUnitWord σ τ,scalar_originalUnitWord_transpose]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `transposed_label_sums` -/

section

/-! # Exact full original-label sums for transposed collision copies -/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private def graphLabelTransposeEquiv (τ : BipartiteShape) (d m : ℕ) :
    HorizontalChainMoments.GraphLabels τ d m ≃ HorizontalChainMoments.GraphLabels τ.transpose d m where
  toFun L := (L.1,L.2)
  invFun L := (L.1,L.2)
  left_inv _L := rfl
  right_inv _L := rfl

noncomputable def transposedOriginalLabelEquiv {K d m : ℕ} (τ : Fin K → BipartiteShape) :
    OriginalFactorLabels τ d m ≃ OriginalFactorLabels (transposedOriginalShapes τ) d m :=
  (Equiv.piCongrRight (fun i => graphLabelTransposeEquiv (τ i) d m)).trans
    (Equiv.piCongrLeft (fun i => HorizontalChainMoments.GraphLabels (τ i).transpose d m) Fin.revPerm).symm

@[simp] theorem transposedOriginalLabelEquiv_apply {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (L : OriginalFactorLabels τ d m) :
    (transposedOriginalLabelEquiv τ) L=transposedOriginalLabels τ L := rfl

/-- The complete actual local scalar/filter is retained when a collision
copy is transposed. Every reversed original factor labeling occurs once. -/
theorem transpose_sum_original_units {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (Φ : OriginalFactorLabels τ d m → ℝ) :
    (∑ L : OriginalFactorLabels τ d m,Φ L • originalUnitWord τ L).transpose=
      ∑ R : OriginalFactorLabels (transposedOriginalShapes τ) d m,
        Φ ((transposedOriginalLabelEquiv τ).symm R) •
          originalUnitWord (transposedOriginalShapes τ) R := by
  rw [Matrix.transpose_sum]
  apply Fintype.sum_equiv (transposedOriginalLabelEquiv τ)
  intro L
  rw [Equiv.symm_apply_apply,scalar_originalUnitWord_transpose]
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
