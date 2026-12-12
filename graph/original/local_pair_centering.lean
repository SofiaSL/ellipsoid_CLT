import graph.original.interval_kernel
import graph.original.interval_sector_regrouping
import graph.actual.random_sector_original_sums

/-!
# Local pair centering

This module collects the following parts, each in its own section:

- `uniform_block_trace`: Exact original-factor trace assembly for equal-length local sectors
- `uniform_block_centering`: Exact Fubini identity for marked groups inside original word blocks
- `local_pair_centering`: Actual local compensated scalars are original marked-group polynomials
-/

/-! ## `uniform_block_trace` -/

section

/-!
# Exact original-factor trace assembly for equal-length local sectors

A local collision at fixed recurrence level has the same number of original
factors in every copy, even when the chosen supported trees differ.  This
assembles all local scalar-atom sums into the single actual trace word, with
arbitrary local scalar polynomials and filters retained.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private def dependentProdCurry {c B : ℕ} (P : Fin c × Fin B → Type*) :
    (∀ z,P z) ≃ (∀ i j,P (i,j)) where
  toFun L i j := L (i,j)
  invFun L z := L z.1 z.2
  left_inv L := by funext z; cases z; rfl
  right_inv L := rfl

noncomputable def uniformBlockLabelEquiv {c B d m : ℕ}
    (τ : Fin (c*B) → BipartiteShape) :
    OriginalFactorLabels τ d m ≃
      (∀ i : Fin c,OriginalFactorLabels (fun j : Fin B => τ (finProdFinEquiv (i,j))) d m) :=
  (Equiv.piCongrLeft (fun a => HorizontalChainMoments.GraphLabels (τ a) d m)
    finProdFinEquiv).symm.trans
      (dependentProdCurry (fun z => HorizontalChainMoments.GraphLabels (τ (finProdFinEquiv z)) d m))

@[simp] theorem uniformBlockLabelEquiv_apply {c B d m : ℕ}
    (τ : Fin (c*B) → BipartiteShape) (L : OriginalFactorLabels τ d m)
    (i : Fin c) (j : Fin B) :
    (uniformBlockLabelEquiv τ) L i j=L (finProdFinEquiv (i,j)) := rfl

/-- Ordered product assembly uses the actual quotient-and-remainder block
index, rather than any commutative reordering of the original factors. -/
theorem originalUnitWord_uniform_blocks {c B d m : ℕ}
    (τ : Fin (c*B) → BipartiteShape) (L : OriginalFactorLabels τ d m) :
    originalUnitWord τ L=
      (List.ofFn (fun i : Fin c => originalUnitWord
        (fun j : Fin B => τ (finProdFinEquiv (i,j)))
          ((uniformBlockLabelEquiv τ) L i))).prod := by
  unfold originalUnitWord
  rw [List.ofFn_mul,List.prod_flatten]
  simp only [List.map_ofFn,uniformBlockLabelEquiv_apply]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  apply congrArg (fun a : Fin (c*B) => Matrix.single
    ((L a).2 (τ a).left) ((L a).2 (τ a).right) (1 : ℝ))
  apply Fin.ext
  change i.val*B+j.val=j.val+B*i.val
  ac_rfl

/-- Complete finite trace assembly from local original-label scalar atoms.
The local scalar can be the actual nonbacktracking or compensated sector. -/
theorem trace_product_original_uniform_sector_sums {c B d m : ℕ}
    (τ : Fin (c*B) → BipartiteShape)
    (Φ : ∀ i : Fin c,
      OriginalFactorLabels (fun j : Fin B => τ (finProdFinEquiv (i,j))) d m → ℝ)
    (hK : 0 < c*B) :
    (List.ofFn (fun i : Fin c =>
      ∑ L : OriginalFactorLabels (fun j : Fin B => τ (finProdFinEquiv (i,j))) d m,
        Φ i L • originalUnitWord (fun j : Fin B => τ (finProdFinEquiv (i,j))) L)).prod.trace=
      ∑ l : TraceOccurrenceLabeling τ d m,
        ∏ i : Fin c,Φ i ((uniformBlockLabelEquiv τ) l.originalFactorLabels i) := by
  rw [matrixProduct_sum]
  simp_rw [matrixProduct_smul]
  have he :
      (∑ L : ∀ i : Fin c,
          OriginalFactorLabels (fun j : Fin B => τ (finProdFinEquiv (i,j))) d m,
        (∏ i,Φ i (L i)) •
          (List.ofFn (fun i : Fin c => originalUnitWord
            (fun j : Fin B => τ (finProdFinEquiv (i,j))) (L i))).prod)=
      ∑ U : OriginalFactorLabels τ d m,
        (∏ i,Φ i ((uniformBlockLabelEquiv τ) U i)) • originalUnitWord τ U := by
    apply Fintype.sum_equiv (uniformBlockLabelEquiv τ).symm
    intro L
    rw [Equiv.apply_symm_apply,originalUnitWord_uniform_blocks]
    rw [Equiv.apply_symm_apply]
  rw [he]
  exact trace_sum_original_units τ _ hK

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `uniform_block_centering` -/

section

/-!
# Exact Fubini identity for marked groups inside original word blocks

The centering groups include the copy number, so no averaging combines
separate collision copies. All groups without a mark retain their original
random factor, and the finite product over copies is literally the one global
partially centered original product.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def uniformBlockGroup {c B : ℕ} {G : Type*}
    (group : Fin c → Fin B → G) (a : Fin (c*B)) : Fin c × G :=
  let z := finProdFinEquiv.symm a
  (z.1,group z.1 z.2)

noncomputable def uniformBlockMarks {c : ℕ} {G : Type*} [Fintype G]
    (marked : Fin c → Finset G) : Finset (Fin c × G) :=
  Finset.univ.filter (fun z => z.2 ∈ marked z.1)

/-- A global group is the actual original scalar of its one local copy. -/
theorem originalCopyWeight_uniform_blocks {c B d m : ℕ}
    (τ : Fin (c*B) → BipartiteShape) (L : OriginalFactorLabels τ d m)
    {G : Type*} (group : Fin c → Fin B → G) (i : Fin c) (g : G)
    (v : Fin m → Fin d → ℝ) :
    originalCopyWeight L (uniformBlockGroup group) (i,g) v=
      originalCopyWeight ((uniformBlockLabelEquiv τ) L i) (group i) g v := by
  classical
  have he : originalCopyWeight L (uniformBlockGroup group) (i,g) v=
      ∏ z : Fin c × Fin B,if (z.1,group z.1 z.2)=(i,g) then
        (τ (finProdFinEquiv z)).labelingWeight v
          (L (finProdFinEquiv z)).1 (L (finProdFinEquiv z)).2 else 1 := by
    unfold originalCopyWeight
    apply Fintype.prod_equiv finProdFinEquiv.symm
    intro a
    let F (b : Fin (c*B)) := (τ b).labelingWeight v (L b).1 (L b).2
    split_ifs <;> first
    | exact congrArg F (finProdFinEquiv.apply_symm_apply a).symm
    | contradiction
    | rfl
  rw [he,Fintype.prod_prod_type]
  have hinner (j : Fin c) :
      (∏ k : Fin B,if (j,group j k)=(i,g) then
        (τ (finProdFinEquiv (j,k))).labelingWeight v
          (L (finProdFinEquiv (j,k))).1 (L (finProdFinEquiv (j,k))).2 else 1)=
      if j=i then originalCopyWeight ((uniformBlockLabelEquiv τ) L i) (group i) g v else 1 := by
    by_cases hj : j=i
    · subst j
      simp only [Prod.mk.injEq,true_and,ite_true,originalCopyWeight,uniformBlockLabelEquiv_apply]
    · simp only [Prod.mk.injEq,hj,false_and,ite_false,Finset.prod_const_one]
  simp_rw [hinner]
  exact Fintype.prod_ite_eq' i _

/-- Centered and uncentered factors form one product over all groups. -/
theorem originalPartiallyCenteredProduct_eq_prod_ite {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (L : OriginalFactorLabels τ d m)
    {G : Type*} [Fintype G] (group : Fin k → G) (marked : Finset G)
    (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct L group marked v=
      ∏ g,if g ∈ marked then originalCopyWeight L group g v-
        ∫ w : Fin m → Fin d → ℝ,originalCopyWeight L group g w ∂gaussianSample d m
      else originalCopyWeight L group g v := by
  classical
  have hm : (Finset.univ : Finset G).filter (fun g => g ∈ marked)=marked := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have hn : (Finset.univ : Finset G).filter (fun g => g ∉ marked)=Finset.univ \ marked := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
  rw [Finset.prod_ite,hm,hn]
  rfl

/-- Literal factorization of the global compensated scalar into local ones. -/
theorem originalPartiallyCenteredProduct_uniform_blocks {c B d m : ℕ}
    (τ : Fin (c*B) → BipartiteShape) (L : OriginalFactorLabels τ d m)
    {G : Type*} [Fintype G] (group : Fin c → Fin B → G)
    (marked : Fin c → Finset G) (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct L (uniformBlockGroup group) (uniformBlockMarks marked) v=
      ∏ i : Fin c,originalPartiallyCenteredProduct
        ((uniformBlockLabelEquiv τ) L i) (group i) (marked i) v := by
  simp_rw [originalPartiallyCenteredProduct_eq_prod_ite]
  rw [Fintype.prod_prod_type]
  simp only [uniformBlockMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  simp_rw [originalCopyWeight_uniform_blocks]

/-- Complete finite trace identity for the local original compensated sums.
The only restriction in a local scalar is its actual finite label predicate. -/
theorem trace_product_original_uniform_centered_sectors {c B d m : ℕ}
    (τ : Fin (c*B) → BipartiteShape) {G : Type*} [Fintype G]
    (group : Fin c → Fin B → G) (marked : Fin c → Finset G)
    (sector : ∀ i : Fin c,
      OriginalFactorLabels (fun j : Fin B => τ (finProdFinEquiv (i,j))) d m → Prop)
    (hK : 0 < c*B) (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun i : Fin c =>
      ∑ L : OriginalFactorLabels (fun j : Fin B => τ (finProdFinEquiv (i,j))) d m,
        (if sector i L then originalPartiallyCenteredProduct L (group i) (marked i) v
          else 0) • originalUnitWord (fun j : Fin B => τ (finProdFinEquiv (i,j))) L)).prod.trace=
    ∑ l : TraceOccurrenceLabeling τ d m,
      if ∀ i,sector i ((uniformBlockLabelEquiv τ) l.originalFactorLabels i) then
        l.partiallyCenteredCopyProduct (uniformBlockGroup group) (uniformBlockMarks marked) v
      else 0 := by
  rw [trace_product_original_uniform_sector_sums τ _ hK]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ,true_implies]
  rw [← originalPartiallyCenteredProduct_uniform_blocks,
    TraceOccurrenceLabeling.originalPartiallyCenteredProduct_eq]

/-- Once the actual original local filters are expressed on the original
partition, the integral is the surviving marked-group Wick sum. -/
theorem integral_trace_product_original_uniform_centered_sectors {c B d m : ℕ}
    (τ : Fin (c*B) → BipartiteShape) {G : Type*} [Fintype G]
    (group : Fin c → Fin B → G) (marked : Fin c → Finset G)
    (sector : ∀ i : Fin c,
      OriginalFactorLabels (fun j : Fin B => τ (finProdFinEquiv (i,j))) d m → Prop)
    (patternSector : TraceOverlapPattern τ → Prop)
    (hsector : ∀ l : TraceOccurrenceLabeling τ d m,
      (∀ i,sector i ((uniformBlockLabelEquiv τ) l.originalFactorLabels i)) ↔
        patternSector l.pattern)
    (hK : 0 < c*B) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c =>
        ∑ L : OriginalFactorLabels (fun j : Fin B => τ (finProdFinEquiv (i,j))) d m,
          (if sector i L then originalPartiallyCenteredProduct L (group i) (marked i) v
            else 0) • originalUnitWord (fun j : Fin B => τ (finProdFinEquiv (i,j))) L)).prod.trace
      ∂gaussianSample d m)=
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern τ)).filter patternSector,
        partiallyCenteredOverlapWeight d m (uniformBlockGroup group) (uniformBlockMarks marked) p := by
  simp_rw [trace_product_original_uniform_centered_sectors τ group marked sector hK,
    hsector]
  simp_rw [← Finset.sum_filter]
  exact integral_sum_traceOccurrenceLabeling_partiallyCenteredCopyProduct_filter
    τ d m (uniformBlockGroup group) (uniformBlockMarks marked) patternSector

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `local_pair_centering` -/

section

/-!
# Actual local compensated scalars are original marked-group polynomials

The first two original factors form one group. Every later original factor
is a separate unmarked group. On the actual head-backtrack sector the first
pair has exactly the head Hermite-square mean; no tail factor is averaged.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The source and first tail factor form the `none` group. -/
def headPairGroup {n : ℕ} (a : Fin (n+2)) : Option (Fin n) :=
  Fin.cases none (Fin.cases none (fun i => some i)) a

noncomputable def originalFactorWeight {k d m : ℕ} {τ : Fin k → BipartiteShape}
    (U : OriginalFactorLabels τ d m) (i : Fin k) (v : Fin m → Fin d → ℝ) : ℝ :=
  (τ i).labelingWeight v (U i).1 (U i).2

theorem originalCopyWeight_headPair_none {n d m : ℕ}
    {τ : Fin (n+2) → BipartiteShape} (U : OriginalFactorLabels τ d m)
    (v : Fin m → Fin d → ℝ) :
    originalCopyWeight U headPairGroup none v=
      originalFactorWeight U 0 v*originalFactorWeight U 1 v := by
  simp only [originalCopyWeight,Fin.prod_univ_succ,headPairGroup,Fin.cases_zero,
    Fin.cases_succ,Option.some_ne_none,ite_true,ite_false,Finset.prod_const_one,
    mul_one,originalFactorWeight]; rfl

theorem originalCopyWeight_headPair_some {n d m : ℕ}
    {τ : Fin (n+2) → BipartiteShape} (U : OriginalFactorLabels τ d m)
    (i : Fin n) (v : Fin m → Fin d → ℝ) :
    originalCopyWeight U headPairGroup (some i) v=
      originalFactorWeight U i.succ.succ v := by
  have hne : (none : Option (Fin n)) ≠ some i := by intro h; cases h
  simp only [originalCopyWeight,Fin.prod_univ_succ,headPairGroup,Fin.cases_zero,
    Fin.cases_succ,hne,Option.some.injEq,ite_false,one_mul,
    originalFactorWeight]
  exact Fintype.prod_ite_eq' i _

theorem originalPartiallyCentered_headPair_empty {n d m : ℕ}
    {τ : Fin (n+2) → BipartiteShape} (U : OriginalFactorLabels τ d m)
    (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct U headPairGroup ∅ v=∏ i,originalFactorWeight U i v := by
  rw [originalPartiallyCenteredProduct_eq_prod_ite,Fintype.prod_option]
  simp only [Finset.notMem_empty,ite_false,originalCopyWeight_headPair_none,
    originalCopyWeight_headPair_some]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,mul_assoc,Fin.succ_zero_eq_one]

theorem originalPartiallyCentered_headPair_singleton {n d m : ℕ}
    {τ : Fin (n+2) → BipartiteShape} (U : OriginalFactorLabels τ d m)
    (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct U headPairGroup {none} v=
      (originalFactorWeight U 0 v*originalFactorWeight U 1 v-
        ∫ w : Fin m → Fin d → ℝ,
          originalFactorWeight U 0 w*originalFactorWeight U 1 w ∂gaussianSample d m) *
      ∏ i : Fin n,originalFactorWeight U i.succ.succ v := by
  rw [originalPartiallyCenteredProduct_eq_prod_ite,Fintype.prod_option]
  simp only [Finset.mem_singleton,Option.some_ne_none,ite_true,ite_false,
    originalCopyWeight_headPair_none,originalCopyWeight_headPair_some]

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainMoments
  OriginalEstimatesProof

noncomputable def PairLabeling.originalFactorLabels {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (chain (List.ofFn τ)) d m) :
    OriginalFactorLabels (Fin.cons σ.toShape (fun i => (τ i).toShape)) d m :=
  sourceTailOriginalLabels σ τ ((sourceTailLabelingEquiv σ τ) L).val

theorem PairLabeling.originalFactorWeight_zero {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (chain (List.ofFn τ)) d m) (v : Fin m → Fin d → ℝ) :
    originalFactorWeight L.originalFactorLabels 0 v=
      σ.toShape.labelingWeight v L.leftSquare L.leftCircle := rfl

theorem PairLabeling.originalFactorWeight_succ {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (chain (List.ofFn τ)) d m) (i : Fin (n+1))
    (v : Fin m → Fin d → ℝ) :
    originalFactorWeight L.originalFactorLabels i.succ v=
      (τ i).toShape.labelingWeight v
        (chainSquareLabels (n+1) τ L.rightSquare i)
        (chainCircleLabels (n+1) τ L.rightCircle i) := rfl

theorem PairLabeling.originalFactorProduct_eq_weight {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (chain (List.ofFn τ)) d m) (v : Fin m → Fin d → ℝ) :
    (∏ i,originalFactorWeight L.originalFactorLabels i v)=L.weight v := by
  rw [Fin.prod_univ_succ,L.originalFactorWeight_zero]
  simp_rw [L.originalFactorWeight_succ]
  unfold PairLabeling.weight
  rw [labelingWeight_actualChain]
  rfl

theorem PairLabeling.originalFactorWeight_source_eq_head {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (chain (List.ofFn τ)) d m) (hB : L.BacktracksHead)
    (v : Fin m → Fin d → ℝ) :
    originalFactorWeight L.originalFactorLabels 0 v=
      originalFactorWeight L.originalFactorLabels 1 v := by
  obtain ⟨e,hs,hc⟩ := hB
  exact labelingWeight_eq_of_labels e v L.leftSquare L.leftCircle
    (chainSquareLabels (n+1) τ L.rightSquare 0)
    (chainCircleLabels (n+1) τ L.rightCircle 0) hs hc

noncomputable def PairLabeling.originalHeadCentered {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (chain (List.ofFn τ)) d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  ((originalFactorWeight L.originalFactorLabels 1 v)^2-(τ 0).toShape.hermiteNorm d) *
    ∏ i : Fin n,originalFactorWeight L.originalFactorLabels i.succ.succ v

/-- The actual head compensation is precisely partial centering of the
literal original pair, with the remaining original tail factors unchanged. -/
theorem PairLabeling.originalPartiallyCentered_eq_headCentered
    {n d m : ℕ} {σ : FramedShape} {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (chain (List.ofFn τ)) d m)
    (hμ : ∀ a b,(τ 0).toShape.index a b ≤ 2) (hB : L.BacktracksHead)
    (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct L.originalFactorLabels headPairGroup {none} v=
      L.originalHeadCentered v := by
  rw [originalPartiallyCentered_headPair_singleton]
  simp_rw [L.originalFactorWeight_source_eq_head hB,← pow_two]
  have hmean : (∫ w : Fin m → Fin d → ℝ,
      (originalFactorWeight L.originalFactorLabels 1 w)^2 ∂gaussianSample d m)=
      (τ 0).toShape.hermiteNorm d :=
    BipartiteShape.integral_labelingWeight_sq (τ 0).toShape hμ
      (chainSquareLabels (n+1) τ L.rightSquare 0)
      (chainCircleLabels (n+1) τ L.rightCircle 0)
  rw [hmean]
  rfl

/-- The literal full-label sector; the chain-labeling witness is uniquely
constructed by the actual finite equivalence. -/
noncomputable def originalHeadSector {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) (centered : Bool)
    (U : OriginalFactorLabels (Fin.cons σ.toShape (fun i => (τ i).toShape)) d m) : Prop :=
  let R := (sourceTailOriginalLabelEquiv σ τ).symm U
  if h : SourceTailCompatible τ R then
    let L := (sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩
    if centered then L.BacktracksHead else ¬L.Fresh ∧ ¬L.BacktracksHead
  else False

/-- Exact scalar identification on all original labels, with zero off the
actual sector. Neither an expansion nor a moment estimate is assumed. -/
theorem originalPairSectorScalar_eq_originalPartiallyCentered
    {n d m : ℕ} (σ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (hμ : ∀ a b,(τ 0).toShape.index a b ≤ 2) (centered : Bool)
    (U : OriginalFactorLabels (Fin.cons σ.toShape (fun i => (τ i).toShape)) d m)
    (v : Fin m → Fin d → ℝ) :
    originalPairSectorScalar σ τ
      (fun L => if centered then L.BacktracksHead else ¬L.Fresh ∧ ¬L.BacktracksHead)
      (fun L => if centered then L.originalHeadCentered v else L.weight v) U=
      if originalHeadSector σ τ centered U then
        originalPartiallyCenteredProduct U headPairGroup (if centered then {none} else ∅) v
      else 0 := by
  classical
  let R := (sourceTailOriginalLabelEquiv σ τ).symm U
  by_cases h : SourceTailCompatible τ R
  · dsimp only [R] at h
    let L := (sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩
    have hU : L.originalFactorLabels=U := by
      change sourceTailOriginalLabels σ τ
        (((sourceTailLabelingEquiv σ τ) ((sourceTailLabelingEquiv σ τ).symm ⟨R,h⟩)).val)=U
      rw [Equiv.apply_symm_apply]
      exact (sourceTailOriginalLabelEquiv σ τ).apply_symm_apply U
    cases hc : centered
    · have hF : originalPartiallyCenteredProduct U headPairGroup ∅ v=L.weight v := by
        rw [← hU,originalPartiallyCentered_headPair_empty,L.originalFactorProduct_eq_weight]
      simp only [originalPairSectorScalar,originalHeadSector,Bool.false_eq_true,
        ite_false,dite_eq_left h]
      change (if ¬L.Fresh ∧ ¬L.BacktracksHead then L.weight v else 0)=
        if ¬L.Fresh ∧ ¬L.BacktracksHead then
          originalPartiallyCenteredProduct U headPairGroup ∅ v else 0
      rw [hF]
    · simp only [originalPairSectorScalar,originalHeadSector,ite_true,dite_eq_left h]
      change (if L.BacktracksHead then L.originalHeadCentered v else 0)=
        if L.BacktracksHead then originalPartiallyCenteredProduct U headPairGroup {none} v else 0
      by_cases hB : L.BacktracksHead
      · rw [ite_eq_left hB,ite_eq_left hB,← hU,L.originalPartiallyCentered_eq_headCentered hμ hB]
      · rw [ite_eq_right hB,ite_eq_right hB]
  · dsimp only [R] at h
    simp only [originalPairSectorScalar,originalHeadSector,dite_eq_right h,ite_false]

end EllipsoidFitting.Graph.HorizontalJoin

end
