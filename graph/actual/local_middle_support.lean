import graph.original.local_pair_centering
import graph.horizontal.space_support
import graph.polynomial.matrix_norm_moments
import graph.local_group_support_code
import graph.reference.joint_degree

/-!
# Local middle support

This module collects the following parts, each in its own section:

- `local_sector_marked_units`: Defined random collision sectors in the original marked-unit normal form
- `collision_supported_levels`: Actual collision levels as signed finite sums of native sectors
- `local_middle_support`: Actual per-S middle supports use only local tokens
-/

/-! ## `local_sector_marked_units` -/

section

/-!
# Defined random collision sectors in the original marked-unit normal form

This one positive-tail matrix is the terminal or longer-tail actual
nonbacktracking/centered-backtrack sector. The formula below is proved from
its actual pair-labeling sum and the exact original matched-pair mean.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainMoments OriginalEstimatesProof

noncomputable def headCollisionSectorMatrix {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) (centered : Bool) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ L : PairLabeling σ (chain (List.ofFn τ)) d m,
    if (if centered then L.BacktracksHead else ¬L.Fresh ∧ ¬L.BacktracksHead) then
      L.scalarAtom (if centered then L.originalHeadCentered v else L.weight v) else 0

/-- Exact original marked-unit form of the actual local random sector. -/
theorem headCollisionSectorMatrix_eq_original_marked_units {n d m : ℕ}
    (σ : FramedShape) (τ : Fin (n+1) → FramedShape)
    (hμ : ∀ a b,(τ 0).toShape.index a b ≤ 2) (centered : Bool)
    (v : Fin m → Fin d → ℝ) :
    headCollisionSectorMatrix σ τ centered v=
      ∑ U : OriginalFactorLabels (Fin.cons σ.toShape (fun i => (τ i).toShape)) d m,
        (if originalHeadSector σ τ centered U then
          originalPartiallyCenteredProduct U headPairGroup (if centered then {none} else ∅) v
        else 0) • originalUnitWord _ U := by
  have h := sum_pairChain_scalarAtoms_eq_full_original_units σ τ
    (fun L => if centered then L.BacktracksHead else ¬L.Fresh ∧ ¬L.BacktracksHead)
    (fun L => if centered then L.originalHeadCentered v else L.weight v)
  simp_rw [originalPairSectorScalar_eq_originalPartiallyCentered σ τ hμ centered] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro L _
  split_ifs <;> rfl

/-- The zero-length remainder is exactly the defined terminal random sector. -/
theorem headCollisionSectorMatrix_terminal {d m : ℕ} (σ μ : FramedShape)
    (centered : Bool) (v : Fin m → Fin d → ℝ) :
    headCollisionSectorMatrix σ (fun _ : Fin 1 => μ) centered v=
      if centered then centeredBacktrackMatrix σ μ v else nonbacktrackCollisionMatrix σ μ v := by
  cases hc : centered
  · simp only [Bool.false_eq_true,ite_false]
    rw [headCollisionSectorMatrix,nonbacktrackCollisionMatrix_eq_full_original_units]
    simp only [Bool.false_eq_true,ite_false]
    convert sum_pairChain_scalarAtoms_eq_full_original_units σ (fun _ : Fin 1 => μ)
      (fun L => ¬L.Fresh ∧ ¬L.BacktracksHead) (fun L => L.weight v) using 1
    apply Finset.sum_congr rfl
    intro L _
    split_ifs <;> rfl
  · simp only [ite_true]
    rw [headCollisionSectorMatrix,centeredBacktrackMatrix_eq_full_original_units]
    simp only [ite_true]
    have hscalar (L : PairLabeling σ (chain (List.ofFn (fun _ : Fin 1 => μ))) d m) :
        L.originalHeadCentered v=originalTerminalCenteredScalar μ L v := by
      have hfirst := L.originalFactorWeight_succ (0 : Fin 1) v
      rw [Fin.succ_zero_eq_one] at hfirst
      unfold PairLabeling.originalHeadCentered originalTerminalCenteredScalar
      rw [hfirst]
      simp
    have h := sum_pairChain_scalarAtoms_eq_full_original_units σ (fun _ : Fin 1 => μ)
      (fun L => L.BacktracksHead) (fun L => originalTerminalCenteredScalar μ L v)
    simpa only [hscalar] using h

/-- The positive remainder is exactly the defined longer-tail random sector. -/
theorem headCollisionSectorMatrix_first {n d m : ℕ} (σ μ : FramedShape)
    (τ : Fin (n+1) → FramedShape) (centered : Bool) (v : Fin m → Fin d → ℝ) :
    headCollisionSectorMatrix σ (Fin.cons μ τ) centered v=
      if centered then centeredBacktrackFirstMatrix σ μ (chain (List.ofFn τ)) v
      else nonbacktrackFirstCollisionMatrix σ μ (chain (List.ofFn τ)) v := by
  cases hc : centered
  · simp only [Bool.false_eq_true,ite_false]
    rw [headCollisionSectorMatrix,nonbacktrackFirstCollisionMatrix_eq_full_original_units]
    simp only [Bool.false_eq_true,ite_false]
    convert sum_pairChain_scalarAtoms_eq_full_original_units σ (Fin.cons μ τ)
      (fun L => ¬L.Fresh ∧ ¬L.BacktracksHead) (fun L => L.weight v) using 1
    apply Finset.sum_congr rfl
    intro L _
    split_ifs <;> rfl
  · simp only [ite_true]
    rw [headCollisionSectorMatrix,centeredBacktrackFirstMatrix_eq_full_original_units]
    simp only [ite_true]
    have hscalar (L : PairLabeling σ (chain (List.ofFn (Fin.cons μ τ))) d m) :
        L.originalHeadCentered v=originalFirstCenteredScalar μ τ L v := by
      have hfirst := L.originalFactorWeight_succ (0 : Fin (n+2)) v
      rw [Fin.succ_zero_eq_one] at hfirst
      unfold PairLabeling.originalHeadCentered originalFirstCenteredScalar
      rw [hfirst]
      simp only [PairLabeling.originalFactorWeight_succ,Fin.cons_zero]
      rfl
    have h := sum_pairChain_scalarAtoms_eq_full_original_units σ (Fin.cons μ τ)
      (fun L => L.BacktracksHead) (fun L => originalFirstCenteredScalar μ τ L v)
    simpa only [hscalar] using h

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `collision_supported_levels` -/

section

/-! # Actual collision levels as signed finite sums of native sectors -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion
open EllipsoidFitting.Graph.HorizontalJoin

 theorem originalCopyWeight_isPolyFn {k d m : ℕ} {τ : Fin k → BipartiteShape}
    (L : OriginalFactorLabels τ d m) {G : Type*} (group : Fin k → G) (g : G) :
    IsPolyFn (originalCopyWeight L group g) := by
  unfold originalCopyWeight
  apply IsPolyFn.prod
  intro i _
  split_ifs
  · exact (τ i).labelingWeight_isPolyFn (L i).1 (L i).2
  · exact IsPolyFn.const _

 theorem originalPartiallyCenteredProduct_isPolyFn {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (L : OriginalFactorLabels τ d m)
    {G : Type*} [Fintype G] (group : Fin k → G) (marked : Finset G) :
    IsPolyFn (originalPartiallyCenteredProduct L group marked) := by
  unfold originalPartiallyCenteredProduct
  apply IsPolyFn.mul
  · apply IsPolyFn.prod
    intro g _
    simpa only [sub_eq_add_neg] using (originalCopyWeight_isPolyFn L group g).add
      (IsPolyFn.const (-(∫ v, originalCopyWeight L group g v ∂gaussianSample d m)))
  · exact IsPolyFn.prod _ (fun g _ => originalCopyWeight_isPolyFn L group g)

 theorem encoded_headCollisionSectorMatrix_isPolyFn {n d m : ℕ}
    (source : DerivationTree) (tail : Fin (n+1) → DerivationTree) (centered : Bool)
    (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      headCollisionSectorMatrix (Cactus.encode source) (fun a => Cactus.encode (tail a)) centered v i j) := by
  simp only [headCollisionSectorMatrix_eq_original_marked_units (Cactus.encode source) (fun a => Cactus.encode (tail a))
    (Cactus.encode_index_le_two (tail 0)), Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply IsPolyFn.sum
  intro U _
  by_cases hsector : originalHeadSector (Cactus.encode source) (fun a => Cactus.encode (tail a)) centered U
  · simp only [hsector,ite_true]
    exact (originalPartiallyCenteredProduct_isPolyFn U _ _).mul (IsPolyFn.const _)
  · simp only [hsector,ite_false,zero_mul]
    exact IsPolyFn.const _

namespace ActualMixedCollision

noncomputable def randomCollisionLevel {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (n : ℕ) (centered : Bool) (v : Fin m → Fin d → ℝ) : Mat d :=
  if centered then centeredBacktrackLevel f (n+1) v else nonbacktrackingCollisionLevel f (n+1) v

/-- The terminal and all positive-tail levels have the same native
source/tail finite sum, including their signed original coefficients. -/
theorem sum_native_head_sectors_eq_level {d m n : ℕ} (f : DerivationTree →₀ ℝ)
    (centered : Bool) (v : Fin m → Fin d → ℝ) :
    (∑ source : f.support, ∑ tail : Fin (n+1) → f.support,
      (f source.val * ∏ i, f (tail i).val) •
        headCollisionSectorMatrix (Cactus.encode source.val)
          (fun a => Cactus.encode (tail a).val) centered v) =
      randomCollisionLevel f n centered v := by
  cases n with
  | zero =>
    unfold randomCollisionLevel
    cases hc : centered <;> simp only [Bool.false_eq_true,ite_true,ite_false,
      centeredBacktrackLevel,nonbacktrackingCollisionLevel,terminalWordSum]
    all_goals
      apply Finset.sum_congr rfl
      intro source _
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
      intro tail
      have he : (fun a => Cactus.encode (tail a).val) =
          (fun _ : Fin 1 => Cactus.encode (tail 0).val) := by funext a; exact congrArg (fun b => Cactus.encode (tail b).val) (Subsingleton.elim a 0)
      rw [he,headCollisionSectorMatrix_terminal]
      simp [Equiv.funUnique,Equiv.piUnique]
  | succ n =>
    unfold randomCollisionLevel
    cases hc : centered <;> simp only [Bool.false_eq_true,ite_true,ite_false,
      centeredBacktrackLevel,nonbacktrackingCollisionLevel,firstTailWordSum]
    all_goals
      apply Finset.sum_congr rfl
      intro source _
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => f.support))]
      simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro tail _
      have he : (fun a => Cactus.encode ((Fin.cons first tail : Fin (n+2) → f.support) a).val) =
          Fin.cons (Cactus.encode first.val) (fun a => Cactus.encode (tail a).val) := by
        funext a; refine Fin.cases rfl (fun _ => rfl) a
      rw [he,headCollisionSectorMatrix_first]
      simp only [Bool.false_eq_true,ite_true,ite_false]
      congr 1
      ring

/-- Each original supported word occurs exactly once. -/
theorem randomCollisionLevel_eq_supported_words {d m n : ℕ}
    (f : DerivationTree →₀ ℝ) (centered : Bool) (v : Fin m → Fin d → ℝ) :
    randomCollisionLevel f n centered v =
      ∑ word : Fin (n+2) → f.support, (∏ i, f (word i).val) •
        headCollisionSectorMatrix (Cactus.encode (word 0).val)
          (fun a => Cactus.encode (word a.succ).val) centered v := by
  rw [← sum_native_head_sectors_eq_level]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => f.support))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

 theorem randomCollisionLevel_isPolyFn {d m n : ℕ}
    (f : DerivationTree →₀ ℝ) (centered : Bool) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => randomCollisionLevel f n centered v i j) := by
  simp only [randomCollisionLevel_eq_supported_words,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun word _ => (encoded_headCollisionSectorMatrix_isPolyFn _ _ centered i j).smul _)

end ActualMixedCollision
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `local_middle_support` -/

section

/-!
# Actual per-S middle supports use only local tokens

The S positions are supplied by the marked-copy support word. At each such
position, sort the actual middle rows and circles and record their bounded
local indices with a square/circle tag. Prefix separators group these tokens
without storing a global S address for each token. The total token count is
bounded by the genuine weighted middle capacity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev LocalMiddleToken (D : ℕ) := Fin D ⊕ Fin D

noncomputable def localMiddleTokenList {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (D : ℕ) (hrow : (Shapes ts i).squares ≤ D) (hcircle : (Shapes ts i).circles ≤ D) :
    List (LocalMiddleToken D) :=
  ((middleSquares p i).sort (· ≤ ·)).map (fun a =>
    Sum.inl (⟨a.val,lt_of_lt_of_le a.isLt hrow⟩ : Fin D)) ++
  ((middleCircles p i).sort (· ≤ ·)).map (fun c =>
    Sum.inr (⟨c.val,lt_of_lt_of_le c.isLt hcircle⟩ : Fin D))

@[simp] theorem localMiddleTokenList_length {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (D : ℕ) (hrow : (Shapes ts i).squares ≤ D) (hcircle : (Shapes ts i).circles ≤ D) :
    (localMiddleTokenList ts p i D hrow hcircle).length =
      (middleSquares p i).card+(middleCircles p i).card := by
  simp only [localMiddleTokenList,List.length_append,List.length_map,Finset.length_sort]

noncomputable def actualLocalMiddleGroups {k s : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (Fin k)) (e : Fin s ≃ S) (D : ℕ)
    (hrow : ∀ i ∈ S, (Shapes ts i).squares ≤ D)
    (hcircle : ∀ i ∈ S, (Shapes ts i).circles ≤ D) : List (List (LocalMiddleToken D)) :=
  List.ofFn (fun i => localMiddleTokenList ts p (e i).val D
    (hrow _ (e i).property) (hcircle _ (e i).property))

/-- The actual S support imposes no separate global position for these
local tokens, and their total count is at most weightedMiddleStep mass. -/
theorem actualLocalMiddleGroups_total_length_le {k s : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (Fin k)) (e : Fin s ≃ S)
    (hS : ∀ i, i ∈ S ↔ MiddleBlockStep p i) (D : ℕ)
    (hrow : ∀ i ∈ S, (Shapes ts i).squares ≤ D)
    (hcircle : ∀ i ∈ S, (Shapes ts i).circles ≤ D) :
    ((actualLocalMiddleGroups ts p S e D hrow hcircle).map List.length).sum ≤ middleStepWeight p := by
  have hlist : ((actualLocalMiddleGroups ts p S e D hrow hcircle).map List.length).sum =
      ∑ i : S, ((middleSquares p i.val).card+(middleCircles p i.val).card) := by
    unfold actualLocalMiddleGroups
    rw [List.map_ofFn,List.sum_ofFn]
    exact Fintype.sum_equiv e _ _ (fun i => localMiddleTokenList_length ts p (e i).val D _ _)
  rw [hlist]
  calc
    _ ≤ ∑ i : S, (2*(middleSquares p i.val).card+(middleCircles p i.val).card) := by
      apply Finset.sum_le_sum
      intro i _
      omega
    _ = middleStepWeight p := by
      have he : S = Finset.univ.filter (MiddleBlockStep p) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact hS i
      calc
        _ = ∑ i ∈ S, (2*(middleSquares p i).card+(middleCircles p i).card) :=
          Finset.sum_coe_sort S (fun i => 2*(middleSquares p i).card+(middleCircles p i).card)
        _ = _ := by
          rw [he,Finset.sum_filter]
          rfl

noncomputable def actualLocalMiddleSupportCode {k s : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (Fin k)) (e : Fin s ≃ S)
    (hS : ∀ i, i ∈ S ↔ MiddleBlockStep p i) (D L : ℕ)
    (hrow : ∀ i ∈ S, (Shapes ts i).squares ≤ D)
    (hcircle : ∀ i ∈ S, (Shapes ts i).circles ≤ D)
    (hcap : middleStepWeight p ≤ L) : LocalSupport.GroupSupport (LocalMiddleToken D) s L :=
  ⟨actualLocalMiddleGroups ts p S e D hrow hcircle,
    by simp only [actualLocalMiddleGroups,List.length_ofFn],
    (actualLocalMiddleGroups_total_length_le ts p S e hS D hrow hcircle).trans hcap⟩

/-- This is the complete local row/circle-position alphabet; it carries
no factor in the total trace length except the already fixed S count. -/
theorem localMiddleSupportAlphabet_card_le (D s L : ℕ) :
    Nat.card (LocalSupport.GroupSupport (LocalMiddleToken D) s L) ≤ (2*D+2)^(s+L) := by
  have hh := LocalSupport.groupSupport_card_le (LocalMiddleToken D) s L
  simpa only [LocalMiddleToken,Nat.card_sum,Nat.card_fin,two_mul] using hh

/-- The capacity used to construct the actual code follows from the
nonzero actual overlap and its genuine dimension deficit. -/
theorem local_middle_token_capacity_le_deficit {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d δ : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hδ : dimensionDeficit ts p ≤ δ) : middleStepWeight p ≤ 4*δ := by
  have hw := middleStepWeight_le_four_deficit ts d p h
  have hh : (middleStepWeight p : ℤ) ≤ 4*(δ : ℤ) := by omega
  exact_mod_cast hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
