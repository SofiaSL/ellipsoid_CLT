import graph.norm.weighted_tail
import graph.original.transposed_label_sums
import graph.norm.fixed_word
import graph.polynomial.matrix_norm_moments

/-!
# Correction

This module collects the following parts, each in its own section:

- `correction_symmetry`: The exact finite norm correction is symmetric
- `correction_norm_moment`: Operator norm moments of the actual finite norm correction
-/

/-! ## `correction_symmetry` -/

section

/-! # The exact finite norm correction is symmetric -/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape Quantitative ProperRecursion
  IsomorphismReduction OriginalEstimatesProof

private noncomputable def chainReversalIso (ts : List DerivationTree) :
    Iso (chain (ts.map Cactus.encode)).toShape.transpose
      (chain (ts.reverse.map Cactus.encode)).toShape := by
  by_cases hts : ts=[]
  · subst ts
    exact ((chain []).transposeIso (by intro s; rfl)).symm
  · have e := (SquareTree.chainReverseFirstPortIso (ts.map SquareTree.expand)
        (by simpa using hts)).iso
    simpa only [SquareTree.chainFrame,SquareTree.encodeList_eq_map,List.map_map,
      Function.comp_def,SquareTree.encode_expand,List.map_reverse] using e

/-- Reversing the supported tail tuple preserves its full signed coefficient
and any scalar weight invariant under the genuine reversed graph isomorphism. -/
theorem weightedHorizontalWord_isSymm_of_transposeIso {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (weight : FramedShape → ℝ)
    (hweight : ∀ (ν μ : FramedShape),Iso ν.toShape.transpose μ.toShape → weight ν=weight μ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) :
    (weightedHorizontalWord f weight s v).IsSymm := by
  classical
  let E : (Fin s → f.support) ≃ (Fin s → f.support) :=
    { toFun := fun t i => t i.rev
      invFun := fun t i => t i.rev
      left_inv := by intro t; funext i; simp
      right_inv := by intro t; funext i; simp }
  change (weightedHorizontalWord f weight s v).transpose=weightedHorizontalWord f weight s v
  simp only [weightedHorizontalWord_eq_sum,Matrix.transpose_sum,Matrix.transpose_smul]
  apply Fintype.sum_equiv E
  intro children
  have hprod : (∏ i : Fin s,f (children i).val)=(∏ i : Fin s,f (children i.rev).val) := by
    apply Fintype.prod_equiv Fin.revPerm
    intro i
    simp only [Fin.revPerm_apply,Fin.rev_rev]
  have hrev : (List.ofFn (fun i => Cactus.encode (children i).val)).reverse=
      List.ofFn (fun i => Cactus.encode (children i.rev).val) :=
    (ofFn_rev_eq_reverse _).symm
  have hmat := (chainReversalIso (List.ofFn (fun i => (children i).val))).matrix_eq v
  rw [BipartiteShape.matrix_transpose] at hmat
  simp only [List.map_ofFn,List.map_reverse,Function.comp_def] at hmat
  have hwt := hweight _ _ (chainReversalIso (List.ofFn (fun i => (children i).val)))
  simp only [List.map_ofFn,List.map_reverse,Function.comp_def] at hwt
  dsimp only [E]
  rw [hprod,hmat,hrev,hwt,hrev]
  rfl

/-- The exact depletion coefficient depends on the two unchanged vertex
counts, so its complete weighted tail sum is symmetric. -/
theorem weighted_normTailWord_isSymm {d m : ℕ} (γ : ℝ)
    (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) :
    (weightedHorizontalWord f (fun ν => normTailCoefficient γ f ν d m-1) s v).IsSymm := by
  apply weightedHorizontalWord_isSymm_of_transposeIso
  intro ν μ e
  have hs : ν.toShape.squares=μ.toShape.squares := by
    have h := Fintype.card_congr e.square
    simp only [Fintype.card_fin] at h
    change ν.toShape.squares=μ.toShape.squares at h
    exact h
  have hc : ν.toShape.circles=μ.toShape.circles := by
    have h := Fintype.card_congr e.circle
    simp only [Fintype.card_fin] at h
    change ν.toShape.circles=μ.toShape.circles at h
    exact h
  exact congrArg (fun x : ℝ => x-1) (normTailCoefficient_congr_counts γ f hs hc d m)

/-- Every positive correction level used in the semicircle recurrence is
symmetric, including the actual terminal scalar correction. -/
theorem backtrackNormCorrection_isSymm {d m s : ℕ} {γ : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (f : DerivationTree →₀ ℝ) (hs : 0 < s) (v : Fin m → Fin d → ℝ) :
    (backtrackNormCorrection f s v).IsSymm := by
  cases s with
  | zero => omega
  | succ s =>
    cases s with
    | zero =>
      rw [backtrackNormCorrection_one_eq_scalar hd hm hcal f]
      exact (Matrix.isSymm_one : (1 : Mat d).IsSymm).smul _
    | succ n =>
      have hrepr : backtrackNormCorrection f (n+2) v=
          weightedHorizontalWord f (fun ν => normTailCoefficient γ f ν d m-1) (n+1) v := by
        rw [backtrackNormCorrection_firstTail hd hm hcal,weightedHorizontalWord_eq_sum]
      rw [hrepr]
      exact weighted_normTailWord_isSymm γ f (n+1) v

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `correction_norm_moment` -/

section

/-! # Operator norm moments of the actual finite norm correction -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalJoin
open Quantitative ProperRecursion FramedShape OriginalEstimatesProof OriginalEstimatesProof.CorePhysical

theorem weightedHorizontalWord_isPolyFn {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (weight : FramedShape → ℝ) (s : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => weightedHorizontalWord f weight s v i j) := by
  simp only [weightedHorizontalWord_eq_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun t _ =>
    ((chain (List.ofFn (fun a => Cactus.encode (t a).val))).toShape.matrix_isPolyFn i j).smul _)

/-- The finite coefficient correction is entrywise polynomial at every
positive level, so its norm moments need no existence premise. -/
theorem backtrackNormCorrection_isPolyFn {d m s : ℕ} {γ : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (f : DerivationTree →₀ ℝ) (hs : 0 < s) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => backtrackNormCorrection f s v i j) := by
  cases s with
  | zero => omega
  | succ s =>
    cases s with
    | zero =>
      simp only [backtrackNormCorrection_one_eq_scalar hd hm hcal f]
      exact IsPolyFn.const _
    | succ n =>
      have hrepr (v : Fin m → Fin d → ℝ) : backtrackNormCorrection f (n+2) v=
          weightedHorizontalWord f (fun ν => normTailCoefficient γ f ν d m-1) (n+1) v := by
        rw [backtrackNormCorrection_firstTail hd hm hcal,weightedHorizontalWord_eq_sum]
      simp only [hrepr]
      exact weightedHorizontalWord_isPolyFn f _ _ i j

theorem backtrackNormCorrection_norm_moment_le_abs_trace {d m s q : ℕ} {γ : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hq : 0 < q)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hs : 0 < s) :
    (∫ v : Fin m → Fin d → ℝ,‖backtrackNormCorrection f s v‖^(2*q) ∂gaussianSample d m) ≤
      |∫ v : Fin m → Fin d → ℝ,(backtrackNormCorrection f s v^(2*q)).trace ∂gaussianSample d m| := by
  have hp := backtrackNormCorrection_isPolyFn hd hm hcal f hs
  apply (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) _))
    (IsPolyFn.trace_pow hp _).integrable
    (Filter.Eventually.of_forall (fun v =>
      norm_even_le_symmetric_trace (backtrackNormCorrection_isSymm hd hm hcal f hs v) hq))).trans
  exact le_abs_self _

/-- The checked finite trace estimate directly gives every even operator
norm moment, including the terminal correction. -/
theorem backtrackNormCorrection_norm_moment_le_dimension_spent
    {d m D s q : ℕ} {γ A : ℝ} (hd : 0 < d) (hm : d ≤ m) (hq : 0 < q)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 1)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1)
    (hproper : ∀ t ∈ f.support,Cactus.Proper t)
    (hsize : ∀ t ∈ f.support,(Cactus.encode t).toShape.vertexCount ≤ D)
    (hA : finiteCoefficientL1 f ≤ A)
    (hsmall : (fixedWordCoreBase ((s*(2*q))*D) : ℝ)/d ≤ 1/2)
    (hexp : Real.exp (91*((s : ℝ)+1)^2) ≤ Real.sqrt d) :
    (∫ v : Fin m → Fin d → ℝ,‖backtrackNormCorrection f (s+1) v‖^(2*q) ∂gaussianSample d m) ≤
      (d : ℝ)*((2 : ℝ)^s*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D))^(2*q) := by
  exact (backtrackNormCorrection_norm_moment_le_abs_trace hd (lt_of_lt_of_le hd hm) hq
    hcal f (Nat.succ_pos s)).trans
    (normBacktrackCorrection_trace_moment_le_dimension_spent_all_tail hd hm hq
      hcal hγ hγ1 f hvar hproper hsize hA hsmall hexp)

end EllipsoidFitting.Graph.HorizontalJoin

end
