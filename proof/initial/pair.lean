import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module
import proof.beta.insertion_beta
import proof.initial.pair_beta_geometry
import proof.horizontal_source
import proof.geometric.word_family_kernel
import graph.vertical.tail_variance
import graph.vertical.finite.forcing_eventual
import graph.vertical.geometric_mass_envelope

/-!
# Pair

This module collects the following parts, each in its own section:

- `pair_cutoff`: A concrete logarithmic cap for the initial insertion
- `pair_sequence`: Exact finite first-order telescopes used by the initial insertion pair.
- `pair_beta_transfer`: Source-uniform traversal weights for the actual initial beta static
- `pair_beta_family`: The actual signed beta family, its exact projector coefficient, and its source-budget mass. No symmetry assumption on individual source shapes is used.
- `pair_beta_events`: The QF static event for the actual signed beta family. The rooted receiver residual is separate: this module controls its explicit alternating wrap static.
- `pair_budget`: Common original radius and allocatable failure budgets for the actual initial Pair. These scalar comparisons preserve the source base `16^Dv` and the original main-theorem radius; no graph estimate is
-/

/-! ## `pair_cutoff` -/

section

/-!
# A concrete logarithmic cap for the initial insertion

The cap has linear logarithmic size and leaves a tail of order `d^(-5/2)`
uniformly throughout the original aspect-ratio window. These numerical facts
do not assume any graph-family estimate.
-/

namespace EllipsoidFitting.Graph.BetaInsertion

noncomputable def initialPairCutoff (d : ℕ) : ℕ := ⌈20 * Real.log (d : ℝ)⌉₊

theorem initialPairCutoff_lower (d : ℕ) :
    20 * Real.log (d : ℝ) ≤ (initialPairCutoff d : ℝ) := Nat.le_ceil _

theorem initialPairCutoff_upper {d : ℕ} (hd : 1 ≤ Real.log (d : ℝ)) :
    (initialPairCutoff d : ℝ) ≤ 21 * Real.log (d : ℝ) := by
  have h := Nat.ceil_lt_add_one
    (show 0 ≤ 20 * Real.log (d : ℝ) by linarith)
  change (initialPairCutoff d : ℝ) < 20 * Real.log (d : ℝ) + 1 at h
  linarith

/-- An explicit exponential comparison preserves enough tail decay for the
second-order event estimates; no asymptotic constant is hidden here. -/
theorem rpow_half_le_of_twenty_mul_log_le {γ x : ℝ} {K : ℕ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) (hx : 0 < x)
    (hK : 20 * Real.log x ≤ (K : ℝ)) :
    γ ^ ((K : ℝ) / 2) ≤ x ^ (-5 / 2 : ℝ) := by
  have hb : γ ≤ Real.exp (-1 / 4 : ℝ) := by
    have he := Real.add_one_le_exp (-1 / 4 : ℝ)
    linarith
  calc
    _ ≤ (Real.exp (-1 / 4 : ℝ)) ^ ((K : ℝ) / 2) :=
      Real.rpow_le_rpow hγ0 hb (by positivity)
    _ = Real.exp ((-1 / 4 : ℝ) * ((K : ℝ) / 2)) := (Real.exp_mul _ _).symm
    _ ≤ Real.exp (Real.log x * (-5 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := (Real.rpow_def_of_pos hx _).symm

theorem initialPairCutoff_tail {d : ℕ} {γ : ℝ}
    (hd : 0 < d) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) :
    γ ^ ((initialPairCutoff d : ℝ) / 2) ≤ (d : ℝ) ^ (-5 / 2 : ℝ) :=
  rpow_half_le_of_twenty_mul_log_le hγ0 hγ1 (by exact_mod_cast hd)
    (initialPairCutoff_lower d)

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_sequence` -/

section

/-! Exact finite first-order telescopes used by the initial insertion pair. -/

open scoped BigOperators

namespace EllipsoidFitting.Graph.InitialPairSequence

variable {M V : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup V] [Module ℝ V]

/-- A finite first-order telescope, including both endpoints. -/
theorem alternating_firstOrder_telescope (γ : ℝ) (Y : ℕ → M) (K : ℕ) :
    Y 0 =
      (1 - γ) • (∑ j ∈ Finset.range (K + 1), (-1 : ℝ)^j • Y j) +
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j • (Y (j + 1) + γ • Y j)) +
        (γ * (-1 : ℝ)^K) • Y K := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.sum_range_zero,
      pow_zero, one_smul, mul_one, add_zero]
    module
  | succ K ih =>
    have hZ : (∑ j ∈ Finset.range (K + 1 + 1), (-1 : ℝ)^j • Y j) =
        (∑ j ∈ Finset.range (K + 1), (-1 : ℝ)^j • Y j) +
          (-1 : ℝ)^(K + 1) • Y (K + 1) := Finset.sum_range_succ _ _
    have hF : (∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ)^j • (Y (j + 1) + γ • Y j)) =
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j • (Y (j + 1) + γ • Y j)) +
          (-1 : ℝ)^K • (Y (K + 1) + γ • Y K) := Finset.sum_range_succ _ _
    rw [hZ, hF, ih]
    module

/-- Split a first-order telescope into a chosen source, its exact collision
residual, and the exact discrepancy of its boundary coefficient. No estimate
or symmetry hypothesis enters this algebraic decomposition. -/
theorem linearMap_firstOrder_decomposition (T : M →ₗ[ℝ] V) (γ : ℝ)
    (Y S B : ℕ → M) (K : ℕ) :
    T (Y 0) =
      (1 - γ) • T (∑ j ∈ Finset.range (K + 1), (-1 : ℝ)^j • Y j) +
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j • T (S j)) -
        T (∑ j ∈ Finset.range K, (-1 : ℝ)^j • (S j - Y (j + 1) - B j)) +
        (γ * (-1 : ℝ)^K) • T (Y K) +
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j • T (γ • Y j - B j)) := by
  have ht := congrArg T (alternating_firstOrder_telescope γ Y K)
  simp only [map_add, map_smul, map_sum] at ht
  rw [ht]
  simp only [map_sub, map_smul, map_sum,
    smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  module

end EllipsoidFitting.Graph.InitialPairSequence

end

/-! ## `pair_beta_transfer` -/

section

/-! # Source-uniform traversal weights for the actual initial beta static -/

open scoped BigOperators Classical
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
open HorizontalSpaceSupport

theorem horizontalStem_activeDegree_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    ∀ x, activeDegree (FramedShape.stem j τ).toShape x ≤ 4 := by
  have hrow := FramedShape.stem_degreeFourRows j
    (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ)
  have hcol := FramedShape.stem_regularColumns j
    (InitialRootedWick.horizontal_source_regularColumns hτ)
  rintro (s | c)
  · exact FramedShape.row_activeDegree_le hrow s
  · exact (FramedShape.column_activeDegree_le hcol c).trans (by omega)

noncomputable def initialBetaStemTraversal {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : Traversal (initialBetaStem τ j) :=
  initialBetaTraversal (FramedShape.stem j τ).toShape
    (FramedShape.admissible_stem j hτ.admissible) (stemTraversal τ hτ.traversal j)

theorem initialBetaStemTraversal_roots_card_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    (initialBetaStemTraversal hτ j).roots.card ≤ 15 := by
  apply (initialBetaTraversal_roots_card_le (FramedShape.stem j τ).toShape
    (FramedShape.admissible_stem j hτ.admissible) (stemTraversal τ hτ.traversal j)).trans
  have h := stemTraversal_roots_card_le τ hτ.traversal j
  rw [hτ.traversal_roots_card] at h
  omega

noncomputable def initialBetaStemWeights {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : BranchWeights (initialBetaStemTraversal hτ j) :=
  initialBetaWeights (FramedShape.admissible_stem j hτ.admissible) (hτ.stemWeights j)
    (horizontalStem_activeDegree_le hτ j) (initialBetaStem_horizontal_metadata hτ j).2.1

/-- The local beta cost is absolute; only the original source contributes an exponential factor. -/
theorem initialBetaStemWeights_factor_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    (initialBetaStemWeights hτ j).factor ≤
      (12^2 * (Nat.factorial 7)^4 * (Nat.factorial 4)^5) * 12^τ.toShape.vertexCount := by
  calc
    (initialBetaStemWeights hτ j).factor ≤
        (hτ.stemWeights j).factor * (Nat.factorial 7)^4 * (Nat.factorial 4)^5 :=
      initialBetaWeights_factor_le (FramedShape.admissible_stem j hτ.admissible)
        (hτ.stemWeights j) (horizontalStem_activeDegree_le hτ j)
        (initialBetaStem_horizontal_metadata hτ j).2.1
    _ ≤ 12^(τ.toShape.vertexCount + 2) * (Nat.factorial 7)^4 * (Nat.factorial 4)^5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hτ.stemWeights_factor_le j))
    _ = _ := by rw [pow_add]; ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_family` -/

section

/-! The actual signed beta family, its exact projector coefficient, and its
source-budget mass. No symmetry assumption on individual source shapes is used. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel

variable {d m : ℕ}

noncomputable def initialBetaFrame (τ : FramedShape) (j : ℕ) : FramedShape :=
  (initialBetaStem τ j).toFramed

noncomputable def initialBetaFrameIso (τ : FramedShape) (j : ℕ) :
    Iso (initialBetaFrame τ j).toShape (initialBetaStem τ j) :=
  (initialBetaStem τ j).toFramedIso (betaRaw_left_ne_right _)

theorem initialBetaFrame_matrix (τ : FramedShape) (j : ℕ)
    (v : Fin m → Fin d → ℝ) :
    (initialBetaFrame τ j).toShape.matrix v = (initialBetaStem τ j).matrix v :=
  (initialBetaFrameIso τ j).matrix_eq v

theorem initialBetaFrame_framedWrap_zero (τ : FramedShape) (j : ℕ)
    (v : Fin m → Fin d → ℝ) :
    framedWrap v (initialBetaFrame τ j) 0 = (initialBetaStem τ j).matrix v := by
  rw [framedWrap, initialBetaFrame_matrix]
  unfold initialBetaStem initialBetaShape
  rw [(betaRaw_matrix_isSymm _ v).eq]
  module

theorem initialBetaFrame_shapeWeight (τ : FramedShape) (j d : ℕ) (γ : ℝ) :
    shapeWeight d γ (initialBetaFrame τ j).toShape = shapeWeight d γ (initialBetaStem τ j) :=
  (initialBetaFrameIso τ j).shapeWeight_eq d γ

theorem initialBetaFrame_metadata {τ : FramedShape} (hτ : ProperHorizontalShape τ) (j : ℕ) :
    GeometricWord.Admissible (initialBetaFrame τ j).toShape ∧
      (∀ x, activeDegree (initialBetaFrame τ j).toShape x ≤ 4) ∧
      (∀ u w, (initialBetaFrame τ j).toShape.index u w ≤ 2) ∧
      (initialBetaFrame τ j).toShape.squares + (initialBetaFrame τ j).toShape.circles =
        τ.toShape.vertexCount + 3 * j + 5 := by
  obtain ⟨ha, hd, hi, hs⟩ := initialBetaStem_horizontal_metadata hτ j
  let e := initialBetaFrameIso τ j
  refine ⟨e.symm.admissible ha, e.symm.activeDegree_le hd, e.symm.index_le hi, ?_⟩
  have hsq : (initialBetaFrame τ j).toShape.squares = (initialBetaStem τ j).squares := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.square
  have hci : (initialBetaFrame τ j).toShape.circles = (initialBetaStem τ j).circles := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.circle
  rw [hsq, hci]
  exact hs

abbrev InitialBetaIndex (H : FramedCombination) (T : ℕ) :=
  Fin (T + 1) × {τ // τ ∈ H.support}

noncomputable def initialBetaFamilyFrame (H : FramedCombination) (T : ℕ)
    (p : InitialBetaIndex H T) : FramedShape := initialBetaFrame p.2.val p.1.val

/-- The original signed coefficient and the exact trace-projector coefficient. -/
noncomputable def initialBetaFamilyCoefficient (H : FramedCombination) (T d : ℕ)
    (p : InitialBetaIndex H T) : ℝ :=
  (-1 : ℝ)^p.1.val * H p.2.val * (1 - 1 / (d : ℝ))

/-- The displayed projector coefficient is exactly the coefficient of the
all-raising beta term in the actual trace-free lift expansion. -/
theorem initialBetaFamilyCoefficient_eq_actual (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T d m : ℕ)
    (p : InitialBetaIndex H T) :
    initialBetaFamilyCoefficient H T d p =
      (-1 : ℝ)^p.1.val * H p.2.val *
        atCoeff (zLead (FramedShape.stem p.1.val p.2.val).toShape) d m
          (betaPattern (zLead (FramedShape.stem p.1.val p.2.val).toShape)) 0 (fun _ => true) := by
  rw [initialBetaStem_leadingCoefficient p.2.val (hH p.2.val p.2.property).admissible]
  rfl

noncomputable def initialBetaFamilyFactor (H : FramedCombination) (T : ℕ)
    (p : InitialBetaIndex H T) : ℝ := (12 : ℝ)^p.2.val.toShape.vertexCount

noncomputable def initialBetaFamilySequence (H : FramedCombination) (T d : ℕ)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  familyWrap v (initialBetaFamilyFrame H T) (initialBetaFamilyCoefficient H T d)

/-- The cap-zero family is exactly the signed leading beta source of D2.
The final static will apply a further alternating wrap series to this sequence. -/
theorem initialBetaFamilySequence_zero (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) :
    initialBetaFamilySequence H T d v 0 =
      (1 - 1 / (d : ℝ)) • ∑ j ∈ Finset.range (T + 1), (-1 : ℝ)^j •
        (∑ τ ∈ H.support, H τ • (initialBetaStem τ j).matrix v) := by
  simp only [initialBetaFamilySequence, familyWrap, Fintype.sum_prod_type,
    initialBetaFamilyFrame, initialBetaFrame_framedWrap_zero, initialBetaFamilyCoefficient]
  have hsum (j : Fin (T + 1)) :
      (∑ τ : {τ // τ ∈ H.support},
        ((-1 : ℝ)^j.val * H τ.val * (1 - 1 / (d : ℝ))) •
          (initialBetaStem τ.val j.val).matrix v) =
      (1 - 1 / (d : ℝ)) • ((-1 : ℝ)^j.val •
        (∑ τ ∈ H.support, H τ • (initialBetaStem τ j.val).matrix v)) := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl)
      (fun τ => ((-1 : ℝ)^j.val * H τ * (1 - 1 / (d : ℝ))) •
        (initialBetaStem τ j.val).matrix v)]
    simp only [Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro τ hτ
    congr 1
    ring
  simp_rw [hsum]
  rw [← Finset.smul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℝ)^j • ∑ τ ∈ H.support, H τ • (initialBetaStem τ j).matrix v) (T + 1)

@[simp] theorem initialBetaFamilySequence_zero_source (T d : ℕ)
    (v : Fin m → Fin d → ℝ) (k : ℕ) :
    initialBetaFamilySequence 0 T d v k = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have hp := p.2.property
  simp only [Finsupp.support_zero, Finset.notMem_empty] at hp

theorem initialBetaFamilyCoefficient_abs_le (H : FramedCombination) (T : ℕ)
    (hd : 1 ≤ (d : ℝ)) (p : InitialBetaIndex H T) :
    |initialBetaFamilyCoefficient H T d p| ≤ |H p.2.val| := by
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) hd
  have hdiv : 1 / (d : ℝ) ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd
  have htrace : |1 - 1 / (d : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hdiv)]
    linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hd0.le]
  simp only [initialBetaFamilyCoefficient, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) htrace

/-- Original-source Hermite and branching costs fit the same exponential
budget as the already integrated created family. -/
theorem horizontal_shapeWeight_mul_twelve_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) {Dv : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    shapeWeight d γ τ.toShape * (12 : ℝ)^τ.toShape.vertexCount ≤ 16^Dv := by
  have hs3 : 3 * τ.squares ≤ τ.toShape.vertexCount := by
    have hb := VerticalRootPairGramWick.properHorizontalShape_balanced hτ
    change τ.interior + 1 = 2 * τ.squares at hb
    change 3 * τ.squares ≤ τ.squares + (τ.interior + 2)
    omega
  have hh : (hermiteFactorialWeight τ.toShape : ℝ) ≤ (4 : ℝ)^τ.squares := by
    exact_mod_cast FramedShape.hermiteFactorialWeight_le
      (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ) hτ.boundedIndex
  have hherm : (12 : ℝ)^τ.toShape.vertexCount * Real.sqrt (hermiteFactorialWeight τ.toShape) ≤
      16^Dv := by
    calc
      _ ≤ (12 : ℝ)^τ.toShape.vertexCount * 2^τ.squares :=
        mul_le_mul_of_nonneg_left (sqrt_le_two_pow_of_le_four_pow hh) (by positivity)
      _ ≤ 16^τ.toShape.vertexCount := twelve_pow_mul_two_pow_le_sixteen_pow hs3
      _ ≤ 16^Dv := pow_le_pow_right₀ (by norm_num) hsize
  have hp : γ ^ ((τ.toShape.squares : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hγ0 hγ1 (by positivity)
  unfold shapeWeight
  rw [hτ.twiceExponent]
  simp only [Int.cast_zero, zero_div, Real.rpow_zero, one_mul]
  calc
    _ = γ ^ ((τ.toShape.squares : ℝ) / 2) *
        ((12 : ℝ)^τ.toShape.vertexCount * Real.sqrt (hermiteFactorialWeight τ.toShape)) := by ring
    _ ≤ 1 * 16^Dv := mul_le_mul hp hherm (by positivity) (by norm_num)
    _ = _ := one_mul _

theorem initialBetaFrame_weighted_mass_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    {Dv : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv) (j : ℕ) {γ : ℝ}
    (hd : 0 < (d : ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    shapeWeight d γ (initialBetaFrame τ j).toShape * (12 : ℝ)^τ.toShape.vertexCount ≤
      2 * 16^Dv * (d : ℝ)^(-(1 / 2 : ℝ)) := by
  rw [initialBetaFrame_shapeWeight, initialBetaStem_shapeWeight τ j hd hγ0]
  have hp : γ ^ ((j : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by positivity)
  have hs := horizontal_shapeWeight_mul_twelve_le (d := d) hτ hsize hγ0.le hγ1
  calc
    _ = (2 * γ * γ ^ ((j : ℝ) / 2)) *
        (shapeWeight d γ τ.toShape * (12 : ℝ)^τ.toShape.vertexCount) *
          (d : ℝ)^(-(1 / 2 : ℝ)) := by ring
    _ ≤ (2 * 1 * 1) * 16^Dv * (d : ℝ)^(-(1 / 2 : ℝ)) := by
      gcongr
      exact mul_nonneg (shapeWeight_nonneg d hγ0.le _) (by positivity)
    _ = _ := by ring

/-- The actual signed beta family has total mass d^(-1/2), with source
scale A*16^Dv*(Dv+T+3)^3 and the fixed relative constant 2. -/
theorem initialBetaFamily_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) (_hA : 0 ≤ A) {γ : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑ p : InitialBetaIndex H T, |initialBetaFamilyCoefficient H T d p| *
      (shapeWeight d γ (initialBetaFamilyFrame H T p).toShape * initialBetaFamilyFactor H T p)) ≤
      (A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (2 * (d : ℝ)^(-(1 / 2 : ℝ))) := by
  let B : ℝ := 2 * 16^Dv * (d : ℝ)^(-(1 / 2 : ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) ≤ A := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hper (j : Fin (T + 1)) (τ : {τ // τ ∈ H.support}) :
      |initialBetaFamilyCoefficient H T d (j, τ)| *
        (shapeWeight d γ (initialBetaFamilyFrame H T (j, τ)).toShape *
          initialBetaFamilyFactor H T (j, τ)) ≤ |H τ.val| * B := by
    exact mul_le_mul (initialBetaFamilyCoefficient_abs_le H T hd (j, τ))
      (initialBetaFrame_weighted_mass_le (horizontalSpace_support hH.1 τ.val τ.property)
        (hH.2.1 τ.val τ.property) j.val (lt_of_lt_of_le (by norm_num) hd) hγ0 hγ1)
      (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (by dsimp [initialBetaFamilyFactor]; positivity))
      (abs_nonneg _)
  have hT : ((T + 1 : ℕ) : ℝ) ≤ (Dv + T + 3 : ℝ)^3 := by
    have h1 : (1 : ℝ) ≤ Dv + T + 3 := by
      linarith only [Nat.cast_nonneg Dv (α := ℝ), Nat.cast_nonneg T (α := ℝ)]
    have hp : (Dv + T + 3 : ℝ) ≤ (Dv + T + 3 : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 3)
    have hlin : ((T + 1 : ℕ) : ℝ) ≤ Dv + T + 3 := by push_cast; linarith [Nat.cast_nonneg Dv (α := ℝ)]
    exact hlin.trans hp
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin (T + 1), ∑ τ : {τ // τ ∈ H.support}, |H τ.val| * B :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun τ _ => hper j τ
    _ = ((T + 1 : ℕ) : ℝ) * ((∑ τ : {τ // τ ∈ H.support}, |H τ.val|) * B) := by
      rw [← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (Dv + T + 3 : ℝ)^3 * (A * B) :=
      mul_le_mul hT (mul_le_mul_of_nonneg_right hL hB)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB) (by positivity)
    _ = _ := by dsimp [B]; ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_events` -/

section

/-! The QF static event for the actual signed beta family. The rooted receiver
residual is separate: this module controls its explicit alternating wrap static. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel
  VerticalLongFiniteCoefficients

variable {d m : ℕ}

noncomputable def initialBetaFrameTraversal {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : Traversal (initialBetaFrame τ j).toShape :=
  (initialBetaStemTraversal hτ j).ofIso (initialBetaFrameIso τ j).symm

noncomputable def initialBetaFrameWeights {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) : BranchWeights (initialBetaFrameTraversal hτ j) :=
  (initialBetaStemWeights hτ j).ofIso (initialBetaFrameIso τ j).symm

theorem initialBetaFrameTraversal_roots_card_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    (initialBetaFrameTraversal hτ j).roots.card ≤ 15 :=
  (Traversal.ofIso_roots_card_le _ _).trans (initialBetaStemTraversal_roots_card_le hτ j)

/-- Fixed local cost, independent of either stem cap and of the source. -/
def initialBetaBranchConstant : ℕ := 12^2 * (Nat.factorial 7)^4 * (Nat.factorial 4)^5

theorem initialBetaFrameWeights_factor_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    (initialBetaFrameWeights hτ j).factor ≤
      initialBetaBranchConstant * 12^τ.toShape.vertexCount :=
  (BranchWeights.factor_ofIso_le _ _).trans (initialBetaStemWeights_factor_le hτ j)

noncomputable def initialBetaFamilyTraversal (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaIndex H T) :
    Traversal (initialBetaFamilyFrame H T p).toShape :=
  initialBetaFrameTraversal (hH p.2.val p.2.property) p.1.val

noncomputable def initialBetaFamilyWeights (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaIndex H T) :
    BranchWeights (initialBetaFamilyTraversal H hH T p) :=
  initialBetaFrameWeights (hH p.2.val p.2.property) p.1.val

/-- **The actual S2 static.** At q=128, mass d^(-1/2) gives the radius
d^(-15/32) and failure d^(-4), uniformly in the original signed source and
both logarithmic caps. The exact coefficient `1-1/d` is retained. -/
theorem eventually_initialBetaStatic_qf_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv T K : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (T : ℝ) ≤ κ * Real.log (d : ℝ) → (K : ℝ) ≤ κ * Real.log (d : ℝ) →
      gaussianSample d m {v |
        ¬QFBound (alternatingSeries (initialBetaFamilySequence H T d v) K)
          ((A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-15 / 32 : ℝ))} ≤
        ENNReal.ofReal ((d : ℝ)^(-4 : ℝ)) := by
  let F : ℝ := ((initialBetaBranchConstant * (Nat.factorial 5)^2 : ℕ) : ℝ)
  have hF : 0 ≤ F := Nat.cast_nonneg _
  filter_upwards [eventually_familyWrap_series_qf_failure_le 4 2 15
    (1 + 3 * κ) 5 2 F κ hF, eventually_ge_atTop (1 : ℕ)]
    with d htail hd m γ hcal hγ hγ1 H Dv T K A hH hA hDv hT hK
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hγ0 : 0 < γ := by linarith only [hγ]
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have hz (v : Fin m → Fin d → ℝ) :
        alternatingSeries (initialBetaFamilySequence H T d v) K = 0 := by
      simp only [hHz, alternatingSeries, initialBetaFamilySequence_zero_source,
        smul_zero, Finset.sum_const_zero]
    have he : {v : Fin m → Fin d → ℝ |
        ¬QFBound (alternatingSeries (initialBetaFamilySequence H T d v) K)
          ((A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-15 / 32 : ℝ))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hbad
      apply hbad
      simp only [hz, hAz, zero_mul]
      exact QFBound.zero le_rfl
    rw [he, measure_empty]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hm (p : InitialBetaIndex H T) := initialBetaFrame_metadata (hp p.2.val p.2.property) p.1.val
  have hdeg (p : InitialBetaIndex H T) :
      ∀ x, activeDegree (initialBetaFamilyFrame H T p).toShape x ≤ 4 := (hm p).2.1
  have hfactor (p : InitialBetaIndex H T) (k : ℕ) (b : Bool) :
      (((initialBetaFamilyWeights H hp T p).orientedStem (hdeg p) k b).factor : ℝ) ≤
        F * initialBetaFamilyFactor H T p := by
    have ho := (initialBetaFamilyWeights H hp T p).factor_orientedStem_le (hdeg p) k b
    have hw := initialBetaFrameWeights_factor_le (hp p.2.val p.2.property) p.1.val
    have hn : ((initialBetaFamilyWeights H hp T p).orientedStem (hdeg p) k b).factor ≤
        (initialBetaBranchConstant * 12^p.2.val.toShape.vertexCount) * (Nat.factorial 5)^2 := by
      apply ho.trans
      exact Nat.mul_le_mul_right _ hw
    have hr : (((initialBetaFamilyWeights H hp T p).orientedStem (hdeg p) k b).factor : ℝ) ≤
        (((initialBetaBranchConstant * 12^p.2.val.toShape.vertexCount) *
          (Nat.factorial 5)^2 : ℕ) : ℝ) := by exact_mod_cast hn
    convert hr using 1; 
      simp only [F, initialBetaFamilyFactor, Nat.cast_mul, Nat.cast_pow]; ring
  have hsize (p : InitialBetaIndex H T) :
      (((initialBetaFamilyFrame H T p).squares +
        ((initialBetaFamilyFrame H T p).interior + 2) : ℕ) : ℝ) ≤
        (1 + 3 * κ) * Real.log (d : ℝ) + 5 := by
    have hs : (initialBetaFamilyFrame H T p).toShape.squares +
        (initialBetaFamilyFrame H T p).toShape.circles ≤ Dv + 3 * T + 5 := by
      unfold initialBetaFamilyFrame
      rw [(hm p).2.2.2]
      have hτ := hH.2.1 p.2.val p.2.property
      have hj := p.1.isLt
      omega
    have hsR : (((initialBetaFamilyFrame H T p).squares +
        ((initialBetaFamilyFrame H T p).interior + 2) : ℕ) : ℝ) ≤
        (Dv : ℝ) + 3 * T + 5 := by exact_mod_cast hs
    nlinarith only [hsR, hDv, hT]
  have hsign : ∀ k ≤ K, |(-1 : ℝ)^k| ≤ (K : ℝ) + 5 := by
    intro k _
    simp only [abs_pow, abs_neg, abs_one, one_pow]
    linarith only [Nat.cast_nonneg K (α := ℝ)]
  exact htail m γ hcal hγ hγ1 K hK (fun k => (-1 : ℝ)^k) hsign
    (initialBetaFamilyFrame H T) (initialBetaFamilyTraversal H hp T)
    (fun p k b => (initialBetaFamilyWeights H hp T p).orientedStem (hdeg p) k b)
    (initialBetaFamilyCoefficient H T d) (initialBetaFamilyFactor H T)
    (A * 16^Dv * (Dv + T + 3 : ℝ)^3) (by positivity)
    (fun p => (hm p).1) hdeg (fun p => (hm p).2.2.1) hsize hfactor
    (fun p => initialBetaFrameTraversal_roots_card_le (hp p.2.val p.2.property) p.1.val)
    (fun p => by dsimp [initialBetaFamilyFactor]; positivity)
    (by simpa only [neg_div] using
      initialBetaFamily_mass_le H Dv T A hH hA hd1 hγ0 (by linarith only [hγ1] : γ ≤ 1))

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_budget` -/

section

/-! Common original radius and allocatable failure budgets for the actual
initial Pair. These scalar comparisons preserve the source base `16^Dv` and
the original main-theorem radius; no graph estimate is assumed here. -/

open Filter
open scoped Classical

namespace EllipsoidFitting.Graph.BetaInsertion

open ProperRecursion OriginalEstimatesProof Quantitative VerticalCoarseEnvelope

theorem initialPair_half_tail_le {RH : ℝ} (hRH : 0 ≤ RH) (N : ℕ) :
    tailEnvelope (1 / 2 : ℝ) N ≤ (1 + RH) * tailEnvelope (1 / 2 : ℝ) N := by
  exact le_mul_of_one_le_left (by unfold tailEnvelope; positivity) (by linarith)

theorem initialPair_small_tail_le {RH : ℝ} (hRH : 0 ≤ RH) (N : ℕ) :
    tailEnvelope (1 / 16 : ℝ) N ≤ (1 + RH) * tailEnvelope (1 / 2 : ℝ) N := by
  apply le_trans _ (initialPair_half_tail_le hRH N)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) N)
    (by positivity)

/-- All powers of the combined source/cap size are charged to the existing
radius with a source-independent constant. This includes the degree-five
created-receiver radius and leaves room for higher fixed-degree terms. -/
theorem initialPair_polylog_radius_le {d N Dv q K p : ℕ} {A C RH : ℝ}
    (hd : 1 ≤ d) (hA : 0 ≤ A) (hC : 0 ≤ C) (hRH : 0 ≤ RH)
    (hq : 1 ≤ q) (hDv : (Dv : ℝ) ≤ Real.log d)
    (hK : (K : ℝ) ≤ 21 * Real.log d) (hp : p ≤ 312) :
    C * (Dv + K + 3 : ℝ)^p * (A * 16^Dv * (d : ℝ)^(-15 / 32 : ℝ)) ≤
      (C * 220003^p) *
        (rawGraphNoise d q N Dv A + (1 + RH) * tailEnvelope (1 / 2 : ℝ) N) := by
  have hcap : ((Dv + K : ℕ) : ℝ) ≤ 22 * Real.log d := by
    push_cast
    linarith
  have hb := polylog_sixteen_source_radius_le_original_noise_add_tail
    (N := N) (Dv := Dv) (K := Dv + K) (p := p) (κ := 22)
    hd hA hq hcap hp
  norm_num only [show max (22 : ℝ) 0 = 22 by norm_num,
    show (10000 : ℝ) * 22 + 3 = 220003 by norm_num] at hb
  have hc := mul_le_mul_of_nonneg_left hb hC
  calc
    _ ≤ (C * 220003^p) *
        (rawGraphNoise d q N Dv A + tailEnvelope (1 / 2 : ℝ) N) := by
      convert hc using 1 <;> push_cast <;> ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (initialPair_half_tail_le hRH N) _) (by positivity)

/-- Any fixed multiple of the logarithmic graph-event ledger fits in an
arbitrarily chosen fraction of the component failure budget. -/
theorem eventually_initialPair_graph_failure_le (C b : ℝ)
    (hC : 0 ≤ C) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ K : ℕ, (K : ℝ) ≤ 21 * Real.log d →
      C * (((K : ℝ) + 6) * (d : ℝ)^(-5 : ℝ) + (d : ℝ)^(-4 : ℝ)) ≤
        1 / (b * (d : ℝ)^2) := by
  filter_upwards [GeometricWord.eventually_const_le_rpow (28 * b * C)
      (by norm_num : (0 : ℝ) < 2), eventually_ge_atTop (1 : ℕ)] with d hc hd K hK
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hlog : Real.log (d : ℝ) ≤ d :=
    (Real.log_le_sub_one_of_pos hd0).trans (by linarith)
  have hk6 : (K : ℝ) + 6 ≤ 27 * (d : ℝ) := by linarith
  have hm : (d : ℝ) * (d : ℝ)^(-5 : ℝ) = (d : ℝ)^(-4 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd0]
    norm_num
  have hconstant : 28 * C ≤ (1 / b) * (d : ℝ)^(2 : ℝ) := by
    have hh : 28 * C ≤ (d : ℝ)^(2 : ℝ) / b :=
      (le_div_iff₀ hb).mpr (by nlinarith only [hc])
    simpa [div_eq_mul_inv, mul_comm] using hh
  calc
    _ ≤ C * ((27 * (d : ℝ)) * (d : ℝ)^(-5 : ℝ) + (d : ℝ)^(-4 : ℝ)) := by
      gcongr
    _ = (28 * C) * (d : ℝ)^(-4 : ℝ) := by rw [mul_assoc, hm]; ring
    _ ≤ ((1 / b) * (d : ℝ)^(2 : ℝ)) * (d : ℝ)^(-4 : ℝ) := by gcongr
    _ = (1 / b) * (d : ℝ)^(-2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hd0]
      norm_num
    _ = _ := by rw [Real.rpow_neg hd0.le, Real.rpow_two]; field_simp

end EllipsoidFitting.Graph.BetaInsertion

end
