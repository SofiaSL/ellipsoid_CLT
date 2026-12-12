import graph.horizontal.mp_whole_terminal_bound
import graph.vertical.finite.forcing
import graph.offdiag.gram.tight_window
import graph.geometric_proper_trace
import proof.seed.energy
import graph.fixed.word
import graph.variance.classes
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.norm.fixed_word

/-!
# Middle moment

This module collects the following parts, each in its own section:

- `mp_identity`: The actual raw seed as an MP evolution of the leaf
- `window_spectral`: The proved tight Gram window is shared with the original middle-tail proof.
- `middle_moment`: Geometric trace moments for the seed cap difference
-/

/-! ## `mp_identity` -/

section

/-!
# The actual raw seed as an MP evolution of the leaf

At every positive cap the raw seed series is the single-source vertical series of the H2 leaf,
shifted by one level: `stem (l+1) leaf = stem l (wrap leaf)` and the raw multipliers shift with
the cap. Hence it is the leaf at its level-zero multiplier, minus the MP polynomial mode of the
leaf, minus the exact single-source collision error of the leaf. Equivalently, it is the raw sum
of the MP evolution started at the leaf and driven by the leaf's literal collision forcing. These
are finite algebraic identities; no collision term is bounded or discarded here.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold
open VerticalRawEvaluation HorizontalMPEvolution WrapTelescope MPForcedRecurrence
  VerticalLongFiniteCoefficients VerticalMPCollision

theorem seedLevel_succ_eq_neg_verticalLevel {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) :
    seedLevel v (l + 1) = -verticalLevel v l (Finsupp.single FramedShape.leaf 1) := by
  simp only [seedLevel, verticalLevel, Finsupp.linearCombination_single, one_smul,
    ← VerticalRootPairGramWick.stem_wrap_eq_succ, pow_succ, mul_neg_one, neg_smul]

theorem seedLevel_zero {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    seedLevel v 0 = FramedShape.leaf.toShape.matrix v := by
  simp only [seedLevel, pow_zero, one_smul]
  rfl

/-- The raw seed at cap `T + 1` is its leaf minus the single-source vertical series of the leaf
at cap `T`, with the original level-zero multiplier. -/
theorem rawSeedLeading_succ_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    rawSeedLeading v γ (T + 1) =
      rawPathCutMultiplier γ (T + 1) 0 • FramedShape.leaf.toShape.matrix v -
        rawVerticalLeading v γ T (Finsupp.single FramedShape.leaf 1) := by
  rw [rawSeedLeading, Finset.sum_range_succ']
  simp only [rawVerticalLeading, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm, seedLevel_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [rawPathCutMultiplier_shift γ T 1 l, seedLevel_succ_eq_neg_verticalLevel, smul_neg]

theorem symmetrizedFramedSource_leaf {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    symmetrizedFramedSource FramedShape.leaf v = FramedShape.leaf.toShape.matrix v := by
  have h : (FramedShape.leaf.toShape.matrix v)ᵀ = FramedShape.leaf.toShape.matrix v :=
    (FramedShape.stem_leaf_matrix_isSymm 0 v).eq
  rw [symmetrizedFramedSource, h]
  module

/-- At cap `T + 1` the raw seed is the leaf at its level-zero multiplier, minus the MP polynomial
mode of the leaf at cap `T`, minus the leaf's exact single-source collision error at cap `T`. -/
theorem rawSeedLeading_succ_eq_rawMPPolynomial_sub_error {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (T : ℕ) :
    rawSeedLeading v γ (T + 1) =
      rawPathCutMultiplier γ (T + 1) 0 • FramedShape.leaf.toShape.matrix v -
        aeval (offdiagLiftConstraint v) (rawMPPolynomial γ T)
          (FramedShape.leaf.toShape.matrix v) -
        singleSourceRawMPError FramedShape.leaf v γ T := by
  rw [rawSeedLeading_succ_eq, singleSourceRawMPError, symmetrizedFramedSource_leaf]
  abel

/-- The literal collision forcing of the seed evolution started at the leaf. Its first entry
is the leaf minus the leaf's compensated wrap collision; the later entries are the leaf's
single-source MP forcings. -/
noncomputable def seedMPForcing {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) : ℕ → Mat d
  | 0 => FramedShape.leaf.toShape.matrix v - compensatedWrapCollision FramedShape.leaf v
  | n + 1 => singleSourceMPForcing FramedShape.leaf v γ n

theorem forcingPrimitive_leaf_succ {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (j : ℕ) :
    forcingPrimitive (FramedShape.leaf.toShape.matrix v) (seedMPForcing v γ) (j + 1) =
      singleSourceMPPrimitive FramedShape.leaf v γ j := by
  induction j with
  | zero =>
    simp only [forcingPrimitive, seedMPForcing, singleSourceMPPrimitive]
    abel
  | succ j ih =>
    rw [forcingPrimitive, ih]
    simp only [seedMPForcing, singleSourceMPPrimitive, forcingPrimitive]

/-- **Seed MP identity.** The raw seed is the raw primitive convolution of the leaf's
forcing primitive, with both padded endpoint multipliers. -/
theorem rawSeedLeading_succ_eq_rawPrimitiveConvolution {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (T : ℕ) (hm : 1 + T ≤ m) :
    rawSeedLeading v γ (T + 1) =
      rawPrimitiveConvolution v γ
        (forcingPrimitive (FramedShape.leaf.toShape.matrix v) (seedMPForcing v γ)) (T + 1) := by
  rw [rawSeedLeading_succ_eq_rawMPPolynomial_sub_error,
    singleSourceRawMPError_eq_primitive_polynomial FramedShape.leaf v γ hcal T hm]
  conv_rhs => rw [rawPrimitiveConvolution, Finset.sum_range_succ']
  simp only [forcingPrimitive_leaf_succ, forcingPrimitive_zero, Nat.sub_zero, pow_zero, one_smul,
    Nat.add_sub_add_right, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    rawMPPrimitivePolynomial_succ, map_sub, aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply]
  abel

end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `window_spectral` -/

section

/-! The proved tight Gram window is shared with the original middle-tail proof. -/

end

/-! ## `middle_moment` -/

section

/-!
# Geometric trace moments for the seed cap difference

The aspect factor retains a geometric weight for every original tree cost.
That weight survives the actual stopped-core count and every greedy peak
removal. Summing complete signed graph words therefore costs a weighted
coefficient mass, rather than the unweighted number of long-cap levels.

For seed cap differences, all common levels cancel exactly. The remaining
weighted coefficient mass is geometric in the original cutoff, while the
long cutoff enters only a polynomial size condition that holds eventually.
This file uses no unfinished comparison estimate.
-/

set_option maxRecDepth 4096

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold
open Quantitative ProperRecursion OriginalEstimatesProof.CorePhysical

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation

end EllipsoidFitting.Graph.RemainingScaffold

open Filter Topology Asymptotics

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof MPInverse Quantitative CorePhysical

theorem eventually_seedMiddle_fixedWordCoreBase_small (ε κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
      (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
      (2 * (fixedWordCoreBase
        ((2 * sharpenedTraceOrder ε d) * (mpLongInverseCap κ d N + 1)) : ℝ)) / d ≤ 1/2 := by
  let C : ℝ := 2 * (500 * (2 * (κ+3) + 1))^300
  have hs := (((Real.isLittleO_pow_log_id_atTop (n:=1200)).const_mul_left
    (4*C)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hq := (sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [hs, hl, hq, eventually_ge_atTop (1 : ℕ)]
    with d hs hl hq hd N hbudget
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hdim : 4*C*Real.log (d : ℝ)^1200 ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs,
        abs_of_nonneg hdpos.le] using hs)
  have hqb : (sharpenedTraceOrder ε d : ℝ) ≤ Real.log (d : ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hlog0 3), one_mul] using hq
  have hcap : (mpLongInverseCap κ d N : ℝ) ≤ (κ+2)*Real.log (d : ℝ) := by
    exact mpLongInverseCap_le_log_multiple_of_budget (Dv:=0) hκ hl
      (by simpa only [rawVertexBudget, zero_add] using hbudget)
  have hcap1 : ((mpLongInverseCap κ d N + 1 : ℕ) : ℝ) ≤ (κ+3)*Real.log (d : ℝ) := by
    push_cast
    nlinarith only [hcap,hl]
  have hmul := mul_le_mul hqb hcap1 (Nat.cast_nonneg (mpLongInverseCap κ d N+1))
    (pow_nonneg hlog0 3)
  have hR : (((2 * sharpenedTraceOrder ε d) * (mpLongInverseCap κ d N + 1) + 1 : ℕ) : ℝ) ≤
      (2*(κ+3)+1)*Real.log (d : ℝ)^4 := by
    have hfour : 1 ≤ Real.log (d : ℝ)^4 := one_le_pow₀ hl
    push_cast at hmul ⊢
    nlinarith only [hmul,hfour]
  push_cast at hR
  have hbase : (fixedWordCoreBase
      ((2 * sharpenedTraceOrder ε d) * (mpLongInverseCap κ d N + 1)) : ℝ) ≤
      C*Real.log (d : ℝ)^1200 := by
    unfold fixedWordCoreBase
    push_cast
    calc
      _ ≤ 2 * (500 * ((2*(κ+3)+1)*Real.log (d : ℝ)^4))^300 := by
        gcongr
      _ = _ := by
        rw [show 500 * ((2*(κ+3)+1)*Real.log (d : ℝ)^4) =
          (500 * (2*(κ+3)+1))*Real.log (d : ℝ)^4 by ring,
          mul_pow, ← pow_mul]
        simp only [C, show 4*300=1200 by decide, mul_assoc]
  apply (div_le_iff₀ hdpos).mpr
  calc
    _ ≤ 2*(C*Real.log (d : ℝ)^1200) :=
      mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = (1/2 : ℝ)*(4*C*Real.log (d : ℝ)^1200) := by
      simp only [←mul_assoc, show (1/2 : ℝ)*4=2 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdim (by norm_num)

theorem seedMiddle_geometric_absorbed (N : ℕ) :
    (7/8 : ℝ)^(N-2) ≤ 2*tailEnvelope (63/64) N := by
  by_cases hn : 2 ≤ N
  · have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7/8)
      (by norm_num : (7/8 : ℝ) ≤ 63/64) N
    have he : (7/8 : ℝ)^N = (7/8 : ℝ)^(N-2)*(7/8 : ℝ)^2 := by
      rw [←pow_add, Nat.sub_add_cancel hn]
    rw [he] at hp
    have hmass0 : 0 ≤ (7/8 : ℝ)^(N-2) := by positivity
    have hr0 : 0 ≤ (63/64 : ℝ)^N := by positivity
    have hfactor : (63/64 : ℝ)^N ≤ tailEnvelope (63/64) N := by
      unfold tailEnvelope
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith only [mul_nonneg hN hr0]
    norm_num only [show (7/8 : ℝ)^2=49/64 by norm_num] at hp
    nlinarith only [hp,hmass0,hfactor]
  · have hN : N=0 ∨ N=1 := by omega
    rcases hN with rfl | rfl <;> norm_num [tailEnvelope]

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
open OriginalEstimatesProof.CorePhysical

end EllipsoidFitting.Graph.RemainingScaffold

end
