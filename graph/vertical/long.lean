import graph.vertical.offdiag.witness
import graph.vertical.root.pair.small_failure
import graph.vertical.actual.nonroot_comparison
import graph.horizontal.source_small_failure
import graph.offdiag.schur.retained.insertion_lift_transfer

/-!
# Long

This module collects the following parts, each in its own section:

- `actual_collision_reduction`
- `nonroot_collision_reduction`
- `insertion_collision_reduction`
-/

/-! ## `actual_collision_reduction` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse OriginalEstimatesProof GramRankOne
open ProperRecursion HorizontalSpaceSupport SourceSchurBudget VerticalRawEvaluation
open VerticalRootPairGramWick.FreeInterval

/-- The ORIGINAL source graph budget and actual calibrated sample size
supply every slot needed by the true long raw cutoff. -/
theorem eventually_longCap_fits_original_source_size (κ : ℝ) (hκ : 1280  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ),2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4  ≤  γ →
      2  ≤  mpLongInverseCap κ d N ∧ Dv+mpLongInverseCap κ d N  ≤  m := by
  have hκ0 : 0  ≤  κ:=by linarith
  have hl : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [SourceScalar.Probability.eventually_inverse_cap_card_small κ hκ0,
    hl,eventually_ge_atTop (32 : ℕ)] with d hcard hl hd N Dv hbudget m γ hcal hγ0
  have hdpos : (0 : ℝ) < d:=by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ) ≠ 0:=hdpos.ne'
  have hdR : (16 : ℝ)  ≤  d:=by exact_mod_cast (by omega : 16  ≤  d)
  have hT : 2  ≤  mpLongInverseCap κ d N := by
    have hc : κ*Real.log (d : ℝ)  ≤  (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ):=Nat.le_ceil _
    have hceil : (2 : ℝ)  ≤  (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ):=by nlinarith
    have hn : 2  ≤  Nat.ceil (κ*Real.log (d : ℝ)):=by exact_mod_cast hceil
    unfold mpLongInverseCap
    omega
  have hDv : (Dv : ℝ)  ≤  (d : ℝ) := by
    have hb : (Dv : ℝ)  ≤  Real.log (d : ℝ) := by
      dsimp only [rawVertexBudget] at hbudget
      push_cast at hbudget
      linarith only [hbudget, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact hb.trans ((Real.log_le_sub_one_of_pos hdpos).trans (by linarith))
  have hTreal : (mpLongInverseCap κ d N : ℝ)  ≤  (d : ℝ) := by
    have hh:=hcard N Dv hbudget
    push_cast at hh
    linarith
  have hmLower : (d : ℝ)^2/8  ≤  (m : ℝ) := by
    have hr : (1/8 : ℝ)  ≤  (m : ℝ)/(d : ℝ)^2 := by linarith only [hcal,hγ0]
    have hh:=(le_div_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    linarith
  have hsmall : 2*(d : ℝ)  ≤  (d : ℝ)^2/8 := by
    nlinarith [mul_nonneg hdpos.le (sub_nonneg.mpr hdR)]
  refine ⟨hT,?_⟩
  have hh : ((Dv+mpLongInverseCap κ d N : ℕ) : ℝ)  ≤  (m : ℝ) := by
    push_cast
    exact (add_le_add hDv hTreal).trans (by linarith only [hsmall,hmLower])
  exact_mod_cast hh

noncomputable def actualLongVerticalWitness {d m : ℕ} (H : FramedCombination)
    (κ γ : ℝ) (N : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagActualVerticalWitness v γ (mpLongInverseCap κ d N-2) (evaluateFramed v H)

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `nonroot_collision_reduction` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse OriginalEstimatesProof GramRankOne
open ProperRecursion HorizontalSpaceSupport SourceSchurBudget VerticalRawEvaluation
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FixedSourceWalk

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `insertion_collision_reduction` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse MPInsertion VerticalInverse OriginalEstimatesProof GramRankOne
open ProperRecursion HorizontalSpaceSupport SourceSchurBudget VerticalRawEvaluation Quantitative
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FixedSourceWalk
variable {d m : ℕ}

/-- The remaining actual matrix after paying the retained-lift/insertion
replacement. All original wrapped/stem terms remain inside the nonroot
primitive, and no assertion that this remaining matrix is small is made. -/
noncomputable def nonrootInsertionCollision (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  nonrootPrimitiveCombination H v γ L-
    actualFeatureInsertionLift v γ L (evaluateFramed v H)

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
