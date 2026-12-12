import roadmap.critical_stem_countersequence
import roadmap.critical_window_schedule

/-! # Counterexample to the unrestricted finite-label correction estimate

At ε = 1/12 one can satisfy the cutoff, variance and sample-count
conditions of the proposed estimate while keeping a fixed positive
probability of an excessive operator norm along a subsequence. The
construction already works within the initial 12K+2 activation levels.
-/

open MeasureTheory Filter Topology Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.Backtrack
open Quantitative EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof

/-- The hypotheses on general normalized families do not ensure the
claimed probability limit. The same example applies to any larger
detector horizon, including the full escape schedule used in the roadmap. -/
theorem unrestricted_backtrack_counterexample (J : ℕ → ℕ)
    (hJ : ∀ d, 12*degree (1/12) d+2 ≤ J d) :
    ∃ (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ),
      (∀ d, (S d : ℝ) ≤ 1*(degree (1/12) d : ℝ)) ∧ (∀ d, d ≤ m d) ∧ (∀ d, d^3 ≤ m d) ∧
      (∀ d, c d 1 = 0) ∧ (∀ᶠ d : ℕ in atTop,
        1-1/(d : ℝ) ≤ leadingVariance (aspect d (m d)) (retainedWith (1/12) c S d) ∧
        leadingVariance (aspect d (m d)) (retainedWith (1/12) c S d) ≤ 1) ∧
      ¬ Tendsto (fun d => gaussianSample d (m d) {x | ∃ s ∈ Finset.Ico 1 (J d),
        collisionRadius (1/12) d/4 < ‖HorizontalJoin.backtrackNormCorrection
          (retainedWith (1/12) c S d) s x‖}) atTop (𝓝 0) := by
  let K := degree (1/12)
  have hpos : ∀ᶠ d : ℕ in atTop, 1 ≤ K d := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hl := (Real.one_le_rpow hd' (exponent_pos (by norm_num : (1:ℝ)/12 < 1/2)).le).trans
      (degree_bounds (by norm_num : (1:ℝ)/12 < 1/2) hd).1
    exact_mod_cast hl
  have hlevels (n : ℕ) (hn : 2 ≤ n) : n^8+1 < J (n^72) := by
    apply lt_of_lt_of_le _ (hJ (n^72))
    rw [degree_on_stem_subsequence]
    have hJK : n^8 ≤ n^10 := Nat.pow_le_pow_right (by omega : 0 < n) (by decide)
    omega
  obtain ⟨m,c,hm,hlarge,hc,hv,hbad⟩ := arbitrary_schedule_excess K J (fun d => d^3) (fun d => collisionRadius (1/12) d/4)
    (fun n _ => degree_on_stem_subsequence n) hlevels (fun n _ => by rw [radius_on_stem_subsequence,one_div]) hpos
  refine ⟨m,c,K,by simp [K],hm,hlarge,hc,?_,hbad⟩
  filter_upwards [hv] with d hd
  change leadingVariance (aspect d (m d)) (retainedWith (1/12) c K d) = 1 at hd
  rw [hd]
  exact ⟨sub_le_self _ (by positivity),le_rfl⟩

end EllipsoidFitting.Roadmap.Backtrack

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph Graph.ProperRecursion Graph.HorizontalJoin Graph.OriginalEstimatesProof

/-- With only a variance normalization and the cutoff bound, the proposed
per-level probability estimate fails. This is the negation of the
unrestricted assertion at ε = 1/12. -/
theorem not_backtrack_correction_near_optimal :
    ¬ ∀ (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (C : ℝ),
      (∀ d, (S d : ℝ) ≤ C*(degree (1/12) d : ℝ)) →
      (∀ᶠ d : ℕ in atTop, d ≤ m d) → (∀ᶠ d : ℕ in atTop, c d 1 = 0) →
      (∀ᶠ d : ℕ in atTop,
        1-1/(d : ℝ) ≤ leadingVariance (aspect d (m d)) (retainedWith (1/12) c S d) ∧
        leadingVariance (aspect d (m d)) (retainedWith (1/12) c S d) ≤ 1) →
      Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels (1/12) d),
        collisionRadius (1/12) d/4 < ‖backtrackNormCorrection (retainedWith (1/12) c S d) s v‖})
        atTop (𝓝 0) := by
  obtain ⟨m,c,S,hS,hm,_,hc,hv,hbad⟩ :=
    Backtrack.unrestricted_backtrack_counterexample (levels (1/12)) (polynomialEscapeLength_ge _)
  exact fun h => hbad (h m c S 1 hS (.of_forall hm) (.of_forall hc) hv)

end EllipsoidFitting.Roadmap
