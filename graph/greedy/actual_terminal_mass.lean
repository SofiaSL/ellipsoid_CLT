import graph.greedy.peak
import graph.ideal.dyck_count
import graph.positive.deficit
import graph.sharp.actual

/-!
# Actual terminal mass

This module collects the following parts, each in its own section:

- `deficit_coefficient_contraction`: Coefficient contraction through the actual greedy deficit recursion
- `deficit_terminal_fiber`: A stopped greedy code is exactly the actual same-deficit core fiber
- `deficit_radius_transfer`: Transferring a terminal-core radius through all actual peak deletions
- `actual_terminal_mass`: Exact identification of the actual stopped same-deficit mass
-/

/-! ## `deficit_coefficient_contraction` -/

section

/-!
# Coefficient contraction through the actual greedy deficit recursion

The least peak is fixed by the original full step word. Its two coefficient
positions therefore sum to exactly the family variance, while the shorter
code remains in the same actual deficit fiber.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion

noncomputable def weightedGreedyDeficitMass {T : Type*} [Fintype T]
    (d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ)
    (k : ℕ) (word : Fin k → Bool × Bool) (δ : ℤ) : ℝ :=
  ∑ ts : Fin k → T, (∏ i, c (ts i)) *
    ∑ z : GreedyDeficitWordCode d k (fun i => tree (ts i)) word δ,
      greedyPeakWordWeight d m k _ word z.val

/-- A recursive deletion contracts the two actual coefficient positions;
there is no new position or step-word choice. -/
theorem weightedGreedyDeficitMass_some {T : Type*} [Fintype T]
    (n d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ)
    (word : Fin (n+3) → Bool × Bool) (a : Fin (n+2))
    (ha : greedyFRPeak word = some a) (δ : ℤ) {γ : ℝ}
    (hγ : (m : ℝ)/(d : ℝ)^2 = γ/2) :
    weightedGreedyDeficitMass d m tree c (n+3) word δ =
      familyLeadingVariance γ tree c *
        weightedGreedyDeficitMass d m tree c (n+1)
          (fun r => word (adjacentSkip a r)) δ := by
  unfold weightedGreedyDeficitMass
  simp_rw [sum_greedyDeficitWordWeight_some _ d m word a ha δ hγ]
  have hh := sum_coefficient_adjacent_contraction a c
    (fun u v => Cactus.leadingCovariance γ (tree u) (tree v))
    (fun ts : Fin (n+1) → T =>
      ∑ z : GreedyDeficitWordCode d (n+1) (fun i => tree (ts i))
          (fun r => word (adjacentSkip a r)) δ,
        greedyPeakWordWeight d m (n+1) _ _ z.val)
  simpa only [mul_assoc,familyLeadingVariance,Finset.mul_sum] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deficit_terminal_fiber` -/

section

/-!
# A stopped greedy code is exactly the actual same-deficit core fiber

Both the original full step word and the integer dimension deficit are
retained. This is an exact identification before a terminal pattern/Wick
encoder or weighted bound is applied.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private noncomputable def stoppedCodeEquiv {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) :
    GreedyPeakWordCode d (n+3) ts word ≃ GreedyTerminalPattern ts d word :=
  Equiv.cast (by rw [GreedyPeakWordCode,ha])

private theorem stoppedCode_deficit {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none)
    (c : GreedyPeakWordCode d (n+3) ts word) :
    greedyPeakWordDeficit d (n+3) ts word c =
      dimensionDeficit ts (stoppedCodeEquiv ts d word ha c).val := by
  have hc : HEq c (stoppedCodeEquiv ts d word ha c) := (Equiv.cast_eq_iff_heq _).mp rfl
  exact greedyPeakWordDeficit_none ts d word ha c _ hc

private theorem stoppedCode_weight {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d m : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none)
    (c : GreedyPeakWordCode d (n+3) ts word) :
    greedyPeakWordWeight d m (n+3) ts word c =
      overlapWeight d m (stoppedCodeEquiv ts d word ha c).val := by
  have hc : HEq c (stoppedCodeEquiv ts d word ha c) := (Equiv.cast_eq_iff_heq _).mp rfl
  exact greedyPeakWordWeight_none ts d m word ha c _ hc

noncomputable def greedyDeficitWordCode_none_equiv {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) (δ : ℤ) :
    GreedyDeficitWordCode d (n+3) ts word δ ≃
      {p : GreedyTerminalPattern ts d word // dimensionDeficit ts p.val = δ} := by
  let E := stoppedCodeEquiv ts d word ha
  refine {
    toFun := fun c => ⟨E c.val,(stoppedCode_deficit ts d word ha c.val).symm.trans c.property⟩
    invFun := fun p => ⟨E.symm p.val,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [stoppedCode_deficit]
    have he := E.apply_symm_apply p.val
    exact (congrArg (fun z : GreedyTerminalPattern ts d word => dimensionDeficit ts z.val) he).trans p.property
  · intro c
    exact Subtype.ext (E.symm_apply_apply c.val)
  · intro p
    exact Subtype.ext (E.apply_symm_apply p.val)

theorem sum_greedyDeficitWordWeight_none {n : ℕ}
    (ts : Fin (n+3) → Quantitative.DerivationTree) (d m : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) (δ : ℤ) :
    (∑ c : GreedyDeficitWordCode d (n+3) ts word δ,
      greedyPeakWordWeight d m (n+3) ts word c.val) =
      ∑ p : {p : GreedyTerminalPattern ts d word // dimensionDeficit ts p.val = δ},
        overlapWeight d m p.val.val := by
  apply Fintype.sum_equiv (greedyDeficitWordCode_none_equiv ts d word ha δ)
  intro c
  exact stoppedCode_weight ts d m word ha c.val

/-- Exact stopped mass on supported tree words. The remaining hypotheses
are the actual nonzero moment, its original word, and its SAME deficit. -/
theorem weightedGreedyDeficitMass_none {T : Type*} [Fintype T]
    (n d m : ℕ) (tree : T → Quantitative.DerivationTree) (c : T → ℝ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) (δ : ℤ) :
    weightedGreedyDeficitMass d m tree c (n+3) word δ =
      ∑ ts : Fin (n+3) → T, (∏ i, c (ts i)) *
        ∑ p : {p : GreedyTerminalPattern (fun i => tree (ts i)) d word //
          dimensionDeficit (fun i => tree (ts i)) p.val = δ}, overlapWeight d m p.val.val := by
  unfold weightedGreedyDeficitMass
  apply Finset.sum_congr rfl
  intro ts _
  rw [sum_greedyDeficitWordWeight_none _ d m word ha δ]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deficit_radius_transfer` -/

section

/-!
# Transferring a terminal-core radius through all actual peak deletions

The positive-deficit fiber is empty at positive arity at most two. At every
recursive node the exact coefficient covariance is at most the square of
the chosen radius. A single terminal-core estimate therefore propagates
without any extra choice of a peak, pair, or original word.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion

theorem greedyDeficitWordCode_isEmpty_small {k : ℕ} (hk : 0 < k) (hsmall : k ≤ 2)
    (ts : Fin k → DerivationTree) (d : ℕ) (word : Fin k → Bool × Bool)
    {δ : ℤ} (hδ : 0 < δ) : IsEmpty (GreedyDeficitWordCode d k ts word δ) := by
  have hempty (l : ℕ) (hl : 0 < l) (hs : l ≤ 2)
      (us : Fin l → DerivationTree) (w : Fin l → Bool × Bool) :
      IsEmpty {p : GreedyTerminalPattern us d w // dimensionDeficit us p.val = δ} := by
    refine ⟨fun p => ?_⟩
    have hp := (positive_small_nonzero_overlap_deficit_zero us d p.val.val p.val.property.1 hl hs).2
    have he := p.property
    omega
  rcases k with _ | k
  · omega
  rcases k with _ | k
  · exact hempty 1 (by omega) (by omega) ts word
  rcases k with _ | k
  · exact hempty 2 (by omega) (by omega) ts word
  · omega

theorem weightedGreedyDeficitMass_small_zero {T : Type*} [Fintype T]
    (d m : ℕ) (tree : T → DerivationTree) (c : T → ℝ)
    {k : ℕ} (hk : 0 < k) (hsmall : k ≤ 2) (word : Fin k → Bool × Bool)
    {δ : ℤ} (hδ : 0 < δ) :
    weightedGreedyDeficitMass d m tree c k word δ = 0 := by
  unfold weightedGreedyDeficitMass
  apply Finset.sum_eq_zero
  intro ts _
  let := greedyDeficitWordCode_isEmpty_small hk hsmall (fun i => tree (ts i)) d word hδ
  simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero]

/-- The premise is only a bound at stopped ACTUAL cores. Every removed
peak is summed by exact coefficient contraction in the same deficit fiber. -/
theorem weightedGreedyDeficitMass_le_of_terminal_bounds {T : Type*} [Fintype T]
    (d m K : ℕ) (tree : T → DerivationTree) (c : T → ℝ)
    {γ L r : ℝ} {δ : ℤ} (hδ : 0 < δ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hγ : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hV0 : 0 ≤ familyLeadingVariance γ tree c)
    (hV : familyLeadingVariance γ tree c ≤ r^2)
    (hterminal : ∀ n : ℕ, n+3 ≤ K → ∀ word : Fin (n+3) → Bool × Bool,
      greedyFRPeak word = none →
      weightedGreedyDeficitMass d m tree c (n+3) word δ ≤ L*r^(n+3))
    (k : ℕ) (hk : 0 < k) (hK : k ≤ K) (word : Fin k → Bool × Bool) :
    weightedGreedyDeficitMass d m tree c k word δ ≤ L*r^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hsmall : k ≤ 2
    · rw [weightedGreedyDeficitMass_small_zero d m tree c hk hsmall word hδ]
      exact mul_nonneg hL (pow_nonneg hr _)
    · rcases k with _ | k
      · omega
      rcases k with _ | k
      · omega
      rcases k with _ | n
      · omega
      cases ha : greedyFRPeak word with
      | none => exact hterminal n hK word ha
      | some a =>
        rw [weightedGreedyDeficitMass_some n d m tree c word a ha δ hγ]
        have hc := ih (n+1) (by omega) (by omega) (by omega)
          (fun s => word (adjacentSkip a s))
        calc
          _ ≤ familyLeadingVariance γ tree c * (L*r^(n+1)) :=
            mul_le_mul_of_nonneg_left hc hV0
          _ ≤ r^2 * (L*r^(n+1)) :=
            mul_le_mul_of_nonneg_right hV (mul_nonneg hL (pow_nonneg hr _))
          _ = L*r^(n+3) := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `actual_terminal_mass` -/

section

/-! # Exact identification of the actual stopped same-deficit mass -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative CorePhysical

noncomputable def stoppedDeficitPatternEquiv {n : ℕ}
    (ts : Fin (n+3) → DerivationTree) (d δ : ℕ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) :
    {p : GreedyTerminalPattern ts d word // dimensionDeficit ts p.val = (δ : ℤ)} ≃
      ActualSharpPattern ts d δ word where
  toFun p := ⟨p.val.val,p.val.property.1,
    greedyTerminalPattern_noAdjacent_of_none ts d word ha p.val,p.val.property.2,p.property⟩
  invFun p := ⟨⟨p.val,p.property.1,p.property.2.2.1⟩,p.property.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weightedGreedyDeficitMass_none_eq_actualSharpTerminalMass
    (n d m δ : ℕ) (f : DerivationTree →₀ ℝ)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) :
    weightedGreedyDeficitMass d m (fun t : f.support => t.val) (fun t => |f t.val|)
      (n+3) word (δ : ℤ) = actualSharpTerminalMass f (n+3) d m δ word := by
  rw [weightedGreedyDeficitMass_none _ d m _ _ word ha]
  unfold actualSharpTerminalMass
  apply Finset.sum_congr rfl
  intro ts _
  congr 1
  apply Fintype.sum_equiv (stoppedDeficitPatternEquiv (fun i => (ts i).val) d δ word ha)
  intro p
  rfl

theorem weightedGreedyDeficitMass_none_eq_actualSharpTerminalMass_of_nonneg
    (n d m δ : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t, 0 ≤ f t)
    (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) :
    weightedGreedyDeficitMass d m (fun t : f.support => t.val) (fun t => f t.val)
      (n+3) word (δ : ℤ) = actualSharpTerminalMass f (n+3) d m δ word := by
  simpa only [abs_of_nonneg (hf _)] using
    weightedGreedyDeficitMass_none_eq_actualSharpTerminalMass n d m δ f word ha

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
