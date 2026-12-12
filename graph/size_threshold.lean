import graph.proper.correction
import linalg.duality
import model.monotone
import model.invariance

/-!
# Fitting and refutation with the actual hereditary witnesses

The deterministic witnesses use the retained proper graph expansion and its
single first-exit boundary. This module performs the probability union bound.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative


/-- The six primitive bad events for the actual primal size construction. -/
noncomputable def primalSizeBad (m L D S : ℕ → ℕ) (b : ℕ → ℕ → ℝ)
    (p : ℕ → ℝ[X]) (r eH eSeed eVertical eBoundary : ℕ → ℝ) :
    Fin 6 → ∀ d, Set (Fin (m d) → Fin d → ℝ) := ![
  fun _ => {v | ¬ IsUnit (gramMatrix v).det},
  fun d => {v | ¬ QFBound (evaluate v (retained (fun j => -b d j) (L d) (D d) (S d))) (r d)},
  fun d => {v | ¬ QFBound (horizonErr (b d 0) (p d)
    (evaluate v (retained (fun j => -b d j) (L d) (D d) (S d)))
    (evaluateFramed v (properHorizontalPolynomial (b d) (D d)
      (retained (fun j => -b d j) (L d) (D d) (S d))))) (eH d)},
  fun d => {v | ¬ QFBound (seedError v (L d)) (eSeed d)},
  fun d => {v | ¬ QFBound (verticalError v (aspect d (m d)) (L d)
    (properHorizontalPolynomial (b d) (D d)
      (retained (fun j => -b d j) (L d) (D d) (S d)))) (eVertical d)},
  fun d => {v | ¬ QFBound (evaluate v (residual (fun j => -b d j) (L d) (D d) (S d)))
    (eBoundary d)}]

/-- The primitive estimates imply fitting for the actual hereditary
construction. This is probability assembly; the estimates are separate,
explicit premises. -/
theorem primal_size_threshold_of_errors (ε : ℕ → ℝ) (m L D S : ℕ → ℕ)
    (b : ℕ → ℕ → ℝ) (p : ℕ → ℝ[X])
    (κ r eH eSeed eVertical eBoundary : ℕ → ℝ)
    (hcal : ∀ᶠ d in atTop, (1 - ε d) * (d : ℝ) ^ 2 / 4 ≤ m d)
    (hparams : ∀ᶠ d in atTop,
      aspect d (m d) ≠ 1 ∧ b d 1 = 0 ∧ 0 < b d 0 ∧
      (∀ x ∈ Set.Icc (-(r d)) (r d), κ d ≤ (p d).eval x) ∧
      eH d + (|b d 0| * eSeed d + eVertical d) + eBoundary d ≤ κ d)
    (hbad : ∀ i : Fin 6, Tendsto (fun d => gaussianSample d (m d)
      (primalSizeBad m L D S b p r eH eSeed eVertical eBoundary i d)) atTop (𝓝 0)) :
    ∀ n : ℕ → ℕ, (∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - ε d) * (d : ℝ) ^ 2 / 4) →
      Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) := by
  have hfail : Tendsto (fun d => noFitProb d (m d)) atTop (𝓝 0) := by
    apply tendsto_zero_of_subset_iUnion (fun d => gaussianSample d (m d))
      (fun d => {v | HasEllipsoidFit v})
      (primalSizeBad m L D S b p r eH eSeed eVertical eBoundary) ?_ hbad
    filter_upwards [hparams] with d hd
    intro v hv
    by_contra hn
    simp only [Set.mem_iUnion, not_exists] at hn
    have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
    have h3 := hn 3; have h4 := hn 4; have h5 := hn 5
    simp only [primalSizeBad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Set.mem_ofPred_eq, not_not] at h0 h1 h2 h3 h4 h5
    exact hv ⟨_, primalWitness_fits v h0 hd.1 hd.2.2.1 (p d) _ _ (L d) (D d) (S d)
      h1 hd.2.2.2.1 h2 (primalStepError_bound v _ (b d) hd.2.1 (L d) (D d) (S d) h3 h4) h5
      hd.2.2.2.2⟩
  exact tendsto_one_of_antitone_single fitProb fitProb_le_one fitProb_antitone ε m hcal
    ((tendsto_fitProb_one_iff m).2 hfail)



end EllipsoidFitting.Graph.ProperRecursion
