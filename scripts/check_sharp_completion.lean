import roadmap.near_optimal_window
import roadmap.critical_window_tasks
import Lean.Util.CollectAxioms

/-! # Kernel check for the sharp ellipsoid fitting theorem

Run `lake env lean scripts/check_sharp_completion.lean` after building its two
imports. Print the transitive axiom status of each analytic estimate and of
the assembled two-sided probability limit. Any unproved estimate makes
the command fail.
-/

open Filter Topology

example : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ → ℕ,
    ((∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ)^2/4 - (d : ℝ)^(3/2 + ε)) →
      Tendsto (fun d => EllipsoidFitting.fitProb d (m d)) atTop (𝓝 1)) ∧
    ((∀ᶠ d : ℕ in atTop, (d : ℝ)^2/4 + (d : ℝ)^(3/2 + ε) ≤ (m d : ℝ)) →
      Tendsto (fun d => EllipsoidFitting.fitProb d (m d)) atTop (𝓝 0)) :=
  EllipsoidFitting.Roadmap.roadmap_criticalWindow

open Lean Elab Command
open EllipsoidFitting.Roadmap in
run_cmd do
  let roots := [
    ``first_collision_variance_gap, ``first_collision_trace_moment,
    ``calibrated_first_long_pairs, ``calibrated_later_collisions,
    ``calibrated_escape_random_tail, ``calibrated_restored_collision,
    ``mixed_collision_trace_moment, ``nonlinear_gram_fluctuation,
    ``roadmap_criticalWindow]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    if unexpected.isEmpty then
      logInfo m!"Verified {name}"
    else
      logError m!"{name} depends on {unexpected}"
