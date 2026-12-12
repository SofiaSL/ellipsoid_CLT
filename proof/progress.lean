import proof.bounded_product_integration
import proof.assembly
import proof.progress.vertical

/-!
# Progress

This module collects the following parts, each in its own section:

- `leave_two_out_mean`: Concentration of an average of leave-one-out distances
- `progress`: Numbered proof checklist
-/

/-! ## `leave_two_out_mean` -/

section

/-! # Concentration of an average of leave-one-out distances

Deleting two observations gives a common training sample for both test rows.
Conditional independence then bounds the cross moment by the square of the
one-row mean, even when the original leave-one-out distances are dependent.
-/

open MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.LeaveTwoOut
open ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private noncomputable abbrev samples (μ : Measure Ω) (n : ℕ) := Measure.pi fun _ : Fin n => μ

variable (L : {k : ℕ} → (Fin k → Ω) → Ω → ℝ)


variable (hmeas : ∀ k, Measurable (fun p : (Fin k → Ω) × Ω => L p.1 p.2))
variable (hb : ∀ {k} (w : Fin k → Ω) x, L w x ∈ Set.Icc (0 : ℝ) 1)

include hmeas in
private theorem remove_measurable {n : ℕ} (i : Fin (n+1)) :
    Measurable (Fin.removeNth (α := fun _ => Ω) i) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (i.succAbove j)

variable (hanti : ∀ {k} (w : Fin k → Ω) (i : Fin (k+1)) x y, L (i.insertNth x w) y ≤ L w y)




end EllipsoidFitting.Graph.RemainingScaffold.LeaveTwoOut

end

/-! ## `progress` -/

section

/-!
# Numbered proof checklist

The numbered estimates are:

1. `step_01_initial_insertion`: common initial prefix versus actual insertion.
2. `VerticalLong.SingleHitDefect.principalKernelResponse_bound`: collapsed signed-stem kernel
   response.
3. `seed_identity_lift_bound`: seed inverse lift of the identity.
4. `seed_tracefree_lift_bound`: seed inverse lift of the trace-free diagonal.
5. `step_05_seed_collision_response`: signed seed collision response.

Steps 1 and 5 are restated in `proof/progress/vertical.lean` and `proof/progress/seed.lean`;
steps 2–4 are used directly from the files that prove them.
-/
open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress
open OriginalEstimatesProof ProperRecursion Quantitative
variable {ε : ℝ} {a : ℕ} {m : ℕ→ℕ} {γ : ℕ→ℝ}






end EllipsoidFitting.Graph.RemainingScaffold.Progress

end
