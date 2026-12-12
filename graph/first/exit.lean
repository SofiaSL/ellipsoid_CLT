import graph.counting
import graph.cactus

/-!
# Exact first-exit cancellation for the proper graph grammar

We truncate the actual signed expansion coefficients by total decorated size.
One further proper recursion step agrees coefficientwise on every retained
derivation; its residual is supported on parents outside the cutoff whose
children all remain inside. Evaluation as concrete Hermite graph matrices is
linear, so this cancellation persists when duplicate graphs are collected.

This describes the proper recursion. The errors introduced by replacing actual
matrix multiplication and affine correction by proper graph operations require
their own collision estimates.
-/

open scoped BigOperators

namespace EllipsoidFitting.Graph

open Quantitative

namespace ProperRecursion

def stepCoefficient (b : ℕ → ℝ) (L D : ℕ) (f : DerivationTree → ℝ) : DerivationTree → ℝ
  | .node l ts => if l ≤ L ∧ ts.length ≤ D then
      b ts.length * (-1) ^ l * (ts.map f).prod else 0

def fullCoefficient (b : ℕ → ℝ) (L D : ℕ) : DerivationTree → ℝ
  | .node l ts => if l ≤ L ∧ ts.length ≤ D then
      b ts.length * (-1) ^ l * (ts.map (fullCoefficient b L D)).prod else 0

noncomputable def retainedCoefficient (b : ℕ → ℝ) (L D S : ℕ) (t : DerivationTree) : ℝ :=
  if t.cost ≤ S then fullCoefficient b L D t else 0

theorem retainedCoefficient_eq_zero {b : ℕ → ℝ} {L D S : ℕ} {t : DerivationTree}
    (h : ¬ t.Retained S) : retainedCoefficient b L D S t = 0 := ite_eq_right h

/-- A single proper recursion step agrees with the full coefficient whenever
all immediate children are retained, even when the parent is omitted.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem step_eq_full_of_children (b : ℕ → ℝ) (L D S l : ℕ)
    (ts : List DerivationTree) (hc : ∀ t ∈ ts, t.Retained S) :
    stepCoefficient b L D (retainedCoefficient b L D S) (.node l ts) =
      fullCoefficient b L D (.node l ts) := by
  have he : ts.map (retainedCoefficient b L D S) = ts.map (fullCoefficient b L D) := by
    apply List.map_congr_left
    intro t ht
    exact ite_eq_left (hc t ht)
  simp only [stepCoefficient, fullCoefficient, he]

/-- A nonzero step coefficient can only use retained immediate children. -/
theorem step_nonzero_children {b : ℕ → ℝ} {L D S l : ℕ} {ts : List DerivationTree}
    (h : stepCoefficient b L D (retainedCoefficient b L D S) (.node l ts) ≠ 0) :
    ∀ t ∈ ts, t.Retained S := by
  intro t ht
  by_contra hn
  have hz : (ts.map (retainedCoefficient b L D S)).prod = 0 :=
    List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨t, ht, retainedCoefficient_eq_zero hn⟩)
  exact h (by simp [stepCoefficient, hz])

theorem step_support_cost {b : ℕ → ℝ} {L D S : ℕ} {t : DerivationTree}
    (h : stepCoefficient b L D (retainedCoefficient b L D S) t ≠ 0) :
    t.cost ≤ 1 + L + D * S := by
  cases t with
  | node l ts =>
    have hroot : l ≤ L ∧ ts.length ≤ D := by
      by_contra hn
      exact h (by simp [stepCoefficient, hn])
    have hc := DerivationTree.outer_cost_le (l := l) hroot.2 (step_nonzero_children h)
    omega

/-- The finite signed retained graph expansion, with no height parameter.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
noncomputable def retained (b : ℕ → ℝ) (L D S : ℕ) : DerivationTree →₀ ℝ :=
  Finsupp.onFinset (DerivationCode.treesUpTo S) (retainedCoefficient b L D S) (by
    intro t ht
    apply (DerivationCode.mem_treesUpTo S t).mpr
    by_contra hn
    exact ht (retainedCoefficient_eq_zero hn))

theorem retained_support_cost (b : ℕ → ℝ) (L D S : ℕ) (t : DerivationTree)
    (ht : t ∈ (retained b L D S).support) : t.cost ≤ S := by
  by_contra hn
  have h := Finsupp.mem_support_iff.mp ht
  exact h (retainedCoefficient_eq_zero hn)

/-- Apply the proper graph recursion once to the retained expansion.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
noncomputable def step (b : ℕ → ℝ) (L D S : ℕ) : DerivationTree →₀ ℝ :=
  Finsupp.onFinset (DerivationCode.treesUpTo (1 + L + D * S))
    (stepCoefficient b L D (retainedCoefficient b L D S)) (by
      intro t ht
      exact (DerivationCode.mem_treesUpTo _ t).mpr (step_support_cost ht))

/-- Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
noncomputable def residual (b : ℕ → ℝ) (L D S : ℕ) : DerivationTree →₀ ℝ :=
  step b L D S - retained b L D S

/-- Cancellation is exact: the residual is supported on first exits.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem residual_support_firstExit (b : ℕ → ℝ) (L D S : ℕ) (t : DerivationTree)
    (ht : t ∈ (residual b L D S).support) : t.FirstExit S := by
  have h := Finsupp.mem_support_iff.mp ht
  change stepCoefficient b L D (retainedCoefficient b L D S) t -
    retainedCoefficient b L D S t ≠ 0 at h
  cases t with
  | node l ts =>
    by_cases hkeep : (DerivationTree.node l ts).cost ≤ S
    · rw [step_eq_full_of_children b L D S l ts
        (fun u hu => (DerivationTree.cost_lt_parent l hu).le.trans hkeep),
        retainedCoefficient, ite_eq_left hkeep, sub_self] at h
      exact (h rfl).elim
    · rw [retainedCoefficient_eq_zero hkeep, sub_zero] at h
      exact ⟨Nat.lt_of_not_ge hkeep, step_nonzero_children h⟩

theorem residual_support_cost (b : ℕ → ℝ) (L D S : ℕ) (t : DerivationTree)
    (ht : t ∈ (residual b L D S).support) : t.cost ≤ 1 + L + D * S := by
  have hfirst := residual_support_firstExit b L D S t ht
  have hnot : ¬ t.Retained S := by cases t; exact Nat.not_le.mpr hfirst.1
  have hne : stepCoefficient b L D (retainedCoefficient b L D S) t ≠ 0 := by
    have h := Finsupp.mem_support_iff.mp ht
    change stepCoefficient b L D (retainedCoefficient b L D S) t -
      retainedCoefficient b L D S t ≠ 0 at h
    simpa only [retainedCoefficient_eq_zero hnot, sub_zero] using h
  exact step_support_cost hne

/-- Substitute the concrete Gaussian graph matrices into a signed expansion. -/
noncomputable def evaluate {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    (DerivationTree →₀ ℝ) →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun t => (Cactus.encode t).toShape.matrix v)

/-- Exact matrix cancellation, including the collection of all duplicate graphs.

Paper: Quantitative-sharpening note §6 (iv): first-exit cancellation and witness split. -/
theorem evaluate_residual {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (L D S : ℕ) :
    evaluate v (step b L D S) - evaluate v (retained b L D S) =
      evaluate v (residual b L D S) := (map_sub (evaluate v) _ _).symm

end ProperRecursion
end EllipsoidFitting.Graph
