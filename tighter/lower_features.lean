import Mathlib
import linalg.operators

/-!
# The Gaussian reference-feature law on `Sym_d` (worker A03)

`gaussFeatureLaw d` is the law of `G = (√(2/d)/2) (H + Hᵀ)` for `H` a `d × d` matrix with i.i.d.
`𝒩(0,1)` entries. Hence `G` is symmetric, `G_ii = √(2/d) H_ii` has variance `2/d` and, for
`i ≠ j`, `G_ij = (√(2/d)/2)(H_ij + H_ji)` has variance `(2/d)/4 · 2 = 1/d`; distinct entries
`G_ij` (`i ≤ j`) are independent. In Frobenius-orthonormal coordinates on `Sym_d` (diagonal entries
and `√2 G_ij`, `i < j`) the covariance is `(2/d) Id`, as in the handoff's `mathematical_setup`.
(The variance statements are by construction and are documented, not stated as Lean theorems.)

`gaussFeatureSample d n` is the law of `n` i.i.d. such features. Both are probability measures.
-/

open MeasureTheory ProbabilityTheory

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- i.i.d. standard Gaussian entries of a `d × d` array. -/
noncomputable def stdEntryLaw (d : ℕ) : Measure (Fin d → Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (stdEntryLaw d) := by
  unfold stdEntryLaw; infer_instance

/-- The symmetrizing map `H ↦ (√(2/d)/2)(H + Hᵀ)`. -/
noncomputable def symFeature (d : ℕ) (H : Fin d → Fin d → ℝ) : Mat d :=
  Matrix.of fun i j => (Real.sqrt (2 / d) / 2) * (H i j + H j i)

theorem symFeature_isSymm (d : ℕ) (H : Fin d → Fin d → ℝ) : (symFeature d H).IsSymm := by
  ext i j
  simp [symFeature, add_comm]

theorem measurable_symFeature (d : ℕ) : Measurable (symFeature d) := by
  have : ∀ i j : Fin d, Measurable fun H : Fin d → Fin d → ℝ =>
      (Real.sqrt (2 / d) / 2) * (H i j + H j i) := fun i j => by fun_prop
  exact (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => this i j :
    Measurable fun H : Fin d → Fin d → ℝ => fun i j => (Real.sqrt (2 / d) / 2) * (H i j + H j i))

/-- The Gaussian reference feature law on `Sym_d` (covariance `(2/d) Id` in Frobenius coordinates). -/
noncomputable def gaussFeatureLaw (d : ℕ) : Measure (Mat d) :=
  (stdEntryLaw d).map (symFeature d)

instance (d : ℕ) : IsProbabilityMeasure (gaussFeatureLaw d) := by
  unfold gaussFeatureLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_symFeature d).aemeasurable).mpr inferInstance

/-- `n` i.i.d. Gaussian reference features. -/
noncomputable def gaussFeatureSample (d n : ℕ) : Measure (Fin n → Mat d) :=
  Measure.pi fun _ : Fin n => gaussFeatureLaw d

instance gaussFeatureSample.isProbabilityMeasure (d n : ℕ) :
    IsProbabilityMeasure (gaussFeatureSample d n) := by
  unfold gaussFeatureSample; infer_instance

/-- Samples are symmetric almost surely (in fact on the support of the pushforward). -/
theorem gaussFeatureLaw_ae_isSymm (d : ℕ) : ∀ᵐ G ∂gaussFeatureLaw d, G.IsSymm := by
  unfold gaussFeatureLaw
  rw [ae_map_iff (measurable_symFeature d).aemeasurable]
  · exact Filter.Eventually.of_forall fun H => symFeature_isSymm d H
  · have : {G : Mat d | G.IsSymm} = ⋂ i, ⋂ j, {G : Mat d | G j i = G i j} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i j; exact congrFun (congrFun h i) j
      · intro h; ext i j; exact h i j
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

end EllipsoidFitting.TighterWindow
