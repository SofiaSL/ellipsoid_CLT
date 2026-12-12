import roadmap.ellipsoid_clt

/-!
# Gaussian ellipsoid fitting CLT

The statement defines the Gaussian sample, fitting predicate and stopping
index locally. Its center and limiting variance are explicit.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace EllipsoidFittingChallenge

/-- `Λ` is a fitting ellipsoid for the points `v : Fin m → ℝᵈ`: it is positive semidefinite and
`vᵢᵀ Λ vᵢ = 1` for every `i`. Degenerate ellipsoids (singular `Λ`) are allowed. -/
def IsFittingEllipsoid {d m : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  Λ.PosSemidef ∧ ∀ i, v i ⬝ᵥ (Λ *ᵥ v i) = 1

/-- The points `v₁, …, vₘ` lie on a common centered (possibly degenerate) ellipsoid. -/
def HasEllipsoidFit {d m : ℕ} (v : Fin m → Fin d → ℝ) : Prop :=
  ∃ Λ : Matrix (Fin d) (Fin d) ℝ, IsFittingEllipsoid Λ v

/-- The Gaussian law `𝒩(0, I_d / d)` on `ℝᵈ`: `d` i.i.d. centered real Gaussians of variance
`1 / d`. -/
noncomputable def gaussianPoint (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹

/-- The law of an i.i.d. sample `v₁, …, vₘ ∼ 𝒩(0, I_d / d)`. -/
noncomputable def gaussianSample (d m : ℕ) : Measure (Fin m → Fin d → ℝ) :=
  Measure.pi fun _ : Fin m => gaussianPoint d

instance (d m : ℕ) : IsProbabilityMeasure (gaussianSample d m) := by
  unfold gaussianSample gaussianPoint
  infer_instance

/-- Number of independent entries in a symmetric matrix. -/
def symDim (d : ℕ) : ℕ := d * (d + 1) / 2

abbrev Cloud (d : ℕ) := Fin (symDim d) → Fin d → ℝ

/-- The first k points in the ordered sample admit a common fit. -/
def prefixFits {d : ℕ} (v : Cloud d) (k : ℕ) : Prop :=
  ∃ h : k ≤ symDim d, HasEllipsoidFit (v ∘ Fin.castLE h)

/-- Largest fitting prefix, including the empty prefix. -/
noncomputable def lastFit {d : ℕ} (v : Cloud d) : ℕ := by
  classical exact Nat.findGreatest (prefixFits v) (symDim d)

/-- Central limit theorem for the largest fitting prefix of a Gaussian sample.
The second parameter of `gaussianReal` is the variance. -/
theorem ellipsoid_threshold_CLT :
    TendstoInDistribution
      (fun (d : ℕ) (v : Cloud d) =>
        ((lastFit v : ℝ) - ((d : ℝ) * ((d : ℝ) + 1) / 4 - 352 / (225 * Real.pi ^ 2) * d)) / d)
      atTop id (fun d => gaussianSample d (symDim d))
      (gaussianReal 0 (4 / Real.pi ^ 2 - 1 / 4).toNNReal) :=
  EllipsoidFitting.CriticalCLT.ellipsoid_threshold_CLT

end EllipsoidFittingChallenge
