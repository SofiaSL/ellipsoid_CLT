import Mathlib
import Ellipsoid.Library.linalg.operators

/-! # Definitions used in the main theorems -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Asymptotics Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting

/-- `Λ` is a fitting ellipsoid for the points `v : Fin m → ℝᵈ`: it is positive semidefinite and
`vᵢᵀ Λ vᵢ = 1` for every `i`. Degenerate ellipsoids (singular `Λ`) are allowed, as in the
paper.

Paper: Origin-centered, possibly degenerate ellipsoid through v₁,…,v_m, i.e. Λ ⪰ 0 and vᵢᵀΛvᵢ = 1. -/
def IsFittingEllipsoid {d m : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  Λ.PosSemidef ∧ ∀ i, v i ⬝ᵥ (Λ *ᵥ v i) = 1

/-- The points `v₁, …, vₘ` lie on a common centered (possibly degenerate) ellipsoid.

Paper: An origin-centered ellipsoid fits v₁,…,v_m. -/
def HasEllipsoidFit {d m : ℕ} (v : Fin m → Fin d → ℝ) : Prop :=
  ∃ Λ : Matrix (Fin d) (Fin d) ℝ, IsFittingEllipsoid Λ v

/-- The Gaussian law `𝒩(0, I_d / d)` on `ℝᵈ`, realized as `d` i.i.d. centered real Gaussians of
variance `1 / d`. (For `d = 0` this is the unique probability measure on `ℝ⁰`.)

Paper: Sample law v₁,…,v_m ∼ 𝒩(0, I_d/d), independent (intro.tex:155,164). -/
noncomputable def gaussianPoint (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹

/-- The law of an i.i.d. sample `v₁, …, vₘ ∼ 𝒩(0, I_d / d)`.

Paper: Sample law v₁,…,v_m ∼ 𝒩(0, I_d/d), independent (intro.tex:155,164). -/
noncomputable def gaussianSample (d m : ℕ) : Measure (Fin m → Fin d → ℝ) :=
  Measure.pi fun _ : Fin m => gaussianPoint d

/-- The probability that `m` i.i.d. `𝒩(0, I_d / d)` points in `ℝᵈ` lie on a common centered
ellipsoid.

Paper: Probability that an origin-centered ellipsoid fits v₁,…,v_m (the quantity in Theorems 1.1/1.2). -/
noncomputable def fitProb (d m : ℕ) : ℝ≥0∞ :=
  gaussianSample d m {v | HasEllipsoidFit v}


end EllipsoidFitting
