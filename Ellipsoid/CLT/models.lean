import Ellipsoid.Library.model.invariance

/-! # Probability spaces for the ellipsoid critical-window CLT -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal BigOperators NNReal

namespace EllipsoidFitting.CriticalCLT

/-- Independent standard normal coordinates on one vector. -/
def standardPointLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

/-- Two Gaussian vectors for the radii and an independent array for the angular matrix. -/
abbrev RowNoise (d : ℕ) := (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → Fin d → ℝ))

/-- All entries of the raw matrix are independent, including entries on opposite sides of its
diagonal. The symmetric projection is performed after sampling. -/
def rowNoiseLaw (d : ℕ) : Measure (RowNoise d) :=
  let γ := standardPointLaw d
  (γ.prod (γ.prod (Measure.pi fun _ : Fin d => γ)))

instance (d : ℕ) : IsProbabilityMeasure (standardPointLaw d) := by
  unfold standardPointLaw
  infer_instance

instance (d : ℕ) : IsProbabilityMeasure (rowNoiseLaw d) := by
  unfold rowNoiseLaw
  infer_instance

/-- Squared length of an unscaled standard Gaussian point has chi-square law on `d` degrees of
freedom. -/
def radiusSq {d : ℕ} (g : Fin d → ℝ) : ℝ := ∑ j, g j ^ 2

/-- Unit vector along the identity for positive dimension. -/
def traceAxis (d : ℕ) : Mat d := (Real.sqrt (d : ℝ))⁻¹ • (1 : Mat d)

/-- Frobenius-orthogonal projection of an iid standard normal array onto symmetric matrices.
The diagonal variance is 1 and each off-diagonal variance is 1/2. -/
def canonicalGaussian {d : ℕ} (a : Fin d → Fin d → ℝ) : Mat d :=
  (2 : ℝ)⁻¹ • (Matrix.of a + (Matrix.of a)ᵀ)

/-- The original centered feature, exactly normalized to identity feature covariance. -/
def rankOneRow {d : ℕ} (g : Fin d → ℝ) : Mat d :=
  (Real.sqrt 2)⁻¹ • (vecMulVec g g - (1 : Mat d))

/-- The exact true probability from the production model, in real coordinates. -/
def actualProb (d m : ℕ) : ℝ := (fitProb d m).toReal

/-- Evaluation of a centered row on a witness before rescaling to level one. -/
theorem rankOne_evaluation {d : ℕ} (g : Fin d → ℝ) (X : Mat d) :
    frobInner (rankOneRow g) X = (Real.sqrt 2)⁻¹ * (g ⬝ᵥ (X *ᵥ g) - X.trace) := by
  rw [rankOneRow, frobInner_smul_left, frobInner_comm, frobInner_sub_right,
    frobInner_one_right, frobInner_eq_sum]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  simp only [mul_comm, mul_left_comm]

end EllipsoidFitting.CriticalCLT
