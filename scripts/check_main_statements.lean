import solution

/-!
# Statement pin for the Gaussian ellipsoid fitting CLT

Check the comparator solution against the project's prefix statistic and
sample law. Spell out both constants so a change in normalization fails here.
-/

open Filter MeasureTheory ProbabilityTheory EllipsoidFitting
open CriticalCLT (Cloud symDim lastFit)

example :
    TendstoInDistribution
      (fun (d : ℕ) (v : Cloud d) =>
        ((lastFit v : ℝ) - ((d : ℝ) * ((d : ℝ) + 1) / 4 - 352 / (225 * Real.pi ^ 2) * d)) / d)
      atTop id (fun d => gaussianSample d (symDim d))
      (gaussianReal 0 (4 / Real.pi ^ 2 - 1 / 4).toNNReal) :=
  EllipsoidFittingChallenge.ellipsoid_threshold_CLT

example (d : ℕ) : symDim d = d * (d + 1) / 2 := rfl

example (d : ℕ) (v : Cloud d) (k : ℕ) :
    k ≤ lastFit v ↔ ∃ h : k ≤ d * (d + 1) / 2, HasEllipsoidFit (v ∘ Fin.castLE h) :=
  CriticalCLT.le_lastFit_iff v

#print EllipsoidFitting.IsFittingEllipsoid
#print EllipsoidFitting.HasEllipsoidFit
#print EllipsoidFitting.gaussianPoint
#print EllipsoidFitting.gaussianSample
#print axioms EllipsoidFittingChallenge.ellipsoid_threshold_CLT
