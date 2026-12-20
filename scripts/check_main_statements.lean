import solution

/-!
# Statement pin for the Gaussian ellipsoid fitting CLT

Check the comparator solution against the project's stopping index and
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

-- Pin Theorem 1.1 in its infinite-sample normalization as well.
example :
    TendstoInDistribution
      (fun (d : ℕ) (v : ℕ → Fin d → ℝ) =>
        ((CriticalCLT.infiniteLastFit v : ℝ) - (d : ℝ)^2 / 4) / d)
      atTop id
      (fun d => Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin d => gaussianReal 0 1)
      (gaussianReal (1/4 - 352 / (225 * Real.pi ^ 2)) (4 / Real.pi ^ 2 - 1 / 4).toNNReal) :=
  CriticalCLT.infinite_threshold_CLT

#print EllipsoidFitting.IsFittingEllipsoid
#print EllipsoidFitting.HasEllipsoidFit
#print EllipsoidFitting.gaussianPoint
#print EllipsoidFitting.gaussianSample
#print axioms EllipsoidFittingChallenge.ellipsoid_threshold_CLT
