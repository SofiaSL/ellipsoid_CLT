import graph.ridge_neumann_inverse
import graph.vertical.inverse.receiver_sample_derivative
import proof.vertical.long_single_initial_derivative_insertion_adapter

/-!
# Shared definitions for the initial derivative/insertion proof

The analytic contracts and actual ridge field are separated from the ridge-field theorems
of `proof.progress_initial_insertion`, so that this module can be imported by supporting
modules without an import cycle.
-/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  RadialCoefficientTransfer

/-- Global coordinate IBP, with all integrability obligations explicit. -/
def GaussianCoordinateIBP : Prop :=
  ∀ (d m : ℕ), 0 < d → ∀ (r : Fin m) (a : Fin d)
    (F F' : (Fin m → Fin d → ℝ) → ℝ),
    (∀ v, HasDerivAt (fun t => F (perturbSampleRow v r (Pi.single a 1) t)) (F' v) 0) →
    Integrable F (gaussianSample d m) →
    Integrable (fun v => v r a * F v) (gaussianSample d m) →
    Integrable F' (gaussianSample d m) →
    (∫ v, v r a * F v ∂gaussianSample d m) =
      (d : ℝ)⁻¹ * (∫ v, F' v ∂gaussianSample d m)

/-- The triangular tail in the derivative of the finite ridge sum. -/
noncomputable def ridgeDifferentialTail {m : ℕ} (G D : Mat m) (L : ℕ) : Mat m :=
  ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
    if L ≤ a + b then
      ((ridgeMatrix G 1)⁻¹)^(a+1) * D * ((ridgeMatrix G 1)⁻¹)^(b+1)
    else 0

def RidgeDifferentialFormula : Prop :=
  ∀ (m : ℕ) (G D : Mat m) (L : ℕ),
    ridgeNeumannDerivative G D L =
      -(ridgeNeumannInverse G L * D * ridgeNeumannInverse G L) +
        ridgeDifferentialTail G D L

/-- Polynomials in sample coordinates and entries of the unit-ridge inverse.
This class includes finite ridge receivers, their derivatives, and complete
trace tests with every receiver copy retained. The functions are rational
in the sample; they are not being declared polynomial in the sample alone. -/
noncomputable def ridgePolynomialTest {d m : ℕ}
    (p : MvPolynomial ((Fin m × Fin d) ⊕ (Fin m × Fin m)) ℝ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim (fun ra => v ra.1 ra.2)
    (fun rs => (ridgeMatrix (offdiagGram v) 1)⁻¹ rs.1 rs.2)) p

noncomputable def samplePartial {d m : ℕ}
    (F : (Fin m → Fin d → ℝ) → ℝ) (r : Fin m) (a : Fin d)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  deriv (fun t => F (perturbSampleRow v r (Pi.single a 1) t)) 0

/-- Regularity and integrability for the full rational test class. -/
def RidgePolynomialRegularity : Prop :=
  ∀ (d m : ℕ)
    (p : MvPolynomial ((Fin m × Fin d) ⊕ (Fin m × Fin m)) ℝ)
    (r : Fin m) (a : Fin d),
    (∀ v, HasDerivAt
      (fun t => ridgePolynomialTest p (perturbSampleRow v r (Pi.single a 1) t))
      (samplePartial (ridgePolynomialTest p) r a v) 0) ∧
    Integrable (ridgePolynomialTest p) (gaussianSample d m) ∧
    Integrable (fun v => v r a * ridgePolynomialTest p v) (gaussianSample d m) ∧
    Integrable (samplePartial (ridgePolynomialTest p) r a) (gaussianSample d m) ∧
    ∃ p' : MvPolynomial ((Fin m × Fin d) ⊕ (Fin m × Fin m)) ℝ,
      samplePartial (ridgePolynomialTest p) r a = ridgePolynomialTest p'

/-- A fixed auxiliary length suffices because the true inverse pair is
independent of the paper's truncation parameter N. -/
noncomputable def ridgeLength (d : ℕ) : ℕ := mpLongInverseCap 1280 d 0 - 2

/-- The joint regularized field uses the actual ridge differential. The
finite tail from 01b is therefore present, not silently discarded. -/
noncomputable def ridgeDerivativeInsertion {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v (ridgeNeumannInverse (offdiagGram v) (ridgeLength d) *ᵥ
    sourceDerivativeInitialCoordinates H v) -
  offdiagLift v (ridgeNeumannDerivative (offdiagGram v)
    (traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ)
    (ridgeLength d) *ᵥ constraintMap v (evaluateFramed v H))

def originalGates {d m : ℕ} (H : FramedCombination) (γ RH : ℝ)
    (v : Fin m → Fin d → ℝ) : Prop :=
  QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v - (1+γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001/1000 : ℝ))

noncomputable def pairRadius (ε : ℝ) (d N Dv : ℕ) (A RH C r : ℝ) : ℝ :=
  C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
    (1+RH) * tailEnvelope r N)

/-- The gate is only in the final moment to be bounded. Establish its bound
from global smooth tests; differentiating this indicator is not authorized. -/
noncomputable def gatedRidgeMoment {d m : ℕ} (H : FramedCombination) (γ RH : ℝ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  if originalGates H γ RH v then ‖ridgeDerivativeInsertion H v‖^32 else 0

def JointRidgeMomentEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    Integrable (gatedRidgeMoment H (γ d) RH) (gaussianSample d (m d)) ∧
    (∫ v, gatedRidgeMoment H (γ d) RH v ∂gaussianSample d (m d)) ≤
      (pairRadius ε d N Dv A RH C r)^32 / (1024 * (d : ℝ)^2)

def RidgeComparisonEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | originalGates H (γ d) RH v ∧
      ¬QFBound (RemainingScaffold.InitialInsertion.initialDerivativeInsertion H v -
          ridgeDerivativeInsertion H v)
        (pairRadius ε d N Dv A RH C (1/16))} ≤
      ENNReal.ofReal (1/(1024 * (d : ℝ)^2))

theorem ridgeDerivativeInsertion_isSymm {d s : ℕ} (H : FramedCombination)
    (v : Fin s → Fin d → ℝ) : (ridgeDerivativeInsertion H v).IsSymm :=
  (offdiagLift_isSymm v _).sub (offdiagLift_isSymm v _)

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
