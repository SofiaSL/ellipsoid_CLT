import graph.offdiag.schur.polynomial.source_diagonal_scalar_probability
import graph.offdiag.schur.full_error_lift_energy
import graph.wishart.projected_identity_event

/-!
# Source common event

This module collects the following parts, each in its own section:

- `source_retained_lift_probability`
- `source_common_event`
-/

/-! ## `source_retained_lift_probability` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget
open GramRankOne MPInverse ProperRecursion OriginalEstimatesProof Quantitative
open NonrootSourceSurrogate VerticalRootPairGramWick.FreeInterval

noncomputable def sourceRetainedTransferConstant : ℝ:=
  originalSchurTransferConstant+polynomialSourceDiagonalScalarConstant

theorem sourceRetainedTransferConstant_pos : 0 < sourceRetainedTransferConstant := by
  exact add_pos originalSchurTransferConstant_pos polynomialSourceDiagonalScalarConstant_pos

end EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget

end

/-! ## `source_common_event` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget
open GramRankOne MPInverse ProperRecursion OriginalEstimatesProof Quantitative
open NonrootSourceSurrogate VerticalRootPairGramWick.FreeInterval

/-- One actual source event retaining the window, H2 gate, PI bound and
the inverse-diagonal plus SAME polynomial lift. The retained lift must
still be matched by the actual signed collision response. -/
noncomputable def SourceRetainedGood (ε κ : ℝ) (d m N Dv : ℕ) (A γ : ℝ)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Prop :=
  QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
  ‖H2Covariance.h2Gram v‖  ≤  2 ∧ QFBound (projPerp v (1 : Mat d)) 64 ∧
  QFBound ((1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))+
    polynomialSourceRetainedLift H (mpInversePolynomial γ (mpLongInverseCap κ d N-2)) v)
    (sourceRetainedTransferConstant*rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A)

end EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget

end
