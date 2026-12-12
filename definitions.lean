import linalg.operators
import graph.vertical.raw_evaluation
import graph.sharpened_truncation
import quantitative.variance_chebyshev

/-!
# Definitions used in the main theorems

The model and the parameters of the construction used by the two main theorems of `main.lean`:

* the model: the fit predicate and the law of `m` i.i.d. `𝒩(0, I_d / d)` points in `ℝᵈ`;
* the parameter record `SharpenedSetup` of a witness construction;
* the records `OriginalGraphEstimates` and `OriginalGraphRateBounds`, which state the
  probabilistic graph estimates of the paper for one construction. They are *not* hypotheses of
  the main theorems: they are an interface between the proof's layers.

The objects inside the hypothesis records (graph matrices, leading variances, the SDP operators)
are defined in the subdirectories.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Asymptotics Polynomial
open scoped NNReal ENNReal
open EllipsoidFitting.Quantitative EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.VerticalRawEvaluation

namespace EllipsoidFitting

/-! ## The model -/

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

/-! ## The parameters of the construction

Both witnesses apply one polynomial activation of degree `12K + 2` to a size-truncated
graph-matrix expansion. A `SharpenedSetup ε` fixes every parameter of such a construction: the
degree `K(d)`, the size cutoff, and two integer sample sizes, `m₋(d) ≥ d²/4 − f(d)` for the fitting
witness and `m₊(d) ≤ d²/4 + f(d)` for the refutation witness (for all large `d`). The original
estimates are assumed at these two sample sizes; every other `m` follows by monotonicity in `m`.
-/

/-- The trace order `q(d) = 4 ⌈2 log d / τ(d)⌉` at which the graph moment estimates are assumed,
where `τ(d) = degreeAdjustedMargin ε d` is the spectral margin of the construction.

Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
noncomputable def sharpenedTraceOrder (ε : ℝ) (d : ℕ) : ℕ :=
  4 * degreeAdjustedOrder 1 ε d

/-- The three constants of the construction: a degree multiplier `a` (the approximation degree
is `K = a · activationDegree ε d`), a size-cutoff constant `C` (expansions are truncated at size
`⌈C K⌉`) and a positive-floor constant `c`. For all large `d` they satisfy the hereditary
truncation estimate `SharpenedTruncation` and the scalar conditions `SharpenedParameters`. Both
are deterministic: no probabilistic estimate enters the choice of parameters.

Paper: Quantitative-sharpening note §8: calibration and rounding. -/
structure SharpenedSetup (ε : ℝ) where
  multiplier : ℕ
  multiplier_pos : 0 < multiplier
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  floor : ℝ
  floor_pos : 0 < floor
  parameters : ∀ᶠ d : ℕ in atTop,
    SharpenedTruncation (scaledDegree ε multiplier 0 d) cutoff 16 ∧
      SharpenedParameters ε multiplier floor d

namespace SharpenedSetup
variable {ε : ℝ} (P : SharpenedSetup ε)








/-- The sample size `m₊(d) = ⌈(1 + δ/2) d²/4⌉` of the refutation witness, where
`δ = sharpenedSlack ε d`. -/
noncomputable def samplePlus (_P : SharpenedSetup ε) (d : ℕ) : ℕ :=
  dualCalibratedSampleSize (sharpenedSlack ε d) d




end SharpenedSetup

/-! ## The original estimates (proof interface)

These records state probabilistic graph estimates of the paper. They are **not**
assumptions of the main theorems, which take no such hypotheses.
Each failure probability concerns one fixed input: no simultaneous event over all coefficient
vectors is claimed, and no field mentions the size cutoff of the construction.
-/

/-- The span of the complete proper horizontal operations of arity at least two: the inputs of the
original vertical estimate. -/
noncomputable def horizontalSpace : Submodule ℝ FramedCombination :=
  Submodule.span ℝ {H | ∃ (f : DerivationTree →₀ ℝ) (j : ℕ),
    (∀ t ∈ f.support, Cactus.Proper t) ∧ 2 ≤ j ∧ H = properHorizontalChain f j}

/-- The original graph-matrix estimates at dimension `d`, sample size `m`, trace order `q` and
aspect ratio `γ`, for arbitrary finite proper expansions `f` with vertex budget `Dv` and
coefficient budget `A`. The error sizes and failure probabilities are data here;
`OriginalGraphRateBounds` bounds them. -/
structure OriginalGraphEstimates (d m q : ℕ) (γ : ℝ) where
  nonideal : ℕ → ℝ → ℝ
  nonideal_nonneg : ∀ Dv A, 0 ≤ nonideal Dv A
  semicircleFailure : ℕ → ENNReal
  verticalRadius : ℕ → ℕ → ℝ → ℝ → ℝ
  verticalFailure : ℕ → ENNReal
  seedRadius : ℕ → ℝ
  seedFailure : ℕ → ENNReal
  /-- The high-moment bound `𝔼 Tr Q_f^{2q} ≤ d (2 √σ + nonideal)^{2q}`, where `σ` is the leading
  variance of `f`. -/
  moment : ∀ (f : DerivationTree →₀ ℝ) (Dv : ℕ) (A : ℝ),
    (∀ t ∈ f.support, Cactus.Proper t) →
    (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
    finiteCoefficientL1 f ≤ A →
    (∫ v, (evaluate v f ^ (2 * q)).trace ∂gaussianSample d m) ≤
      d * (2 * Real.sqrt (leadingVariance γ f) + nonideal Dv A) ^ (2 * q)
  /-- At unit leading variance, the Chebyshev polynomial `U_j` of `Q_f` matches the `j`-fold
  horizontal concatenation up to `2^j · nonideal`, except with probability
  `semicircleFailure j`. -/
  semicircle : ∀ (f : DerivationTree →₀ ℝ) (Dv : ℕ) (A : ℝ),
    (∀ t ∈ f.support, Cactus.Proper t) →
    (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
    finiteCoefficientL1 f ≤ A → leadingVariance γ f = 1 → ∀ j : ℕ, 0 < j →
    gaussianSample d m {v | ¬ QFBound
      (aeval (evaluate v f) (varianceChebyshev 1 j) -
        evaluateFramed v (properHorizontalChain f j))
      ((2 : ℝ) ^ j * nonideal Dv A)} ≤ semicircleFailure j
  /-- For a horizontal input `H` of norm at most `RH`, the raw vertical (Marchenko–Pastur)
  correction at level `N` matches `−corr(H)` up to `verticalRadius`, except with probability
  `verticalFailure N`. -/
  vertical : ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    H ∈ horizontalSpace →
    (∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv) →
    finiteCoefficientL1 H ≤ A →
    gaussianSample d m {v | QFBound (evaluateFramed v H) RH ∧ ¬ QFBound
      (rawVerticalLeading v γ N H + corrPrimal v γ (evaluateFramed v H))
      (verticalRadius N Dv A RH)} ≤ verticalFailure N
  /-- The raw seed at level `N` matches the identity perturbation `𝓡` up to `seedRadius N`,
  except with probability `seedFailure N`. -/
  seed : ∀ N : ℕ,
    gaussianSample d m {v | ¬ QFBound (rawSeedLeading v γ N - calR v)
      (seedRadius N)} ≤ seedFailure N

/-- The coefficient budget of the raw vertical and seed records at Marchenko–Pastur level `N`:
nine matching records per level, with `(1 − γ)⁻² ≤ 16` throughout `0 ≤ γ ≤ 3/4`. -/
noncomputable def rawCoefficientBudget (N : ℕ) (A : ℝ) : ℝ :=
  144 * (N + 1 : ℝ) * A + 1

/-- The vertex budget of the raw vertical and seed records at Marchenko–Pastur level `N`. -/
def rawVertexBudget (N Dv : ℕ) : ℕ := Dv + 3 * N + 7

/-- Quantitative bounds for the estimates `I d` along sample sizes `m(d)` and aspect ratios
`γ(d)`, at the trace order `sharpenedTraceOrder ε d`. The constant and the ratio `r < 1` do not
depend on `d`. Coefficient budgets are arbitrary; vertex budgets range up to `log d`. These are
original graph and Marchenko–Pastur inputs, not statements about the size cutoff. -/
structure OriginalGraphRateBounds (ε : ℝ) (a : ℕ) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    (I : ∀ d, OriginalGraphEstimates d (m d) (sharpenedTraceOrder ε d) (γ d)) where
  constant : ℝ
  constant_pos : 0 < constant
  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_lt_one : ratio < 1
  aspectRange : ∀ᶠ d in atTop, 0 ≤ γ d ∧ γ d ≤ 3 / 4
  nonideal : ∀ᶠ d : ℕ in atTop, ∀ Dv : ℕ, ∀ A : ℝ,
    (Dv : ℝ) ≤ Real.log (d : ℝ) → 0 ≤ A →
    (I d).nonideal Dv A ≤ constant * (d : ℝ) ^ (-1 / 2 : ℝ) *
      coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) Dv
  vertical : ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ, ∀ A RH : ℝ,
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) → 0 ≤ A → 0 ≤ RH →
    0 ≤ (I d).verticalRadius N Dv A RH ∧
    (I d).verticalRadius N Dv A RH ≤ constant *
      ((d : ℝ) ^ (-1 / 2 : ℝ) * coefficientMomentFactor
        (rawCoefficientBudget N A) (sharpenedTraceOrder ε d) (rawVertexBudget N Dv) +
        (1 + RH) * (N + 1 : ℝ) * ratio ^ N)
  seed : ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
    (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
    0 ≤ (I d).seedRadius N ∧ (I d).seedRadius N ≤ constant *
      ((d : ℝ) ^ (-1 / 2 : ℝ) * coefficientMomentFactor
        (rawCoefficientBudget N 1) (sharpenedTraceOrder ε d) (rawVertexBudget N 0) +
        (N + 1 : ℝ) * ratio ^ N)
  semicircle : ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, j ≤ 12 * scaledDegree ε a 0 d + 2 →
    (I d).semicircleFailure j ≤ ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ))
  seedFailure : Tendsto (fun d => (I d).seedFailure (scaledDegree ε a 0 d + 2)) atTop (𝓝 0)
  verticalFailure : Tendsto (fun d => (I d).verticalFailure (scaledDegree ε a 0 d + 2)) atTop (𝓝 0)

/-- The Chebyshev part of the refutation witness: the horizontal assembly of the size-truncated
dual expansion. -/
noncomputable def dualHorizontalMatrix {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b bDual : ℕ → ℝ) (L D S : ℕ) : Mat d :=
  evaluateFramed v (properHorizontalPolynomial b D (retained bDual L D S))

end EllipsoidFitting
