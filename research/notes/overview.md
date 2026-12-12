# How the proof works

This is a map of the certificate proof of the two theorems in [`main.lean`](../../main.lean), from the
certificates down to the estimates. The theorems say that the fitting probability tends to 1 for
`m ≤ d²/4 − g(d)` and to 0 for `m ≥ d²/4 + g(d)`, with `g(d) = d^(2 − 1/67)`. The sharper
comparison-route window `K·d^(15/8)` is proved in [`tighter/`](../../tighter/main.lean) and stated in
[`challenge.lean`](../../challenge.lean); see [What is proved](results.md).
Section 1 recalls the framework of [de la Cerda, Potechin, Tulsiani and Xu](../../readme.md#credit);
the rest describes how this development uses it. Every file named here is under the repository
root, and [What is proved](results.md) gives the Lean location of each estimate.

## 1. Fitting and refutation as certificates

Let `𝓛(X)ᵢ = vᵢᵀ X vᵢ`. An ellipsoid fits exactly when some `Λ ⪰ 0` has `𝓛(Λ) = 𝟙`.

- **Fitting** is shown by exhibiting such a `Λ`: the *primal witness*.
- **Refuting** a fit is shown by weak duality: a certificate whose pairing with every feasible `Λ` has
  the wrong sign (`linalg/duality`: `not_hasEllipsoidFit_of_certificate`). This is the *dual witness*.

Both witnesses are built from one nonlinear function of the sample. Let `Π` be the Frobenius
projection onto the span of the matrices `vᵢvᵢᵀ`, and `Π^⊥` the complementary projection. Start from
the affine solution `I − 𝓡` of `𝓛(·) = 𝟙`, where `𝓡` is the correction from the identity. The witness
adds a polynomial of a matrix `W` whose spectrum approaches the semicircle law, followed by an exact
correction (`corrPrimal`, `corrDual`) that restores the linear constraints. Positivity of the primal
witness and of the dual witness then comes down to a spectral floor of the activation on the
spectrum of `W`, and the objective of the dual witness comes down to a scalar calibration. The
model, the witnesses and the duality statements are in `model/` and `linalg/`.

## 2. Activation and the size of the window

The activation is a polynomial `p` of degree at most `D`, nonnegative on the spectrum, with
semicircle Chebyshev coefficient `1` on `U₁`. Put `A = E_sc[p²] − 1`. The two ideal sample sizes are
`d²/[2(1+A)]` (primal) and `A d²/[2(1+A)]` (dual); both sit at distance
`d²(A−1)/[4(1+A)]` from `d²/4`. So the width of the window is governed by the **activation gap**
`A − 1`. The gap is at least inverse-cubic in the degree
([Limits of the method](limits.md), §1), and the explicit activation of `quantitative/localized_positive`
reaches `K⁻³` at degree `12K + 2`.

The parameter choice is in [`quantitative/polynomial.lean`](../../quantitative/polynomial.lean):
`K = ⌈1024·d^κ⌉`, `κ = 1/201`, `D = 12K + 2`, `δ = K⁻³`. Then `δ ≈ d^(−3κ) = d^(−1/67)` and the
half-width is `d²·δ`. Integer sample sizes `sampleMinus` and `samplePlus` are calibrated in
`quantitative/calibration` and `quantitative/rounding_asymptotics`.

## 3. Truncated witnesses

The matrix `W` is a linear combination of Hermite graph matrices indexed by proper trees (cactus
encodings, `graph/cactus`, `graph/cactus`). The expansion is truncated hereditarily: a tree is dropped
once it first exits a size budget, and the *first-exit cancellation* (`graph/first/exit`) writes the
witness as a retained part plus a residual with small leading variance
(`graph/size_witness`: `primalWitness_split`, `dualWitness_split`). A single cutoff serves both
witnesses (`graph/sharpened_truncation`). Branching-process bounds
(`quantitative/size_recursion`, `quantitative/decorations`) control the total mass of what is omitted.

## 4. The two analytic estimates

For the polynomial window, both sides reduce to two estimates, proved for the actual witnesses at
the calibrated sample sizes with probability tending to one:

- **Horizontal estimate.** The collision of the retained expansion with one step of the recurrence
  has operator norm at most `K⁻⁵/2` at every level simultaneously. It is proved by a fourth-moment
  calculation that keeps the Gaussian weights of the actual witness
  (`graph/polynomial/horizontal/`, `proof/polynomial/horizontal_profiles`). This is where the
  logarithmic window of the quantitative note stops: a uniform bound on absolute coefficients cannot do this
  ([Limits of the method](limits.md), §2).
- **Vertical estimate.** The correction coming from the inverse of the Gram operator `G = 𝓛∘𝓐` (`𝓐`
  the off-diagonal lift) has a deterministic operator radius `o(K⁻³)`. This is the longest part of
  the development: it splits the correction into an initial derivative, a signed collision field, a
  repeated-row response, a Schur-complement diagonal and a mean of a trace-free projected identity,
  and bounds each (`proof/polynomial/vertical/`).

For the dual side one further input is needed: the projected identity `Π^⊥ I` must have operator norm
`o(δ)`, so that subtracting it does not destroy positivity. The paper bounds it only in Frobenius
norm; the operator bound is proved here (`proof/ridge/dual_gap`), and
[Limits of the method](limits.md), §3 shows that no certificate of this shape can use a radius smaller than
`1/(25√d)`. The dual objective is then controlled by an exact identity and empirical energies
(`proof/polynomial/dual/objective`, `proof/polynomial/vertical`,
`quantitative/polynomial`).

## 5. Assembly

`proof/polynomial/horizontal_profiles` combines the estimates into the two calibrated statements
`polynomialWitness.positive_of_vertical_estimate` and `negative_of_vertical_estimate`. Monotonicity
of the fitting probability in `m` (`model/monotone`) transfers them from the two calibrated integer
sample sizes to every sequence `m(d)`, which is what `main.lean` states.

## 6. Interface records

`definitions.lean` defines two records, `OriginalGraphEstimates` and `OriginalGraphRateBounds`,
that package probabilistic estimates in the form the graph-matrix method of the paper provides
(high-moment norm bound, semicircle concatenation, raw vertical and seed corrections). They are
not assumptions of any theorem. The polynomial window of `main.lean` uses the estimates of
Section 4 directly; parts of the roadmap use the records. Their exact statements are in
[Correspondence with the paper](paper-lean-map.md), §5.
