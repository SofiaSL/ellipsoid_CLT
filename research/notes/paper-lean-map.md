# Correspondence with the paper

This development extends the sharp threshold of the paper below. This document says what is taken from
the sources, how each source statement enters the Lean proof, and where it is located.

## Sources

> S. de la Cerda, A. Potechin, M. Tulsiani, J. Xu,
> **Sharp Phase Transition for Ellipsoid Fitting**, [arXiv:2608.12415](https://arxiv.org/abs/2608.12415).

**Canonical version.** The reference text is now the November 3, 2026 version
([STOC 2027 submission 193](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/193.pdf)), which supersedes arXiv v1. Lemma and
section numbers below that are marked "canonical" refer to it. Rows tagged with TeX file names and line
numbers (and all of [Remarks on the paper](paper-notes.md)) cite the earlier source files. The canonical
version proves an operator-norm bound on `Π^⊥I` (Lemma 5.11, Corollary B.4) that the earlier one lacked; see
[the section below](#canonical-version-the-projected-identity).
The status of each remark of [Remarks on the paper](paper-notes.md) against the canonical version is in its section
["Status against the canonical version"](paper-notes.md#status-against-the-canonical-version).

The model, the threshold `m = d²/4`, the SDP refutation and its weak duality, the construction of
primal and dual witnesses from a function of the sample, the Hermite graph-matrix expansion and its
norm and semicircle estimates, and the Marchenko–Pastur inverse analysis are from this paper.
Section 3 and the paper rows of Section 5 below list those results and their Lean counterparts.

> *Quantitative Sharpening of the Vanishing Slack in the Sharp Phase Transition for Ellipsoid
> Fitting*, October 2026 note.

The explicit activation and its mass gap, the branching bounds on truncated expansions, the common
hereditary truncation and the integer calibration come from this note, which obtains the window
`d²/(log d)^(3/2)`.

**New here.** The polynomial window `d^(2 − 1/67)` of `main.lean` with its horizontal and vertical
estimates ([What is proved](results.md)); the lower bounds of [Limits of the method](limits.md); the polynomial-rate operator-norm
bound on `Π^⊥I` (the canonical version has one at the `o(1/√loglog d)` scale, below); and the corrections and clarifications of [Remarks on the paper](paper-notes.md).
Any use of a source statement is tagged with a `Paper:` line in the declaration's docstring, so
`grep -rn "Paper:" --include=*.lean .` lists them. The tag text is the first column of the rows below.

## Conventions

Paths are relative to the repository root. `definitions:OriginalGraphRateBounds`
means the declaration `OriginalGraphRateBounds` in `definitions.lean`. The module prefix
names a file, not an extra Lean namespace. All declarations live in `EllipsoidFitting.*`
namespaces except the `MvPolynomial` lemmas of `random_matrix/poly_null.lean` (`measure_pi_zeroSet_eq_zero`,
`measurableSet_zeroSet` and a private helper). In a list, a name without a prefix
is in the most recently named module.

**Status key**
- **PROVED**: proved with clean axioms. Where the row names a record such as
  `OriginalGraphEstimates`, the record is an internal interface that the proof constructs; it is
  not an assumption of the main theorems.
- **NOT FORMALIZED**: not part of this repository.

## Correspondence

### 1. Model and faithfulness

#### 1.1 Sample space and law

Paper (intro.tex:155,164): `v₁, …, v_m ∼ 𝒩(0, I_d/d)` independent. (intro.tex:5 says
"standard normal"; this is harmless, see §1.3.)

`definitions.lean` uses the type `Fin m → Fin d → ℝ`:
- `definitions:gaussianPoint d := Measure.pi (fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹)`, that is,
  `d` i.i.d. `𝒩(0, 1/d)` coordinates, which is exactly `𝒩(0, I_d/d)`;
- `gaussianSample d m := Measure.pi (fun _ : Fin m => gaussianPoint d)`;
- `fitProb d m := gaussianSample d m {v | HasEllipsoidFit v}`; `noFitProb` is the complement event.

All linear algebra then uses `⬝ᵥ` and `*ᵥ` with no `EuclideanSpace` coercions.

**Literal form.** `model/invariance:gaussianSampleE` is the law of `m` i.i.d. Mathlib
`multivariateGaussian 0 ((d : ℝ)⁻¹ • 1)` vectors on `EuclideanSpace ℝ (Fin d)`.
`model/invariance:fitProb_eq_euclidean` and `noFitProb_eq_euclidean` show that the fit event and
its complement have the same probabilities in both models. The proof pushes the product of
one-dimensional Gaussians forward along `toLp 2` and uses measurability (§1.3).

Edge cases:
- At `d = 0` the variance `(0 : ℝ≥0)⁻¹ = 0` gives `gaussianReal 0 0 = dirac 0`, which is harmless.
- `multivariateGaussian μ S` silently becomes `dirac μ` when `S` is not PSD. Here
  `(d : ℝ)⁻¹ • 1` is always PSD.

#### 1.2 What "ellipsoid" means

Paper: an origin-centered, possibly degenerate ellipsoid, i.e. `Λ ⪰ 0` with `vᵢᵀ Λ vᵢ = 1`.

`definitions:IsFittingEllipsoid Λ v := Λ.PosSemidef ∧ ∀ i, v i ⬝ᵥ (Λ *ᵥ v i) = 1` and
`HasEllipsoidFit v := ∃ Λ, IsFittingEllipsoid Λ v`. `Matrix.PosSemidef` includes symmetry, and
singular `Λ` is allowed.

- **Symmetrization.** `model/invariance:hasEllipsoidFit_iff_nonsymm`: asking only
  `xᵀ Λ x ≥ 0` for all `x`, without symmetry, gives the same notion (replace `Λ` by `(Λ + Λᵀ)/2`).
  So the symmetric convention costs nothing.
- **Scaling.** `hasEllipsoidFit_smul_iff`: `HasEllipsoidFit (c • v) ↔ HasEllipsoidFit v` for
  `c ≠ 0` (`Λ ↦ Λ / c²`).

For any joint sample law with a density, feasibility almost surely implies the
existence of a positive definite fit. This applies in particular to the Gaussian
model in each finite dimension. Rescale the rows by
$(1+t\lVert v_i\rVert^2)^{-1/2}$. Increasing $t$ adds a positive multiple of
the identity to any earlier feasible matrix, so at most one parameter on this
curve can require a singular fit. Fubini's theorem and a smooth change of
variables give the null-set assertion. [Strict feasibility](../../model/strict_fitting.lean)

The limiting probability at `m = d²/4` remains undetermined.

For every fixed real sample, infeasibility is equivalent to the existence
of weights $y_i$ with $\sum_i y_i v_i v_i^{\mathsf T}\succeq0$ and
$\sum_i y_i<0$. The closedness needed for strict separation holds even when
the sample spans a proper subspace. Indeed, the tuples $(T v_i)_i$ form a
closed linear subspace, and taking all their squared norms is a proper map.
Its image is the cone of attainable quadratic values.
[Closedness and the two dual formulations](../../linalg/strong_duality.lean)

#### 1.3 Measurability and scale invariance

**Measurability.** `model/invariance:measurableSet_hasEllipsoidFit`: `{v | HasEllipsoidFit v}`
is the projection of the closed set `{(v, Λ) : Λ ⪰ 0, ∀ i, vᵢᵀ Λ vᵢ = 1}` in a σ-compact space.
So the projection is σ-compact, hence Borel. Consequences: `noFitProb_eq`
(`noFitProb = 1 − fitProb`), `tendsto_fitProb_one_iff` and `tendsto_noFitProb_one_iff`. These are
used in `graph/size_threshold.lean` to pass between the fit event and its complement.

The Mathlib `Measure` coercion is an outer measure, so `fitProb` is defined for any set. Every
failure estimate is phrased as "the probability of a bad set tends to 0" for arbitrary sets.
The estimates are combined by the union bound `model/monotone:tendsto_zero_of_subset_iUnion`, which
holds for outer measures. So no measurability of any construction map is needed.

**Scale invariance.** `model/invariance:gaussianPoint_eq_map_smul` and `fitProb_eq_std`: for
`d ≥ 1`, `fitProb d m` equals the probability under i.i.d. `𝒩(0, I_d)` points. So the "standard
normal" phrasing and `𝒩(0, I_d/d)` give the same theorem.

The constructions are **not** scale invariant: `𝓛(I) ≈ 𝟙`, the semicircle on `[−2, 2]` and the
MP spectrum all assume `I_d/d`. Every probabilistic hypothesis is stated under `gaussianSample`,
i.e. for `I_d/d`.

### 2. Main theorems

The public declarations `sharpened_threshold_positive` and `sharpened_threshold_negative`
([`main.lean`](../../main.lean)) have half-width `g(d) = d^(2 − 1/67)`.

- If `m(d) ≤ d²/4 − g(d)` for all sufficiently large `d`, then `fitProb d (m d) → 1`.
- If `m(d) ≥ d²/4 + g(d)` for all sufficiently large `d`, then `fitProb d (m d) → 0`.

The proof takes `K = ⌈1024·d^(1/201)⌉` and a positive activation with gap at most `(1074135081/8)·K⁻³`, so the
half-width is at most `(1074135081/8)·1024⁻³·d^(2−1/67) < d^(2−1/67)`
([`quantitative/polynomial.lean`](../../quantitative/polynomial.lean)); the
horizontal and vertical comparisons are in
[`proof/polynomial/horizontal_profiles.lean`](../../proof/polynomial/horizontal_profiles.lean) and
[`proof/polynomial/vertical/endpoint.lean`](../../proof/polynomial/vertical/endpoint.lean).
Monotonicity transfers the conclusions at the two calibrated integer sample sizes to every
sequence. The estimates are described in [What is proved](results.md).



### 3. Original paper: deterministic results used by the proof

| Paper result | Lean declaration(s) | Status | Note / deviation |
|---|---|---|---|
| Monotonicity in `m` (never stated in the paper; paper-notes 2.4) | `model/monotone:HasEllipsoidFit.comp`, `gaussianSample_map_comp_injective`, `measurePreserving_comp_castLE`, `fitProb_antitone`, `noFitProb_monotone`; `model/monotone:tendsto_one_of_antitone_single`, `tendsto_one_of_monotone_single` | PROVED | Transfers the statement from `sampleMinus`/`samplePlus` to every admissible `m`. Indispensable on the dual side, since `M` is singular for `m > d(d+1)/2`. |
| `M` invertible w.h.p. (lem:M-inverse, Cor. "M invertible") | `random_matrix/hermite_contractions:gaussianSample_gram_singular`, `tendsto_gaussianSample_gram_singular_of_le`; `random_matrix/poly_null:MvPolynomial.measure_pi_zeroSet_eq_zero` | PROVED (almost surely, for `m ≤ d(d+1)/2`) | Replaces the Woodbury/spectral-radius route. |
| Introduction, dimension count above `d(d+1)/2` | [Quadratic interpolation and the fitting probability](../../random_matrix/overdetermined_fit.lean) | `fitProb_eq_zero_of_symm_dimension_lt` | For every `m > d(d+1)/2`, the probability is exactly zero. The proof rules out even an arbitrary real matrix satisfying all the equations. |
| Prop def:refutation-sdp (refutation:21); weak-duality proposition (refutation:31) | `linalg/duality:not_hasEllipsoidFit_of_certificate`, `not_hasEllipsoidFit_of_dual` | PROVED in both directions | For every finite sample, infeasibility is equivalent to a strictly separating choice of weights. Given any interpolation solution `X₀`, it is also equivalent to strict separation by a positive semidefinite matrix in the span of the sample outer products. [Converses](../../linalg/strong_duality.lean) |
| Def target-refutation-witness and its proposition (refutation:45, 88) | `linalg/duality:sixTerm`, `objective_le`, `not_hasEllipsoidFit_of_target`, `frobInner_projS_one_calR`; `linalg/psd:frobInner_projS_one_one` | PROVED (non-asymptotic) | The `o(d)` hypotheses become one explicit inequality. The `−‖Π^⊥I‖²` term is dropped. Applied in `graph/size_threshold:dualWitness_refutes` with the objective estimates at accuracy `ε/10000`. |
| SDP operators; `Π` projection facts; `𝓛(I − 𝓡) = 𝟙` | `linalg/operators:constraintMap_liftMap`, `frobInner_liftMap_left`, `range_liftMap`, `gramMatrix_isSymm`; `linalg/psd:projS_projS`, `projS_mem`, `projS_of_mem`, `frobInner_projS_comm`, `frobInner_pythagoras`, `constraintMap_projS`, `constraintMap_projPerp`, `constraintMap_one_sub_calR` | PROVED (assuming `M` invertible) | `linalg/operators:calR` corrects the overview:556 typo (`𝓛` should be `𝓛*`). When `M` is singular, `M⁻¹ = 0` and `Π`, `𝓡` take junk values. |
| Correction primitive corr / corr_dual; eq:primal-dual-correction | `linalg/operators:corrPrimal`, `corrDual`; `linalg/psd:corrPrimal_add_self`, `corrDual_add_self`, `corrDual_eq_neg_dualRatio_smul_corrPrimal` | PROVED | Signs follow overview:766. The signs at overview:3591 and vertical:13 are wrong in the paper. |
| prop:invariant-primal (overview:885); prop:invariant-dual (refutation:261), at height zero | `linalg/duality:primalWitness_eq`, `constraintMap_primalWitness`, `dualWitness_eq_dualZ`, `dualZ_mem`; `linalg/operators:primalWitness`, `dualWitness` | PROVED (corrected form) | The witnesses take a single matrix `Q` (resp. `W`) and `A` instead of an iteration sequence: the hereditary construction replaces the iteration by one proper step and one first-exit residual. The `Init = Q + C𝓡` (resp. `W − Cc𝓡`) correction is kept, where `Q` (resp. `W`) is the single matrix the polynomial is applied to (the retained expansion). The general-height iteration identities are not in the current tree. |
| "Weyl step": `p(Q) ⪰ κ I` from a spectral bound on `Q` and a floor of `p` | `linalg/psd:loewnerLB_aeval`, `LoewnerLB.sub_QFBound`, `spectrum_subset_Icc_of_QFBound`, `posSemidef_iff_real` | PROVED | Used in `graph/size_witness:primalWitness_fits` and `dualWitness_posSemidef`. |
| `c_R` computation; claim `c_R > ρ` (refutation:357–392) | `quantitative/scalars:cR`, `cR_sq_sub_sq`, `dualRatio_lt_one_iff`; `quantitative/rounding_asymptotics:cR_relative_margin`, `cR_le_two` | PROVED | Stated for a general coefficient mass `A`, i.e. for any activation, so the `F` vs `F_δ` issue of paper-notes 2.1 does not arise. Fixes the coefficient typo at refutation:357. For the calibrated `m₊` the margin is explicit: `ρ (1 + ε/400) ≤ c_R`. |
| def:F-function; semicircle moments | `random_matrix/trace_method:semicircleDensity`, `outerF`, `chebCoeff`, `integral_chebyshevU_mul_chebyshevU`, `integral_outerF`, `chebCoeff_outerF_zero`, `integral_outerF_sq` | PROVED | `C_F = 8/(3π)`, `E[F²] = 2`, orthonormality of `U_j(x/2)`. `F = 2x₊` is only the comparison target; the witnesses use `positiveLocalizedActivation` (§4). |
| thm:SC-concate / lem:semicircle-shape-concatenation (algebraic core) | `quantitative/variance_chebyshev:three_term_propagation`, `varianceChebyshev` | Core PROVED | The probabilistic SC estimate itself is the `semicircle` field of `OriginalGraphEstimates` (§5). |
| claim:trace-to-norm-rough | `random_matrix/trace_method:trace_to_norm`, `pow_lt_trace_of_not_QFBound` | PROVED (symmetric case) | Only symmetric `Y` (the only case used). The quantitative form used downstream is `quantitative/decorations:trace_to_norm_relative_margin`. |

### 4. Quantitative sharpening note

| Note section | Lean declaration(s) / modules | Status / scope |
|---|---|---|
| §1.2 / §10: sharpened probability conclusion | `main:sharpened_threshold_positive`, `sharpened_threshold_negative` | PROVED for all sample-size sequences. `main` has the polynomial window `d^(2 − 1/67)` (§2), sharper than the note's window `d²/(log d)^(3/2)`. |
| §3, Lemma 3.2 | `quantitative/activation:activation_gap_identity` | PROVED for continuous activations with normalized linear coefficient, using actual semicircle integrals and the explicit leakage term `activationLeakage`. |
| §3, Proposition 3.1 | `quantitative/activation:chebCoeff_outerF_even`; `quantitative/contraction:reluBranchingMean_le`, `reluBranchingMean_lt_one` | PROVED: the exact even coefficients `(−1)^k · 8 / (π (2k+1)(2k+5))` and the strict weighted contraction `β ≤ 8/π² < 1`. The asymptotically sharp tail constant is not asserted; only the strict contraction is used. |
| §3, Corollary 3.3 (inverse-cube lower bound for polynomial activations) | `quantitative/activation:inverse_cube_le_activationMass_gap`, `activation_calibration_separation` | PROVED for every nonnegative polynomial of degree at most `D` with normalized linear semicircle coefficient. Each calibrated sample lies at least `d²/[2052(D+1)³]` from `d²/4` before rounding. |
| §4.1–4.2: explicit positive activation | `quantitative/localized_activation:localizedKernel`, `localizedActivation`, `localizedActivation_natDegree_le`, `localizedActivation_chebCoeff_one`, `localizedSlope_nonneg`, `localizedSlope_le_two`, `localizedActivation_squaredError_le`, `localizedActivation_leakage_le`, `localizedActivation_gap_le`; `quantitative/localized_positive:localizedFloor`, `positiveLocalizedActivation`, `positiveLocalizedActivation_natDegree_le`, `positiveLocalizedActivation_floor`, `positiveLocalizedActivation_derivative_bound`, `positiveLocalizedActivation_gap_le`; `quantitative/activation:activationMass_add_const` | PROVED. The activation is the normalized double primitive of a sixth power of a centered Dirichlet kernel. It has degree at most `12K+2`, linear coefficient exactly one, slope in `[0, 2]` on `[−2, 2]`, and squared error and leakage `O((2K+1)⁻³)`. Adding the constant `(2K+1)⁻³` keeps the inverse-cube gap and gives a strict positive floor on `[−2, ∞)`. |
| §5.1–5.2: scalar branching, size tail, decorations | `quantitative/size_recursion:OffspringLaw`, `totalProgenyPolynomial`, `barrier_of_moments`, `decoratedProgeny_tail_of_moments`; `quantitative/decorations:geometricCost`, `geometricDecorated_polynomial_tail`, `eventually_geometricDecorated_linear_cutoff`; `quantitative/size_recursion:retainedSize_mass_defect`; `quantitative/contraction:quadraticCoefficientBound_of_tendsto`, `eventually_subcritical_squaredLaws`; `quantitative/derivative_mass:quadraticCoefficientBound_of_derivative_bound`; `quantitative/localized_positive:positiveLocalizedOffspringCoefficients_quadratic_bound`, `positiveLocalizedOffspringLaw_uniformly_subcritical`; `quantitative/calibration:dualOffspringLaw`, `dualOffspringCoefficients_mass`, `dualOffspringLaw_mean_le`, `dualOffspringLaw_secondMoment_le`; `graph/uniform_cutoff:uniform_offspring_cutoff` | PROVED. The generating-function barrier is derived from a strict mean bound and a second-moment bound, not assumed. The decorated tail, with geometric MP path weights, is uniform in depth and in the path cap. The offspring laws of the positive activation are uniformly subcritical with second moment at most `32`. Their quadratic coefficient bound comes from the derivative bound `\|p'\| ≤ 2`, a substitute for the exact Dirichlet identity. The dual laws (positive arities scaled by `ρ`, constant adjusted by `c_R`, squared mass exactly `ρ`) inherit both bounds. One linear cutoff `⌈CK⌉` makes the retained-mass loss at most `3K^{−M}` and every omitted tail at most `K^{−M}`, for all laws with these moments. |
| §6 (i)–(vi): common certificate | `graph/sharpened_truncation:SharpenedTruncation`, `sharpened_hereditary_truncation`; `residual_leadingVariance_le_omitted`, `residual_squared_mass_le_omitted` | PROVED, with one cutoff constant `C` for primal and dual (the setup uses `M = 16`). `SharpenedTruncation` records only what the construction consumes. (a) The leading variance of the first-exit residual is at most `K^{−M}` (`residual_leadingVariance_le_omitted`), for every path cap and every admissible aspect ratio. It follows from the universal omitted squared mass. (b) The retained leading variance lies in `[1 − 3K^{−M}, 1]` on the dual side, and in `[1 − 3K^{−M} − ⌈CK⌉·2(1+A)/d², 1]` at the integer-calibrated primal sample size. Heredity, first-exit cancellation, size bounds and coefficient budgets are proved lemmas used directly (rows below), not part of the certificate. No Gaussian-variance bound is formalized. Operator-norm transfer goes through the original moment estimate. |
| §6: actual graph grammar | `graph/cactus:BipartiteShape`, `matrix`, `Iso.matrix_eq`, `matrix_isPolyFn`; `graph/cactus:encode`, `Proper`, `encode_squares`, `encode_circles`, `encode_vertexCount`, `encode_matrix_isSymm`; `graph/routes:encode_indexTwoCount`; `graph/separation:ExteriorVertex`, `encode_rootedBoundary`; `graph/parent_pairs:encode_parentPairs`; `graph/square/tree:expand_compress`, `compress_expand`, `encode_compress` | PROVED. Graph matrices sum edge products over vertex-injective labelings (paper Defs. 2.4–2.6) and are actual polynomial functions of the sample. An encoded derivation has exactly `cost` squares and `2·cost+1` circles, one Hermite-two edge per terminal leaf, and intrinsic parent pairs. Proper derivations correspond to ordinary square trees by MP-path compression. |
| §6: automorphisms and derivation fibers | `graph/orbit_count:Realization.firstPorts_injective`; `graph/outgoing:outgoingAssignment`; `graph/outgoing:card_outgoingProfile_mul_leaf_factor`; `graph/orbit_count:proper_finset_iso_row_bound`; `graph/orbit_equality:exists_singleFlip`, `Realization.profile_surjective_reoriented`, `Realization.reoriented_of_same_graph`, `proper_finset_iso_row_eq`, `retainedCoefficient_eq_of_iso`; `graph/orbit_equality:Reoriented.compress_cost_eq`, `Reoriented.retainedCoefficient_eq`; supporting modules `graph/routes`, `graph/embedded_chain`, `graph/iso_gluing`, `graph/orbit_equality`, `graph/chain_reversal` | PROVED. A rooted graph and one outgoing port per square determine the ordered tree. The number of orientation profiles times `2^leafCount` is `2^cost`. Every isomorphism fiber is exactly one local-reorientation class, so the orbit bound is an equality on complete proper fibers, including the Hermite-two leaf factor. Cost and retained coefficients are constant on fibers. No injectivity assumption on ordered derivations is used. |
| §6: branching mass | `graph/tree/completeness:BoundedTree`, `retained_sum_weight`, `omitted_sum_weight`, `weight_eq_squared_amplitude`; `graph/tree/completeness:retained_squared_mass_eq`, `residual_apply_of_firstExit`; `graph/universal/mass:omitted_full_squared_mass_le`, `finite_full_squared_mass_le_one`, `retained_squared_mass_le_one` | PROVED. The retained ordered squared mass equals the scalar retained-size mass, which is at most one below criticality. The full omitted squared mass (every derivation above the cutoff, not only the first-exit boundary) is bounded by the scalar tail. First-exit residual coefficients are the original signed coefficients. |
| §6: leading variance and normalization | `graph/truncation_variance:leadingCovariance`, `leadingVariance`, `leadingVariance_le`, `retained_support_proper`, `residual_support_proper`; `graph/sharpened_truncation:leadingVariance_eq_of_iso_invariant`, `retained_leadingVariance_eq`, `retained_leadingVariance_eq_pgf`, `joint_retained_leadingVariance_of_uniform`; `graph/truncation_variance:primal_retained_mass_rounding_defect`; `graph/horizontal/scaling:variance_horizontal_bound`; `quantitative/variance_chebyshev:abs_sum_varianceChebyshev_sub_le` | PROVED for the leading (paired-label) variance. It is at most the ordered squared mass for any proper vector and equal to it for isomorphism-invariant vectors, hence equal to the scalar generating function at criticality. One cutoff serves the primal law and every dual rescaling. Normalizing a retained expansion of variance `σ` near one costs `e⁶ · B · \|1 − σ\| · (D+1)⁴`. The exact finite-dimensional Gaussian covariance and second-moment comparison, including labeling corrections, are PROVED in `graph/size_witness.lean` (`evaluate_second_moment_eq_sum_class_squares`, `evaluate_second_moment_le_leadingVariance`). |
| §6 (iv): first-exit cancellation and witness split | `graph/first/exit:retained`, `step`, `residual`, `step_eq_full_of_children`, `residual_support_firstExit`, `evaluate_residual`; `graph/size_witness:primalWitness_split`, `dualWitness_split`, `primalWitness_fits`, `dualWitness_posSemidef`; `graph/proper/correction:evaluate_step_eq_lifted_polynomial`, `primalStepError_eq_seed_vertical`, `dualStepError_eq_seed_vertical` | PROVED. One proper recursion step agrees with the full expansion on every retained derivation, and the residual is supported on first exits. The witnesses are `primalWitness` / `dualWitness` applied to the evaluated retained expansion. Their error is the horizon error, plus the proper-step error, plus one first-exit residual, with no iteration-height factor. The step errors are exact combinations of the proper-cap seed and vertical errors (`seedError`, `verticalError`). These equal the raw records bounded by the `seed`/`vertical` hypotheses minus two path tails controlled by `moment` (§6.2 row, §5). |
| §6.2: vertical records | `graph/horizontal/scaling:properHorizontalChain`, `properHorizontalPolynomial`, `properVerticalLift`, `verticalSeed`; `graph/vertical/raw_evaluation:sum_multiplier`, `rawPathCut_sum`, `rawVerticalLeading`, `rawSeedLeading`, `rawVerticalLeading_eq`, `rawSeedLeading_eq`; `graph/vertical/tail_variance:sum_pathLevel_apply`, `scaled_pathLevel_leadingVariance_le`; `graph/vertical/failure:verticalError_eq_raw_sub_tails`, `seedError_eq_raw_sub_tails` | PROVED: the four matching-record multipliers sum to one, and a raw path cap `L+2` recovers the proper cap `L` exactly, up to two explicit tails. The tails have geometric leading variance `≤ 1024 B γ^L`. The leaf and one-wrap Hermite identities, with explicit collision complements, are PROVED in `graph/seed/leaf_bridge.lean` and `graph/wrap.lean`. Global collision, diagonal, Woodbury and MP control stays inside the `vertical` and `seed` hypotheses. |
| §6 and §8: geometry and coefficient budgets | `graph/counting:card_le_of_cost_le`, `sum_abs_le`, `graph/coefficient_bounds:fullCoefficient_abs_le`, `tree_coefficient_envelope`, `coefficientMomentFactor`, `graph/horizontal/source_small_failure:retained_horizontal_l1_le_exp`, `graph/unrestricted_wick_pairing_count:coefficientMomentFactor_le_exponential` | PROVED. There are at most `(2S+1)·4^{2S}` derivations of cost at most `S`, and absolute coefficient sums are at most `(2U+1)·80^U`. One quadratic budget (`⌈BK²⌉` vertices, coefficient mass `e^{BK²}`) covers the retained, residual, horizontal and path-tail inputs. The resulting nonideal factor is at most `exp(O(K⁴))·q²`. |
| §7.1, Lemma 7.1 (uniform MP inverse tails) | `graph/mp/inverse:mpInversePolynomial_uniform_eval_error`, `graph/mp/inverse:mpInversePolynomial_matrix_error`, `graph/mp/inverse:eventually_mp_inverse_tail_le_dimension_tenth` | PROVED deterministic scalar and matrix inverse approximation on the specified MP window for `1/4 ≤ γ ≤ 3/4`, with error `200 (L+2) (15/16)^L`, and an eventual `d^(-10)` bound above a logarithmic cutoff. The proof of `pathTailRadius_isLittleO_slack` uses the graph comparison and rate records assembled in `proof/assembly.lean`. |
| §7.2: positivity beyond the semicircle support | `quantitative/localized_positive:polynomial_floor_thick`, `spectralFloorLoss_isLittleO`, `random_matrix/poly_null:chebRatio`, `abs_chebyshevU_eval_le_chebRatio` | PROVED. A polynomial-loss substitute for the Bernstein–Walsh estimate gives the floor `c·ε` on `[−(2+τ), 2+τ]`, where `τ = degreeAdjustedMargin`. No approximation or outer-floor hypothesis is made. |
| §7.3: trace order and norm transfer | `quantitative/decorations:momentMargin`, `degreeAdjustedMargin`, `degreeAdjustedOrder`, `trace_to_norm_relative_margin`, `definitions:sharpenedTraceOrder`, `graph/unrestricted_wick_pairing_count:sharpenedTraceOrder_isLittleO_log_cube`, `retained_spectral_failure_tendsto_zero`, `boundary_spectral_failure_tendsto_zero`, `graph/product_gaussian_polynomial_ibp:evaluate_trace_to_norm`, `random_matrix/trace_method:trace_to_norm`, `random_matrix/gaussian:IsPolyFn.integrable` | The conversion is PROVED: trace order `q = 4⌈2 log d / τ⌉ = o(log³ d)`, with integrability proved rather than assumed. W.h.p. the retained matrix has norm at most `2 + τ` and the first-exit residual has negligible norm, given the moment inequality. That inequality is the `moment` field of `OriginalGraphEstimates` (CONDITIONAL). |
| §8: parameters | `quantitative/scalars:sharpenedSlack`, `tendsto_sharpenedSlack`, `degreeScale`, `activationDegree`, `quantitative/graph_degree_growth:scaledDegree`, `quantitative/graph_degree_growth:nonidealEnvelope_isLittleO_degreeAdjustedMargin`, `graph/unrestricted_wick_pairing_count:nonidealFactor_isLittleO_margin` | PROVED. The slack is `ε = (log log d)^η / (log d)^{3/4}`. The degree is `K = a·⌈(log d)^{1/4} / (log log d)^{η/3}⌉` for a fixed integer `a`, so that `C/K³ ≤ ε` and `K⁴ = o(log d)` (this needs `η > 0`). Hence `d^{−1/2}·exp(O(K⁴))·q² = o(τ)`. |
| §8: calibration and rounding | `quantitative/calibration:calibratedSampleSize`, `calibratedSampleSize_subcritical`, `quantitative/rounding_asymptotics:dualCalibratedSampleSize`, `dualCalibratedSampleSize_gap`, `SharpenedParameters`, `definitions:SharpenedSetup`, `graph/truncation_variance:primal_retained_mass_rounding_defect` | PROVED. The sample sizes are `m₋ = ⌊d²/(2(1+A))⌋`, exactly subcritical (`γA ≤ 1 − γ`), and `m₊ = ⌈(1+ε/2) d²/4⌉`, with dual margin `c_R ≥ ρ(1 + ε/400)`. All conditions are collected once in the predicate `SharpenedParameters`. One degree multiplier, one cutoff and one floor serve both sides. The rounding loss stays `o(ε)` even after the `(D+1)⁴` normalization loss. No IVT calibration is used (cf. paper-notes 2.3). |
| §8: application of the original estimates | `graph/construction/limits:ConstructionControl`, `graph/vertical/failure:proper_vertical_failure`, `proper_seed_failure`, `graph/vertical/limits:proper_vertical_failure_tendsto_zero`, `proper_seed_failure_tendsto_zero`, `graph/original/estimates:OriginalGraphEstimates.activation_horizon_failure` | CONDITIONAL on `OriginalGraphEstimates` and `OriginalGraphRateBounds`. `ConstructionControl` collects, for the actual retained vector, negligible horizon/seed/vertical/boundary radii and vanishing spectral/horizon/seed/vertical/boundary failure probabilities. It is a derived conclusion, not a hypothesis. Its scalar and hereditary premises are supplied by `SharpenedSetup`. |
| §9: compatible-coefficient improvement | — | NOT FORMALIZED. The compatible graph estimate proposed in §9.1 is not proved here. |

### 5. Original estimates and where they enter

The two records are defined in `definitions.lean`. The interfaces below describe internal
construction lemmas, not extra arguments of the main theorems.

| Paper estimate | Lean statement | Status | Note |
|---|---|---|---|
| Graph-matrix high-moment / norm bound (thm:Q-norm; direct_trace_method_Q.tex:24–40, 291–299) | `OriginalGraphEstimates.moment`; rate `OriginalGraphRateBounds.nonideal` | PROVED | For every finite proper expansion `f` within given vertex and coefficient budgets: `E Tr (evaluate f)^{2q} ≤ d (2√σ(f) + nonideal)^{2q}` with `σ = leadingVariance`. Used for the retained matrix, the first-exit residual and the two vertical path tails. |
| SC concatenation (thm:SC-concate, lem:semicircle-shape-concatenation; Qapprox.tex:84–100) | `OriginalGraphEstimates.semicircle`; rate `OriginalGraphRateBounds.semicircle` | PROVED | Stated for unit leading variance. `graph/original/estimates:OriginalGraphEstimates.variance_semicircle_failure` transports it to variance in `[1/2, 1]`. |
| Vertical correction (lem:error-vertical, MP truncation, collisions; paper-notes 1.2) | `OriginalGraphEstimates.vertical`; rates `OriginalGraphRateBounds.vertical`, `verticalFailure` | PROVED | Ranges over finite combinations of complete horizontal operations (`definitions:horizontalSpace`); membership of the constructed polynomial is proved (`properHorizontalPolynomial_mem_horizontalSpace`). It bounds the raw linearized record against `linalg/operators:corrPrimal` as a `d × d` matrix, so the `m × m → d × d` transfer of paper-notes 1.2 is part of this hypothesis. |
| Initialization `Q₀ ≈ −C𝓡` (lem:q0-graph-variance; paper-notes 1.3) | `OriginalGraphEstimates.seed`; rates `OriginalGraphRateBounds.seed`, `seedFailure` | PROVED | Compares the raw seed expansion with the exact `calR`. The initialization residue of paper-notes 1.3 is part of this hypothesis. |
| `‖Π^⊥I‖_op` bound (absent from the earlier version, paper-notes 1.1; canonical Cor. B.4 / Lemma 5.11) | `proof/ridge/dual_gap:traceFree_identity_gap_of_sample_window`, `ridgeGapRadius_isLittleO_slack` | PROVED by a different (ridge, fourth-moment) route | Radius `d^(−1/14)` at the refutation sample. Negative side only. The canonical Cor. B.4 gives `O(κ_D) = o(δ)` with `δ = D^(−1/2)` by the graph-matrix route; see the canonical-version section. |
| clm:refutation-aux-bounds; `⟨𝓡, 𝓡⟩ ≈ d/ρ` | `proof/polynomial/dual/objective:dual_objective_energy_identity`, `dual_refutes_of_energy` | PROVED | The polynomial proof controls the dual objective by an exact energy identity and the empirical energies of the actual witness. Negative side only. |Tr 𝓡\|`, `\|Tr Z\|`, `\|⟨Z, 𝓡⟩\| ≤ ε d/10000`, for the actual `Z = dualZ` of `definitions:dualHorizontalMatrix`. Negative side only. |
| lem:early-termination-correction (norm part) | none: replaced | PROVED (norm part from `OriginalGraphEstimates.moment` and the `nonideal` rate) | The single first-exit residual has leading variance at most `K^{−16}` (`residual_leadingVariance_le_omitted`), and its norm then follows from the moment hypothesis (`graph/unrestricted_wick_pairing_count:boundary_spectral_failure_tendsto_zero`). There is no separate termination hypothesis. |
| clm:outer-truncation (paper-notes 2.5) | none: replaced | PROVED | The explicit floor of `positiveLocalizedActivation` on the enlarged symmetric interval (§4, §7.2 row). |
| lem:spectral-radius-A; MP inverse expansion and truncation; Woodbury form of `M⁻¹` | `graph/mp/inverse.lean`, `graph/mp/inverse.lean`, `graph/mp/inverse.lean`, `graph/gram_positive_rank_one_decomposition.lean` | Deterministic inverse/window estimates and Woodbury algebra PROVED | Scalar inverse errors and their matrix transfer on the specified MP window, logarithmic truncation tails, and the exact Woodbury identity are formalized. The numbered vertical and seed estimates supply the probabilistic comparisons in `proof/progress.lean`. |

#### Exact statement of the interface records

`graph/original/estimates.lean` defines `OriginalGraphEstimates d m q γ`. Its data are the radius
and failure functions `nonideal`, `semicircleFailure`, `verticalRadius`, `verticalFailure`,
`seedRadius` and `seedFailure`, with the deterministic side condition `nonideal_nonneg`. Its
probabilistic fields are `moment`, `semicircle`, `vertical` and `seed`.
- The `moment` and `semicircle` fields range over arbitrary finite proper backbone-dangling
  expansions.
- The `vertical` field ranges over finite linear combinations of complete horizontal operations.
- `seed` is one statement per MP path cap.

These are per-input probability statements, not a common event quantified over all real
coefficient vectors. No field mentions the hereditary cutoff, retained expansions or first exits.
The general linear-combination scope matches the original source's norm theorem and moment proof
(`direct_trace_method_Q.tex:24–40,291–299`) and its SC theorem (`Qapprox.tex:84–100`). The moment and centered-collision bounds are proved in `graph/original/estimates_support.lean`.
The numbered vertical and seed estimates are in `proof/progress.lean`.

`graph/original/rates.lean` defines `OriginalGraphRateBounds η a m γ I`, made of uniform bounds and
failure rates:
- A fixed `constant` and a fixed geometric `ratio < 1`, and the aspect ratio stays in `[0, 3/4]`.
- The nonideal radius is at most `constant · d^{−1/2} · coefficientMomentFactor` for vertex budgets
  up to `log d`.
- The raw vertical and seed radii are at most the same nonideal term, with the raw budgets, plus
  a geometric MP tail, both terms multiplied by `constant`: `(1 + RH)(N + 1) ratio^N` (vertical) or
  `(N + 1) ratio^N` (seed).
- Semicircle failures are at most `d^{−2}` for arities up to `12K+2`.
- The seed and vertical failures at path cap `K+2` tend to 0.

The MP tail is multiplied by the horizontal input radius `RH`, never by an exponential coefficient
bound. The exponential absolute-coefficient budget enters only the nonideal term.

The projection-gap estimate on `‖Π^⊥I‖_op` is absent from the paper ([Remarks on the paper](paper-notes.md) §1.1)
and is proved in this development (`proof/ridge/dual_gap.lean`).

The following are proved, not assumed:
- every graph count, hereditary mass or variance bound, first-exit or size statement;
- the outer-truncation step, and the termination step apart from its use of `moment` for the norm;
- the invertibility of `M`;
- the activation's approximation and floor properties;
- the integer calibration and the dual coefficient margin.

Consequently the combinatorial truncation, normalization, deterministic construction and the
original probabilistic machinery are all proved. Local collision algebra
is not presented as a proof of the global collision estimate (and is not in the current tree).
Variance enters only through the leading paired-label variance `leadingVariance`.

## Canonical version: the projected identity

The canonical version ([STOC 2027 #193](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/193.pdf), November 3, 2026) bounds `‖Π^⊥I‖_sp` by the
Woodbury route. Which parts the repository has:

| Canonical statement | Content | Lean | Status |
|---|---|---|---|
| Cor. B.4 | `Π^⊥I = (I − sR − Y)/(r+s)`; `‖Π^⊥I‖_sp = O(κ_D) = o(δ)`, `κ_D = d^(−1/4) + (D+1)ϑ^D`, `D = (loglog d)^a`, `δ = D^(−1/2)` | exact identity: `roadmap/schatten_minkowski:projPerp_one_eq_split`, `woodburyDual`, `trace_projPerp_one`, `frobInner_projPerp_one`; reduction to the identity lift: `roadmap/projection_gap_reduction:offdiag_projPerp_one_eq`, `identity_lift_of_levels` | identity PROVED (roadmap); the norm bound is not. |
| Lemma 5.11 | `Y = 𝓛*(A⁻¹𝟙) − (r+s−1)I`; `‖Y‖_sp ≤ √d [Cq(D+1)]^(C(D+1)) + Cd(D+1)ϑ^D`, `q = ⌈(log d)^4⌉`, `1 ≤ D ≤ 2(loglog d)^a` | levels 0 and 1 of the off-diagonal lift: `roadmap/identity_levels_low:level_one_sharp` (`d^(1/2+η)`, fixed `η`); exact level-2 decomposition: `roadmap/level_two_backtracking` | levels 0, 1 PROVED sharp; general `D`: `identity_levels_sharp`, `sorry`. |
| eq. (18) | injective graph matrix with connected distinct circle boundaries: `E Tr(XXᵀ)^q ≤ d [Cqk]^(Ck) d^((w−e−1)/2·2q)`; lifted proper path has `(w−e−1)/2 = (1−b)/2 ≤ 1/2` | none (needs the graph-matrix trace method for general shapes) | NOT FORMALIZED. |
| Lemma 4.3 | `q_t(A) = P_t(A) + Err_t`, `‖Err_t‖ ≤ 1/poly(d)`, `t ≤ d^δ` | MP polynomials `mpGraphPolynomial`, `mpInversePolynomial` (roadmap/repo); the graph-matrix identification is the backtracking cancellation of `level_two_backtracking` for one wrap | one wrap PROVED exactly; general `t` NOT FORMALIZED. |
| Lemma 4.10, Claims 4.11, 4.23, 4.24, Lemma 4.22 | spectral radius of `A` by MP-basis trace moments; block value `poly(t,q) √γ^(t−1)/√d` for locally proper concatenations | none | NOT FORMALIZED (the repository bounds the retained matrix by `OriginalGraphEstimates.moment`). |
| Lemma 4.14, B.5 (half-diamond cancellation) | scalar bounds on `r, s, u`; `M_HalfDiamondInt = γ M_α + o(1)` | `roadmap/level_two_backtracking:halfDiamond_eq` (exact form), scalars: `graph/gram_positive_rank_one_decomposition` | exact identity PROVED; norm bound not. |

**Why Cor. B.4 does not reach `d^(−1/2+η)`.** The tail of the truncated inverse is `(D+1)ϑ^D` with `ϑ < 1`
fixed, so a polynomial tail needs `D ≍ log d`. Eq. (18) loses `[Cqk]^(Ck)` with `k ≍ D`, which is
`exp(Θ(log d·loglog d))` at that `D`. The sharper block-value bound of Lemma 4.22 (global `poly(t,q)`, no
per-vertex loss) is stated only for locally proper concatenations, not for the lifted path. See
[Notes on the projection gap](projection-gap-attempt.md) and [Audit of the roadmap](roadmap-audit.md).
