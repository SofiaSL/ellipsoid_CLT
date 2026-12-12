# Independent statistical interpretation audit

**Scope.** This is a read-only statistical audit of the fresh Gaussian ellipsoid-fitting experiment, separate from its solver and geometry audits. No additional SDP instances were run. It uses completed `R` and `H` cells in `independent_numerics/raw_records.jsonl`: dimensions 8, 12, 16, 24, 32, 40, and 48, plus the completed `R` cell at dimension 64. The `H` cell at 64 was still running when these calculations were made and is excluded from the numerical comparisons below. The baseline sampling plan fixes its eventual size at 200. The independent experiment is not the unavailable original WP01 code/data.

## Assessment

The fresh data establish a substantial **finite-dimensional** displacement of the rank-one fitting curve relative to the Haar reference. They reproduce the original report's qualitative finding that rank-one points are less feasible in the tested critical window. They do not establish the limiting displacement, establish a limiting Gaussian profile, or justify rejecting a limiting center of zero by a finite-dimensional significance calculation.

The evidence is more suggestive of a negative limiting center than of a simple one-term correction returning to zero: the measured location remains negative through dimension 64, and the fixed event probability at `m=mu` is about 0.38 from dimensions 24 through 64. That is meaningful empirical evidence, not a reason to dismiss the experiment. However, the dimensions span a short range, the largest samples are small, and different plausible extrapolation forms yield substantially different intercepts. A zero limiting intercept with two inverse-dimension correction terms can fit the data from dimension 16 onward. This is an illustration of nonidentification, not a proposed theory for the correction.

The specific limiting value `b=-1/4` is also not determined. At dimension 64, the fitted finite-dimensional location is about -0.147, and its paired 95% interval is approximately [-0.228, -0.069]. Thus both uncorrected finite-dimensional profiles with locations 0 and -1/4 are disfavored. Either asymptotic value remains compatible with finite-dimensional corrections that have not been bounded analytically.

Width requires separate treatment. The dimension-64 estimate is 0.481 with a broad paired interval of approximately [0.372, 0.659], which comfortably includes the reference width `sigma=0.3940618410`. There is finite-dimensional evidence of broadening at some smaller dimensions, and a conditional pooled analysis also finds a finite width excess. Neither establishes a different limiting width.

## 1. Data and sampling units checked

The completed fixed-probability cells have the following independent replicate counts per ensemble:

| Dimension | 8 | 12 | 16 | 24 | 32 | 40 | 48 | 64 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Fixed-probability replicates | 1500 | 1500 | 1500 | 1000 | 1000 | 600 | 400 | 200 |
| Replicates with full threshold `N` | 500 | 500 | 500 | 400 | 300 | 150 | 0 | 0 |

The original `summary_live.json` was stale when inspected: it contained only 380 of the eventual 400 `H` replicates at dimension 48 and no dimension-64 table. The calculations here were recomputed directly from complete raw records. The complete dimension-48 `H` probabilities are 208/400 at `mu` and 299/400 at `d²/4`.

The fixed events at the two values of `m` are nested within each replicate. There were no reversed event pairs in the audited `R`/`H` records, no ambiguous fixed-event labels, and no duplicate `(dimension, ensemble, replicate)` keys. Each record is one independent stream, regardless of how many cached SDP solves it contains. The number of optimization solves is not the Monte Carlo sample size.

The threshold cohort consists of the first prespecified replicate indices, not a fresh independent sample and not all fixed-probability replicates. Comparisons between threshold statistics and event probabilities therefore need the same cohort, or an uncertainty calculation accounting for their unequal overlapping cohorts. The same replicate number in `R` and `H` does not create a pairing: their random streams are independent.

The raw file marks its numerical bounds as nonrigorous float64 checks. The statistical conclusions here are conditional on the event labels passing the separate numerical audit; this audit does not relabel those bounds as rigorous interval certificates.

### Selection and adaptive-design checks

For every completed baseline cell, the raw replicate IDs exactly equal `0,...,n-1` from the current plan, with no missing or extra IDs. Threshold observations occur exactly on `0,...,n_seq-1`, as specified by the source's `rep<n_seq` rule. No completed cell required removing a failed or ambiguous record. These checks support the stated sampling unit and outcome-independent cohort rule.

The experiment operator confirms that the entire baseline plan, including dimension 64 with 200 replicates per ensemble, was created before the baseline run and has not been edited. Its recorded SHA256 is `1a1c95a07a5f496de10afce574a81b4b7730fdec0aaa05c2dd83b6bf3e0dce72`; the current file matches that hash. This is documented execution provenance, not an external preregistration that this audit can independently reconstruct from file timestamps alone.

The incomplete Haar-64 cell is excluded until all its planned replicates finish. Reading only instances that have completed by a wall-clock cutoff can introduce selection through solver runtime, even when the underlying queue is fixed. Complete fixed-size batches avoid that ambiguity. Larger-dimensional timing pilots should likewise be excluded from the inferential sample if their timings determine the subsequent dimension or count; fresh independent replicates at the selected fixed design then permit ordinary conditional inference.

The angular auxiliary designs are follow-on diagnostics, not part of the original baseline design. `angular_plan_declaration.json` records a dimension-32, 300-per-model `K2/K4/J` design at 15:53:01 UTC and states that no angular outcomes had been observed at declaration. If capacity-derived auxiliary samples are subsequently compared, reusing one Haar capacity in several profiles creates pairing, not several independent capacities. Statistical uncertainty must retain that shared replicate structure. None of those later auxiliary outcomes enters this audit's tables or extrapolations.

## 2. Distinguish the estimands

Write `mu=d(d+1)/4`, `m=mu-alpha*d`, and `q_d(alpha)=P(fit)`. The conjectured limiting form is `Phi((alpha+b)/s)`. Several statistics have been called a centering shift, but they are not identical at finite dimension.

| Statistic | Definition | What it directly estimates |
|---|---|---|
| Two-probability location | `b_2 = (1/4) z_0/(z_1-z_0)`, with `z_j=Phi^{-1}(q_j)` | Location of the unique normal profile interpolating the probabilities at alpha 0 and 1/4 |
| Two-probability width | `s_2=(1/4)/(z_1-z_0)` | Width of that two-point interpolation |
| Exact-Haar-calibrated threshold mean | `b_N=(E N-mu-1/2)/d` | Displacement of the threshold mean from the exact Haar threshold mean |
| Fixed-width probability transform | `sigma Phi^{-1}(q_d(alpha))-alpha` | A location conditional on imposing width sigma at that alpha |
| Fixed-width `R-H` probability transform | `sigma[Phi^{-1}(q_R)-Phi^{-1}(q_H)]` | Relative transformed probabilities at one alpha, imposing the same width |
| Mean-margin difference | `E zeta_R-E zeta_H` | A difference in means of the optimization margin |

Two probabilities always fit two location/scale parameters, when they are interior and ordered. This is a saturated interpolation and cannot itself test Gaussian shape. A difference of mean margins does not determine an event probability or a threshold location. Even an approximately alpha-independent difference of mean margins does not imply that the full distributions are translations of one another.

The exact Haar identities supplied and checked in the parent analysis are

`E N_H = mu+1/2` and `q_H(m)+q_H(p+2-m)=1`.

When `mu` is an integer, the exact event-probability midpoint is therefore `m=mu+1`, whereas the threshold mean is `mu+1/2`. The normalized offsets differ by a half step. If the integer threshold is well approximated by a rounded normal with mean `mu+1/2+b_N*d` and standard deviation `s*d`, then

`q(m) ≈ Phi((mu+1+b_N*d-m)/(s*d)) = Phi((alpha+b_N+1/d)/s)`.

Thus the appropriate continuity-corrected comparison is **`b_2 ≈ b_N+1/d`**, not `b_2≈b_N`. This is a finite-dimensional approximation; the exact Haar identity does not make every finite Haar probability exactly normal.

The dimension-8 Haar example is instructive: its mean margin is approximately 0.0455, its fitted two-point location is 0.1240, and its exact event midpoint corresponds to 1/d=0.125. The exact-Haar-calibrated threshold mean is zero in expectation. None of these numbers conflicts with a limiting Haar center of zero.

Convergence in distribution of `(N-mu)/d` to a normal law would imply the event-profile limit at continuity points. Convergence of its mean or variance additionally needs appropriate control of tails or uniform integrability. Thus even an eventual threshold-mean limit requires a small additional justification before being identified with the center in a distributional CLT.

## 3. The paired two-probability calculation is correct

Let `Y_0=1{fit at mu}`, `Y_1=1{fit at d²/4}`, and `a=1/4`. Nested prefixes imply `Y_0<=Y_1`. The three relevant multinomial probabilities are

`P(0,0)=1-q_1`, `P(0,1)=q_1-q_0`, and `P(1,1)=q_0`.

For `n` independent streams, the covariance of the two estimated probabilities is

`Cov(qhat_0,qhat_1)=q_0(1-q_1)/n`,

with marginal variances `q_j(1-q_j)/n`. The sample covariance with denominator `n-1`, divided by `n`, is also appropriate and is what the numerical analysis code uses.

Put `z_j=Phi^{-1}(q_j)`, `h=z_1-z_0`, and `phi_j=phi(z_j)`. The Jacobian of `(b_2,s_2)` with respect to `(q_0,q_1)` is

```text
J = [[ a*z_1/(h²*phi_0), -a*z_0/(h²*phi_1)],
     [ a/(h²*phi_0),     -a/(h²*phi_1)    ]].
```

The implemented delta covariance `J Cov(qhat) J^T` is correct. Resampling the observed joint event counts multinomially is also correct. An independent 100,000-draw calculation agrees with the numerical agent's 10,000-draw bootstrap to ordinary Monte Carlo percentile error.

Pairing matters in different directions for location and width. In the central rank-one cells, `q_0<1/2<q_1`, so both location derivatives are positive and ignoring positive covariance understates location uncertainty. The width derivatives have opposite signs, so ignoring the same covariance overstates width uncertainty. At dimension 64:

| Standard error | Correct pairing | Incorrectly independent probabilities |
|---|---:|---:|
| Location | 0.03948 | 0.03100 |
| Width | 0.06862 | 0.11757 |

This distinction concerns pairing across the two `m` values within an ensemble. It does not justify treating independent `R` and `H` ensemble samples as paired.

## 4. Completed rank-one event results

Intervals below are independent paired multinomial bootstrap percentile intervals, using 100,000 draws. They describe Monte Carlo uncertainty for the finite-dimensional two-point interpolation; they do not include uncertainty in an asymptotic extrapolation or solver systematic error.

| d | n | q(mu) | q(d²/4) | b_2 | 95% interval for b_2 | s_2 | 95% interval for s_2 |
|---|---:|---:|---:|---:|---|---:|---|
| 8 | 1500 | 0.5787 | 0.7733 | 0.0900 | [0.0585, 0.1253] | 0.4534 | [0.4097, 0.5050] |
| 12 | 1500 | 0.4780 | 0.6813 | -0.0262 | [-0.0548, 0.0039] | 0.4747 | [0.4299, 0.5278] |
| 16 | 1500 | 0.4427 | 0.6447 | -0.0700 | [-0.0985, -0.0403] | 0.4853 | [0.4390, 0.5394] |
| 24 | 1000 | 0.3860 | 0.6400 | -0.1118 | [-0.1390, -0.0841] | 0.3857 | [0.3469, 0.4321] |
| 32 | 1000 | 0.3790 | 0.6110 | -0.1305 | [-0.1607, -0.1003] | 0.4237 | [0.3791, 0.4785] |
| 40 | 600 | 0.3800 | 0.5967 | -0.1388 | [-0.1813, -0.0968] | 0.4544 | [0.3918, 0.5342] |
| 48 | 400 | 0.3750 | 0.5950 | -0.1425 | [-0.1942, -0.0915] | 0.4472 | [0.3729, 0.5480] |
| 64 | 200 | 0.3800 | 0.5850 | -0.1468 | [-0.2278, -0.0687] | 0.4806 | [0.3719, 0.6590] |

At dimension 64, the two-sided exact binomial test of `q(mu)=1/2` has p approximately 0.000845. The corresponding test of `q(d²/4)=1/2` has p approximately 0.0194. These directly concern finite-dimensional probabilities. For a symmetric normal location profile, `b=0` forces the first probability to be 1/2 for any width, and `b=-1/4` forces the second to be 1/2 for any width. The observed probabilities therefore locate the finite-dimensional center between those two candidate endpoints, within Monte Carlo error.

A limiting statement does not force exact equality at finite dimension. In particular, the Haar model itself has a highly significant positive finite-dimensional two-point location at dimension 8 despite its known limiting location zero. This gives a concrete warning against interpreting a finite rejection of zero as a rejection of a zero limiting center.

### Width evidence, without overstatement

At dimension 64 alone, a paired multinomial likelihood-ratio comparison of fixed width sigma against free width, with location free in both models, gives a nominal p approximately 0.144. Its profile-likelihood interval for width is [0.370, 0.647], consistent with the bootstrap interval.

A pooled finite-dimensional calculation can be more sensitive, but adds an assumption. If the widths at dimensions 32, 40, 48, and 64 are constrained to a common value while each location is free, the multinomial MLE gives width 0.4408 and profile interval [0.4075, 0.4783], with nominal p approximately 0.0049 against sigma. Permitting separate widths instead gives an omnibus fixed-sigma comparison with p approximately 0.063. Starting the common-width pooling at dimension 24 changes the nominal p to approximately 0.035. These cutoffs were examined for sensitivity after seeing the data; they are not a prespecified confirmatory test.

The fair description is a finite-dimensional broadening signal that depends on pooling assumptions, with insufficient high-dimensional precision to determine the limiting width. Neither “the widths are equal” nor “the limiting width differs” is established.

A scalar drift calculation at one state cannot settle width universality. For example, if a prospective profile is `q(alpha)=Phi(g(alpha)/sigma)` and `g(alpha_*)=0`, its local width at the midpoint is `sigma/g'(alpha_*)`. Knowing the drift value at one state does not determine this derivative. Thus an observation such as `c_field -> 0` at a selected state must not be promoted to an unchanged limiting width without a further argument controlling state dependence.

## 5. The threshold distributions provide a useful shape check

The maximum feasible prefix `N` determines the whole empirical fitting curve through `q(m)=P(N>=m)`. The following statistics use only the prespecified threshold cohorts and the exact Haar expectation as the location reference.

| d | n_N | b_N | SE(b_N) | SD(N)/d | 95% bootstrap interval for SD/d | Sample skewness |
|---|---:|---:|---:|---:|---|---:|
| 16 | 500 | -0.1658 | 0.0216 | 0.4828 | [0.4537, 0.5100] | 0.0004 |
| 24 | 400 | -0.1305 | 0.0226 | 0.4514 | [0.4186, 0.4836] | 0.0180 |
| 32 | 300 | -0.1253 | 0.0236 | 0.4090 | [0.3774, 0.4387] | 0.0218 |
| 40 | 150 | -0.1535 | 0.0361 | 0.4425 | [0.3862, 0.4953] | -0.0832 |

The normal widths calculated from the empirical 10th-to-90th percentile span are respectively 0.488, 0.439, 0.415, and 0.439. They are close to the standard-deviation widths. The threshold distributions at these dimensions are therefore reasonably compatible with a shifted normal as a finite-dimensional description. The samples are not sufficiently informative to prove Gaussian shape, control far tails, or establish a limiting distribution.

A check accounting for both parameter fitting and the integer lattice used the maximum discrepancy between the empirical integer CDF and the fitted rounded-normal CDF. The observed discrepancies were 0.0166, 0.0337, 0.0299, and 0.0581. Parametric bootstrap samples were rounded to integers and had their mean and SD refitted before recomputing the same discrepancy. The resulting tail fractions were approximately 0.842, 0.167, 0.522, and 0.140. These are exploratory fitted-model diagnostics, not ordinary Kolmogorov–Smirnov p-values with fixed parameters.

For a direct location comparison, the two event probabilities were recomputed on exactly these threshold cohorts. The differences

`b_2 - [(mean(N)-mu+1/2)/d]`

were 0.0058, -0.0078, -0.0100, and -0.0075. Every corresponding paired-bootstrap 95% interval contained zero. Hence the apparent differences between some full-cohort two-probability locations and threshold means largely disappear after the continuity correction and cohort matching.

One local width comparison at dimension 24 gave `s_2-SD(N)/d=-0.0796`, with paired interval [-0.132, -0.011]. This single exploratory discrepancy suggests caution about treating a local two-probability slope as identical to the whole-distribution SD. It is not stable across dimensions and does not establish a changed limiting shape.

## 6. Extrapolation is model dependent

For illustration only, weighted regressions used the marginal delta variances of the finite-dimensional `b_2` estimates, with independent dimensions. They are not a substitute for a justified finite-size expansion.

| Dimensions used | Assumed correction form | Fitted limiting intercept | Conditional standard error |
|---|---|---:|---:|
| 16–64 | `b_inf+c/d` | -0.184 | 0.021 |
| 16–64 | `b_inf+c/sqrt(d)` | -0.251 | 0.039 |
| 16–64 | `b_inf+c/d+c2/d²` | -0.161 | 0.064 |
| 24–64 | `b_inf+c/d+c2/d²` | -0.148 | 0.131 |

The first two models fit the observed finite-dimensional points very well but disagree materially on the extrapolated intercept. The conditional standard errors omit uncertainty over which correction law, dimension cutoff, and functional form are justified.

There is an even more direct demonstration of the limitation. Fixing `b_inf=0` and fitting `c/d+c2/d²` to dimensions 16–64 gives coefficients approximately -7.51 and 104.2, with weighted residual sum of squares 6.38 on four residual degrees of freedom. Starting at dimension 24 gives residual sum of squares 1.28 on three degrees of freedom. These are acceptable fits to the observed points. Conversely, fixing `b_inf=-1/4` with a `1/sqrt(d)` correction also fits dimensions 16–64 well.

Neither construction should be promoted to a physical or geometric theory. Their purpose is to demonstrate that finite significance and a visually stable negative displacement do not identify the limit without restrictions on convergence. The simpler one-term returns to zero fit poorly over the wider dimension range, so the experiment does provide substantive qualitative evidence in favor of a persistent negative displacement. It does not supply a rigorous or statistically model-free exclusion of zero in the limit.

## 7. What the original WP01 report supports

The original JSON contains summaries and references to unavailable code/data paths. Its raw sample labels, exact covariances, stopping behavior, and solver implementation cannot be independently reconstructed from those summaries. The new experiment reproduces the central event-probability finding closely: at dimension 32, the original reports `q_R(mu)=0.380`, while the new experiment gives 0.379.

The report's negative finite mean-margin difference is well supported by its own reported standard errors and is qualitatively reproduced. The stronger extrapolation was too confident for three reasons.

First, its text treats mean-margin, fixed-width probit, and threshold-mean differences as alternative definitions of the same finite-dimensional center. They need not agree, and their differences are visible in the supplied summaries. At dimension 32, the original values are approximately -0.198 for the mean-margin difference, -0.141 for the fixed-width probit `R-H` difference, and -0.153 for the rank-one threshold mean calibrated against the **exact** Haar mean. Those are different estimands.

Second, calibrating the reported rank-one sequential means to `E N_H=mu+1/2` gives:

| d | Original rank-one threshold displacement relative to exact Haar mean | Reported SE |
|---|---:|---:|
| 8 | -0.0481 | 0.00995 |
| 12 | -0.1123 | 0.01075 |
| 16 | -0.1552 | 0.01222 |
| 24 | -0.1484 | 0.01645 |
| 32 | -0.1534 | 0.02150 |

Those sequential statistics do not exhibit a continued increase in magnitude after dimension 16. The extrapolation toward -1/4 was driven more strongly by the mean-margin statistic and the chosen correction form. A plausible heuristic range is not a confidence interval for a universal constant.

Third, an approximately alpha-independent shift of the **mean** margin is insufficient to conclude that the correction is purely a profile translation. A normal profile's width controls how a probability changes under a location shift; imposing the Haar width can turn width differences into apparent alpha-dependent center differences. In the original dimension-24 summaries, the fixed-width probability-derived locations at alpha -1, 0, and 1 are approximately +0.021, -0.103, and -0.250. Tail probabilities have greater sampling and approximation sensitivity, but these values plainly do not justify equating all finite-dimensional location summaries by definition.

Consequently, “zero is excluded at each tested dimension for this mean-margin difference” is a legitimate finite-dimensional statement if tied to that statistic. “The limiting center is excluded at the 10^-9 level” would not follow. The original report already labels extrapolation heuristic in parts; its more categorical statements about the target and the identity of the centering statistics should be weakened to match that qualification.

## 8. Useful next experiments and approximate power

The main remaining limitation is dimension and convergence control, not merely proving that a fixed moderate-dimensional curve differs from the asymptotic candidate. More repetitions at dimension 64 can improve finite-dimensional precision but cannot establish the limit on their own.

A useful next design would fix a geometric range of larger dimensions before reading outcomes, retain an overlap dimension for reproducibility, and collect several well-separated critical-window probabilities on the same streams. For example, an alpha grid spanning roughly -0.4 to 0.7 would cover much more of a putative profile centered near alpha 0.15 with width around 0.4 than the present grid `{0,1/4}`. Exact effective alphas after rounding `m` should be used. A threshold `N` cohort is especially valuable because it supplies the whole empirical curve and permits direct checks of location, width, skewness, and tail behavior.

Approximate design calculations below assume independent streams and a roughly normal finite-dimensional profile. They describe power or precision for **finite-dimensional parameters**, not power to prove a limiting statement.

| Design | Approximate independent streams needed | Target |
|---|---:|---|
| Current close pair of probabilities, parameters near the observed d64 fit | 1300 | 95% location half-width about 0.03 |
| Same close pair | 4000 | 95% width half-width about 0.03 |
| Same close pair | 2900 | About 80% power for a finite width difference 0.05, at two-sided 5% level |
| Two nested probabilities near the 10th and 90th percentiles, width near sigma | 525 | 95% width half-width about 0.03 |
| Same wider pair | 385 | About 80% power for a finite width difference 0.05 |
| Full threshold samples, approximately normal width near sigma | 665 | 95% mean-location half-width about 0.03 |
| Full threshold samples, approximately normal width near sigma | 330 | 95% width half-width about 0.03 |

The full-threshold calculation uses `SE(mean(N)/d)≈s/sqrt(n)` and `SE(SD(N)/d)≈s/sqrt(2n)`. The two-event calculations use the paired multinomial covariance above. The apparently large gain from a wider pair arises because the present two alphas are only 0.25 apart, making a width estimate a ratio involving a relatively short probit difference. Full-threshold samples generally cost more SDP solves per stream; allocation should compare that computational cost with the information gained.

For context, if the two fully specified finite profiles were already `b=0` and `b=-1/4` with width sigma and no finite-size corrections, approximately 35–40 labels at `alpha=0` would give 80% power to distinguish their probabilities 0.5 and 0.263 by a two-sided binomial test. The fact that the scientific question remains open despite hundreds or thousands of replicates is precisely because the asymptotic candidates do not specify the finite-dimensional correction.

Use the exact Haar mean for threshold-mean calibration instead of subtracting an independent noisy Haar sample mean. Haar samples remain useful for testing the numerical pipeline and comparing distributional shape. Prespecify the dimension sequence, replicate counts, profile grid, stopping rule, and any extrapolation family; retain independent validation dimensions after choosing a correction model. A useful theoretical advance would provide a bound on the finite-dimensional remainder or a justified correction exponent, because that would turn the present qualitative evidence into a meaningful quantitative test of the limiting center.

## Suggested conclusion for the parent report

> The independent simulations reproduce a negative finite-dimensional rank-one displacement and show that identifying it with a mean-margin difference can be misleading. At dimension 64, two paired event probabilities yield a finite profile location of about -0.147, with substantial uncertainty, and do not resolve the limiting width. The data make a persistent negative correction plausible, but they do not determine a universal constant or formally refute a zero limiting center. The original extrapolation should therefore be presented as a hypothesis supported by finite-dimensional evidence, with center, width, and convergence rate left as separate questions.

## Reproduction notes

All original-summary figures above come from `upload/ellipsoid_clt_answer_WP01_centering_calculation.json`. Fresh data come from `tmp/ellipsoid_clt/independent_numerics/raw_records.jsonl`, and cohort sizes from `experiment_plan.json`. The paired-profile formula was independently checked against `analyze_experiment.py`. The additional shape checks resampled whole threshold observations; the cohort-matched comparisons used the same resampled observations for threshold and event statistics. Extrapolation regressions used independent dimensions and did not multiply the sample size by the number of SDP solves or fixed `m` values. No additional numerical ellipsoid-solving work was performed for this audit.

## Completion update — 2026-12-08, 16:18 UTC

The earlier audit and its inferential conclusions above are preserved as a record of the completed-data analysis at that time. **The earlier exclusion of the incomplete Haar-64 cell no longer applies to the final baseline table.** The original baseline finished at 16:14:08 UTC according to `baseline_completion.json`; an independent raw-record pass at 16:17:54 UTC verifies all 16 baseline `(d, ensemble)` cells and all 15,400 planned streams are now complete.

Every baseline cell contains exactly replicate IDs `0,...,n-1`, and every threshold cohort exactly matches `0,...,n_seq-1`. There are no missing or extra baseline IDs, duplicate record keys, error records, or partial JSON lines in that pass. The current baseline plan still has SHA256 `1a1c95a07a5f496de10afce574a81b4b7730fdec0aaa05c2dd83b6bf3e0dce72`, matching both the original recorded plan hash and the completion record. The independent pass filters to the baseline `R/H` ensembles and dimensions, so appending angular auxiliary records does not enlarge baseline sample counts.

The completed dimension-64 event counts and independently recomputed **marginal Wilson 95% intervals** are:

| Ensemble | m | Successes / streams | Fitting probability | Wilson 95% interval |
|---|---:|---:|---:|---|
| Rank-one R | mu = 1040 | 76 / 200 | 0.380 | [0.3156, 0.4489] |
| Haar H | mu = 1040 | 100 / 200 | 0.500 | [0.4314, 0.5686] |
| Rank-one R | d²/4 = 1024 | 117 / 200 | 0.585 | [0.5157, 0.6511] |
| Haar H | d²/4 = 1024 | 147 / 200 | 0.735 | [0.6698, 0.7913] |

For `qhat=k/n` and `z=Phi^{-1}(0.975)`, these use center `(qhat+z²/(2n))/(1+z²/n)` and half-width `z*sqrt(qhat*(1-qhat)/n+z²/(4n²))/(1+z²/n)`. They are intervals for each probability separately; joint inference on center and width continues to require the paired covariance and joint-event bootstrap described above. These completed Haar counts do not change the rank-one values, the previously reported extrapolation sensitivity, or the distinction between finite-dimensional displacement and an asymptotic center.

A separate follow-on dimension-96 rank-one batch was declared at 16:17:06 UTC with 60 new streams, IDs 0–59, only `alpha=0` (`m=2328`), and an explicit full-batch completion rule. Its timing pilot is excluded from inference, and the declaration states zero fresh outcomes had been observed when the count was fixed. It is not complete at this update and contributes no estimate to this audit. If incorporated later, it can provide a binomial probability and uncertainty at one alpha; it cannot identify a two-parameter location/width fit.
