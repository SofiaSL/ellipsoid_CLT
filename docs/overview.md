# Lean dependencies of the Gaussian ellipsoid CLT

The [public solution](../solution.lean) applies
`EllipsoidFitting.CriticalCLT.ellipsoid_threshold_CLT`. The theorem takes
no hypotheses. This page follows its dependencies from the conclusion
back to the estimates used in the proof.

| Step | Lean source | Role |
|---|---|---|
| Weak convergence | [`ellipsoid_threshold_CLT`](../Ellipsoid/CLT.lean) | Convert the prefix CDF to a Gaussian law and scale by the standard deviation. |
| Exact upper tails | [`tail_lastFit`](../Ellipsoid/CLT/threshold.lean) | Identify each tail within the cloud with the probability of a fit. |
| Fitting profile | [`shiftedFitProfile`](../Ellipsoid/CLT/rank_one_upper.lean) | Combine the surplus law, completion and exclusion (Proposition 1.2). |
| Surplus law | [`pilotLaw`](../Ellipsoid/CLT/rank_one_lower.lean) | Track the statistical dimension after exposing the first $j$ rows (Proposition 7.2). |
| Completion | [`pilotCompletion`](../Ellipsoid/CLT/rank_one_lower.lean) | Supply a fitting witness on a surplus (Proposition 2.7). |
| Exclusion | [`pilotExclusion`](../Ellipsoid/CLT/rank_one_upper.lean) | Rule out unrestricted fits on a deficit (Proposition 2.10). |

## How the reductions fit together

The [machinascript](../research/manuscript/machinascript.pdf) gives the
mathematical proof. The [TeX](../research/manuscript/machinascript.tex)
and [symbolic checks](../research/manuscript/check_sections.py) accompany it.
The section and result numbers below refer to it. Each subsection of its
Sections 2–7 corresponds to one page of the earlier
[43-page draft](../research/manuscript/sections.pdf), and equations (1)–(28)
keep their numbers. The links identify the
Lean results used in the proof and the hypotheses under which they apply.

| Machinascript | Reduction used by the Lean proof |
|---|---|
| §2.3–2.5, Proposition 2.4 | [Average coefficients](../Ellipsoid/Library/support_bins.lean) inside finite bins by Birkhoff's theorem. Count profiles by multiplicities and sums. The [same bound on the design](../Ellipsoid/CLT/support_mesh.lean) controls rounding. |
| §2.6, Lemma 2.8 | A fit has one level for all weights. The [chord from the opposite slice](../Ellipsoid/CLT/offset_directional.lean) violates the score bound at zero or twice the step. Apply this to the two signs. |
| §3.1–3.5, Lemmas 3.1–3.9 | [Pair the two rays](../Ellipsoid/CLT/level_inversion.lean) before averaging. The [exposed rows](../Ellipsoid/CLT/row_comparison.lean) use the general fixed-level estimate at level four. Frequency zero gives the mean loss. |
| §3.6–3.7, Lemmas 3.11–3.12 | [Integrate each monomial](../Ellipsoid/CLT/fourier_correction.lean) and evaluate the [surviving mixed traces](../Ellipsoid/CLT/mixed_scalar.lean). The [finite rectangle estimate](../Ellipsoid/CLT/level_contour.lean) transfers the calculation back to the actual probes. |
| §4.5–4.6, Lemma 4.12 | Scale two projections so they contribute equal trace. The [midpoint](../Ellipsoid/CLT/joint_projection.lean) belongs to the middle cone. [Three ordinary width bounds](../Ellipsoid/CLT/joint_distance.lean) then control the distance between the projections. |
| §4.7–4.8, Proposition 4.15 | [Capped rows](../Ellipsoid/CLT/level_late.lean) and [uncapped rows](../Ellipsoid/CLT/level_free_late.lean) supply the same [radius-weighted trace conditions](../Ellipsoid/CLT/late_polynomial.lean). |
| §5.1–5.6, Proposition 5.1 | Compare [mean support under two invariant laws](../Ellipsoid/CLT/spectral_support.lean) in either direction. Completion and exclusion each apply the [same inward estimate](../Ellipsoid/CLT/inward.lean). |
| §6.3–6.6, Theorem 6.12 | [One escape estimate](../Ellipsoid/CLT/offset_loss.lean) accepts a reference radius. The [exposed rows](../Ellipsoid/CLT/offset_pilot.lean) use $d/2$ and [general directions](../Ellipsoid/CLT/offset_general.lean) use $\sqrt j$. |
| §6.3, §6.10, Proposition 6.7 | [Interpolate all rows together](../Ellipsoid/CLT/offset_rows.lean). Both the escape loss and the smoothed separator use [the same comparison](../Ellipsoid/CLT/offset_rank_one.lean) and [Gibbs moment bounds](../Ellipsoid/CLT/offset_gibbs_bounds.lean). |
| §6.12, Lemma 6.31 | Use the [second moment of one row](../Ellipsoid/CLT/score_moment.lean) and its exact mean. [Independence](../Ellipsoid/CLT/score_budget.lean) controls the drift of the sum for every sample size. |
| §7.1, Proposition 7.2 | [Bound the fitting probability](../Ellipsoid/CLT/sections.lean) from both sides at fixed positive tolerance, then use continuity. The [integer cutoff](../Ellipsoid/CLT/threshold.lean) requires only prefixes in the sampled cloud. |

## What cancels in the row calculation

Write $p$ for the length of the projection divided by $d$ and $s=pt$.
The polynomial correction is $W_a=R+P_a^2/2$. Its signed integral
$\mathcal L W_a$ has a simple rule on monomials. For $j+k$ even and
$q=(k-j+2)/2$, the value on $z^j s^k$ is $k!/(2^q q!)$ for $q\ge 0$
and zero otherwise. In particular $z^4$ and $z^6$ have zero weight.
This removes the fourth projection moment and the square of the third
projection moment from the full integral.

[Equation (9)](../Ellipsoid/CLT/mixed_scalar.lean) of Lemma 3.12 is exact in Lean.
It keeps the deviations of the probe moments from the semicircle values.
On the event defined by `ContourData`, the [frequency tail](../Ellipsoid/CLT/fourier_frequency.lean),
[ray tail](../Ellipsoid/CLT/fourier_tail.lean) and
[coefficient bounds](../Ellipsoid/CLT/mixed_envelope.lean) give
$$
\left|\mathrm{scalarGap}-\frac{\mathcal L W_a-\mathfrak d(a)}{d}\right|\le d^{-4}
$$
for $d\ge 10^6$ and $|a|+4\le\log d$. The event also requires
$\log d\ge 64000$.

The [averaging argument](../Ellipsoid/CLT/level_probe_average.lean)
allows cancellation between probes. Its `weightedMean_of_traces` theorem
takes a bound on one complex expectation over the good event. The CLT
uses `weightedMean_scalar` on the finite rectangle. Early and middle
rows supply this bound by uniform estimates. Late rows use the
[scalar calculation](../Ellipsoid/CLT/late_scalar.lean) on each good probe.
The small-radius hypothesis only controls the two cubic direction traces
after multiplication by the radius scale. No separate late-row bound
on the fourth direction moment appears in `Control`.

## One finite game for both orders of play

The [finite comparison](../Ellipsoid/CLT/separator_transfer.lean)
takes a pair of strategies $(i,j)$ to a matrix $X_{ij}$, a vector
$y_{ij}$ and a constant $w_{ij}$. Its payoff against the row array $B$ is
$$
w_{ij}+\sum_r y_{ij,r}\langle B_r,X_{ij}\rangle.
$$
Let $V(B)$ be the minimum over $i$ of the maximum over $j$. To minimize
over matrices, choose $X_{ij}=X_i$ and $y_{ij}=y_j$. To minimize over
vectors, choose $X_{ij}=X_j$ and $y_{ij}=y_i$. In either case
$w_{ij}=y_{ij}\cdot z$ incorporates a fixed shift $z$.

For nonempty finite strategy sets with $N$ pairs, at most $d^2$ rows,
symmetric matrices of operator norm at most $K/\sqrt d$, and
$\|y_{ij}\|_2\le 1$, $\|y_{ij}\|_\infty\le b$, equation (24) of Section 6.3 becomes
$$
|\mathbb E V(A)-\mathbb E V(\Gamma)|\le
\frac{\log N}{\beta}+5952\,\frac{\beta^2 b K^3}{\sqrt d},\qquad \beta>0.
$$
The [one-sided smoothing inequalities](../Ellipsoid/CLT/game_discrete.lean)
charge the entropy term once. The [third derivatives](../Ellipsoid/CLT/game_derivatives.lean)
are controlled by averaging cubed coordinates over both players.
[Summing over the rows](../Ellipsoid/CLT/game_rows.lean) then costs at
most $b$ for the coordinate factor.

The CLT separator uses the smooth comparison directly. The escape
argument uses the same simultaneous interpolation with its shifted
bounded loss and frame construction. Deriving the sharper logarithmic
bounds of the manuscript from the reversed game remains separate work.

## Scope of the Lean proof

All three columns start at
`EllipsoidFittingChallenge.ellipsoid_threshold_CLT` in `solution.lean`.
They exclude Lean and Mathlib. The middle column records the standalone
proof before the scalar and geometric changes.

| Project source | Original at `4de4dfe` | Previous standalone | Current |
|---|---:|---:|---:|
| Imported modules, including the solution | 2,136 | 490 | 497 |
| All lines in those modules | 743,640 | 81,846 | 82,727 |
| Declarations reached through types and proof terms | 8,909 | 8,747 | 8,831 |
| Distinct lines covered by those declarations | 68,058 | 66,805 | 67,271 |

Most of the drop from the original file count comes from isolating the
needed lemmas from larger files. The last row counts each line in a
declaration range once per file. It skips constants without a range
and excludes surrounding context. The [audit](../scripts/check_axioms.lean)
also checks which branches use the shared arguments.

The current solution has 62,152 lines under `Ellipsoid/CLT.lean` and
`Ellipsoid/CLT/`, 20,500 under `Ellipsoid/Library/`, and 75 in
`main.lean` and `solution.lean`. The shared estimates remove separate
late polynomial calculations. The general integral, tail estimates and
finite game add more source lines than those deletions save.

## The law of the dimension surplus

The [initial energy CLT](../Ellipsoid/CLT/goe_limit.lean) uses
[Gaussian interpolation](../Ellipsoid/CLT/gaussian_covariance.lean)
and [mixed traces](../Ellipsoid/CLT/goe_words.lean).
[Fourier inversion](../Ellipsoid/CLT/fourier_correction.lean)
and [integration of the polynomial correction](../Ellipsoid/CLT/coefficient.lean)
determine the drift per row. The proof controls the accumulated errors by
[stopping](../Ellipsoid/CLT/adaptive.lean) and
[summation](../Ellipsoid/CLT/summation.lean).
[Concentration](../Ellipsoid/CLT/pilot_concentration.lean)
transfers the resulting law to statistical dimension, as in Proposition 7.2.

## Completing a fit

A [separator](../Ellipsoid/CLT/separator_complete.lean) for failure
would yield weights on the reserved rows (Proposition 6.28). A
[Gaussian comparison](../Ellipsoid/CLT/separator_primal_width.lean),
[transfer to rank-one samples](../Ellipsoid/CLT/separator_transfer.lean)
and [sampling](../Ellipsoid/CLT/sampling.lean) control those weights.
The [support estimate](../Ellipsoid/CLT/support_bridge.lean)
then produces a witness incompatible with separation.

## Excluding a fit

The [coupling](../Ellipsoid/CLT/joint_coupling.lean) compares the
dimensions of two sections at different trace levels on the same sample
(Proposition 4.11). The
[stopping argument](../Ellipsoid/CLT/joint_stop.lean) charges a
failed history only once. Applied to the nonnegative increase in dimension
when the cap is removed, it gives
[`Level.Joint.uncap`](../Ellipsoid/CLT/joint_uncap.lean) (Proposition 4.15).
[Shifted Gaussian energies](../Ellipsoid/CLT/level_free_simultaneous.lean)
bound the support of the unrestricted section. The
[score estimate](../Ellipsoid/CLT/score_reduction.lean) and
[directional test](../Ellipsoid/CLT/offset_directional.lean)
apply to every possible fitting witness.

[Read the mathematical argument](critical-clt.md) ·
[Inspect the dependency graph](https://sofia.lc/blog/ellipsoid_blueprint/) · [Verify locally](building.md)
