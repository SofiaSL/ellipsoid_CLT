# Lean dependencies of the Gaussian ellipsoid CLT

The [public solution](../solution.lean) applies
`EllipsoidFitting.CriticalCLT.ellipsoid_threshold_CLT`. The theorem takes
no hypotheses. This page follows its dependencies from the conclusion
back to the estimates used in the proof. The threshold in Lean's finite
sample [agrees almost surely](results.md) with the threshold of the
infinite Gaussian sequence.

| Step | Lean source | Role |
|---|---|---|
| Weak convergence | [`ellipsoid_threshold_CLT`](../Ellipsoid/CLT.lean) | Convert the CDF of the fitting threshold to a Gaussian law and scale by the standard deviation (Theorem 1.1). |
| Exact upper tails | [`tail_lastFit`](../Ellipsoid/CLT/threshold.lean) | Identify each tail within the cloud with the probability of a fit. |
| Fitting profile | [`shiftedFitProfile`](../Ellipsoid/CLT/rank_one_upper.lean) | Combine the surplus law, completion and exclusion (Propositions 1.2, 2.6 and 2.9). |
| Surplus law | [`pilotLaw`](../Ellipsoid/CLT/rank_one_lower.lean) | Track the statistical dimension after exposing the first $m_0=m-r$ rows (Proposition 1.2). |
| Completion | [`pilotCompletion`](../Ellipsoid/CLT/rank_one_lower.lean) | Supply a fitting witness on a surplus (Proposition 2.6). |
| Exclusion | [`pilotExclusion`](../Ellipsoid/CLT/rank_one_upper.lean) | Rule out unrestricted fits on a deficit (Proposition 2.9). |

## How the reductions fit together

The [machinascript](../ellipsoid_blueprint/machinascript.pdf) gives the
mathematical proof. The [TeX](../ellipsoid_blueprint/machinascript.tex)
and [symbolic checks](../ellipsoid_blueprint/check_sections.py) accompany it.
Section and result numbers below follow the machinascript. Each link
identifies a Lean result used for the corresponding step. Several
declarations can support one statement. Some prove a variant under
different hypotheses.

The machinascript uses $\kappa=352/(225\pi^2)$ and
$m=d^2/4+(1/4-\kappa)d-xd+o(d)$. Positive $x$ means fewer rows.
Lean calls the coefficient `kappaT` and the quantity
$d^2/4+(1/4-\kappa)d$ [`sectionCenter`](../Ellipsoid/CLT/sections.lean).
The [auxiliary constants](../Ellipsoid/CLT/profile.lean) `kappa` and
`center` use a different origin for the sample count. Lean’s `CriticalScale`
takes $m=\mathrm{center}(d)-\alpha d+o(d)$. By `sectionCenter_eq`,

$$
\mathrm{sectionCenter}(d)=\mathrm{center}(d)+\mathrm{sectionShift}\cdot d,
\qquad x=\alpha+\mathrm{sectionShift}.
$$

Thus Lean’s `sectionProfile α` is $\Phi(x/\sigma)$. Its `pilotLaw` gives
the limiting upper tail $\Phi((x-\varepsilon)/\sigma)$ at every real
threshold $\varepsilon$ for the dimension surplus $Z_d$.

| Machinascript | Reduction used by the Lean proof |
|---|---|
| §§2.3–2.5, Proposition 2.4 | [Average coefficients](../Ellipsoid/Library/support_bins.lean) inside finite bins by Birkhoff's theorem. Count profiles by multiplicities and sums. The [same bound on the design](../Ellipsoid/CLT/support_mesh.lean) controls rounding. |
| §2.6, Lemma 2.7 | A fit has one level for all weights. The [chord from the opposite slice](../Ellipsoid/CLT/offset_directional.lean) violates the score bound at zero or twice the step. Apply this to the two signs. |
| §3.3, Proposition 3.5 | [Interpolate all rows together](../Ellipsoid/CLT/offset_rows.lean). Both the escape loss and the smoothed separator use [the same comparison](../Ellipsoid/CLT/offset_rank_one.lean) and [Gibbs moment bounds](../Ellipsoid/CLT/offset_gibbs_bounds.lean). |
| §§3.5–3.6, Corollary 3.11 and Theorem 3.12 | [One escape estimate](../Ellipsoid/CLT/offset_loss.lean) accepts a reference radius. The [exposed rows](../Ellipsoid/CLT/offset_pilot.lean) use $d/2$ and [general directions](../Ellipsoid/CLT/offset_general.lean) use $\sqrt j$ for $j$ equations in Lean. |
| §3.7, Proposition 3.14 | [Annihilate the head](../Ellipsoid/CLT/light_width_base.lean), [detect any light tail](../Ellipsoid/CLT/light_uniform.lean) and [split the weights](../Ellipsoid/Library/tighter/lower_exactifier.lean) to bound their pairing with a test vector. |
| §3.8, Proposition 3.16 | [Correct sparse constraints](../Ellipsoid/CLT/separator_correction.lean) and [condition on those rows](../Ellipsoid/CLT/separator_heads.lean) to obtain a margin against exceptional weights. |
| §3.9, Proposition 3.18 | [Control the mass of large weights](../Ellipsoid/CLT/separator_complete.lean), then [sample the reserved block](../Ellipsoid/CLT/sampling.lean). |
| §§4.1–4.5, Lemma 4.1 and Proposition 4.4 | [Pair the two rays](../Ellipsoid/CLT/level_inversion.lean) before averaging. The [exposed rows](../Ellipsoid/CLT/row_comparison.lean) use the general fixed-level estimate at level four. Frequency zero gives the mean loss. |
| §§4.5–4.7, Lemmas 4.9 and 4.10 | [Integrate each monomial](../Ellipsoid/CLT/fourier_correction.lean) and evaluate the [surviving mixed traces](../Ellipsoid/CLT/mixed_scalar.lean). The [finite rectangle estimate](../Ellipsoid/CLT/level_contour.lean) transfers the calculation back to the actual probes. |
| §5.8, Proposition 5.17 | Scale two projections so they contribute equal trace. The [midpoint](../Ellipsoid/CLT/joint_projection.lean) belongs to the middle cone. [Three ordinary width bounds](../Ellipsoid/CLT/joint_distance.lean) then control the distance between the projections. |
| §5.9, Proposition 5.18 | [Capped rows](../Ellipsoid/CLT/level_late.lean) and [uncapped rows](../Ellipsoid/CLT/level_free_late.lean) supply the same [radius-weighted trace conditions](../Ellipsoid/CLT/late_polynomial.lean). |
| §§6.1–6.5, Proposition 6.1 | Compare [mean support under two invariant laws](../Ellipsoid/CLT/spectral_support.lean) in either direction. Completion and exclusion each apply the [same inward estimate](../Ellipsoid/CLT/inward.lean). |
| §6.5, Corollary 6.7 | Use the [second moment of one row](../Ellipsoid/CLT/score_moment.lean) and its exact mean. [Independence](../Ellipsoid/CLT/score_budget.lean) controls the drift of the sum for every sample size. |
| §7.1, proof of Proposition 1.2 | [Transfer the fluctuation law](../Ellipsoid/CLT/pilot_concentration.lean) from projection energy to conditional mean. |
| Theorem 1.1 from Propositions 1.2, 2.6 and 2.9 | [Bound the fitting probability](../Ellipsoid/CLT/sections.lean) from both sides at fixed positive tolerance, then use continuity. The [integer cutoff](../Ellipsoid/CLT/threshold.lean) only uses sample sizes within the original cloud. |

## What cancels in the row calculation

Write $p$ for the length of the projection divided by $d$ and $s=pt$.
The polynomial correction is $\mathcal W_a(z,s)=P_4+P_{3,a}^2/2$ after
substituting $t=s/p$. Lemma 4.9 replaces it by the model polynomial
$z^2 F_a$, cancels $z^2$ and computes a Gaussian expectation. Lemma 4.10
and Corollary 4.11 bound the coefficient error for the late cuts.

Lean instead evaluates the signed integral $\mathcal L\mathcal W_a$
on monomials. For $j+k$ even and
$q=(k-j+2)/2$, the value on $z^j s^k$ is $k!/(2^q q!)$ for $q\ge 0$
and zero otherwise. In particular $z^4$ and $z^6$ have zero weight.
This removes the fourth projection moment and the square of the third
projection moment from the full integral.

The [mixed trace calculation](../Ellipsoid/CLT/mixed_scalar.lean) is exact in Lean.
It keeps the deviations of the probe moments from the semicircle values.
On the event defined by `ContourData`, the [frequency tail](../Ellipsoid/CLT/fourier_frequency.lean),
[ray tail](../Ellipsoid/CLT/fourier_tail.lean) and
[coefficient bounds](../Ellipsoid/CLT/mixed_envelope.lean) give
$$
\left|\mathrm{scalarGap}-\frac{\mathcal L\mathcal W_a-\mathfrak d(a)}{d}\right|\le d^{-4}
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
$y_{ij}$ and a constant $w_{ij}$. Its payoff against a measurement map
$\mathcal B$ with rows $B_r$ is
$$
w_{ij}+\sum_r y_{ij,r}\langle B_r,X_{ij}\rangle.
$$
Let $\mathsf v(\mathcal B)$ be the minimum over $i$ of the maximum over $j$. To minimize
over matrices, choose $X_{ij}=X_i$ and $y_{ij}=y_j$. To minimize over
vectors, choose $X_{ij}=X_j$ and $y_{ij}=y_i$. In either case
$w_{ij}=y_{ij}\cdot\eta$ incorporates a fixed shift $\eta$.

For nonempty finite strategy sets with $N$ pairs, at most $d^2$ rows,
symmetric matrices of operator norm at most $\Lambda/\sqrt d$, and
$\|y_{ij}\|_2\le 1$, $\|y_{ij}\|_\infty\le b$, the bound in Proposition 3.5 becomes
$$
|\mathbb E\mathsf v(\mathcal A)-\mathbb E\mathsf v(\mathcal G)|\le
\frac{\log N}{\lambda}+5952\,\frac{\lambda^2 b\Lambda^3}{\sqrt d},\qquad \lambda>0.
$$
Here $\mathcal A$ uses centered rank-one rows and
$(\mathcal G X)_i=\operatorname{tr}(\Gamma_i X)$ for independent
[GOE matrices](critical-clt.md) $\Gamma_i$. Lean’s [`finite_comparison`](../Ellipsoid/CLT/separator_transfer.lean)
uses $K,\varepsilon,\beta$ for $\Lambda,b,\lambda$, respectively.
The [one-sided smoothing inequalities](../Ellipsoid/CLT/game_discrete.lean)
charge the entropy term once. The [third derivatives](../Ellipsoid/CLT/game_derivatives.lean)
are controlled by averaging cubed coordinates over both players.
[Summing over the rows](../Ellipsoid/CLT/game_rows.lean) then costs at
most $b$ for the coordinate factor.

In the machinascript, Proposition 3.14 uses a nuclear norm estimate of
Koehler and Sohn to bound the mass of the largest weights. Proposition 3.16
conditions on their rows and keeps their contribution as a fixed offset
in the Gaussian game. Lean uses a Gaussian game for both stages.

### How Lean uses the two games

In the first game, let $g_i$ be the standard Gaussian rows. Lean uses
the full centered adjoint
$$
A(w)=\frac{1}{\sqrt d}\sum_i w_i(g_i g_i^\top-I).
$$
Fix a head $H$ of at most $D_0d\log d$ rows for any fixed $D_0>0$.
A [test matrix](../Ellipsoid/CLT/light_width_base.lean) $X$ has unit
Frobenius norm, operator norm at most $10/\sqrt d$, and satisfies
$g_i^\top Xg_i=\operatorname{tr}X$ for every $i\in H$. Thus
$\langle A(h+t),X\rangle=\langle A(t),X\rangle$ for **any** choice
of coefficients $h$ on $H$. Only the tail $t$ needs rounding.

The [width of the tests](../Ellipsoid/CLT/light_width.lean) is at least
$3d/5$ for large $d$. For $m\le 3d^2/10$, the [cost of the unit
weights](../Ellipsoid/CLT/light_game.lean) is at most $11d/20$. The gap
survives discretization and the [comparison with the head held fixed](../Ellipsoid/CLT/light_frozen.lean).
[Conditioning](../Ellipsoid/CLT/light_condition.lean) and a
[union over heads](../Ellipsoid/CLT/light_uniform.lean) give the
[full-matrix estimate for light tails](../Ellipsoid/CLT/light_certificate.lean).
With high probability, simultaneously for all such $H,h$ and all $t$
vanishing on $H$ with $\|t\|_\infty\le\|t\|_2/\sqrt{Kd}$,
$$
\|A(h+t)\|_*\ge d\|t\|_2/2000
$$
for a fixed sufficiently large $K$. Here $\|\cdot\|_*$ is the nuclear norm.

The [dual estimate](../Ellipsoid/CLT/separator_dual.lean) yields
[spread](../Ellipsoid/CLT/separator_spread.lean) and
[sparse interpolation](../Ellipsoid/CLT/separator_correction.lean).
The spread estimate plays the role of Proposition 3.14. Sparse
interpolation lets Lean impose the head equations exactly, including
the trace term.

In the second game, the [margin argument](../Ellipsoid/CLT/separator_complete.lean)
uses the corrected cone to rule out exceptional weights (the conclusion
needed in Lemma 3.17).
Both games invoke the [same Gaussian lower bound](../Ellipsoid/CLT/separator_gaussian_net.lean)
and [same concentration inequality](../Ellipsoid/CLT/separator_concentration.lean).
The [escape argument](../Ellipsoid/CLT/offset_loss.lean) also uses the
simultaneous interpolation, with a shifted bounded loss and a frame.

## Size of the Lean proof

The counts start at `EllipsoidFittingChallenge.ellipsoid_threshold_CLT`
in `solution.lean`. They exclude Lean and Mathlib. The [module index](module-index.md)
also lists the challenge, which compiles separately.

| Project source | Original at `4de4dfe` | First standalone | At `ca22fb7` | Shared separator games |
|---|---:|---:|---:|---:|
| Imported modules, including the solution | 2,136 | 490 | 497 | 492 |
| All lines in those modules | 743,640 | 81,846 | 82,727 | 80,462 |
| Declarations reached through types and proof terms | 8,909 | 8,747 | 8,831 | 8,575 |
| Distinct lines covered by those declarations | 68,058 | 66,805 | 67,271 | 65,070 |

The first standalone proof isolated the needed lemmas from larger files.
Sharing the Gaussian comparison between the two separator games
removed the separate six-block proof, including its covering and small-ball
estimates. This reduced the imported source by 2,265 lines relative to
`ca22fb7`. The active proof has 63,066 lines in `Ellipsoid/CLT.lean` and
`Ellipsoid/CLT/`, 17,321 in `Ellipsoid/Library/`, and 75 in `main.lean`
and `solution.lean`.

The [audit](../scripts/check_axioms.lean) checks from the proof terms
that both games use the common estimates. The last row counts each line
in a declaration range once per file. It skips constants without a range
and excludes surrounding context.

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
transfers the resulting law to statistical dimension. In the machinascript,
Lemma 3.3 gives the initial variance, Proposition 5.16 computes the
accumulated conditional variance of the row losses and Lemma 7.1 gives
their martingale limit. Both arguments yield Proposition 1.2.

## Completing a fit

A [separator](../Ellipsoid/CLT/separator_complete.lean) for failure
would yield weights on the reserved rows (Proposition 3.18). A
[Gaussian comparison](../Ellipsoid/CLT/separator_primal_width.lean),
[transfer to rank-one samples](../Ellipsoid/CLT/separator_transfer.lean)
and [sampling](../Ellipsoid/CLT/sampling.lean) control those weights.
The [support estimate](../Ellipsoid/CLT/support_bridge.lean)
then produces a witness incompatible with separation.

## Excluding a fit

The [coupling](../Ellipsoid/CLT/joint_coupling.lean) compares the
dimensions of two sections at different trace levels on the same sample
(Proposition 5.17). In the machinascript the centered losses cancel by
the covariance calculation in Proposition 5.16. In Lean the
[stopping argument](../Ellipsoid/CLT/joint_stop.lean) charges a
failed history only once. Applied to the nonnegative increase in dimension
when the cap is removed, it gives
[`Level.Joint.uncap`](../Ellipsoid/CLT/joint_uncap.lean) (Proposition 5.18).
[Shifted Gaussian energies](../Ellipsoid/CLT/level_free_simultaneous.lean)
bound the support of the unrestricted section. The
[score estimate](../Ellipsoid/CLT/score_reduction.lean) and
[directional test](../Ellipsoid/CLT/offset_directional.lean)
apply to every possible fitting witness.

Lemma 2.7 bounds a concave support function at all trace levels from
its values at offsets $-s,0,s$. Lean uses the same geometry with different
offsets. For either sign of $s$, `ScoreTest.excludes` takes a witness at
$-s$ and upper bounds at $0$ and $2s$. A fit at offset $ts$ with $t\ge0$
has score zero. The segment joining it to the witness violates the bound
at $0$ if $t\le2$ and the bound at $2s$ otherwise. Taking both signs
of $s$ covers all possible traces, as required for Proposition 2.9.

[Read the mathematical argument](critical-clt.md) ·
[Inspect the dependency graph](https://sofia.lc/blog/ellipsoid_blueprint/) · [Verify locally](building.md)
