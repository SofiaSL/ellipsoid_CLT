# Lean dependencies of the Gaussian ellipsoid CLT

The [public solution](../solution.lean) applies the unconditional theorem
`EllipsoidFitting.CriticalCLT.ellipsoid_threshold_CLT`. Lean proves
Theorem 1.1 first for an infinite sequence of independent standard
Gaussian rows. The last step transfers the law of the stopping index
to the [finite sample of the comparator](results.md).

| Step | Lean source | Role |
|---|---|---|
| Finite comparator | [`ellipsoid_threshold_CLT`](../Ellipsoid/CLT.lean) | Use [`map_infiniteLastFit`](../Ellipsoid/CLT/infinite_sample.lean) and subtract the limiting mean. |
| Infinite sample | [`infinite_threshold_CLT`](../Ellipsoid/CLT.lean) | Prove weak convergence of $(N_d-d^2/4)/d$ from the standardized CDF (Theorem 1.1). |
| Integer cutoff | [`threshold_cdf` and `fitting_window`](../Ellipsoid/CLT.lean) | Complement the upper tail at the floor plus one. |
| Exact upper tails | [`tail_infiniteLastFit`](../Ellipsoid/CLT/infinite_sample.lean) | Identify the upper tail at every sample size with the probability of a fit. |
| Fitting profile | [`fitProfile`](../Ellipsoid/CLT/rank_one_upper.lean) | Combine the surplus law, completion and exclusion. |
| Surplus law | [`surplus_CLT` and `pilotLaw`](../Ellipsoid/CLT/rank_one_lower.lean) | Prove weak convergence of $Z_d$ and read off its closed upper tails (Proposition 1.2). |
| Completion | [`pilotCompletion`](../Ellipsoid/CLT/rank_one_lower.lean) | Supply a capped fit on $Z_d\ge\varepsilon$ up to vanishing error (Proposition 2.6). |
| Exclusion | [`pilotExclusion`](../Ellipsoid/CLT/rank_one_upper.lean) | Rule out unrestricted fits on $Z_d\le-\varepsilon$ up to vanishing error (Proposition 2.9). |

## How the reductions fit together

The [machinascript](../ellipsoid_blueprint/machinascript.pdf) gives the
mathematical proof. The [TeX](../ellipsoid_blueprint/machinascript.tex)
and [symbolic checks](../ellipsoid_blueprint/check_sections.py) accompany it.
Section and result numbers below follow the machinascript. Each link
identifies a Lean result for the corresponding step. Several
declarations can support one statement. Some prove a variant under
different hypotheses.

The [Lean constants](../Ellipsoid/CLT/profile.lean) match the paper.
`kappa` is $\kappa=352/(225\pi^2)$ and `center d` is
$d^2/4+(1/4-\kappa)d$. The hypothesis `CriticalScale m x` means

$$
m=\frac{d^2}{4}+\left(\frac14-\kappa\right)d-xd+o(d).
$$

Some Lean proofs write $\alpha$ for $x$. Positive
$x$ means fewer rows. The fitting probability tends to `profile x`,
or $\Phi(x/\sigma)$. At level $4+\theta$, the additional cost per
dimension is $4\theta^2/(9\pi^2)$. Lean calls the coefficient `levelPrice`.

| Machinascript | Reduction used by the Lean proof |
|---|---|
| §§2.3–2.5, Proposition 2.4 | [Average coefficients](../Ellipsoid/Library/support_bins.lean) inside finite bins by Birkhoff's theorem. Count profiles by multiplicities and sums. The [same bound on the design](../Ellipsoid/CLT/support_mesh.lean) controls rounding. |
| §2.6, Lemma 2.7 | A fit has one level for all weights. The [chord from the opposite slice](../Ellipsoid/CLT/offset_directional.lean) violates the score bound at zero or twice the step. Apply this to the two signs. |
| §3.3, Lemma 3.4 and Proposition 3.5 | [Interpolate all rows together](../Ellipsoid/CLT/offset_rows.lean). Both the escape loss and the smoothed separator use [the same comparison](../Ellipsoid/CLT/offset_rank_one.lean) and [Gibbs moment bounds](../Ellipsoid/CLT/offset_gibbs_bounds.lean). |
| §§3.5–3.6, Corollary 3.11 and Theorem 3.12 | [One escape estimate](../Ellipsoid/CLT/offset_loss.lean) accepts a reference radius. The [exposed rows](../Ellipsoid/CLT/offset_pilot.lean) use $d/2$ and [general directions](../Ellipsoid/CLT/offset_general.lean) use $\sqrt j$ for $j$ equations in Lean. |
| §3.7, Proposition 3.14 | [Annihilate the head](../Ellipsoid/CLT/light_width_base.lean), [detect any light tail](../Ellipsoid/CLT/light_uniform.lean) and [split the weights](../Ellipsoid/Library/tighter/lower_exactifier.lean) to bound their pairing with a test vector. |
| §3.8, Proposition 3.16 | [Correct sparse constraints](../Ellipsoid/CLT/separator_correction.lean) and [condition on those rows](../Ellipsoid/CLT/separator_heads.lean) to obtain a margin against exceptional weights. |
| §3.9, Proposition 3.18 | [Control the mass of large weights](../Ellipsoid/CLT/separator_complete.lean), then [sample the reserved block](../Ellipsoid/CLT/sampling.lean). |
| §4.1, Proposition 4.1 | The [Laplace form of the conic Crofton formula](../Ellipsoid/CLT/section_transform.lean) gives [`characteristic_step`](../Ellipsoid/CLT/section_characteristic.lean) for the CLT. [`gaussian_cut_laplace` and its moment consequences](../Ellipsoid/CLT/gaussian_section.lean) are supplementary results. |
| §§4.1–4.5, Lemma 4.2 and Proposition 4.5 | [Pair the two rays](../Ellipsoid/CLT/level_inversion.lean) before averaging. The [exposed rows](../Ellipsoid/CLT/row_comparison.lean) use the general fixed-level estimate at level four. Frequency zero gives the mean loss. |
| §§4.5–4.7, Lemmas 4.10 and 4.11 | [Integrate each monomial](../Ellipsoid/CLT/fourier_correction.lean) and evaluate the [Gaussian model](../Ellipsoid/CLT/gaussian_drift.lean) and [surviving mixed traces](../Ellipsoid/CLT/mixed_scalar.lean). The [finite rectangle estimate](../Ellipsoid/CLT/level_contour.lean) transfers the calculation back to the actual probes. |
| §5.4, Lemma 5.9 | [Equation (16)](../Ellipsoid/CLT/level_shift_transport.lean) compares consecutive shifted energies at different shifts and isolates the centered truncated loss. |
| §5.6, Corollary 5.13 | [Sum absolute drift errors](../Ellipsoid/CLT/loss_drift.lean) on regular histories using one deterministic bound for all three ranges. |
| §5.7, Lemmas 5.14–5.15 | [Minimize the quadratic](../Ellipsoid/CLT/covariance_loss_limit.lean) to get the loss approximation. The [fourth moments](../Ellipsoid/CLT/covariance_statistics.lean) enter both the [product of losses (5.4)](../Ellipsoid/CLT/covariance_product.lean) and the [mixed pairing (17)](../Ellipsoid/CLT/covariance_mixed.lean). |
| §5.7, Proposition 5.16 | [Track probe covariance and the bracket](../Ellipsoid/CLT/covariance_transport.lean) under common cuts. At level four the [uniform estimate](../Ellipsoid/CLT/covariance_pilot.lean) gives the variance limit at the reserve. |
| §5.8, Proposition 5.17 | Scale two projections so they contribute equal trace. The [midpoint](../Ellipsoid/CLT/joint_projection.lean) belongs to the middle cone. [Three ordinary width bounds](../Ellipsoid/CLT/joint_distance.lean) then control the distance between the projections. |
| §5.9, Proposition 5.18 | [Capped rows](../Ellipsoid/CLT/level_late.lean) and [uncapped rows](../Ellipsoid/CLT/level_free_late.lean) supply the same [radius-weighted trace conditions](../Ellipsoid/CLT/late_polynomial.lean). |
| §§6.1–6.5, Proposition 6.1 | Compare [mean support under two invariant laws](../Ellipsoid/CLT/spectral_support.lean) in either direction. Completion and exclusion each apply the [same inward estimate](../Ellipsoid/CLT/inward.lean). |
| §6.5, Corollary 6.7 | Use the [second moment of one row](../Ellipsoid/CLT/score_moment.lean) and its exact mean. [Independence](../Ellipsoid/CLT/score_budget.lean) controls the drift of the sum for every sample size. |
| §7.1, Lemma 7.1 and Proposition 1.2 | [Apply the scalar martingale CLT](../Ellipsoid/CLT/loss_limit.lean) to the stopped dimension losses and restore the drift. |
| Theorem 1.1 from Propositions 1.2, 2.6 and 2.9 | [Bound the fitting probability](../Ellipsoid/CLT/sections.lean) from both sides at fixed positive tolerance, then use continuity. The [integer cutoff](../Ellipsoid/CLT/profile.lean) recovers the CDF on the infinite sample. |

## What cancels in the row calculation

Write $p$ for the length of the projection divided by $d$ and $s=pt$.
The polynomial correction is $\mathcal W_a(z,s)=P_4+P_{3,a}^2/2$ after
substituting $t=s/p$. Lemma 4.10 replaces it by the model polynomial
$z^2 F_a$, cancels $z^2$ and computes a Gaussian expectation. Lemma 4.11
and Corollary 4.12 bound the coefficient error for the late cuts.

In Lean, [`gaussian_mean_eq_drift`](../Ellipsoid/CLT/gaussian_drift.lean)
integrates $F_a(Z_1+\mathrm i Z_2,Z_1)$ for two independent standard
normals using the Hermite weights. In the same file `gaussian_mean_eq`
evaluates the square and the remaining terms separately. Equating these
values gives `drift_eq`. With $b_+=2\sqrt 2/(3\pi)$,
[`correction_eq`](../Ellipsoid/CLT/coefficient.lean) gives

$$
\frac{\mathfrak d(a)}2=\frac{b_+^2}2\left(\frac{88}{25}+(a-4)^2\right)
=\kappa+\frac{4}{9\pi^2}(a-4)^2.
$$

For the actual probes, Lean evaluates the signed integral
$\mathcal L\mathcal W_a$ on monomials. For $j+k$ even and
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
assigns each pair of strategies $(i,j)$ a matrix $X_{ij}$, a vector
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
[GOE matrices](critical-clt.md) $\Gamma_i$. Lean’s [`finite_game_comparison`](../Ellipsoid/CLT/separator_transfer.lean)
uses $K,\varepsilon,\beta$ for $\Lambda,b,\lambda$, respectively.
The [one-sided smoothing inequalities](../Ellipsoid/CLT/game_discrete.lean)
charge the entropy term once. The [third derivatives](../Ellipsoid/CLT/game_derivatives.lean)
use the same Gibbs weights on strategy pairs for every row.
[`common_weight_bound`](../Ellipsoid/CLT/game_rows.lean) sums the
third derivative bounds to at most $24\lambda^2b$ (Lemma 3.4).
Both the exact finite theorem and the separator proof use
[`smooth_comparison`](../Ellipsoid/CLT/separator_transfer.lean).
The separator proof applies the smooth bound directly.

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

| Project source | Original at `4de4dfe` | First standalone | At `ca22fb7` | Shared separator games | After cleanup | Energy proof | Section 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Imported modules, including the solution | 2,136 | 490 | 497 | 492 | 486 | 491 | 508 |
| All lines in those modules | 743,640 | 81,846 | 82,727 | 80,462 | 79,747 | 80,922 | 84,049 |
| Declarations reached through types and proof terms | 8,909 | 8,747 | 8,831 | 8,575 | 8,578 | 8,611 | 8,861 |
| Distinct lines covered by those declarations | 68,058 | 66,805 | 67,271 | 65,070 | 65,016 | 65,389 | 67,290 |

The first standalone proof isolated the needed lemmas from larger files.
Sharing the Gaussian comparison between the two separator games
removed the separate six-block proof, including its covering and small-ball
estimates. This reduced the imported source by 2,265 lines relative to
`ca22fb7`. The cleanup combined the separation arguments, used
Gaussian symmetry for the two tails, and removed unused auxiliary results.

The threshold proof uses the scalar case of
[Lemma 7.1](../Ellipsoid/CLT/centered_losses.lean). The same build also
checks the joint martingale limit, the [common surplus formula](../Ellipsoid/CLT/loss_common.lean), the
[Gaussian section moments](../Ellipsoid/CLT/gaussian_section.lean) and the
[nearby-level laws](../Ellipsoid/CLT/level_coupling.lean) as separate results.

The active proof has 67,313 lines in `Ellipsoid/CLT.lean` and
`Ellipsoid/CLT/`, 16,660 in `Ellipsoid/Library/`, and 76 in `main.lean`
and `solution.lean`.

The [audit](../scripts/check_axioms.lean) checks from the proof terms
that both games use the common estimates. The last row counts each line
in a declaration range once per file. It skips constants without a range
and excludes surrounding context.

## The law of the dimension surplus

Let $Y_\ell=D_\ell-D_{\ell+1}$ and write $\mathbb E_\ell$ for expectation
given the first $\ell$ rows. [Redrawing the next row](../Ellipsoid/CLT/loss_row.lean)
gives the conditional mean and variance. On survival the
[drift calculation](../Ellipsoid/CLT/loss_drift.lean) gives

$$
Z_d=x+\sum_{\ell<m_0}X_\ell+o_{\mathbb P}(1),\qquad
X_\ell=\frac{\mathbb E_\ell Y_\ell-Y_\ell}{d}.
$$

For Proposition 5.16, [single-system estimates](../Ellipsoid/CLT/covariance_inputs.lean)
imply the three covariance estimates uniformly in the probe correlation.
The [one-cut identity](../Ellipsoid/CLT/covariance_cut.lean) then gives
[equation (18)](../Ellipsoid/CLT/covariance_transport.lean). The
[general variance and comparison arguments](critical-clt.md#two-systems-on-the-same-rows)
also require moment, tail and stopping bounds.

At level four, [`PilotWidth.diagonal_transport`](../Ellipsoid/CLT/covariance_pilot.lean)
tracks the sum of the scaled probe and row variances uniformly through
the reserve. The proof uses [two frequencies of a fresh probe](critical-clt.md#how-lean-computes-the-predictable-variance)
at a first crossing. The [terminal probe variance](../Ellipsoid/CLT/loss_terminal.lean)
vanishes on scale $d^2$, so the row variances sum to $\sigma^2$ in probability.
For each fixed level in $[3,5]$, Lean also proves
[agreement with level four](../Ellipsoid/CLT/covariance_levels.lean)
by subtracting the accumulated drift from the coupled dimension difference.

[`PilotWidth.surplus_of_centered_losses`](../Ellipsoid/CLT/loss_limit.lean)
combines this limit and the [moment estimates](../Ellipsoid/CLT/loss_moments_stopped.lean)
to apply [`CenteredLoss.gaussian_limit`](../Ellipsoid/CLT/centered_losses.lean)
to the stopped sum. Early stopping has vanishing probability. Restoring
$x$ gives $Z_d\Rightarrow\mathcal N(x,\sigma^2)$. The Gaussian has no atoms,
so $\Pr(Z_d\ge\varepsilon)\to\Phi((x-\varepsilon)/\sigma)$ for every
fixed $\varepsilon$.

The [common case of Lemma 7.1](../Ellipsoid/CLT/loss_common.lean) takes
the diagonal variance and agreement of the centered sums as inputs
from Proposition 5.16. It uses one reference sum for all systems.
Their drift coefficients can depend on the past. Boundedness lets Lean
[extend the sums](../Ellipsoid/CLT/loss_schedule.lean) to the same index
$\lfloor\rho d^2\rfloor$.

## Completing a fit

The [separation argument](../Ellipsoid/CLT/last_block.lean) works after any
number of equations. Taking that number to be zero gives a [dual bound
on the whole sample](../Ellipsoid/CLT/separator_dual.lean). Taking it to be
the exposed sample size shows that failure
would yield a [separator](../Ellipsoid/CLT/separator_complete.lean) on the reserved rows (Proposition 3.18). A
[Gaussian comparison](../Ellipsoid/CLT/separator_primal_width.lean),
[transfer to rank-one samples](../Ellipsoid/CLT/separator_transfer.lean)
and [sampling](../Ellipsoid/CLT/sampling.lean) control those weights.
The [support estimate](../Ellipsoid/CLT/support_bridge.lean)
then produces a witness incompatible with separation.

Combining completion with the limiting fitting probability gives
[`cost_of_fixing_trace`](../Ellipsoid/CLT.lean). Throughout the critical
window the probability that a fit exists but no capped level-four fit
exists tends to zero.

## Excluding a fit

The [coupling](../Ellipsoid/CLT/joint_coupling.lean) compares the
dimensions of two sections at different trace levels on the same sample
(Proposition 5.17). In the machinascript the centered losses cancel by
the covariance calculation in Proposition 5.16. In Lean the
[stopping argument](../Ellipsoid/CLT/joint_stop.lean) charges a
failed history only once. Applied to the nonnegative increase in dimension
when the cap is removed, it gives
[`Level.Joint.uncap`](../Ellipsoid/CLT/joint_uncap.lean) (Proposition 5.18).
For each fixed $|\theta|\le 1$, [`Level.free_surplus_tails`](../Ellipsoid/CLT/level_coupling.lean)
combines these bounds with Proposition 1.2. The uncapped surplus at
level $4+\theta$ converges in law to a Gaussian with mean
$x-4\theta^2/(9\pi^2)$ and variance $\sigma^2$.

[Shifted Gaussian energies](../Ellipsoid/CLT/level_free_simultaneous.lean)
bound the support of the unrestricted section. The
[score estimate](../Ellipsoid/CLT/score_reduction.lean) uses the surplus
law again. [`Score.pilot_tight`](../Ellipsoid/CLT/score_complete.lean)
bounds both tails to show $\Pr(|Z_d|>\log d)\to0$. Within this band,
width estimates at fixed levels suffice for the
[directional test](../Ellipsoid/CLT/offset_directional.lean).

Lemma 2.7 bounds a concave support function at all trace levels from
its values at offsets $-s,0,s$. Lean uses the same geometry with different
offsets. For either sign of $s$, `ScoreTest.excludes` takes a witness at
$-s$ and upper bounds at $0$ and $2s$. A fit at offset $ts$ with $t\ge0$
has score zero. The segment joining it to the witness violates the bound
at $0$ if $t\le2$ and the bound at $2s$ otherwise. Taking both signs
of $s$ covers all possible traces. The two tests may use different
weights because the trace level of a fit is the same for every choice of
weights. The machinascript uses a single direction across levels.

[Read the mathematical argument](critical-clt.md) ·
[Inspect the dependency graph](https://sofia.lc/blog/ellipsoid_blueprint/) · [Verify locally](building.md)
