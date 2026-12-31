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
| Completion | [`pilotCompletion`](../Ellipsoid/CLT/rank_one_lower.lean) | Supply a capped fit on $Z_d\ge\varepsilon$ up to vanishing error (Proposition 2.5). |
| Exclusion | [`pilotExclusion`](../Ellipsoid/CLT/rank_one_upper.lean) | Rule out unrestricted fits on $Z_d\le-\varepsilon$ up to vanishing error (Proposition 2.8). |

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
| §§2.3–2.5, Proposition 2.3 | [Average coefficients](../Ellipsoid/Library/support_bins.lean) inside finite bins by Birkhoff's theorem. Count profiles by multiplicities and sums. The [same bound on the design](../Ellipsoid/CLT/support_mesh.lean) controls rounding. |
| §2.6, Lemma 2.6 | A fit has one level for all weights. The [chord from the opposite slice](../Ellipsoid/CLT/offset_directional.lean) violates the score bound at zero or twice the step. Apply this to the two signs. |
| §3.3, Lemma 3.4 | Use [Gordon’s inequality on unit spheres](../Ellipsoid/Library/tighter/gordon_escape_compact.lean) to compare widths and [pass to a finite net](../Ellipsoid/CLT/separator_gaussian_net.lean). |
| §3.4, Lemma 3.5 and Proposition 3.6 | [Interpolate all rows together](../Ellipsoid/CLT/offset_rows.lean). Both the escape loss and the smoothed separator use [the same comparison](../Ellipsoid/CLT/offset_rank_one.lean) and [Gibbs moment bounds](../Ellipsoid/CLT/offset_gibbs_bounds.lean). |
| §§3.5–3.6, Corollary 3.10 and Theorem 3.11 | [One escape estimate](../Ellipsoid/CLT/offset_loss.lean) accepts a reference radius. The [exposed rows](../Ellipsoid/CLT/offset_pilot.lean) use $d/2$ and [general directions](../Ellipsoid/CLT/offset_general.lean) use $\sqrt j$ for $j$ equations in Lean. |
| §3.7, Proposition 3.13 | [Annihilate the head](../Ellipsoid/CLT/light_width_base.lean), [detect any light tail](../Ellipsoid/CLT/light_uniform.lean) and [split the weights](../Ellipsoid/Library/tighter/lower_exactifier.lean) to bound their pairing with a test vector. |
| §3.8, Proposition 3.15 | [Correct sparse constraints](../Ellipsoid/CLT/separator_correction.lean) and [condition on those rows](../Ellipsoid/CLT/separator_heads.lean) to obtain a margin against exceptional weights. |
| §3.9, Proposition 3.17 | [Control the mass of large weights](../Ellipsoid/CLT/separator_complete.lean), then [sample the reserved block](../Ellipsoid/CLT/sampling.lean). |
| §4.1, uniform cuts | The [Laplace form of the conic Crofton formula](../Ellipsoid/CLT/section_transform.lean) gives [`characteristic_step`](../Ellipsoid/CLT/section_characteristic.lean) for the CLT. [`gaussian_cut_laplace` and its moment consequences](../Ellipsoid/CLT/gaussian_section.lean) are supplementary results. |
| §§4.1–4.5, Lemmas 4.1–4.2 and Proposition 4.4 | [Pair the two rays](../Ellipsoid/CLT/level_inversion.lean) before averaging. The [exposed rows](../Ellipsoid/CLT/row_comparison.lean) use the general fixed-level estimate at level four. Frequency zero gives the mean loss. The [exponential test function](../Ellipsoid/CLT/row_phase.lean) gives the change in the characteristic function. |
| §§4.5–4.7, Lemmas 4.9 and 4.10 | [Integrate each monomial](../Ellipsoid/CLT/fourier_correction.lean) and evaluate the [Gaussian model](../Ellipsoid/CLT/gaussian_drift.lean) and [surviving mixed traces](../Ellipsoid/CLT/mixed_scalar.lean). The [finite rectangle estimate](../Ellipsoid/CLT/level_contour.lean) transfers the calculation back to the actual probes. |
| §5.4, Lemma 5.9 | [Equation (16)](../Ellipsoid/CLT/level_shift_transport.lean) compares consecutive shifted energies at different shifts and isolates the centered truncated loss. |
| §5.6, Corollary 5.13 | Control the [drift error](../Ellipsoid/CLT/joint_estimates.lean) on regular histories by one [summable bound](../Ellipsoid/CLT/joint_rate.lean) for all three ranges. |
| §5.7, Lemma 5.14 | Combine the [radial correction](../Ellipsoid/CLT/row_radial_average.lean) and [comparison with a Gaussian cut](../Ellipsoid/CLT/row_comparison.lean) to get the multiplier in (17) through second order. |
| §5.7, Proposition 1.2 | [Telescope the weighted characteristic functions](../Ellipsoid/CLT/pilot_law.lean), [remove the probe](../Ellipsoid/CLT/pilot_concentration.lean) and use the [initial energy law](../Ellipsoid/CLT/goe_limit.lean). |
| §5.8, Lemma 5.15 | Scale two projections so they contribute equal trace. The [midpoint](../Ellipsoid/CLT/joint_projection.lean) belongs to the middle cone. [Three width bounds](../Ellipsoid/CLT/joint_distance.lean) then control the distance between the projections. |
| §5.8, Lemma 5.16 and Proposition 5.17 | Bound the [second moment of the loss difference](../Ellipsoid/CLT/joint_second.lean) and [track the squared dimension difference after correcting for drift](../Ellipsoid/CLT/joint_transport.lean). |
| §5.9, Proposition 5.18 | [Capped rows](../Ellipsoid/CLT/level_late.lean) and [uncapped rows](../Ellipsoid/CLT/level_free_late.lean) supply the same [radius-weighted trace conditions](../Ellipsoid/CLT/late_polynomial.lean). |
| §§6.1–6.5, Proposition 6.1 | Compare [mean support under two invariant laws](../Ellipsoid/CLT/spectral_support.lean) in either direction. Completion and exclusion each apply the [same inward estimate](../Ellipsoid/CLT/inward.lean). |
| §6.5, Corollary 6.7 | Use the [second moment of one row](../Ellipsoid/CLT/score_moment.lean) and its exact mean. [Independence](../Ellipsoid/CLT/score_budget.lean) controls the drift of the sum for every sample size. |
| §7, Theorem 1.1 from Propositions 1.2, 2.5 and 2.8 | [Bound the fitting probability](../Ellipsoid/CLT/sections.lean) from both sides at fixed positive tolerance, then use continuity. The [integer cutoff](../Ellipsoid/CLT/profile.lean) recovers the CDF on the infinite sample. |

## What cancels in the row calculation

Write $p$ for the length of the projection divided by $d$ and $s=pt$.
The polynomial correction is $\mathcal W_a(z,s)=P_4+P_{3,a}^2/2$ after
substituting $t=s/p$. Lemma 4.9 replaces it by the model polynomial
$z^2 F_a$, cancels $z^2$ and computes a Gaussian expectation. Lemma 4.10
and Corollary 4.11 bound the coefficient error for the late cuts.

In Lean, [`gaussian_mean_eq_drift`](../Ellipsoid/CLT/gaussian_drift.lean)
integrates $F_a(Z_1+\mathrm i Z_2,Z_1)$ for two independent standard
normals using the Hermite weights. In the same file `gaussian_mean_eq`
evaluates the square and the remaining terms separately. Equating these
values gives `drift_eq`. With $b_+=2\sqrt 2/(3\pi)$,
[`correction_eq`](../Ellipsoid/CLT/coefficient.lean) gives

$$
\frac{\mu(a)}2=\frac{b_+^2}2\left(\frac{88}{25}+(a-4)^2\right)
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
\left|\mathrm{scalarGap}-\frac{\mathcal L\mathcal W_a-\mu(a)}{d}\right|\le d^{-4}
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

## Gordon’s inequality and the rank-one comparison

For nonempty compact sets $U,V$ of unit vectors, let
$h_V(z)=\max_{v\in V}v^\top z$ and write $w(V)$ for its Gaussian mean.
For a matrix $G$ of independent standard Gaussians, Lean’s
[`gordon_bilinear_compact`](../Ellipsoid/Library/tighter/gordon_escape_compact.lean)
gives the unit sphere case of Lemma 3.4,

$$
\mathbb E\min_{u\in U}h_V(Gu)\ge w(V)-w(U).
$$

For escape the inputs $U$ are matrices and the tests $V$ are weights.
For separation the negative adjoint takes weights to matrices, so the
widths exchange roles. The manuscript keeps the contribution of fixed
rows or eigenspaces as a shift of the support function. Lean handles
the selected rows by correcting the matrices before comparing widths.

### From Gaussian to rank-one measurements

The [finite comparison](../Ellipsoid/CLT/separator_transfer.lean)
assigns each index pair $(i,j)$ a matrix $X_{ij}$, a vector
$y_{ij}$ and a constant $w_{ij}$. The entry for a measurement map
$\mathcal B$ with rows $B_r$ is

$$
w_{ij}+\sum_r y_{ij,r}\langle B_r,X_{ij}\rangle.
$$

Let $\mathsf v(\mathcal B)$ be the minimum over $i$ of the maximum over $j$.
For escape, choose $X_{ij}=X_i$ and $y_{ij}=y_j$. For the negative
adjoint, choose $X_{ij}=X_j$ and $y_{ij}=-y_i$. A shift $a$ contributes
$y_j\cdot a$ in the first case and $\langle X_j,a\rangle$ in the second.

For a finite array of $N$ entries, at most $d^2$ rows,
symmetric matrices of operator norm at most $\Lambda/\sqrt d$, and
$\|y_{ij}\|_2\le 1$, $\|y_{ij}\|_\infty\le b$, the bound in Proposition 3.6 becomes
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
use the same Gibbs weights on index pairs for every row.
[`common_weight_bound`](../Ellipsoid/CLT/game_rows.lean) sums the
third derivative bounds to at most $24\lambda^2b$ (Lemma 3.5).
Both the exact finite theorem and the separator proof use
[`smooth_comparison`](../Ellipsoid/CLT/separator_transfer.lean).
The separator proof applies the smooth bound directly.

In the machinascript, Proposition 3.13 uses a nuclear norm estimate of
Koehler and Sohn to bound the mass of the largest weights. Proposition 3.15
conditions on their rows and keeps their contribution as a fixed offset
in the width bound. Lean uses Gaussian comparison at both stages.

### How Lean bounds separating weights

For the first bound, let $g_i$ be the standard Gaussian rows. Lean uses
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
The spread estimate plays the role of Proposition 3.13. Sparse
interpolation lets Lean impose the head equations exactly, including
the trace term.

For the second bound, the [margin argument](../Ellipsoid/CLT/separator_complete.lean)
uses the corrected cone to rule out exceptional weights (the conclusion
needed in Lemma 3.16).
Both bounds use the [same Gaussian lower bound](../Ellipsoid/CLT/separator_gaussian_net.lean)
and [same concentration inequality](../Ellipsoid/CLT/separator_concentration.lean).
The [escape argument](../Ellipsoid/CLT/offset_loss.lean) also uses the
simultaneous interpolation, with a shifted bounded loss and a frame.

## Size of the Lean proof

With the energy and midpoint arguments, the [axiom audit](building.md#inspect-the-checks)
reaches 8,612 project declarations covering 65,399 lines. The full solution
imports 545 project modules including the solution itself, with 91,611 lines
and 11,836 declarations. This larger count includes the supplementary
results. The [module index](module-index.md) also lists the separate challenge.

The historical counts below start at `EllipsoidFittingChallenge.ellipsoid_threshold_CLT`
in `solution.lean`. They exclude Lean and Mathlib and the separately compiled challenge.

| Project source | Original at `4de4dfe` | First standalone | At `ca22fb7` | Shared separator bounds | After cleanup | Earlier energy proof | Centered losses at `3e7e97a` |
|---|---:|---:|---:|---:|---:|---:|---:|
| Imported modules, including the solution | 2,136 | 490 | 497 | 492 | 486 | 491 | 508 |
| All lines in those modules | 743,640 | 81,846 | 82,727 | 80,462 | 79,747 | 80,922 | 84,049 |
| Declarations reached through types and proof terms | 8,909 | 8,747 | 8,831 | 8,575 | 8,578 | 8,611 | 8,861 |
| Distinct lines covered by those declarations | 68,058 | 66,805 | 67,271 | 65,070 | 65,016 | 65,389 | 67,290 |

The first standalone proof isolated the needed lemmas from larger files.
Sharing the Gaussian comparison between the two separator estimates
removed the separate six-block proof, including its covering and small-ball
estimates. This reduced the imported source by 2,265 lines relative to
`ca22fb7`. The cleanup combined the separation arguments, used
Gaussian symmetry for the two tails, and removed unused auxiliary results.

The [audit](../scripts/check_axioms.lean) checks from the proof terms
that both arguments use the common estimates. The last row counts each line
in a declaration range once per file. It skips constants without a range
and excludes surrounding context.

## The law of the dimension surplus

The theorem [`surplus_CLT`](../Ellipsoid/CLT/rank_one_lower.lean)
applies [`surplus_CLT_of_energy`](../Ellipsoid/CLT/pilot_law.lean)
to two inputs. [`initialEnergyCLT`](../Ellipsoid/CLT/goe_limit.lean)
gives the starting distribution and [`pilotStep`](../Ellipsoid/CLT/rank_one_lower.lean)
controls the cumulative error of the one-row recursion.

Let $r$ be the number of reserved rows and $m_0=m-r$. For each $\ell$,
let $Q_{K_\ell}(G)$ be the squared length of the projection of a fresh
GOE matrix onto the capped level-four cone after $\ell$ rows.
The surplus is $Z_d=(\mathbb E_G Q_{K_{m_0}}(G)-r)/d$.

The paper evaluates (18) using the intrinsic-volume index of the PSD cone.
Lean computes the initial energy law from
[overlaps of correlated GOE projections](../Ellipsoid/CLT/goe_overlap.lean).
The centered energy divided by $d$ converges to a Gaussian with variance
$\sigma^2+1/2$. The extra $1/2$ is the contribution of the Gaussian probe.

For fixed $t$, write $\xi=\mathrm i t/d$ and
$\phi_\ell=\mathbb E_G e^{\xi Q_{K_\ell}(G)}$. In [`rowMultiplier`](../Ellipsoid/CLT/coefficient.lean)
Lean takes the one-cut factor to be
$\sqrt{1-2\xi}-2\mu(4)\xi/d$. This agrees with (17) up to $O_t(d^{-3})$.
[`PilotStepEstimate`](../Ellipsoid/CLT/pilot_law.lean) integrates
each error over the histories still running before taking its absolute
value. The [local comparison](../Ellipsoid/CLT/row_local.lean) and
[truncation bounds](../Ellipsoid/CLT/summation.lean) give a sum of
$o(1)$ and the probability of an early stop tends to zero.

With $\delta_d=d(d+1)/4$, Lean multiplies $\phi_\ell$ by

$$
\exp\left(-\frac{t^2\ell}{d^2}
 +\xi\left(\ell-\delta_d+\frac{2\mu(4)\ell}{d}\right)\right).
$$

This cancels the one-cut factor through second order. The expected
increments telescope. At the reserve, $m_0/d^2\to1/4$, so the real factor
tends to $e^{-t^2/4}$. Dividing by it cancels the extra $1/2$ in the
initial variance. The phase contributes the limiting mean $x$.

Lean first obtains tightness of the energy centered at $r$ on scale
$d$. Hence the energy is $o_{\mathbb P}(d^2)$. Together with the
[conditional variance bound](../Ellipsoid/CLT/pilot_concentration.lean)
this permits replacing the probe energy by its conditional mean at
cost $o_{\mathbb P}(d)$. Thus [`pilotChar_limit`](../Ellipsoid/CLT/pilot_law.lean)
gives the limiting characteristic function of $Z_d$. Lévy's continuity
theorem yields Proposition 1.2. The Gaussian has no atoms, so
[`pilotLaw`](../Ellipsoid/CLT/rank_one_lower.lean) gives
$\Pr(Z_d\ge\varepsilon)\to\Phi((x-\varepsilon)/\sigma)$ for every
fixed $\varepsilon$.

## Completing a fit

The [separation argument](../Ellipsoid/CLT/last_block.lean) works after any
number of equations. Taking that number to be zero gives a [dual bound
on the whole sample](../Ellipsoid/CLT/separator_dual.lean). Taking it to be
the exposed sample size shows that failure
would yield a [separator](../Ellipsoid/CLT/separator_complete.lean) on the reserved rows (Proposition 3.17). A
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

The two trace levels $4$ and $a=4+\theta$, with $|\theta|\le1$, use the same rows.
[The midpoint argument](../Ellipsoid/CLT/joint_projection.lean)
and a bound on the [distance between projections](../Ellipsoid/CLT/joint_distance.lean)
let Lean control the [second moment of the difference of the losses](../Ellipsoid/CLT/joint_variance.lean).
Lean subtracts the deterministic drift from the difference of the
statistical dimensions and [bounds the expected change in its square](../Ellipsoid/CLT/joint_coupling.lean)
conditional on the old rows. Summing this bound
[up to the first crossing](../Ellipsoid/CLT/joint_transport.lean)
gives [`Level.Joint.transport_limit`](../Ellipsoid/CLT/rank_one_upper.lean),
the comparison needed for Proposition 5.17.

The [stopping argument](../Ellipsoid/CLT/joint_stop.lean) charges a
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

Lemma 2.6 bounds a concave support function at all trace levels from
its values at offsets $-s,0,s$. Lean uses the same geometry with different
offsets. For either sign of $s$, `ScoreTest.excludes` takes a witness at
$-s$ and upper bounds at $0$ and $2s$. A fit at offset $ts$ with $t\ge0$
has score zero. The segment joining it to the witness violates the bound
at $0$ if $t\le2$ and the bound at $2s$ otherwise. Taking both signs
of $s$ covers all possible traces. The two tests may use different
weights because the trace level of a fit is the same for every choice of
weights. The machinascript uses a single direction across levels.

## Supplementary Lean results

The [companion paper](../ellipsoid_blueprint/machinascript2.pdf)
uses covariance estimates from Section 8 to prove a joint law for the
optimal minimum eigenvalue in Section 9. Lean checks the following
ingredients separately. The [proof guide](critical-clt.md#additional-results-on-common-cuts)
describes their hypotheses.

- For companion Lemmas 8.1–8.2, [minimize the quadratic](../Ellipsoid/CLT/covariance_loss_limit.lean)
  and use [fourth moments](../Ellipsoid/CLT/covariance_statistics.lean)
  in the [product of losses (8.4)](../Ellipsoid/CLT/covariance_product.lean)
  and the [mixed pairing (8.5)](../Ellipsoid/CLT/covariance_mixed.lean).
  The [one-cut identity](../Ellipsoid/CLT/covariance_cut.lean) then gives
  [the drift (8.6)](../Ellipsoid/CLT/covariance_transport.lean) of companion
  Proposition 8.3 under [single-system hypotheses](../Ellipsoid/CLT/covariance_inputs.lean).
- At level four the [sum of the probe and row variances](../Ellipsoid/CLT/covariance_pilot.lean)
  is controlled by [two frequencies of a fresh probe](critical-clt.md#how-lean-computes-the-predictable-variance).
  The [terminal probe variance](../Ellipsoid/CLT/loss_terminal.lean)
  vanishes on scale $d^2$. The [moment estimates](../Ellipsoid/CLT/loss_moments_stopped.lean)
  and [scalar martingale CLT](../Ellipsoid/CLT/centered_losses.lean)
  yield [a second proof of Proposition 1.2](../Ellipsoid/CLT/loss_limit.lean).
- The [common case of companion Lemma 8.4](../Ellipsoid/CLT/loss_common.lean)
  takes the diagonal variance and agreement of the centered sums as inputs.
  Bounded drift coefficients let Lean [extend the sums](../Ellipsoid/CLT/loss_schedule.lean)
  to the same index $\lfloor\rho d^2\rfloor$. For fixed levels in $[3,5]$,
  Lean proves [agreement with level four](../Ellipsoid/CLT/covariance_levels.lean)
  by subtracting the accumulated drift from the coupled dimension difference.

The build also checks [Gaussian section moments](../Ellipsoid/CLT/gaussian_section.lean)
and [nearby-level laws](../Ellipsoid/CLT/level_coupling.lean) separately.

[Read the mathematical argument](critical-clt.md) ·
[Inspect the dependency graph](https://sofia.lc/blog/ellipsoid_blueprint/) · [Verify locally](building.md)
