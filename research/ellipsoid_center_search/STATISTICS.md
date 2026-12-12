# Estimating the center without assuming it

The primary analysis uses independent point clouds at every `(d, n, replicate)`.
It fits

\[
p_d(n)=\Phi\!\left(\frac{c_d-(n-1/2)}{s_d}\right),\qquad
\beta_d=\frac{c_d-d^2/4}{d}.
\]

Both `beta_d` and `s_d/d` are free. The conjectural values `1/4` and
`sqrt(4/pi^2 - 1/4)` are not constraints on the fit. The half-integer correction
interprets the fit as a latent approximation to the integer threshold `N` with
`p_d(n)=Pr(N>=n)`. The actual fitted 50% point in sample size is `c_d+1/2`.
Setting the correction to zero changes the reported `c_d` by `1/2`, hence
`beta_d` by `1/(2d)`; it cannot change a limiting coefficient of `d`.

The implemented fit requires at least three sample sizes with both feasible
and infeasible observations. It reports the inverse observed-Hessian uncertainty,
a binomial deviance diagnostic, and optional within-grid bootstrap intervals.
The synthetic tests verify the score and Hessian numerically and recover free
center and width parameters. Synthetic results are not ellipsoid experiments.

## Unresolved solver outcomes

Every sample is counted, including `unknown`. At each grid point, if `F` trials
are feasible and `U` unresolved out of `T`, the empirical feasibility probability
lies in `[F/T, (F+U)/T]`. The reported approximate sampling interval takes the
lower Wilson endpoint for `F` successes and the upper endpoint for `F+U`.
These intervals are pointwise, not simultaneous confidence bands.

If any trial at a dimension remains unresolved, the primary probit estimate
for that dimension is withheld. Solver failure can depend on the instance,
so dropping unresolved trials or converting them to infeasible would bias the
center. Retrying the same `trial_id` does not increase the sample count. An
inconsistent feasible/infeasible decision raises an error.

## Finite-size extrapolation

The analysis compares weighted fits

\[
\beta_d=\beta_\infty+a/d,
\qquad
\beta_d=\beta_\infty+a/d+b/d^2,
\]

and repeats the first fit after dropping the smallest dimension. At least one
residual degree of freedom is required. Reported errors are inflated when
residual scatter exceeds the dimension-level sampling errors. This does not
bound omitted corrections. Changes under omitting small dimensions or adding
the quadratic term are evidence of extrapolation uncertainty. A CLT itself,
Gaussian shape, and uniform integrability are not established by these fits.

The same comparisons are supplied for the normalized width. Inspect transition
curves and empirical quantiles before trusting the fitted normal family.

## Prefix threshold experiments

Shared-prefix bisection outcomes must not be counted as independent Bernoulli
trials. A threshold record stores an inclusive integer interval `[lo, hi]`
containing its threshold. The analysis retains every interval and reports bounds
on empirical means and quantiles. Approximate confidence intervals use the
lower and upper endpoint sample means, with Bonferroni normal bounds, or paired
endpoint bootstrap intervals. The bounds remain valid as sample bounds even if
wide brackets arise preferentially on difficult instances. Intervals wider
than `0.1d` flag the aggregate as unsuitable for a precise center estimate.

## Production sampling

Use a pilot to select dimensions and a grid spanning both transition shoulders,
then choose a fixed production sample count. Reusing the pilot as if it had a
fixed design, repeatedly testing for significance, or stopping exactly when a
confidence interval becomes narrow can invalidate nominal coverage. A dedicated
confidence-sequence analysis would be needed for unrestricted adaptive stopping.
