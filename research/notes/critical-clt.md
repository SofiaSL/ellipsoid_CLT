# Critical window for Gaussian ellipsoid fitting

**Lean proves the critical-window law for unrestricted Gaussian ellipsoid fitting.**
The last fitting prefix, centered at $d(d+1)/4-352d/(225\pi^2)$ and divided by $d$,
converges in distribution to a centered Gaussian with variance $4/\pi^2-1/4$.
The theorem `ellipsoid_threshold_CLT` has no hypotheses. The probability version,
`rankOne_fit_probability`, takes only the limiting offset of the sample count.

[Lean entry point](../../roadmap/ellipsoid_clt.lean) · [Proof inventory](critical-clt-missing-steps.md) ·
[Paper argument](signed-angular-disproof.pdf) ·
[Experiments and research archive](../README.md) ·
[Standalone LaTeX source](signed-angular-disproof.tex) · [Proved polynomial window](critical-window.md)

## Two centers and one coordinate system

Let $N_d$ be the last fitting prefix of an ordered Gaussian sample, allowing
degenerate ellipsoids. Write $P_T(d,m)=\Pr(N_d\ge m)$ and let $P_J(d,m)$
be the fitting probability for the one-leg surrogate. Fix
$$
\mu_d=\frac{d(d+1)}4,\qquad \kappa=\frac{16}{9\pi^2},\qquad
\sigma^2=\frac4{\pi^2}-\frac14,\qquad s=\frac{3\kappa}{25}.
$$
In Lean, `CriticalScale m α` still means $(c_d-m(d))/d\to\alpha$ with
$c_d=\mu_d-\kappa d$. Positive $\alpha$ means fewer points. Keeping this
coordinate lets us compare both models at exactly the same integer sample count.

| Quantity | Center | Value at offset $\alpha$ | Status |
|---|---|---|---|
| One-leg benchmark | $c_d$ | $p(\alpha)=\Phi(\alpha/\sigma)$ | Proved in Lean by `oneLeg_fit_profile`. |
| Actual Gaussian points | $c_d^*=c_d+sd=\mu_d-(22\kappa/25)d$ | $q(\alpha)=\Phi((\alpha+s)/\sigma)$ | Proved in Lean by `shiftedFitProfile`. |
| Signed angular response | Same sample count in both models | $q(\alpha)-p(\alpha)$ | Proved in Lean by `signedResponse_limit`. |

Here $\Phi$ is the standard Gaussian CDF. Strict monotonicity gives
$q(\alpha)>p(\alpha)$ at every fixed offset. At $m(d)=\lfloor c_d\rfloor$,
the limiting fitting probability is about $0.52187192$ for actual samples
and $1/2$ for the one-leg model.
[Reference constants](../../roadmap/ellipsoid_clt_profile.lean) ·
[Shift and strict inequality](../../roadmap/ellipsoid_clt_sections.lean)

## Which constant is $\kappa$?

Lean uses `kappa` for the one-leg coefficient $\kappa_J=16/(9\pi^2)\approx0.18012655$.
In [the sections module](../../roadmap/ellipsoid_clt_sections.lean), `kappaT` names
the unrestricted coefficient $\kappa_T=352/(225\pi^2)\approx0.15851136$.
The definition `sectionCenter` uses it to give
$$
c_d^*=\frac{d(d+1)}4-\kappa_T d\approx\frac{d^2}4+0.09148864\,d.
$$
For a fixed trace-normalized level $1-\lambda/d$, the
[correction calculation](signed-angular-coupling.md) gives
$$
 \kappa(\lambda)=\frac{352}{225\pi^2}
                 +\frac{\kappa_J}{4}(\lambda-4)^2 .
$$
The [Lean arithmetic check](../../scripts/check_angular_coefficient.lean)
verifies the polynomial expansion, its Hermite weights and the unique minimum at
$\lambda=4$. The [Fourier calculation](../../roadmap/ellipsoid_clt_fourier_correction.lean)
proves the integral formula at the limiting polynomial. The [matching probability bounds](../../roadmap/ellipsoid_clt_rank_one_upper.lean)
identify this minimum with the unrestricted coefficient $\kappa_T$.

## What determines the center

The [dependency check](../../scripts/check_clt_dependencies.lean) follows both
statements and proofs. In `ellipsoid_threshold_CLT` the center appears through
`sectionCenter`. Its value is justified by the pilot drift, completion and
exclusion. The rank-one proof does not require the one-leg law.

Lean proves `rankOne_center_iff` for **any** integer schedule $m(d)$,
$$
 P_T(d,m(d))\longrightarrow\tfrac12
 \quad\Longleftrightarrow\quad
 \frac{\mu_d-m(d)}d\longrightarrow\kappa_T.
$$
To recover the location from the probability, compare the schedule
with the two rounded cutoffs at normalized displacements $\kappa_T\pm\eta$.
Strict monotonicity of the limiting Gaussian profile separates their limiting
probabilities from $1/2$. Monotonicity in the number of equations then traps
$m(d)$ between the two cutoffs. No prior convergence of its displacement is needed.

The [pilot law](../../roadmap/ellipsoid_clt_pilot_law.lean) explains the factor
$1/2$ in the correction. Write $D_*$ for the [one-row drift](../../roadmap/ellipsoid_clt_coefficient.lean).
At the critical scale, $j/d^2\to 1/4$, since $r=\lfloor d(\log d)^{1000}\rfloor=o(d^2)$ and
$j=m-r$. Lean proves
$$
   2 D_*\frac{j}{d^2}\longrightarrow \frac{D_*}{2}
     =\frac{352}{225\pi^2},
   \qquad
   \frac{\mu_d-m}{d}-2D_*\frac{j}{d^2}\longrightarrow\alpha+s.
$$
The first equality uses only the fixed polynomial calculation and the schedule.
The [stopped comparison](../../roadmap/ellipsoid_clt_rank_one_lower.lean) verifies the resulting pilot law.

## The proof for actual points

For independent standard Gaussian $g_i$, let $K_l$ be the cone of matrices satisfying
$$
0\preceq X,\qquad d X\preceq 10\operatorname{tr}(X)I,\qquad
g_i^\top Xg_i=(1-4/d)\operatorname{tr}(X)\quad(1\le i\le l).
$$
Lean proves that $K_m\ne\{0\}$ is equivalent to the existence of a trace-one
witness (`CappedFit`). For $d>4$ this implies an unrestricted fit by rescaling.
Reserve $r=\lfloor d(\log d)^{1000}\rfloor$ rows and call the section after
$j=m-r$ rows the pilot cone. Its statistical dimension is
$\delta_j=\mathbb E_G\sup_{X\in K_j}(2\langle G,X\rangle-\|X\|_F^2)$
for an independent Frobenius-standard symmetric Gaussian $G$. Lean proves
integrability of the Gaussian objective and measurability of the events $E_t=\{\delta_j\ge r+td\}$.
[Capped event](../../roadmap/ellipsoid_clt_capped.lean) · [Pilot dimension](../../roadmap/ellipsoid_clt_pilot.lean)

Let $A$ be the unrestricted fit event and $C$ the capped fit event.
For $d>4$, $\eta>0$ and $\epsilon\ge0$, `pilot_bounds` proves
$$
\Pr(E_\eta)-\Pr(E_\eta\setminus C)+\Pr(A\setminus E_{-\epsilon})
\;\le\; P_T(d,m)
\;\le\; \Pr(E_{-\epsilon})+\Pr(A\setminus E_{-\epsilon}).
$$
The completed surplus and the fit on a deficit are disjoint. Both are genuine
fits. This finite inequality separates the work into three estimates.

| Intermediate claim | Probability statement | Consequence in Lean |
|---|---|---|
| `PilotLaw` | $\Pr(E_t)\to q(\alpha-t)$ for each real $t$ | Calibrates the two tails at the pilot stage. |
| `PilotCompletion` | $\Pr(E_\eta\setminus C)\to0$ for each $\eta>0$ | With the law, `sectionLowerBound_of_pilot` gives $\liminf P_T\ge q(\alpha)$. |
| `PilotExclusion` | $\Pr(A\setminus E_{-\epsilon})\to0$ for each $\epsilon>0$ | With the law, `sectionUpperBound_of_pilot` gives $\limsup P_T\le q(\alpha)$. |

### From capped witnesses to the exact probability

The [lower bound](../../roadmap/ellipsoid_clt_rank_one_lower.lean) combines
`pilotLaw` and `pilotCompletion`. It already rules out the historical center.

The [upper bound](../../roadmap/ellipsoid_clt_rank_one_upper.lean) compares
the same sample at levels $4$ and $4+x$. The change in pilot dimension
divided by $d$ converges in probability to $-\kappa x^2/4$. Removing the
operator cap costs $o_{\mathbb P}(d)$ in dimension. The resulting Gaussian
width estimates control the last-block scores at three levels.
[Trace localization and the directional test](../../roadmap/ellipsoid_clt_offset_directional.lean)
then rule out unrestricted fits on a fixed deficit, up to a probability tending
to zero. This is `pilotExclusion`. Together the three estimates give
`shiftedFitProfile`. [Proof inventory](critical-clt-missing-steps.md)

The finite inequality also gives
$P_T(d,m)=q(\alpha)+\Pr(A\cap\{\delta_j<r\})+o(1)$.
Since the exact profile is known, the probability of a fit on **any**
strict deficit tends to zero, even at zero margin (`deficitFitProb_zero`).

## Consequences for the threshold

It suffices to draw one cloud of $D=d(d+1)/2$ ordered points. Fitting is
monotone under restriction to shorter prefixes, and more than $D$ Gaussian
equations are almost surely inconsistent. Thus $\Pr(N_d\ge k)=\texttt{fitProb}(d,k)$
for every natural $k$, including $k>D$. Scaling the standard points to
covariance $I/d$ preserves the event. [Tail identity](../../roadmap/ellipsoid_clt_threshold.lean) ·
[Scaling invariance](../../model/invariance.lean) · [Overdetermination](../../random_matrix/overdetermined_fit.lean)

**Conditional target.** If the lower profile is sharp on every critical
schedule (`ShiftedFitProfile`), Lean gives
$$
\frac{N_d-c_d^*}{d}\Rightarrow\mathcal N(0,\sigma^2),
\qquad \sigma^2=\frac4{\pi^2}-\frac14\approx0.15528473.
$$
At fixed $x$ the CDF in standard-deviation units is eventually
$1-P_T(d,\lfloor c_d^*+\sigma xd\rfloor+1)$. The extra point handles exact
integer crossings. `section_threshold_cdf_eq` reuses the original cutoff
with argument $x+s/\sigma$. The corresponding fitting probability tends
to $\Phi(-x)$, giving the CDF $\Phi(x)$ by reflection. Convergence of
variances would require additional moment control.

The lower bound at all offsets alone yields fitting with probability
tending to one for $(c_d-m(d))/d\to+\infty$. The matching upper bound
alone yields probability tending to zero for offsets going to $-\infty$.
The earlier `fitProfile_iff_threshold_clt` at $c_d$ remains useful for
testing the historical claim. [Outer limits](../../roadmap/ellipsoid_clt_outer.lean) ·
[Threshold CLT](../../roadmap/ellipsoid_clt.lean)

## The independent-radius surrogate

Work in the real symmetric matrices with the Frobenius inner product and unit trace direction $e=I/\sqrt d$. The actual row is $Q=(gg^\top-I)/\sqrt2$. The surrogate draws independent $R,R'\sim\chi_d^2$ and a standard traceless Gaussian matrix $H^0$. Its row is

$$
B=Te+sH^0,\qquad T=\frac{R-d}{\sqrt{2d}},\qquad s=\frac{\sqrt{RR'}}d .
$$

Draw fresh noise for each row. Feasibility asks for a nonzero PSD matrix $X$ such that all $\langle B_i,X\rangle$ are equal. For the actual rows this is equivalent almost surely in the critical window to the repository's fitting event. Spanning guarantees that the common uncentered level of a nonzero PSD witness is positive, so it can be normalized to one. [Models, product law and event equivalence](../../roadmap/ellipsoid_clt_models.lean)

| Part of the surrogate calculation | Argument and status |
|---|---|
| Radial moments | Put $w=s^{-2}$ and $b=\mathbb E(wT)/\mathbb E w$. Weighting by $w$ changes both degrees of freedom to $d-2$. Lean proves $b=-\sqrt{2/d}$ and $\nu=\mathbb E[w(T-b)^2]=d/(d-2)$ for $d>2$. The shared-radius model gives $(d+2)/(d-2)$ for $d>4$. The ratio of the two excesses above one is exactly $1/2$. |
| Empirical trace load | Eliminating the common level leaves $S=\min_b\sum_i w_i(T_i-b)^2$. Lean proves the square completion, uniform third moment bound and empirical centering estimate. The triangular-array CLT is proved. At $k=m-1$ and $m\sim d^2/4$, the statistic $d(S-k)/(2k)$ tends to $\mathcal N(1,2)$. |
| Angular capacity | Conditional on the radii, rotate the $m-1$ contrast equations. On the trace-normalized PSD section, attainable distances along a fixed output axis form a compact interval $[0,C]$. Lean shows that fitting is the event $S\le C^2$ in law and that $C$ is independent of $S$ in this representation. |
| Haar calibration | Stretch the trace direction by $1+t/d$ in a standard symmetric Gaussian reference. Its statistical dimension is $\mu_d-\kappa td+o(d)$. The master Steiner identity gives intrinsic-volume variance as projection-energy variance minus twice the statistical dimension. The normalized intrinsic variance tends to $\sigma^2$. Apply the conic CLT and squeeze the Crofton intersection probability between adjacent integer tails at $m$ and $m-1$. |
| Recover the crossing | Calibrate $C$ against an independent $\chi^2_{m-1}$ trace load in the Gaussian reference. Deconvolve its limiting variance $2$. The rescaled capacity has mean $1+\alpha/\kappa$ and variance $\sigma^2/\kappa^2-2>0$. Crossing it with the independent surrogate load of mean $1$ and variance $2$ gives $\Phi(\alpha/\sigma)$. |

The [inventory](critical-clt-missing-steps.md) describes the checked proof of `oneLeg_fit_profile`. The Gaussian reference is modeled with $m-1$ contrasts because subtracting the common measurement removes one scalar degree of freedom. [Haar calibration](../../roadmap/ellipsoid_clt_haar.lean) · [Radial moments and surrogate profile](../../roadmap/ellipsoid_clt_proxy.lean)

The Gaussian reference uses the conic kinematic formula, the master Steiner formula and the positive-semidefinite cone variance calculation, and the intrinsic-volume CLT. Each applies to the indicated Gaussian cone calculation. The independent calculation supplies the benchmark for the signed gap. The proof of the lower bound for actual points uses its own section estimates. [Amelunxen, Lotz, McCoy and Tropp](https://tropp.caltech.edu/papers/ALMT14-Living-Edge-preprint.pdf) · [McCoy and Tropp, §6.2](https://arxiv.org/abs/1308.5265) · [Goldstein, Nourdin and Peccati](https://arxiv.org/abs/1411.6265)

## What the signed comparison measures

Replace one row at a time. In replacement $k$, keep the first $k$ rows genuine and the rows after $k$ surrogate. Remove the row at $k$ and let $\mathcal C_k$ be all PSD witnesses giving the remaining affine measurements $I+\sqrt2 B_i$ the common level one. When the average remaining measurement is at least $I/2$, the set has trace bound two. Call this event $G_k$. The lemma `cavity_compact` proves compactness and convexity on $G_k$. An empty set of witnesses has insertion probability zero. [Witnesses and good event](../../roadmap/ellipsoid_clt_transfer.lean)

Condition on the remaining rows, the inserted direction $u=g/\lVert g\rVert$, the independent length $R'$ and the traceless Gaussian noise. The remaining randomness is $y=1/R$. For a witness $X\in\mathcal C_k$ the required value of $y$ is explicit.

| Inserted row | Required inverse squared radius |
|---|---|
| Actual | $u^\top X u$ |
| Shared radial | $\operatorname{tr}(X)/d+\sqrt{2/[d(d+2)]}\langle H^0,X\rangle$ |
| Independent radial | $[(b+\sqrt{b^2+4c})/2]^2$, where $c=\operatorname{tr}(X)/d$ and $b=\sqrt{2R'}\langle H^0,X\rangle/d$ |

Each continuous function of $X$ takes a compact interval of values on a nonempty good cavity. Integrating out $y$ gives the difference of the inverse-chi-square CDF at the two endpoints. Write $A_k$ for the expected good-cavity insertion probability change from the shared-radius row to the true row, and $J_k$ for the change from the shared-radius row to the independent-radius row. Both use the **same** cavity. The finite comparison in Lean is

$$
\left|p_{\rm actual}(d,m)-p_{\rm surrogate}(d,m)-\sum_{k=0}^{m-1}(A_k-J_k)\right|
\le \sum_{k=0}^{m-1}\mathbb P(G_k^c).
$$

The error on the right tends to zero. The signed sum therefore measures the full difference between the two limiting profiles at each fixed offset.

1. `conditional_interval_formula` proves all three CDF increments. The proof resamples only the inserted radius, applies Fubini to the measurable insertion event, and uses compactness, convexity and atomlessness to compute each fiber probability. Empty cavities contribute zero. [Measure-preserving resampling](../../roadmap/ellipsoid_clt_resampling.lean)
2. `badCavity_sum_tendsto_zero` proves that the sum of the exception probabilities vanishes. Its finite-dimensional bound holds for every replacement index. [Cavity concentration](../../roadmap/ellipsoid_clt_cavity_concentration.lean)
3. `comparison_remainder_tendsto_zero` shows that the sum tracks $P_T-P_J$ up to $o(1)$. The [signed gap theorem](../../roadmap/ellipsoid_clt_signed_gap.lean) proves
   $$
   \lim_d \sum_{k<m}(A_k-J_k)= q(\alpha)-p(\alpha)>0.
   $$
   The theorem `floor_center_signed_gap` specializes this to $\Phi(s/\sigma)-1/2$ at the rounded reference center. The old admission `signed_angular_ghost_balance` has been removed. Its assertion survives as the proposition `SignedAngularGhostBalance`. [Comparison](../../roadmap/ellipsoid_clt_transfer.lean) · [Conditional counterexample](../../roadmap/ellipsoid_clt_sections.lean)

### Locating the discrepancy

Lean proves that the true-only crossings on backgrounds with a one-leg spectral margin and the one-leg-only crossings on backgrounds with a true-row spectral margin each have total mass $o(1)$. Since the true-row margin implies the one-leg margin, both crossing probabilities can be restricted to the same backgrounds lacking the true-row margin. The joint inverse-radius law also removes good cavities contained in a Frobenius ball of radius $d^{-4}$. Independent pairs of background equations also exclude cavities with any witness within $1/(128d\sqrt d)$ of a scalar matrix, with vanishing total probability. The remaining backgrounds must carry a positive total discrepancy. [Random-background bound](../../roadmap/ellipsoid_clt_scalar_exclusion.lean) [Narrow-cavity reduction](../../roadmap/ellipsoid_clt_narrow_cavity.lean) [Two-sided reduction](../../roadmap/ellipsoid_clt_true_insertion.lean) [One-leg rejection bound](../../roadmap/ellipsoid_clt_insertion_bound.lean) [Localization argument](cavity-spectral-margins.md) [Definitions and finite comparison](../../roadmap/ellipsoid_clt_transfer.lean)

Assuming the one-leg profile, Lean also proves that the balance at all critical schedules is equivalent to testing Gaussian averages of the original signed response. The smoothing width is fixed at $\sigma d$ rows. [Averaged comparison](signed-angular-interpolation.md#gaussian-averaging-at-a-fixed-critical-width)

There is already a discrepancy for a *fixed* traceless symmetric probe $A$ of Frobenius norm one. In the true row, $\mathbb E[\langle Q,A\rangle^2\mid R]=R^2/[d(d+2)]$. In the surrogate, $\mathbb E[\langle B,A\rangle^2\mid R]=R/d$. Multiplying by $T$ and averaging gives $2\sqrt{2/d}$ and $\sqrt{2/d}$, respectively. The section argument tracks the effect of the angular law on the optimizing witnesses. [Cubic correction](signed-angular-cubic.md) · [Independent Fourier heuristic](signed-angular-fourier.md)

### The proved exceptional-event bound

Put $n=m-1$ and $g_d=(2\lceil 2\sqrt d\rceil+1)^d$. For every $d\ge1$, $m\ge2$ and $k<m$, Lean proves
$$
\mathbb P(G_k^c)\le 4g_d e^{-n/18432}+3m e^{-d/512}.
$$
The Wishart estimate controls the true rows uniformly over unit directions. Each surrogate contributes $(R_i/d)I+\sqrt2\,s_iH_i^0$. The primary radii lie in $[7d/8,2d]$ and the ghost radii are at most $2d$ outside an event of probability at most $3m e^{-d/512}$. On this event of regular radii, clipping $s_i$ at two preserves the angular matrix. Given the two radii, each unit-direction angular measurement is centered Gaussian. Its clipped moment-generating function has variance proxy at most nine. Independence of the rows and a finite sphere grid bound the operator norm of the clipped sum. The radius failure is counted once per cavity. At critical scale $n\sim d^2/4$, so even the sum of these bounds over all $m$ replacements tends to zero. [Wishart and radius bounds](../../roadmap/ellipsoid_clt_wishart_tail.lean) · [Angular tail](../../roadmap/ellipsoid_clt_angular_tail.lean) · [Finite bound and critical limit](../../roadmap/ellipsoid_clt_cavity_concentration.lean)

### A single angular capacity for the whole sample

Normalize the vector of inverse squared radii by its sample mean and write it as $\mathbf1+\rho\theta$, where $\|\theta\|_2=1$. In either row model, the attainable distances along this ray form a compact interval whenever the mean shape matrix is positive definite. Lean identifies fitting with $\rho\le C$, where $C$ is the endpoint of that interval. For the true cloud this gives an exact identity of probabilities whenever $1\le d\le m$. For the one-leg sample the probability error is bounded by the chance that the normalized mean lacks a spectral floor, which tends to zero. Thus the original signed estimate is equivalent in Lean to agreement of the two whole-sample crossing probabilities. [True capacity identity](../../roadmap/ellipsoid_clt_global_capacity.lean) · [One-leg bound](../../roadmap/ellipsoid_clt_one_leg_capacity_bound.lean) · [Signed equivalence](../../roadmap/ellipsoid_clt.lean)

The conditional density of $\rho$ gives an averaged anti-concentration bound of order $\sqrt d$. A paper derivation couples the optimized one-leg capacity to the full-radial Gaussian capacity $C_G$ with difference $1/\sqrt{2d}+o_{\mathbb P}(d^{-1/2})$. After integrating out the radius, the remaining comparison is between the Gaussian CDF tests of the true capacity and the shifted $C_G$ at each critical offset. The proof still needs control of the optimized rank-one capacity at this precision. [Radial calculation and Gaussian test](critical-clt-global-radius.md) · [Gaussian correction and the true dual optimizer](critical-clt-angular-capacity.md)

### Local measurements of the gap

A literature review identifies a signed interpolation formula for rank-one Gaussian measurements. Paired simulations compare the true, one-leg, and shared-radius fitting probabilities inside the linear window. [Literature and numerical results](signed-angular-ghost-evidence.md)

On a fixed nonempty good cavity let $[L_T,U_T]$ and $[L_J,U_J]$ be the inverse-radius intervals of the true and independent-radius insertions. Their signed difference of insertion probabilities is exactly

$$
\int_{U_J}^{U_T} f_d(y)\,dy-\int_{L_J}^{L_T} f_d(y)\,dy,\qquad
 f_d(y)=\frac{y^{-d/2-1}e^{-1/(2y)}}{2^{d/2}\Gamma(d/2)}\quad (y>0),
$$

with the density zero for $y\le0$ and the integrals oriented. The shared-radius increment cancels on this same cavity. This expression singles out the joint law of the two upper extrema and the two lower extrema. The historical conjecture would require the signed mean per replacement to be $o(1/m)$. The proposed positive lower bound precludes that cancellation.

The exclusive-crossing identity now has an unconditional Lean proof. A radial dilation inequality for both cavity extrema also has a Lean proof. It bounds the cost of smoothing the insertion indicator in the argument below. [Linear tests and radial bounds](../../roadmap/ellipsoid_clt_signed_interval.lean)

Spherical and Gaussian integration by parts give an explicit Hessian formula for the signed response. Smoothing the indicator costs $O(d^{-1/2})$ after summing all replacement errors at critical scale. Evaluating the Hessian on the actual random cavities would give an independent way to compute the gap. There are good cavities with conditional discrepancies of both signs, including examples where all witnesses have operator norm $O(1/d)$ at trace one. [Interpolation formula and error bound](signed-angular-interpolation.md) · [Conditional counterexamples](signed-angular-cavities.md)

Binomial averaging over the number of true background rows gives a separate bound on the probability of disagreement. The total over sample sizes is bounded at each interior mixing parameter. This leaves open how much discrepancy concentrates at a specified critical sample size. [Finite mixture bounds](../../roadmap/ellipsoid_clt_signed_interpolation.lean)

## Building and verification

The actual-sample reductions build independently of the one-leg calculation.
Run these commands from the repository root.

```bash
export LEAN_NUM_THREADS=$(nproc)
lake build roadmap.ellipsoid_clt
lake env lean scripts/check_critical_clt.lean
lake env lean scripts/check_angular_coefficient.lean
lake build roadmap.ellipsoid_clt_signed_gap
lake env lean scripts/check_clt_dependencies.lean
grep -n '^[[:space:]]*sorry$' roadmap/ellipsoid_clt*.lean
```

The [statement checks](../../scripts/check_critical_clt.lean) spell out the center,
variance, fitting event and Gaussian limit. The [dependency audit](../../scripts/check_clt_dependencies.lean)
checks both models for admissions. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

In `EllipsoidFitting.CriticalCLT` use `rankOne_fit_probability` for the production
probability, `ellipsoid_standardized_CLT` for the standard normal law and
`ellipsoid_threshold_CLT` for fluctuations in units of $d$. The outer limits
are `rankOne_fit_below_window` and `rankOne_fit_above_window`.
