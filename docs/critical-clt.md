# Proof guide for the Gaussian ellipsoid CLT

[Statement](results.md) · [Solution](../solution.lean) · [Machinascript](../ellipsoid_blueprint/machinascript.pdf) · [Proof map](https://sofia.lc/blog/ellipsoid_blueprint/)

The notation and statement numbers in this guide follow the machinascript.
The [Lean dependency guide](overview.md) explains differences in notation
and proof structure.

For independent standard Gaussian points $g_1,g_2,\ldots$ in
$\mathbb R^d$, the fitting threshold $N_d$ is the largest $n\in\mathbb N$ for which the first
$n$ points fit. Lean proves [`infinite_threshold_CLT`](../Ellipsoid/CLT.lean)
by calculating $\Pr(N_d\ge m)$ for integer sample sizes

$$
m=\frac{d^2}{4}+\left(\frac14-\kappa\right)d-xd+o(d),\qquad
\kappa=\frac{352}{225\pi^2},\qquad \sigma^2=\frac4{\pi^2}-\frac14 .
$$

Positive $x$ means fewer rows and a higher fitting probability.
For every fixed $x$, the target probability is $\Phi(x/\sigma)$, where
$\Phi$ is the standard normal distribution function.
[The tail identity](critical-window.md) explains why this limit is equivalent
to Theorem 1.1,
$(N_d-d^2/4)/d\Rightarrow\mathcal N(1/4-\kappa,\sigma^2)$.

The proof combines three results. Proposition 1.2 gives the Gaussian law
of the dimension surplus. Proposition 2.5 gives a fit on a surplus, and
Proposition 2.8 excludes a fit on a deficit, up to vanishing error for
each fixed positive margin.

## Expose the first rows and reserve the rest

Reserve the last $r=\lfloor d(\log d)^{\gamma_{\mathrm{res}}}\rfloor$
rows and expose the first $m_0=m-r$. Both sign tests use this same
reserved block. The paper takes a sufficiently large fixed exponent,
and Lean's [`lastBlockSize`](../Ellipsoid/CLT/pilot.lean) uses $1000$. Increasing
$r/d$ keeps the accumulated error of the first $m_0$ cuts small. The last
$r$ rows must still detect a change of order $d$ in the remaining
dimension, so their support comparison needs relative error $o(h)$ for $h=d/r$.
Section 5.1 of the machinascript derives a sufficient condition on $\gamma_{\mathrm{res}}$
from the one-row error and the estimates for perturbed probes.

For a real trace level $a$, put $c(a)=1-a/d$ and let $\widehat K_\ell(a)$
consist of the positive semidefinite matrices satisfying

$$
g_i^\top Xg_i=c(a)\operatorname{tr}X,\qquad i\in[\ell].
$$

Let $K_\ell(a)$ impose the additional cap $dX\preceq 10(\operatorname{tr}X)I_d$.
Write $D_\ell(a)=\delta(K_\ell(a))$ and $\widehat D_\ell(a)=\delta(\widehat K_\ell(a))$.
At level four write $K_\ell=K_\ell(4)$ and $D_\ell=D_\ell(4)$.
For $d>4$ a [nonzero member of $K_m$](signed-angular-sections.md) gives a fit by
rescaling. To exclude a fit we must allow every level and remove the cap.

Independently of the sample, draw $G\sim\mathrm{GOE}_d$ from the Gaussian
orthogonal ensemble. In the Frobenius normalization the entries on and
above the diagonal are independent, with variance $1$ on the diagonal
and $1/2$ above it. Put

$$
Q_K(G)=\|\Pi_K G\|_F^2,\qquad
\delta(K)=\mathbb E_G Q_K(G),\qquad
Z_d=\frac{D_{m_0}-r}{d}.
$$

Here $\Pi_K$ is nearest-point projection. On a linear subspace, $\delta(K)$
is its ordinary dimension. On a cone, Lemma 2.1 relates the length
of the projection to the largest value of a linear functional,

$$
\sqrt{Q_K(G)}=\sup_{X\in K,\ \|X\|_F\le1}\operatorname{tr}(GX).
$$

The *dimension surplus* $Z_d$ compares the statistical dimension remaining
after the first $m_0$ rows with the number of equations still to be imposed.
A surplus of $\varepsilon d$ in dimension changes the corresponding
length by only $\sqrt{r+\varepsilon d}-\sqrt r\sim\varepsilon d/(2\sqrt r)$.
This is the gap the estimates for the reserved rows must resolve.

## Where the two constants come from

The [initial projection](../Ellipsoid/CLT/goe_limit.lean) replaces
the negative eigenvalues of $G$ by zero. The cap changes this projection
only on an event of exponentially small probability. Lemma 3.3 uses
McCoy and Tropp's variance formula to obtain
$d^{-2}\operatorname{Var}_G Q_{K_0}(G)\to 1/4+4/\pi^2$.

For comparison, a uniformly random hyperplane removes exactly
$1-\mathbb P\{\Pi_KG=0\}$ units of statistical dimension on average.
This is the mean in the conic Crofton formula (Section 4.1). If all the
rows are replaced by Gaussian matrices with the same mean and covariance,
known results give the limit $\mathcal N(1/4,\sigma^2)$ (Section 4.1). The
rank-one rows keep the variance and lower the mean by $\kappa$. Lean proves
an equivalent [Laplace transform identity](../Ellipsoid/CLT/section_transform.lean).
Lean derives the [mean, second moment and total variance](../Ellipsoid/CLT/gaussian_section.lean)
as supplementary results. The CLT uses the
[characteristic function identity](../Ellipsoid/CLT/section_characteristic.lean)
to compare the Gaussian and rank-one cuts.

A fresh row $g$ cuts the cone by the hyperplane orthogonal to
$A=A(a)=(gg^\top-c(a) I_d)/\sqrt2$. By Lemma 2.1 the new energy is

$$
Q_{K\cap A^\perp}(G)=\inf_{t\in\mathbb R}Q_K(G+tA/d).
$$

The loss is the decrease from $t=0$ to this infimum. Convexity
means only one ray can give a strict decrease. Integrating the negative
part of the derivative on both rays $A$ and $-A$ gives that loss. Pairing the rays in the
[Fourier expansion](../Ellipsoid/CLT/fourier_correction.lean) cancels
the odd correction. Lemma 4.1 gives a mean cost per row of
$1+2\mathfrak d(a)/d$ up to a controlled error, where

$$
\mathfrak d(a)=\frac{8}{9\pi^2}
        \left(\frac{88}{25}+(a-4)^2\right).
$$

In Lemma 4.9, [Gaussian integration](../Ellipsoid/CLT/gaussian_drift.lean)
of the model polynomial gives the constant $88/25$. The square
contributes $(a-4)^2+288/25$ and the remaining terms subtract eight,
after factoring out $8/(9\pi^2)$. The minimum is at $a=4$.
A bounded coefficient error suffices for the
first few cuts. A rotation of two GOE probes controls the middle cuts,
and four shifted supports control the late cuts. Together these give
an $o(d)$ bound on the sum of absolute errors in the conditional means
with high probability (Corollary 5.13).
The full PSD cone has statistical dimension
$\delta_d=d(d+1)/4$, so $(\delta_d-m)/d\to\kappa+x$.
Since $m_0/d^2\to1/4$, the accumulated correction to the loss in units of
$d$ is $2m_0\mathfrak d(4)/d^2\to\mathfrak d(4)/2=\kappa$.
Subtracting this correction leaves $x$ as the mean of the Gaussian limit.

To get the variance in the machinascript, let $Y_\ell=D_\ell-D_{\ell+1}$. Track the sum
of the variance left in the probe and the accumulated conditional
variances of the losses. After $\ell$ cuts this sum is

$$
\operatorname{Var}_G Q_{K_\ell}(G)
+\sum_{k<\ell}\operatorname{Var}(Y_k\mid g_1,\ldots,g_k).
$$

Proposition 5.16 shows that each cut in the interior decreases this sum
by two in conditional mean to leading order. By the reserve, the probe
contributes $o_{\mathbb P}(d^2)$. After division by $d^2$ the row
variances therefore sum to $1/4+4/\pi^2-2/4+o_{\mathbb P}(1)$.
Lemma 7.1 gives the Gaussian limit of the sum of centered losses
divided by $d$. Together with the drift this
proves $Z_d\Rightarrow\mathcal N(x,\sigma^2)$ (Proposition 1.2).

### How Lean computes the predictable variance

Lean uses the [covariance process](../Ellipsoid/CLT/covariance_transport.lean)
of Proposition 5.16. On the diagonal,

$$
U_\ell(1)=\frac{C_\ell(1)+B_\ell}{d^2},\qquad
C_\ell(1)=\operatorname{Var}_G Q_{K_\ell}(G),\qquad
B_\ell=\sum_{k<\ell}\operatorname{Var}_k(Y_k).
$$

The [pilot bracket identity](../Ellipsoid/CLT/covariance_four.lean)
identifies $B_\ell/d^2$ with the predictable variance of the centered
sum in Section 7. For level four Lean proves [uniformly up to the reserve](../Ellipsoid/CLT/covariance_pilot.lean)
that

$$
U_\ell(1)+2\ell/d^2=\sigma^2+1/2+o_{\mathbb P}(1).
$$

The proof of uniformity at level four uses two frequencies. Given the
exposed rows, use a fresh GOE probe $G$ and form the
[weighted characteristic function](../Ellipsoid/CLT/loss_frequency.lean)

$$
T_\ell(t)=e^{-t^2(B_\ell/2+\ell)/d^2}
\mathbb E_G\exp\left(\mathrm i t\frac{Q_{K_\ell}(G)-D_\ell}{d}\right).
$$

The [initial energy CLT](../Ellipsoid/CLT/goe_limit.lean) gives the limits
$c=\exp(-(\sigma^2+1/2)/2)$ and $c^4$ at frequencies one and two.
A [one-cut estimate](../Ellipsoid/CLT/loss_balance.lean) controls how
much the expected real parts can change. The error terms involving the
squared imaginary part and squared modulus
[telescope up to any earlier stopping index](../Ellipsoid/CLT/loss_telescope.lean),
so the two expectations still tend to $c$ and $c^4$ there.

A [Gaussian approximation](../Ellipsoid/CLT/loss_probe.lean) uniform over
the cones gives $\operatorname{Re} T_\ell(2)=(\operatorname{Re} T_\ell(1))^4+o(1)$.
Thus the first real part has limiting mean $c$ and limiting fourth
moment $c^4$. By [strict convexity](../Ellipsoid/CLT/loss_convexity.lean)
it [converges in probability](../Ellipsoid/CLT/loss_concentration.lean)
to $c$. This excludes an [early stop due to excess variance](../Ellipsoid/CLT/loss_bracket.lean)
with high probability. Stop again at the first deviation of the real
part from $c$. Concentration at that index controls the entire path.
Since $\operatorname{Re} T_\ell(1)$ differs from
$\exp(-U_\ell(1)/2-\ell/d^2)$ by at most $800/d$, taking logarithms
gives the uniform estimate.

At the reserve, [Gaussian Poincaré](../Ellipsoid/CLT/covariance_nested.lean)
bounds the [terminal probe variance](../Ellipsoid/CLT/loss_terminal.lean)
by four times the remaining dimension. Thus $C_{m_0}(1)/d^2=o_{\mathbb P}(1)$.
Subtract the estimates at $0$ and $m_0$ and use $m_0/d^2\to 1/4$ to get

$$
B_{m_0}/d^2=C_0(1)/d^2-1/2+o_{\mathbb P}(1)
=\sigma^2+o_{\mathbb P}(1).
$$

Section 7 now applies directly. Lean checks the
[moments of the stopped losses](../Ellipsoid/CLT/loss_moments_stopped.lean),
[applies Lemma 7.1](../Ellipsoid/CLT/loss_limit.lean) to their centered
sum and [restores the drift](../Ellipsoid/CLT/loss_drift.lean) to prove
[Proposition 1.2](../Ellipsoid/CLT/rank_one_lower.lean).

### One shifted energy at a time

In [Lemma 5.9](../Ellipsoid/CLT/level_shift_transport.lean) fix the
history and choose $q$ before drawing the next row. The truncated loss
$Y_T(q)$, called $J$ in this part of Lean, is still random in that row.
With $R=\delta_d-\ell$ and $q_-=q-q(1+q^2)/(2R)$, equation (16) reads

$$
E_{\ell+1}(q)\le (1+q^2/R)E_\ell(q_-)
 + C(\log d)^{10}(d/R+q^2\eta^2)
 + \mathbb E_\ell Y_T(q)-Y_T(q).
$$

The [convexity estimate at the previous shift](../Ellipsoid/CLT/shift_scalar.lean)
absorbs the quotient $F/\Lambda$ in (15). The remaining square is
controlled by the deviation in (14). Lean uses these probe bounds, the
exceptional energy estimate and the lower bound on the mean loss as
inputs. It proves the centering and the $304(\log d)^2$ second moment
bound using the [truncated loss](../Ellipsoid/CLT/level_shift_average.lean).
The [fixed-level iteration](../Ellipsoid/CLT/level_shift_iteration.lean)
uses a separate estimate with larger logarithmic powers.

### Two systems on the same rows

The [common-cut identity](../Ellipsoid/CLT/covariance_cut.lean)
holds at every probe correlation $c\in[0,1]$. Total covariance gives

$$
d^2\mathbb E_\ell\Delta U_\ell(c)=
\operatorname{Cov}(L_i,L_j)-
\operatorname{Cov}(L_i,Q_j)-
\operatorname{Cov}(Q_i,L_j).
$$

The [single-system hypotheses](../Ellipsoid/CLT/covariance_inputs.lean)
include the interior geometry, the line approximation and its derivative
from Lemma 5.14, a fourth moment bound on the loss, the escape bounds
and the ray expansion (5.3) with an exceptional-probe estimate.
Each system supplies these at its own level. They imply the three
covariance estimates uniformly for $0\le c\le1$.

For [the product of the losses (5.4)](../Ellipsoid/CLT/covariance_product.lean),
[minimizing the quadratic](../Ellipsoid/CLT/covariance_loss_limit.lean)
gives $L_i=h_i^2+o_{L^2}(1)$. Conditional on the probes, every linear
combination of $h_i$ and $h_j$ is a quadratic form in the fresh row.
[Polarization](../Ellipsoid/CLT/covariance_statistics.lean) gives
$\mathbb E h_i^2h_j^2=1+2q^2+o(1)$, where $q=q_\ell(c)$ is now the
normalized overlap. Centering removes the one.

For [the mixed term (17)](../Ellipsoid/CLT/covariance_mixed.lean),
an $o_{L^2}(1)$ loss error alone would be multiplied by fluctuations
of order $d$. Instead [split the old energy](../Ellipsoid/CLT/covariance_ray.lean)
on the two rays. With $b=cp_j/p_i$, the translated term contributes
$b^2/2$ by [radial regression](../Ellipsoid/CLT/covariance_radial.lean).
Lean takes the symmetric part of the ambient Gaussian matrix for this
GOE norm. On the original ray, [integrating in time](../Ellipsoid/CLT/covariance_polynomial.lean)
gives the leading term

$$
\frac{2b}{3}\mathbb E[h_i^3 h_j]-\frac{b^2}{6}\mathbb E[h_i^4]
=2bq-\frac{b^2}{2}+o(1).
$$

The quadratic terms cancel. Near time zero, the integrated tail bound
starting at zero gives a bounded pairing. In the interior,
[exchanging the probes](../Ellipsoid/CLT/covariance_local.lean) gives the
other mixed term. Applying the one-cut identity now gives
[equation (18)](../Ellipsoid/CLT/covariance_transport.lean).

At $c=1$, adding the two diagonal steps and subtracting twice the cross
step gives the [drift of the difference](../Ellipsoid/CLT/covariance_difference.lean).
When the two radii agree its leading term is $-4(1-q)^2$.

For the martingale part, the
[second moment bound](../Ellipsoid/CLT/covariance_fluctuation.lean)
reduces to fourth moments, the error in replacing each loss by $h^2$,
and two mixed pairings. One can control a squared pairing by taking
[two independent probes](../Ellipsoid/CLT/covariance_replicas.lean)
and the same row. For a proxy $H(g,z)$ and old energy $Y(z)$, put
$R(z,z')=\mathbb E_g[H(g,z)H(g,z')]$. For every constant $b$,

$$
\mathbb E_g\operatorname{Cov}_z(H(g,z),Y(z))^2
\le \|R-b\|_{L^2(z,z')}\operatorname{Var}_z(Y).
$$

The constant drops out against the product of two independent centered
energies. This gives an alternative to differentiating the projection
if the conditional product converges in $L^2$. The general martingale and endpoint results still require the corresponding
moment, tail and stopping bounds for the histories being compared.

[Martingale orthogonality and a first crossing](../Ellipsoid/CLT/covariance_max.lean)
control the fluctuations uniformly. The [two-system argument](../Ellipsoid/CLT/covariance_pair.lean)
uses the nonpositive drift and a bound on the remaining rows to compare
the centered sums at separate endpoints. For nested initial cones the
initial variance costs at most four times the gap in dimensions.
For the actual ellipsoid sample, Lean proves
[agreement between any fixed level in $[3,5]$ and level four](../Ellipsoid/CLT/covariance_levels.lean)
using the coupled dimensions and their accumulated drifts.

## Why the sign decides fitting

### Completion on a surplus

Map the trace-one slice of $K_{m_0}$ to its vector of residuals on the
reserved rows. If zero lies outside this compact convex image, some
weighted sum of residuals is strictly positive everywhere on the slice.
The weights of this separator can depend on all the data.

To control these weights, first take a separator for all $m$ equations
and normalize it to have absolute mass one.
Proposition 3.13 uses a nuclear norm estimate of Koehler and Sohn to
split off its largest coordinates. They carry little absolute mass,
and the normalized remainder has small maximum entry. Condition on the
rows of those large coordinates and keep their contribution fixed in
the Gaussian comparison. If the remainder concentrates too much mass
on large entries, Proposition 3.15 gives a capped matrix with negative
total weighted residual, contradicting separation. Lemma 3.16 bounds
the resulting tail mass. The [formal proof](overview.md#how-lean-uses-the-two-games)
constructs a correction that satisfies the selected equations exactly.
For the smoothed separator, [Lemma 3.4](../Ellipsoid/CLT/game_rows.lean)
bounds the sum of the third derivative costs over all rows using one
set of weights on strategy pairs. This gives the smooth comparison
behind [Proposition 3.5](../Ellipsoid/CLT/separator_transfer.lean).

Proposition 3.17 restricts the separator to a random block of $r$ rows,
then uses exchangeability to handle the last block in the original order.
The spectral cap bounds the largest reference measurement by
$O(\sqrt{\log d})$ with high probability. For the rescaled separator
the total absolute mass of the large weights times this bound
is $o(d/\sqrt r)$, so these coordinates cannot erase the surplus.
On $Z_d\ge\varepsilon$, the uniform support bound
of Proposition 2.3 contradicts strict separation for those weights except
on an event of vanishing probability. This proves [completion](../Ellipsoid/CLT/rank_one_lower.lean)
for each fixed $\varepsilon>0$ (Proposition 2.5).

### Exclusion on a deficit

At level $a=4+\theta$, let $\mathcal X_\theta$ be the trace-one slice
of $\widehat K_{m_0}(4+\theta)$. Define $f_w(\theta)$ as the supremum of
$\sum_{i\in[m]\setminus[m_0]}w_i(g_i^\top Xg_i-c(4+\theta))$ over $\mathcal X_\theta$,
with value $-\infty$ for an empty slice.
Keeping the weights fixed makes $f_w$ concave (Lemma 2.2).
A fit would give $f_w(\theta)\ge0$ at some level. Coupling the levels
on the same sample, removing the cap and evaluating the reserved-block
score (Propositions 5.17 and 5.18 and Corollary 6.7) yield weights for
which, at each fixed $|\theta|\le1$,

$$
f_w(\theta)=Z_d-\frac{4\theta^2}{9\pi^2}+o_{\mathbb P}(1).
$$

On a deficit $Z_d\le-\varepsilon$, Lemma 2.6 needs this estimate only at
$0$ and $\pm\theta_0$ for a small fixed $\theta_0>0$. Concavity then forces $f_w$ below
zero at **every** level with vanishing probability of error. This is the
[exclusion step](../Ellipsoid/CLT/rank_one_upper.lean) of Proposition 2.8.

Lean uses the surplus CLT here as well. [`Score.pilot_tight`](../Ellipsoid/CLT/score_complete.lean)
shows that $\Pr(|Z_d|>\log d)\to0$, so the width estimates only need to
control the score inside this band. For each sign of a small step $s$,
the [directional test](../Ellipsoid/CLT/offset_directional.lean) uses
offsets $-s,0,2s$. Each test can choose its own weights.
Every fit has one trace level, so testing both signs covers all levels.

### From the sign to the CLT

Consequently the fitting probability lies between
$\Pr(Z_d\ge\varepsilon)-o(1)$ and $\Pr(Z_d\ge-\varepsilon)+o(1)$.
By Proposition 1.2 the two bounds tend to $\Phi((x-\varepsilon)/\sigma)$
and $\Phi((x+\varepsilon)/\sigma)$. Letting $\varepsilon$ decrease to zero
gives $\Phi(x/\sigma)$. The [integer cutoff](critical-window.md)
converts these tails to weak convergence on the infinite sample.
Finally, [`map_infiniteLastFit`](../Ellipsoid/CLT/infinite_sample.lean)
transfers the law to the [finite, rescaled sample](results.md), giving
[`ellipsoid_threshold_CLT`](../Ellipsoid/CLT.lean) after centering.

[Detailed Lean dependencies](overview.md) ·
[Build and verify](building.md) · [Module index](module-index.md)
