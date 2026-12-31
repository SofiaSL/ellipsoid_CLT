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
This follows from the conic kinematic formula. Section 4.1 also shows
that replacing the rows by Gaussian matrices with the same mean and
covariance gives the limit $\mathcal N(1/4,\sigma^2)$. The
rank-one rows keep the variance and lower the mean by $\kappa$. Lean proves
a [Laplace transform identity for uniform cuts](../Ellipsoid/CLT/section_transform.lean).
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
part of the derivative on the two rays gives that loss. Pairing the rays in the
[Fourier expansion](../Ellipsoid/CLT/fourier_correction.lean) cancels
the odd correction. Lemma 4.1 gives a mean cost per row of
$1+2\mu(a)/d$ up to a controlled error, where

$$
\mu(a)=\frac{8}{9\pi^2}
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
$d$ is $2m_0\mu(4)/d^2\to\mu(4)/2=\kappa$.
Subtracting this correction leaves $x$ as the mean of the Gaussian limit.

### One shifted energy at a time

In [Lemma 5.9](../Ellipsoid/CLT/level_shift_transport.lean) fix the
history and choose $q$ before drawing the next row. The truncated loss
$Y_T(q)$, called $J$ in this part of Lean, is still random in that row.
Write $R_k=\delta_d-k$ and let $\Xi_k(q)$ be the expected shifted
energy over the two probes, minus $R_k(1+q^2)$. With $R=R_\ell$ and
$q_-=q-q(1+q^2)/(2R)$, equation (16) reads

$$
\Xi_{\ell+1}(q)\le (1+q^2/R)\Xi_\ell(q_-)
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

## The surplus law from the projection energy

Lemma 4.2 computes how a cut changes the expectation of $f(Q)$ for
any continuously differentiable $f$ with bounded derivative. For the
truncated loss $L_T$, equation (4.1) reads

$$
\mathbb E_{A,G}[f(Q)-f(Q-L_T)]=2\mathbb E_G[J(G)f'(Q)],
$$

where $Q=Q_{K_\ell}(G)$ and $J$ is the paired ray integral. The choice
$f(q)=q$ gives the mean loss. To follow the distribution, fix $t\in\mathbb R$,
write $\xi=\mathrm i t/d$ and take $f(q)=e^{\xi q}$. Put
$\phi_\ell=\mathbb E_G e^{\xi Q}$ and $\psi_d=(1-2\xi)^{-1/2}$.
Write $\mathbb E_\ell$ for expectation given the first $\ell$ rows.
Corollary 5.13 supplies error bounds $b_\ell$ with sum $o(1)$.
Until the stopping time in that corollary, Lemma 5.14 gives

$$
\mathbb E_\ell\phi_{\ell+1}
=\psi_d^{-1}e^{-2\mu(4)\xi/d}\phi_\ell+O_t(b_\ell+d^{-3}).
$$

The factor $\psi_d^{-1}$ removes one degree of freedom from a chi-square
law of positive integer dimension. The exponential accounts for the
extra drift of a rank-one row.
The quadratic term of $\psi_d^{-1}$ matters because there are order $d^2$
rows. It comes from the term $(\|G\|_F^2-2\delta_d)/(4Q)$ in $2J(G)$.
Concentration lets us replace the denominator by $4D_\ell$.
Gaussian integration by parts and the homogeneity of $Q$ give

$$
\mathbb E_G[(\|G\|_F^2-2\delta_d)e^{\xi Q}]
=2\xi\mathbb E_G[Qe^{\xi Q}].
$$

Replacing $Q/D_\ell$ by one in the resulting expectation leaves
$\xi\phi_\ell/2$ to leading order. Multiplying by $-\xi$ gives the term
$-\xi^2\phi_\ell/2$ in (17).

Multiply $\phi_\ell$ by $\psi_d^\ell e^{2\mu(4)\xi\ell/d}$ to cancel
the factor in the recursion. The weights have modulus at most one, so
the errors remain summable by Corollary 5.13. The expected increments
telescope. An early stop has probability $o(1)$ and costs at most two
on that event. At the reserve, Proposition 5.3 gives $D_{m_0}=O(r)$
with high probability. Since $\operatorname{Var}_G Q_{K_{m_0}}\le4D_{m_0}$
and $\sqrt r=o(d)$, replacing the final energy by $D_{m_0}$ costs $o(1)$
in the characteristic function. This proves (18), namely

$$
\mathbb E e^{\mathrm i t Z_d}
=e^{-\xi(r+2\mu(4)m_0/d)}\psi_d^{-m_0}\phi_0+o(1).
$$

Let $N$ have the intrinsic-volume distribution of the PSD cone.
By the master Steiner formula and the negligible initial cap,
$\phi_0=\mathbb E\psi_d^N+o(1)$. Since $N-m_0=o_{\mathbb P}(d^2)$ and
$\log\psi_d=\xi+O_t(d^{-2})$, we can replace $\psi_d^{N-m_0}$ by
$e^{\xi(N-m_0)}$ in expectation. Both are bounded for fixed $t$.
Now $m_0+r=m$. The drift calculation above and the intrinsic-volume
CLT of Goldstein, Nourdin and Peccati (Section 4.1) give
$Z_d\Rightarrow\mathcal N(x,\sigma^2)$, proving Proposition 1.2.
The [Lean proof](overview.md#the-law-of-the-dimension-surplus) starts
from the Gaussian projection energy law directly.

## Why the levels share one fluctuation

The deficit test compares levels on the **same sample**. Separate
Gaussian limits would leave open the possibility of improving the fit
by choosing the trace after seeing the data. Section 5.8 compares
$a=4+\theta$ and $4$ for fixed $|\theta|\le1$.

Project one probe onto the two cones and normalize the projections
to unit length. Take a convex combination in which the two terms
contribute equal traces. This puts the combination in the
[midpoint cone](../Ellipsoid/CLT/joint_projection.lean) at level
$(a+4)/2$. While the remaining dimension is of order $d^2$, all three
cones have nearly the same support. The combination must therefore
have norm $1-o(1)$. The cap keeps both weights away from zero, so the
two unit vectors are close. Lemma 5.15 gives mean squared distance
$o(d^2)$ for the original projections.

Lemma 5.16 compares the losses from the same fresh row. On bounded
ray intervals the change of normal between levels costs $o(1)$. With
a common normal we can translate the probe back to its original Gaussian
law and use the projection distance bound. Ray tails and fourth moments
then give a conditional second moment of $o(1)$ for the difference of
the losses. This holds up to $(1/4-\varepsilon)d^2$ rows for any fixed
$\varepsilon>0$. On the remaining rows the second moment is bounded.

After conditional centering and stopping, the differences for distinct
rows are orthogonal. Their sum has second moment $o(d^2)+O(\varepsilon d^2)$.
Let $\varepsilon$ decrease to zero after taking the limit in $d$.
Only the difference of the conditional means remains on scale $d$.
Proposition 5.17 gives

$$
\frac{D_{m_0}(4+\theta)-D_{m_0}(4)}d
=-\frac{4\theta^2}{9\pi^2}+o_{\mathbb P}(1).
$$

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
the Gaussian comparison. If the remaining weights concentrate too much
mass on large entries, their Gaussian width falls below the width of
the test matrices. By [Gordon’s inequality](../ellipsoid_blueprint/index.html#lem:gaussian-game),
the expected minimum of the support function is at least this width gap
minus the cost of fixing the large coordinates. Corollary 3.7 transfers
the bound to rank-one measurements.
Proposition 3.15 then gives a capped matrix with negative
total weighted residual, contradicting separation. Lemma 3.16 bounds
the resulting tail mass. The [formal proof](overview.md#how-lean-bounds-separating-weights)
constructs a correction that satisfies the selected equations exactly.
For the smoothed separator, [Lemma 3.5](../Ellipsoid/CLT/game_rows.lean)
bounds the sum of the third derivative costs over all rows using one
set of weights on index pairs. This gives the smooth comparison
behind [Proposition 3.6](../Ellipsoid/CLT/separator_transfer.lean).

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
$\sum_{i=1}^r w_i(g_{m_0+i}^\top Xg_{m_0+i}-c(4+\theta))$ over $\mathcal X_\theta$,
with value $-\infty$ for an empty slice.
Keeping the weights fixed makes $f_w$ concave (Lemma 2.2).
Coupling the levels on the same sample, removing the cap and evaluating the reserved-block
score (Propositions 5.17 and 5.18 and Corollary 6.7) yield weights for
which, at each fixed $|\theta|\le1$,

$$
f_w(\theta)=Z_d-\frac{4\theta^2}{9\pi^2}+o_{\mathbb P}(1).
$$

On a deficit $Z_d\le-\varepsilon$, Lemma 2.6 needs this estimate only at
$0$ and $\pm\theta_0$ for a small fixed $\theta_0>0$. Concavity then gives
$\sup_\theta f_w(\theta)<-\varepsilon/2$ with vanishing probability of error.

The proof of [Proposition 2.8](../ellipsoid_blueprint/index.html#prop:deficit-fit)
turns this bound into **a certificate on all rows**.
Set $y_{m_0+i}=-w_i$ and vary the first $m_0$ weights with $\sum_j y_j=0$.
For $H(y)=\sum_j y_jg_jg_j^\top$, minimax gives

$$
\sup_y\lambda_{\min}(H(y))=-\sup_\theta f_w(\theta)>\varepsilon/2.
$$

Thus we can find the remaining weights by solving $H(y)\succeq(\varepsilon/2)I_d$.
Checking the sum and the smallest eigenvalue suffices. A fit $X$ would give
$\operatorname{tr}(H(y)X)=\sum_j y_j=0$, although the trace must be positive.

The [Lean proof of exclusion](../Ellipsoid/CLT/rank_one_upper.lean) uses
the surplus CLT and rules out fits directly. [`Score.pilot_tight`](../Ellipsoid/CLT/score_complete.lean)
shows that $\Pr(|Z_d|>\log d)\to0$, so the width estimates only need to
control the score inside this band. For each sign of a small step $s$,
the [directional test](../Ellipsoid/CLT/offset_directional.lean) uses
offsets $-s,0,2s$. Each test can choose its own weights.
Every fit has one trace level, so testing both signs covers all levels.

### From the sign to the CLT

Section 7 bounds the fitting probability between
$\Pr(Z_d\ge\varepsilon)-o(1)$ and $\Pr(Z_d\ge-\varepsilon)+o(1)$.
By Proposition 1.2 the two bounds tend to $\Phi((x-\varepsilon)/\sigma)$
and $\Phi((x+\varepsilon)/\sigma)$. Letting $\varepsilon$ decrease to zero
gives $\Phi(x/\sigma)$. The [integer cutoff](critical-window.md)
converts these tails to weak convergence on the infinite sample.
Finally, [`map_infiniteLastFit`](../Ellipsoid/CLT/infinite_sample.lean)
transfers the law to the [finite, rescaled sample](results.md), giving
[`ellipsoid_threshold_CLT`](../Ellipsoid/CLT.lean) after centering.

## Additional results on common cuts

Sections 8 and 9 of the [companion paper](../ellipsoid_blueprint/machinascript2.pdf)
study joint fluctuations when different lower bounds are imposed on
the smallest eigenvalue. These systems can have distinct limiting
covariances. Section 8 follows the centered losses of statistical
dimension on the same rows. Section 9 computes their limiting covariance
for the specified eigenvalue bounds. The Lean development checks several
ingredients separately and gives a second proof of the level-four
surplus law. Theorem 1.1 uses the energy and midpoint arguments above.

### How Lean computes the predictable variance

Lean uses the [covariance process](../Ellipsoid/CLT/covariance_transport.lean)
of companion Proposition 8.3. For one system with losses
$Y_\ell=D_\ell-D_{\ell+1}$, write

$$
U_\ell(1)=\frac{C_\ell(1)+B_\ell}{d^2},\qquad
C_\ell(1)=\operatorname{Var}_G Q_{K_\ell}(G),\qquad
B_\ell=\sum_{k<\ell}\operatorname{Var}_k(Y_k).
$$

The [pilot bracket identity](../Ellipsoid/CLT/covariance_four.lean)
identifies $B_\ell/d^2$ with the predictable variance of the centered
sum in companion Lemma 8.4. For level four Lean proves [uniformly up to the reserve](../Ellipsoid/CLT/covariance_pilot.lean)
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

Lean checks the
[moments of the stopped losses](../Ellipsoid/CLT/loss_moments_stopped.lean),
[applies the scalar case of companion Lemma 8.4](../Ellipsoid/CLT/loss_limit.lean) to their centered
sum and [restores the drift](../Ellipsoid/CLT/loss_drift.lean) to give a second
proof of Proposition 1.2.

### Two systems on the same rows

For systems $i,j$, let $U_\ell(c)$ be the sum of the covariance
of their probe energies and the accumulated conditional covariance
of their losses, divided by $d^2$. Let $Q_i,Q_j$ be the energies
before the cut and $L_i,L_j$ their respective decreases.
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
from companion Lemma 8.1, a fourth moment bound on the loss, the escape bounds
and the ray expansion (8.2) with an exceptional-probe estimate.
Each system supplies these at its own level. They imply the three
covariance estimates uniformly for $0\le c\le1$.

For [the product of the losses (8.4)](../Ellipsoid/CLT/covariance_product.lean),
[minimizing the quadratic](../Ellipsoid/CLT/covariance_loss_limit.lean)
gives $L_i=h_i^2+o_{L^2}(1)$. Conditional on the probes, every linear
combination of $h_i$ and $h_j$ is a quadratic form in the fresh row.
[Polarization](../Ellipsoid/CLT/covariance_statistics.lean) gives
$\mathbb E h_i^2h_j^2=1+2q^2+o(1)$, where $q=q_\ell(c)$ is now the
normalized overlap. Centering removes the one.

For [the mixed term (8.5)](../Ellipsoid/CLT/covariance_mixed.lean),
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
[equation (8.6)](../Ellipsoid/CLT/covariance_transport.lean).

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

[Detailed Lean dependencies](overview.md) ·
[Build and verify](building.md) · [Module index](module-index.md)
