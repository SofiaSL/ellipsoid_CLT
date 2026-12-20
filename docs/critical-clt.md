# Proof guide for the Gaussian ellipsoid CLT

[Statement](results.md) · [Solution](../solution.lean) · [Machinascript](../ellipsoid_blueprint/machinascript.pdf) · [Proof map](https://sofia.lc/blog/ellipsoid_blueprint/)

The notation and statement numbers in this guide follow the machinascript.
The [Lean dependency guide](overview.md) explains differences in notation
and proof structure.

For an infinite sequence of independent Gaussian points, the fitting
threshold $N_d$ is the largest $n\in\mathbb N$ for which the first $n$ points fit.
It agrees almost surely with the [finite sample threshold](results.md).
The proof of
[`ellipsoid_threshold_CLT`](../Ellipsoid/CLT.lean) obtains its Gaussian
law by calculating $\Pr(N_d\ge m)$ for integer sample sizes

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
of the dimension surplus. Proposition 2.6 gives a fit on a surplus, and
Proposition 2.9 excludes a fit on a deficit, up to vanishing error for
each fixed positive margin.

## Expose the first rows and reserve the rest

Rescale Lean’s points to $g_i=\sqrt d\,v_i$. The fitting matrix absorbs the
change of scale. Reserve $r=\lfloor d(\log d)^{\gamma_{\mathrm{res}}}\rfloor$ rows for a
sufficiently large fixed $\gamma_{\mathrm{res}}$ and expose the first $m_0=m-r$. Increasing
$r/d$ keeps the accumulated error of the first $m_0$ cuts small. The last
$r$ rows must still detect a change of order $d$ in the remaining
dimension, so their support comparison needs relative error $o(h)$ for $h=d/r$.
Section 4.1 of the machinascript derives a sufficient condition on $\gamma_{\mathrm{res}}$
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
is its ordinary dimension. On a cone, Corollary 2.2 relates the length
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
only on an event of exponentially small probability (Lemma 6.2).
[Gaussian interpolation](../Ellipsoid/CLT/gaussian_covariance.lean)
expresses the characteristic-function derivative in terms of gradient
overlaps. [Mixed trace moments](../Ellipsoid/CLT/goe_words.lean) and
a [Chebyshev expansion](../Ellipsoid/CLT/goe_chebyshev.lean) give the
initial variance $4/\pi^2+1/4=\sigma^2+1/2$ for the centered projection
energy divided by $d$ (Proposition 6.3 and Lemmas 6.4–6.5).

A fresh row $g$ cuts the cone by the hyperplane orthogonal to
$A=A(a)=(gg^\top-c(a) I_d)/\sqrt2$. By Corollary 2.2 the new energy is

$$
Q_{K\cap A^\perp}(G)=\inf_{t\in\mathbb R}Q_K(G+tA/d).
$$

The loss is the decrease from $t=0$ to this infimum. Convexity
means only one ray can give a strict decrease. Integrating the negative
part of the derivative on both rays $A$ and $-A$ gives that loss. Pairing the rays in the
[Fourier expansion](../Ellipsoid/CLT/fourier_correction.lean) cancels
the odd correction. Lemma 3.1 gives a mean cost per row of
$1+2\mathfrak d(a)/d$ up to a controlled error, where

$$
\mathfrak d(a)=\frac{8}{9\pi^2}
        \left(\frac{88}{25}+(a-4)^2\right).
$$

The minimum is at $a=4$. The initial statistical dimension is
$\delta_d=d(d+1)/4$, so $(\delta_d-m)/d\to\kappa+x$.
Since $m_0/d^2\to1/4$, the accumulated correction to the loss in units of
$d$ is $2m_0\mathfrak d(4)/d^2\to\mathfrak d(4)/2=\kappa$.
Subtracting this correction leaves $x$ as the mean of the Gaussian limit.
For a fixed frequency $u$, the logarithm of the multiplier $\varphi_d(u)$ in the
one-row characteristic-function estimate is

$$
-\frac{\mathrm i u}{d}+\frac{u^2-2\mathrm i u\mathfrak d(4)}{d^2}+O_u(d^{-3}).
$$

After $m_0$ rows, the real term in the exponent tends to $u^2/4$.
This cancels $1/2$ of the initial variance parameter, leaving $\sigma^2$.
[Stopping and summation](../Ellipsoid/CLT/summation.lean) control the
total error (Corollary 4.21 and Lemma 7.1).
[Conditional concentration](../Ellipsoid/CLT/pilot_concentration.lean)
allows $Q_{K_{m_0}}(G)$ to be replaced by $D_{m_0}$ on this scale.
The resulting [pilot law](../Ellipsoid/CLT/rank_one_lower.lean) gives
$Z_d\Rightarrow\mathcal N(x,\sigma^2)$, as stated in Proposition 1.2
and proved in Section 7.1.

## Why the sign decides fitting

### Completion on a surplus

Map the trace-one slice of $K_{m_0}$ to its vector of residuals on the
reserved rows. If zero lies outside this compact convex image, some
weighted sum of residuals is strictly positive everywhere on the slice.
The weights of this separator can depend on all the data.

Split the data matrix into two column blocks $P_1,P_2$ of width
$\lfloor d/2\rfloor$, leaving out the last column if necessary.
Lemma 6.16 bounds the nuclear norm of $P_1^\top\operatorname{diag}(v)P_2$
from above for all weights $v$ and from below for sparse weights.
By duality, Corollary 6.17 gives a traceless correction that satisfies
a small set of equations exactly. Proposition 6.18 uses the same two
bounds to remove large coefficients until the normalized remainder
has small maximum entry.

The corrected matrices satisfy the removed equations, so the removed
coefficients contribute zero. A width estimate on these matrices
excludes an exceptional concentration of mass in the remaining weights
(Proposition 6.21). The [formal proof](overview.md#how-lean-uses-the-two-games)
uses tests in the full symmetric space to control the large coefficients.

On the reserved rows, the spectral cap bounds the largest reference
measurement by $O(\sqrt{\log d})$ with high probability. Proposition 6.23
shows that the total absolute mass of the large weights times this bound
is $o(d/\sqrt r)$, so these coordinates cannot erase the surplus.
On $Z_d\ge\varepsilon$, the uniform support bound
of Proposition 2.4 contradicts strict separation for those weights except
on an event of vanishing probability. This proves [completion](../Ellipsoid/CLT/rank_one_lower.lean)
for each fixed $\varepsilon>0$ (Proposition 2.6).

### Exclusion on a deficit

At level $a=4+\theta$, let $\mathcal X_\theta$ be the trace-one slice
of $\widehat K_{m_0}(4+\theta)$. Define $f_w(\theta)$ as the supremum of
$\sum_{i\in[m]\setminus[m_0]}w_i(g_i^\top Xg_i-c(4+\theta))$ over $\mathcal X_\theta$,
with value $-\infty$ for an empty slice.
Keeping the weights fixed makes $f_w$ concave (Lemma 2.3).
A fit would give $f_w(\theta)\ge0$ at some level. Coupling the levels
on the same sample, removing the cap and evaluating the reserved-block
score (Propositions 4.11 and 4.15 and Corollary 5.8) yield weights for
which, at each fixed $|\theta|\le1$,

$$
f_w(\theta)=Z_d-\frac{4\theta^2}{9\pi^2}+o_{\mathbb P}(1).
$$

On a deficit $Z_d\le-\varepsilon$, Lemma 2.7 needs this estimate only at
$0$ and $\pm\theta_0$ for a small fixed $\theta_0>0$. Concavity then forces $f_w$ below
zero at **every** level with vanishing probability of error. This is the
[exclusion step](../Ellipsoid/CLT/rank_one_upper.lean) of Proposition 2.9.

### From the sign to the CLT

Consequently the fitting probability lies between
$\Pr(Z_d\ge\varepsilon)-o(1)$ and $\Pr(Z_d\ge-\varepsilon)+o(1)$.
By Proposition 1.2 the two bounds tend to $\Phi((x-\varepsilon)/\sigma)$
and $\Phi((x+\varepsilon)/\sigma)$. Letting $\varepsilon$ decrease to zero
gives $\Phi(x/\sigma)$. The [integer cutoff](../Ellipsoid/CLT/threshold.lean)
converts these tails to weak convergence, as in the proof of Theorem 1.1.

[Detailed Lean dependencies](overview.md) ·
[Build and verify](building.md) · [Module index](module-index.md)
