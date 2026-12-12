# Proof guide for the Gaussian ellipsoid CLT

[Statement](results.md) · [Solution](../solution.lean) · [Proof outline](proof-outline.pdf) · [Proof map](../blueprint/index.html)

The random variable $N_d$ counts the longest fitting prefix. The proof of
[`ellipsoid_threshold_CLT`](../roadmap/ellipsoid_clt.lean) obtains its Gaussian
law by calculating $\Pr(N_d\ge m)$ for integer schedules
$m=c_d+xd+o(d)$, where

$$
c_d=\frac{d(d+1)}4-\frac{352d}{225\pi^2},
\qquad \sigma^2=\frac4{\pi^2}-\frac14 .
$$

The target probability is $\Phi(-x/\sigma)$. [The tail identity](critical-window.md)
explains why this calculation and the CLT determine one another.

## Reserve the final block

Rescale the points to $g_i=\sqrt d\,v_i$. The fitting matrix absorbs the
change of scale. Reserve $r=\lfloor d(\log d)^{1000}\rfloor$ rows and
expose the first $j=m-r$. Both $r=o(d^2)$ and $r/d\to\infty$ matter.

For a real level $a$, let $U_l(a)$ consist of the positive semidefinite
matrices satisfying

$$
g_i^\top Xg_i=(1-a/d)\operatorname{tr}X,\qquad 1\le i\le l.
$$

Let $K_l(a)$ impose the additional cap $dX\preceq 10(\operatorname{tr}X)I$.
Write $K_l=K_l(4)$. For $d>4$ a [nonzero member of $K_m$](signed-angular-sections.md) gives a fit by
rescaling. To exclude a fit we must allow every level and remove the cap.

For an independent standard Gaussian matrix $G$ in the symmetric Frobenius
space, put

$$
Q_K(G)=\|\Pi_K G\|_F^2,\qquad
\delta(K)=\mathbb E_G Q_K(G),\qquad
Z_d=\frac{\delta(K_j)-r}{d}.
$$

The statistic $Z_d$ compares the statistical dimension remaining after the
first $j$ rows with the number of equations still to be imposed.

## Where the two constants come from

The [initial projection](../roadmap/ellipsoid_clt_goe_limit.lean) contributes
a variance parameter $4/\pi^2+1/4$ after normalization by $d$.
[Gaussian interpolation](../roadmap/ellipsoid_clt_gaussian_covariance.lean)
expresses the characteristic-function derivative in terms of gradient
overlaps. [Mixed trace moments](../roadmap/ellipsoid_clt_goe_words.lean) and
a [Chebyshev expansion](../roadmap/ellipsoid_clt_goe_chebyshev.lean)
evaluate the resulting integral.

A fresh row cuts the cone by a hyperplane. The
[paired Fourier expansion](../roadmap/ellipsoid_clt_fourier_correction.lean)
gives the drift
$$
D(a)=\left(\frac{2\sqrt2}{3\pi}\right)^2
        \left(\frac{88}{25}+(a-4)^2\right).
$$
The minimum is at $a=4$. Since $j/d^2\to1/4$, the accumulated displacement
in units of $d$ is $2D(4)j/d^2\to352/(225\pi^2)$. The quadratic term
in the log characteristic function subtracts $1/2$ from the initial
variance parameter, giving $\sigma^2$.
[Stopping and summation](../roadmap/ellipsoid_clt_summation.lean) control the
total error. [Conditional concentration](../roadmap/ellipsoid_clt_pilot_concentration.lean)
allows $Q_{K_j}$ to be replaced by $\delta(K_j)$ on this scale.
The resulting `pilotLaw` gives $Z_d\Rightarrow\mathcal N(-x,\sigma^2)$.

## Why the sign decides fitting

For every fixed $\varepsilon>0$, two error probabilities vanish.

- **Completion on a surplus.** When $Z_d\ge\varepsilon$, failure to
  complete a capped fit has vanishing joint probability. A strict
  separator would contradict the support estimate for the last block.
  See [`pilotCompletion`](../roadmap/ellipsoid_clt_rank_one_lower.lean).
- **Exclusion on a deficit.** When $Z_d<-\varepsilon$, the probability
  of an unrestricted fit on that event vanishes. The proof couples levels
  on the same sample, controls the change in statistical dimension when
  the cap is removed and tests the last block in both directions.
  See [`pilotExclusion`](../roadmap/ellipsoid_clt_rank_one_upper.lean).

Consequently the fitting probability lies between
$\Pr(Z_d\ge\varepsilon)-o(1)$ and $\Pr(Z_d\ge-\varepsilon)+o(1)$.
Taking the limit and then sending $\varepsilon$ to zero gives
$\Phi(-x/\sigma)$. The [integer cutoff](../roadmap/ellipsoid_clt.lean)
converts these tails to weak convergence.

[Detailed Lean dependencies](overview.md) ·
[Build and verify](building.md) · [Module index](module-index.md)
