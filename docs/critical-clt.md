# Proof guide for the Gaussian ellipsoid CLT

[Statement](results.md) · [Solution](../solution.lean) · [Proof outline](proof-outline.pdf) · [Machinascript](../research/manuscript/machinascript.pdf) · [Proof map](https://sofia.lc/blog/ellipsoid_blueprint/)

This guide follows the notation of the [machinascript](../research/manuscript/machinascript.pdf).
Numbered results (Theorem 1.1, Proposition 7.2, ...) refer to it.

The random variable $N_d$ counts the longest fitting prefix. The proof of
[`ellipsoid_threshold_CLT`](../Ellipsoid/CLT.lean) obtains its Gaussian
law by calculating $\Pr(N_d\ge m)$ for integer schedules
$m=\mu_d+xd+o(d)$, where

$$
\delta_d=\frac{d(d+1)}4,\qquad \mu_d=\delta_d-\kappa d,\qquad
\kappa=\frac{352}{225\pi^2},\qquad \sigma^2=\frac4{\pi^2}-\frac14 .
$$

Here $\delta_d$ is the statistical dimension of the positive semidefinite cone
before any equation is imposed and $\mu_d$ is the centering of the zero-mean form.
Theorem 1.1 states the same result as
$(N_d-d^2/4)/d\Rightarrow\mathcal N(1/4-\kappa,\sigma^2)$.

The target probability is $\Phi(-x/\sigma)$. [The tail identity](critical-window.md)
explains why this calculation and the CLT determine one another.
The proof of Theorem 1.1 reduces it to the three inputs of Proposition 1.2.

## Expose the first rows and reserve the rest

Rescale the points to $g_i=\sqrt d\,v_i$. The fitting matrix absorbs the
change of scale. Reserve $r=\lfloor d(\log d)^{1000}\rfloor$ rows and
expose the first $j=m-r$. Both $r=o(d^2)$ and $r/d\to\infty$ matter.

For a real trace level $a$, let $\mathcal U_\ell(a)$ consist of the positive semidefinite
matrices satisfying

$$
g_i^\top Xg_i=(1-a/d)\operatorname{tr}X,\qquad 1\le i\le \ell.
$$

Let $K_\ell(a)$ impose the additional cap $dX\preceq 10(\operatorname{tr}X)I_d$.
Write $K_\ell=K_\ell(4)$ and $D_\ell(a)=\delta(K_\ell(a))$. For $d>4$ a [nonzero member of $K_m$](signed-angular-sections.md) gives a fit by
rescaling. To exclude a fit we must allow every level and remove the cap.

For an independent standard Gaussian matrix $G$ in the symmetric Frobenius
space, put

$$
Q_K(G)=\|\Pi_K G\|_F^2,\qquad
\delta(K)=\mathbb E_G Q_K(G),\qquad
Z_d=\frac{\delta(K_j)-r}{d}.
$$

The statistic $Z_d$ compares the statistical dimension remaining after the
first $j$ rows with the number of equations still to be imposed. We call it the
*dimension surplus*.

## Where the two constants come from

The [initial projection](../Ellipsoid/CLT/goe_limit.lean) contributes
a variance parameter $4/\pi^2+1/4$ after normalization by $d$.
[Gaussian interpolation](../Ellipsoid/CLT/gaussian_covariance.lean)
expresses the characteristic-function derivative in terms of gradient
overlaps. [Mixed trace moments](../Ellipsoid/CLT/goe_words.lean) and
a [Chebyshev expansion](../Ellipsoid/CLT/goe_chebyshev.lean)
evaluate the resulting integral (Proposition 6.3; the parameter is $\sigma^2+1/2$).

A fresh row cuts the cone by a hyperplane (Lemma 3.1). The
[paired Fourier expansion](../Ellipsoid/CLT/fourier_correction.lean)
gives the drift
$$
\mathfrak d(a)=\frac{8}{9\pi^2}
        \left(\frac{88}{25}+(a-4)^2\right).
$$
The minimum is at $a=4$. Since $j/d^2\to1/4$, the accumulated displacement
in units of $d$ is $2\mathfrak d(4)j/d^2\to\mathfrak d(4)/2=\kappa$. The quadratic term
in the log characteristic function subtracts $1/2$ from the initial
variance parameter, giving $\sigma^2$.
[Stopping and summation](../Ellipsoid/CLT/summation.lean) control the
total error. [Conditional concentration](../Ellipsoid/CLT/pilot_concentration.lean)
allows $Q_{K_j}$ to be replaced by $\delta(K_j)$ on this scale.
The resulting `pilotLaw` gives $Z_d\Rightarrow\mathcal N(-x,\sigma^2)$,
which is Proposition 7.2.

## Why the sign decides fitting

For every fixed $\varepsilon>0$, two error probabilities vanish.

- **Completion on a surplus.** When $Z_d\ge\varepsilon$, failure to
  complete a capped fit has vanishing joint probability. A strict
  separator would contradict the support estimate for the reserved block
  (Proposition 2.7). See [`pilotCompletion`](../Ellipsoid/CLT/rank_one_lower.lean).
- **Exclusion on a deficit.** When $Z_d<-\varepsilon$, the probability
  of an unrestricted fit on that event vanishes. The proof couples levels
  on the same sample, controls the change in statistical dimension when
  the cap is removed and tests the reserved block in both directions
  (Proposition 2.10). See [`pilotExclusion`](../Ellipsoid/CLT/rank_one_upper.lean).

Consequently the fitting probability lies between
$\Pr(Z_d\ge\varepsilon)-o(1)$ and $\Pr(Z_d\ge-\varepsilon)+o(1)$.
Taking the limit and then sending $\varepsilon$ to zero gives
$\Phi(-x/\sigma)$. The [integer cutoff](../Ellipsoid/CLT.lean)
converts these tails to weak convergence, as in the proof of Theorem 1.1.

[Detailed Lean dependencies](overview.md) ·
[Build and verify](building.md) · [Module index](module-index.md)
