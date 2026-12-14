# Proof guide for the Gaussian ellipsoid CLT

[Statement](results.md) · [Solution](../solution.lean) · [Machinascript](../research/manuscript/machinascript.pdf) · [Proof map](https://sofia.lc/blog/ellipsoid_blueprint/)

The notation and statement numbers in this guide follow the machinascript.
The [Lean dependency guide](overview.md) explains differences in notation
and proof structure.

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

Here $\Pi_K$ is nearest-point projection. On a linear subspace, $\delta(K)$
is its ordinary dimension. On a cone, Corollary 2.2 relates the length
of the projection to the largest value of a linear functional,

$$
\sqrt{Q_K(G)}=\sup_{X\in K,\ \|X\|_F\le1}\operatorname{tr}(GX).
$$

The *dimension surplus* $Z_d$ compares the statistical dimension remaining
after the first $j$ rows with the number of equations still to be imposed.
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
$A=(gg^\top-(1-a/d)I_d)/\sqrt2$. By Corollary 2.2 the new energy is

$$
Q_{K\cap A^\perp}(G)=\inf_{t\in\mathbb R}Q_K(G+tA/d).
$$

The loss is the decrease from $t=0$ to this infimum. Convexity
means only one ray can give a strict decrease. Integrating the negative
part of the derivative on both rays $A$ and $-A$ gives that loss. Pairing the rays in the
[Fourier expansion](../Ellipsoid/CLT/fourier_correction.lean) cancels
the odd correction. Lemma 3.1 gives a mean cost per row of
$1+2\mathfrak b(a)/d$ up to a controlled error, where

$$
\mathfrak b(a)=\frac{8}{9\pi^2}
        \left(\frac{88}{25}+(a-4)^2\right).
$$

The minimum is at $a=4$. Since $j/d^2\to1/4$, the accumulated displacement
in units of $d$ is $2\mathfrak b(4)j/d^2\to\mathfrak b(4)/2=\kappa$.
For a fixed frequency $u$, the logarithm of the multiplier in the
one-row characteristic-function estimate is

$$
-\frac{iu}{d}+\frac{u^2-2iu\mathfrak b(4)}{d^2}+O_u(d^{-3}).
$$

After $j$ rows, the real term in the exponent tends to $u^2/4$.
This cancels $1/2$ of the initial variance parameter, leaving $\sigma^2$.
[Stopping and summation](../Ellipsoid/CLT/summation.lean) control the
total error (Corollary 4.21 and Lemma 7.1).
[Conditional concentration](../Ellipsoid/CLT/pilot_concentration.lean)
allows $Q_{K_j}$ to be replaced by $\delta(K_j)$ on this scale.
The resulting [pilot law](../Ellipsoid/CLT/rank_one_lower.lean) gives
$Z_d\Rightarrow\mathcal N(-x,\sigma^2)$ (Proposition 7.2).

## Why the sign decides fitting

### Completion on a surplus

Map the trace-one slice of $K_j$ to its vector of residuals on the
reserved rows. If zero lies outside this compact convex image, some
weighted sum of residuals is strictly positive everywhere on the slice.
The weights of this separator can depend on all the data.

The machinascript controls large weights by splitting the coordinates of
each sample into three blocks of size $k=\lfloor d/3\rfloor$. A symmetric
test matrix supported on the three off-diagonal block pairs has $3k^2$
free entries. Requiring its quadratic form to vanish on the rows with
large weights costs at most one dimension per row. After $O(d\log d)$
such constraints, the test matrices still have Gaussian width at least
$d/\sqrt3-o(d)$. Minimizing over the remaining unit weight vectors costs
at most $\sqrt m=d/2+o(d)$. Lemma 6.18 uses Proposition 6.7 to transfer
this positive gap to quadratic measurements. Together with the sparse
bound of Lemma 6.17 this gives the decomposition in Proposition 6.16.

The [Lean proof](overview.md#how-lean-uses-the-two-games) imposes
$g_i^\top Xg_i=\operatorname{tr}X$ in the full symmetric space. This
annihilates the centered measurement on every selected row. In both
arguments the pairing is independent of the values of the large weights,
so a single test works however large those weights are.

Proposition 6.25 then restricts the separator on the reserved rows to a
class of regular weights. On $Z_d\ge\varepsilon$, the uniform support bound
of Proposition 2.4 contradicts strict separation for those weights except
on an event of vanishing probability. This proves [completion](../Ellipsoid/CLT/rank_one_lower.lean)
for each fixed $\varepsilon>0$ (Proposition 2.7).

### Exclusion on a deficit

At level $4+h$, define $f(h)$ as the supremum of
$\sum_{i>j}w_i(g_i^\top Xg_i-1+(4+h)/d)$ over the trace-one slice
of $\mathcal U_j(4+h)$, with value $-\infty$ for an empty slice.
Keeping the weights fixed makes $f$ concave (Lemma 2.3).
A fit would give $f(h)\ge0$ at some level. Coupling the levels
on the same sample, removing the cap and evaluating the reserved-block
score (Propositions 4.11 and 4.15 and Corollary 5.13) yield weights for
which, at each fixed $|h|\le1$,

$$
f(h)=Z_d-\frac{4h^2}{9\pi^2}+o_{\mathbb P}(1).
$$

On a deficit $Z_d\le-\varepsilon$, Lemma 2.8 needs this estimate only at
$0$ and $\pm s$ for a small fixed $s>0$. Concavity then forces $f$ below
zero at **every** level with vanishing probability of error. This is the
[exclusion step](../Ellipsoid/CLT/rank_one_upper.lean) of Proposition 2.10.

### From the sign to the CLT

Consequently the fitting probability lies between
$\Pr(Z_d\ge\varepsilon)-o(1)$ and $\Pr(Z_d\ge-\varepsilon)+o(1)$.
Taking the limit and then sending $\varepsilon$ to zero gives
$\Phi(-x/\sigma)$. The [integer cutoff](../Ellipsoid/CLT/threshold.lean)
converts these tails to weak convergence, as in the proof of Theorem 1.1.

[Detailed Lean dependencies](overview.md) ·
[Build and verify](building.md) · [Module index](module-index.md)
