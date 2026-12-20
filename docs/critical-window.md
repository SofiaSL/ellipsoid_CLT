# Reading fitting probabilities from the CLT

Let $N_d$ be the fitting threshold in the [challenge](../challenge.lean).
Theorem 1.1 of the [machinascript](../research/manuscript/machinascript.pdf)
gives the limit

$$
\frac{N_d-d^2/4}{d}\Longrightarrow
\mathcal N\!\left(\frac14-\kappa,\sigma^2\right),
\qquad
\kappa=\frac{352}{225\pi^2},
\qquad
\sigma=\sqrt{\frac4{\pi^2}-\frac14}.
$$

## A sample count is an upper tail

If a matrix fits the first $m$ points, it also fits the first $k$ for every $k\le m$.
The first $m$ points have the same law as a fresh sample of size $m$.
This gives the exact identity

$$
p_d(m)=\Pr(\text{a fit exists for }m\text{ points})=\Pr(N_d\ge m).
$$

The CLT uses [`tail_lastFit`](../Ellipsoid/CLT/threshold.lean) for
$m\le d(d+1)/2$. That covers every fixed normalized cutoff for large $d$.
For larger samples the identity follows separately from
almost sure inconsistency of the overdetermined linear equations.

## Fixed and diverging offsets

For an integer sample size $m$ that may depend on $d$, put

$$
x_d=\frac{d^2/4+(1/4-\kappa)d-m}{d}.
$$

Positive $x_d$ means fewer rows. If $x_d\to x\in\mathbb R$, then
$m=d^2/4+(1/4-\kappa)d-xd+o(d)$ and

$$
p_d(m)=\Pr\!\left(\frac{N_d-d^2/4}{d}\ge\frac14-\kappa-x_d\right)
\longrightarrow\Phi(x/\sigma).
$$

Indeed, the cutoff eventually lies within $\varepsilon$ of $1/4-\kappa-x$.
Apply the CLT at both endpoints and let $\varepsilon\downarrow0$.
The Gaussian has no atoms, and symmetry gives the upper tail in terms of
the standard normal distribution function $\Phi$.

| Normalized offset | Limiting fitting probability |
|---|---|
| $x_d\to x$ | $\Phi(x/\sigma)$ |
| $x_d\to-\infty$ | $0$ |
| $x_d\to+\infty$ | $1$ |

The last two rows follow by comparison with every fixed cutoff and then
taking a Gaussian tail limit. Rounding any real sample count changes
$x_d$ by at most $1/d$. For example, the nearest integer to
$d^2/4+(1/4-\kappa)d$ gives limiting probability $1/2$.

## Why the proof can run in reverse

For fixed $t$, the CDF of the normalized fitting threshold is eventually

$$
\Pr\!\left(\frac{N_d-d^2/4}{d}\le t\right)
=1-p_d\!\left(\lfloor d^2/4+td\rfloor+1\right).
$$

The extra point is needed even when $d^2/4+td$ is an integer. For this
sample size $x_d\to1/4-\kappa-t$, so the right-hand side converges to
$\Phi((t-1/4+\kappa)/\sigma)$. This recovers the CLT from the fitting
probabilities, the direction used in the [formal proof](critical-clt.md).
