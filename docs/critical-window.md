# Reading fitting probabilities from the CLT

Let $N_d$ be the largest fitting prefix in the [challenge](../challenge.lean).
Use the center and standard deviation from the theorem,

$$
\mu_d=\frac{d(d+1)}4-\frac{352d}{225\pi^2},
\qquad
\sigma=\sqrt{\frac4{\pi^2}-\frac14}.
$$

## A sample count is an upper tail

If a matrix fits a prefix, the same matrix fits every shorter prefix.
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

Let $x_d=(m(d)-\mu_d)/d$. Then $p_d(m(d))$ is the probability that
$(N_d-\mu_d)/d$ is at least $x_d$. If $x_d\to x\in\mathbb R$, bound that
probability between the tails at $x+\varepsilon$ and $x-\varepsilon$.
Apply the CLT to both fixed cutoffs and let $\varepsilon\downarrow0$.
The Gaussian has no atoms, so the strictness of the inequality makes no
difference in the limit.

| Normalized offset | Limiting fitting probability |
|---|---|
| $x_d\to x$ | $\Phi(-x/\sigma)$ |
| $x_d\to-\infty$ | $1$ |
| $x_d\to+\infty$ | $0$ |

The last two rows follow by comparison with every fixed cutoff and then
taking a Gaussian tail limit. Rounding any real sample count changes
$x_d$ by at most $1/d$. For example, the nearest integer to $\mu_d$ gives
limiting probability $1/2$.

## Why the proof can run in reverse

For fixed $x$, the CDF of the normalized prefix is eventually

$$
1-p_d\!\left(\lfloor \mu_d+xd\rfloor+1\right).
$$

The extra point is needed even if $\mu_d+xd$ is an integer. Thus proving
the fitting probability for every fixed offset suffices for the CLT.
The [formal proof](critical-clt.md) uses this direction.
