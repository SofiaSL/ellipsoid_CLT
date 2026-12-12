# Reading fitting probabilities from the CLT

Let $N_d$ be the largest fitting prefix in the [challenge](../challenge.lean).
Use the center and standard deviation from the theorem,

$$
c_d=\frac{d(d+1)}4-\frac{352d}{225\pi^2},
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

It also holds for $m>d(d+1)/2$. In that case the equations on the entries
of a symmetric matrix are almost surely inconsistent. Lean proves this
identity as [`tail_lastFit`](../roadmap/ellipsoid_clt_threshold.lean).

## Fixed and diverging offsets

Let $x_d=(m(d)-c_d)/d$. Then $p_d(m(d))$ is the probability that
$(N_d-c_d)/d$ is at least $x_d$. If $x_d\to x\in\mathbb R$, bound that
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
$x_d$ by at most $1/d$. For example, the nearest integer to $c_d$ gives
limiting probability $1/2$.

The [Lean probability formulation](../roadmap/ellipsoid_clt.lean) uses
$\beta=(c_d-m(d))/d$ in the limit, so `rankOne_fit_probability` gives
$\Phi(\beta/\sigma)$.

## Why the proof can run in reverse

For fixed $x$, the CDF of the normalized prefix is eventually

$$
1-p_d\!\left(\lfloor c_d+xd\rfloor+1\right).
$$

The extra point is needed even if $c_d+xd$ is an integer. Thus proving
the fitting probability for every fixed offset suffices for the CLT.
The [formal proof](critical-clt.md) uses this direction.
