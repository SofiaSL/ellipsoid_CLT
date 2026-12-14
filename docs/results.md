# Gaussian ellipsoid fitting

[Challenge](../challenge.lean) · [Solution](../solution.lean) · [Proof guide](critical-clt.md)

## The statistic

Take $n=d(d+1)/2$ independent vectors with law $\mathcal N(0,I_d/d)$.
Keep their original order. A prefix fits if one symmetric positive semidefinite
matrix $\Lambda$ satisfies $v_i^\top\Lambda v_i=1$ for every point in it.
Allow singular matrices. The empty prefix fits.

Write $N_d$ for the largest fitting prefix length. The sample has $n$ points
because more than $n$ independent Gaussian constraints on the $n$ entries of
a symmetric matrix are almost surely inconsistent. The CLT proof uses
only prefix lengths within this cloud.

## Central limit theorem

$$
\frac{N_d-\left(d(d+1)/4-352d/(225\pi^2)\right)}{d}
\ \Longrightarrow\
\mathcal N\!\left(0,\frac4{\pi^2}-\frac14\right).
$$

In the notation of the [machinascript](../research/manuscript/machinascript.pdf),
the center is $\mu_d=\delta_d-\kappa d$ with $\delta_d=d(d+1)/4$ and
$\kappa=352/(225\pi^2)$, and the variance is $\sigma^2=4/\pi^2-1/4$.
Its Theorem 1.1 states the equivalent form
$(N_d-d^2/4)/d\Rightarrow\mathcal N(1/4-\kappa,\sigma^2)$. The machinascript
works with standard Gaussian points $g_i=\sqrt d\,v_i$ and a fitting matrix
$X=\Lambda/d$. The two scalings give the same prefix events.

In Lean the comparator checks `EllipsoidFittingChallenge.ellipsoid_threshold_CLT`.
Its terms have the following meanings.

| Lean term | Mathematical meaning |
|---|---|
| `Cloud d` | An ordered sample of `symDim d` vectors in $\mathbb R^d$ |
| `gaussianSample d (symDim d)` | The product law of the sample |
| `lastFit v` | The largest $k$ satisfying `prefixFits v k` |
| `TendstoInDistribution` | Weak convergence as $d\to\infty$ |
| `gaussianReal 0 (4 / Real.pi ^ 2 - 1 / 4).toNNReal` | The centered normal law with the stated variance |

[Read off the fitting probability](critical-window.md) ·
[Inspect the Lean statement check](../scripts/check_main_statements.lean)
