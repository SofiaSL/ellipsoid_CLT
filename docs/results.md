# Gaussian ellipsoid fitting

[Challenge](../challenge.lean) · [Solution](../solution.lean) · [Proof guide](critical-clt.md)

## The statistic

Let $v_1,v_2,\ldots$ be independent vectors with law $\mathcal N(0,I_d/d)$.
The fitting threshold $N_d$ is the largest $n\in\mathbb N$ for which one
symmetric positive semidefinite matrix $\Lambda$ satisfies $v_i^\top\Lambda v_i=1$
for every $i\in[n]$, where $[n]=\lbrace 1,\ldots,n\rbrace$. Singular matrices are
allowed and the empty system is feasible.

The [Lean challenge](../challenge.lean) uses only the first $s=\dim\mathbb S^d$
points. Its threshold agrees with $N_d$ almost surely. Indeed, the first
$s$ outer products $v_i v_i^\top$ almost surely form a basis of the symmetric
matrices. Their determinant in any fixed basis is a nonzero polynomial,
as witnessed by the coordinate vectors and their pairwise sums. Thus the
first $s$ equations determine a unique symmetric matrix, and an independent
Gaussian point satisfies its equation with probability zero.

## Central limit theorem

$$
\frac{N_d-\left(d(d+1)/4-352d/(225\pi^2)\right)}{d}
\ \Longrightarrow\
\mathcal N\left(0,\frac4{\pi^2}-\frac14\right).
$$

The [machinascript](../ellipsoid_blueprint/machinascript.pdf) writes
$\kappa=352/(225\pi^2)$ and $\sigma^2=4/\pi^2-1/4$. The center in
the Lean statement above is $d^2/4+(1/4-\kappa)d$.
Theorem 1.1 in the machinascript states the equivalent form
$(N_d-d^2/4)/d\Rightarrow\mathcal N(1/4-\kappa,\sigma^2)$. The machinascript
works with standard Gaussian points $g_i=\sqrt d\,v_i$ and a fitting matrix
$X=\Lambda/d$. The two scalings give the same fitting events.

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
