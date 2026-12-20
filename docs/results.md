# Gaussian ellipsoid fitting

[Challenge](../challenge.lean) · [Solution](../solution.lean) · [Proof guide](critical-clt.md)

## The stopping index

Let $g_1,g_2,\ldots$ be independent standard Gaussian vectors in $\mathbb R^d$.
The fitting threshold $N_d$ is the largest $n\in\mathbb N$ for which one
symmetric positive semidefinite matrix $X$ satisfies $g_i^\top Xg_i=1$
for every $i\in[n]$, where $[n]=\lbrace 1,\ldots,n\rbrace$. Singular
matrices are allowed and the empty system is feasible.

[`infinite_threshold_CLT`](../Ellipsoid/CLT.lean) proves Theorem 1.1 of the
[machinascript](../ellipsoid_blueprint/machinascript.pdf) in this form.

$$
\frac{N_d-d^2/4}{d}\Longrightarrow
\mathcal N\left(\frac14-\kappa,\sigma^2\right),
\qquad \kappa=\frac{352}{225\pi^2},\quad \sigma^2=\frac4{\pi^2}-\frac14.
$$

## Why a finite sample suffices

Put $s=\dim\mathbb S^d$. For fixed rows and $m>s$, the vectors
$(g_i^\top Xg_i)_{i\in[m]}$ obtained by varying symmetric $X$ lie in a
proper linear subspace of $\mathbb R^m$. If the rescaled rows
$g_i/\sqrt{t_i}$ fit, the positive vector $t$ must lie in this null set.
Fubini gives a fixed invertible rescaling for which almost every sample
fails. Undoing the rescaling preserves Lebesgue null sets. Gaussian
absolute continuity then gives $N_d\le s$ almost surely.

Lean proves this bound in [`ae_fits_le_symDim`](../Ellipsoid/CLT/infinite_sample.lean).
The [challenge](../challenge.lean) uses the first $s$ rows scaled to
$v_i=g_i/\sqrt d$. Replacing $X$ by $\Lambda=dX$ preserves every fitting
event. [`map_infiniteLastFit`](../Ellipsoid/CLT/infinite_sample.lean)
transfers the law of the stopping index to this finite sample.
Subtracting the limiting mean gives the comparator's theorem
[`EllipsoidFittingChallenge.ellipsoid_threshold_CLT`](../solution.lean).

$$
\frac{N_d-\left(d^2/4+(1/4-\kappa)d\right)}{d}
\Longrightarrow\mathcal N(0,\sigma^2).
$$

| Lean term | Mathematical meaning |
|---|---|
| `infiniteGaussianSample d` | Product law of the infinite standard Gaussian sequence |
| `infiniteLastFit` | Supremum of all fitting sample sizes, almost surely a maximum |
| `gaussianSample d (symDim d)` | Law of the finite rescaled sample |
| `lastFit` | Largest fitting sample size within the finite cloud |
| `TendstoInDistribution` | Weak convergence as $d\to\infty$ |
| `gaussianReal x sigmaSq.toNNReal` | Normal law with mean $x$ and variance $\sigma^2$ |

[Read off the fitting probability](critical-window.md) ·
[Inspect the Lean statement check](../scripts/check_main_statements.lean)
