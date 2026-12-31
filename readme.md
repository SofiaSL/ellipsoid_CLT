# Central limit theorem for ellipsoid fitting

[Machinascript (PDF)](ellipsoid_blueprint/machinascript.pdf) · [Interactive proof map](https://sofia.lc/blog/ellipsoid_blueprint/) · [Lean statement](challenge.lean) · [Lean solution](solution.lean)

**How many Gaussian points can we take, in order, before no single centered ellipsoid passes through them all?**

Let $g_1,g_2,\ldots$ be an infinite sequence of independent standard Gaussian
vectors in $\mathbb R^d$. The **fitting threshold** $N_d$ is the largest
$n\in\mathbb N$ for which one real symmetric matrix $X\succeq 0$ satisfies

$$
g_i^\top X g_i = 1 \qquad \text{for every } i\in[n].
$$

Here $[n]=\lbrace 1,\ldots,n\rbrace$. We allow singular matrices and count
the empty sample as a fit.

## The central limit theorem

The threshold is close to $d^2/4$. Both the correction to this estimate
and the random fluctuations are of order $d$.
[Theorem 1.1](https://sofia.lc/blog/ellipsoid_blueprint/#thm:main), proved
in Lean 4, gives the limiting law as $d\to\infty$.

$$
\frac{N_d-d^2/4}{d}
\Longrightarrow
\mathcal{N}\left(\frac{1}{4}-\frac{352}{225\pi^2},\ \frac{4}{\pi^2}-\frac{1}{4}\right).
$$

For example, the first $m$ points fit exactly when $N_d\ge m$. At
$m=d^2/4+(1/4-352/(225\pi^2))d+o(d)$, the fitting probability tends to
$1/2$. The [critical window](docs/critical-window.md) gives the probability
at other sample sizes.

## How the proof works

<p align="center">
  <a href="ellipsoid_blueprint/machinascript.pdf"><img src="ellipsoid_blueprint/matryoshkas.svg" width="650" alt="Five matryoshka dolls representing nested cones, from the positive semidefinite cone on the left to the final cone on the right."></a>
</p>

The cones nest like matryoshka dolls. The **matriarch** is the cone of
positive semidefinite matrices. After a spectral constraint, each equation
cuts the current cone by a hyperplane, down to the **baby** $K_m$.

We measure each cone by its statistical dimension. A cut costs about one
unit on average. The small extra drift per cut accumulates over the sample
and accounts for the shift in the threshold.

With $r$ equations left, we subtract $r$ from the remaining statistical
dimension and divide by $d$ to get $Z_d$. Three results finish the proof.

| Result | Role in the proof |
| --- | --- |
| [Proposition 1.2](https://sofia.lc/blog/ellipsoid_blueprint/#prop:surplus-clt) | Gives a Gaussian limit for $Z_d$. |
| [Proposition 2.5](https://sofia.lc/blog/ellipsoid_blueprint/#prop:surplus-fit) | Constructs a fit when $Z_d$ is positive. |
| [Proposition 2.8](https://sofia.lc/blog/ellipsoid_blueprint/#prop:deficit-fit) | Rules out every fit when $Z_d$ is negative. |

To prove the [surplus law](docs/critical-clt.md#the-surplus-law-from-the-projection-energy),
project a fresh Gaussian matrix onto the cone. The squared length of
the projection has conditional mean equal to the statistical dimension.
Section 5.7 follows its characteristic function through the cuts. By
the time only $r$ rows remain, the probe contributes fluctuations of
order at most $\sqrt r=o(d)$. The Gaussian limit therefore describes
the dimension itself.

For exclusion we must also allow the trace of the fit to vary. Section 5.8
[compares two trace levels](docs/critical-clt.md#why-the-levels-share-one-fluctuation)
by projecting the same probe at both levels and at their midpoint.
The two levels share the same random fluctuation, so only the difference
in their mean costs survives on the scale of $d$.

For any fixed margin from zero, the two sign tests hold with probability
tending to one. Letting the margin shrink transfers the Gaussian limit
from $Z_d$ to $N_d$.

## Further results

**[Joint thresholds · companion paper, Section 2 (PDF)](ellipsoid_blueprint/machinascript2.pdf).**
Prescribing different trace levels on the same sample shifts the fitting
thresholds by predictable amounts. They share a single Gaussian fluctuation.

**[Spectrum of ellipsoid fits · companion paper (PDF)](ellipsoid_blueprint/machinascript2.pdf).**
At the threshold, every fit has the same limiting eigenvalue distribution
for $dX$. It is the law of the positive part of a semicircular random variable
rescaled to mean one. Half its mass is at zero.

A trace minimizer has rank about $d/2$, while a fit maximizing the smallest
eigenvalue is positive definite with about $d/2$ eigenvalues at that minimum.
The paper also determines how the optimum grows as rows are removed.

## Verify the Lean proof

With [elan](https://github.com/leanprover/elan) and Python 3.10 or later installed, run

```bash
python3 scripts/build.py
lake comparator
```

Lean and Mathlib are pinned to `v4.36.0`. The [comparator](comparator.json)
checks the unconditional theorem `EllipsoidFittingChallenge.ellipsoid_threshold_CLT`.
Lean first proves [the surplus CLT](Ellipsoid/CLT/rank_one_lower.lean)
and [Theorem 1.1 on the infinite Gaussian sample](Ellipsoid/CLT.lean).
The [statement guide](docs/results.md) shows how equality of the
stopping-index laws gives the comparator's finite-sample formulation.

| To explore | Start here |
| --- | --- |
| The paper proof | [Proof guide](docs/critical-clt.md) · [LaTeX source](ellipsoid_blueprint/machinascript.tex) |
| The formal argument | [Dependency guide](docs/overview.md) · [Final step](Ellipsoid/CLT.lean) · [Module index](docs/module-index.md) |
| Reproducing the checks | [Build and audit instructions](docs/building.md) · [Blueprint sources](ellipsoid_blueprint/) |
