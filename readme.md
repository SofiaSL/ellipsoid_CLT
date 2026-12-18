# Central limit theorem for ellipsoid fitting

How many points of an ordered Gaussian sample can lie on one centered ellipsoid?
This repository proves the limiting distribution of that number in Lean 4.

[Challenge](challenge.lean) · [Solution](solution.lean) · [Machinascript (PDF)](research/manuscript/machinascript.pdf) · [Interactive proof map](https://sofia.lc/blog/ellipsoid_blueprint/)

## The theorem

Let $g_1,\ldots,g_{n_d}$ be independent standard Gaussian vectors in $\mathbb R^d$,
where $n_d=d(d+1)/2$. Let $N_d$ be the largest $0\le n\le n_d$ for which
one real symmetric matrix $X\succeq 0$ satisfies $g_i^\top Xg_i=1$ for
every $i\le n$. The empty prefix fits, and $X$ may be singular.

As $d\to\infty$,

$$
\boxed{\displaystyle
\frac{1}{d}\left(N_d-\frac{d^2}{4}\right)
\Longrightarrow
\mathcal N\!\left(\frac14-\frac{352}{225\pi^2},\frac4{\pi^2}-\frac14\right).}
$$

This is Theorem 1.1 of the [machinascript](research/manuscript/machinascript.pdf).
The Lean statement uses $v_i=g_i/\sqrt d$ and $\Lambda=dX$, so
$v_i^\top\Lambda v_i=g_i^\top Xg_i$. It subtracts the additional
linear term $\left(1/4-352/(225\pi^2)\right)d$ to give a zero-mean limit.

The [comparator](comparator.json) checks one theorem,
`EllipsoidFittingChallenge.ellipsoid_threshold_CLT`. It has no hypotheses.
The challenge spells out the sample law, the fitting predicate, the largest
prefix, the center and the variance. The solution applies the
[Lean proof](Ellipsoid/CLT.lean) through [`main.lean`](main.lean).

The default build uses the files under [Ellipsoid](Ellipsoid/). Start at
[the final step](Ellipsoid/CLT.lean) and follow the argument back through
[the fitting profile](Ellipsoid/CLT/rank_one_upper.lean).
The [Lean dependency guide](docs/overview.md) explains how the formal proof
corresponds to the [machinascript](research/manuscript/machinascript.pdf).
The [proof map](https://sofia.lc/blog/ellipsoid_blueprint/) follows the
machinascript section by section. Start with the three inputs to Theorem 1.1
or look up a statement to see its proof idea, dependencies and Lean links.
The earlier development remains available in the checkout for comparison.

## Reading off fitting probabilities

Let $\kappa=352/(225\pi^2)$, $\mu_d=d(d+1)/4-\kappa d$ and
$\sigma^2=4/\pi^2-1/4$. The probability that the first $m_d$ points fit is
exactly $\Pr(N_d\ge m_d)$. Equivalently, the theorem says that for every
fixed $x\in\mathbb R$ and integers $m_d=\mu_d+xd+o(d)$, this probability
tends to $\Phi(-x/\sigma)$, where $\Phi$ is the standard normal CDF.
In particular, rounding $\mu_d$ to the nearest integer gives limiting
probability $1/2$. If the normalized offset tends to $-\infty$ or $+\infty$, the probability tends to $1$ or $0$,
respectively. [Derivation](docs/critical-window.md)

## Verify the proof

With [elan](https://github.com/leanprover/elan) and Python installed, run

```bash
python3 scripts/build.py
lake comparator
```

Lean and Mathlib are pinned to `v4.36.0`. The build checks the statement
and audits the proof for dependencies beyond `propext`, `Classical.choice`
and `Quot.sound`. See the [build instructions](docs/building.md) for
requirements, the standalone comparator and the proof map.

## Follow the argument

The proof reserves the last $r$ points and exposes the first $m_0=m_d-r$. The constraints
from the exposed points define a cone of possible fits. Its statistical dimension,
compared with $r$, gives the dimension surplus $Z_d$, whose sign predicts
whether a fit survives the reserved block. Tracking that dimension gives the
centering correction and the Gaussian fluctuations.

- [Machinascript](research/manuscript/machinascript.pdf) gives the full proof and a linked index of notation after the references. The [LaTeX source](research/manuscript/machinascript.tex) includes the index.
- [Proof guide](docs/critical-clt.md) explains how the estimates fit together.
- [Lean dependency guide](docs/overview.md) explains where the formal argument takes a different route.
- [Module index](docs/module-index.md) links the Lean files used by the proof.
