# A central limit theorem for Gaussian ellipsoid fitting

How many points of an ordered Gaussian sample can lie on one centered ellipsoid?
This repository proves the limiting distribution of that number in Lean 4.

[Challenge](challenge.lean) · [Solution](solution.lean) · [Machinascript (PDF)](research/manuscript/machinascript.pdf) · [Interactive proof map](https://sofia.lc/blog/ellipsoid_blueprint/)

## The theorem

Draw $d(d+1)/2$ independent points $v_i\sim\mathcal N(0,I_d/d)$ in their sampled order.
Let $N_d$ be the largest $k$ for which one real symmetric matrix $\Lambda\succeq0$
satisfies $v_i^\top\Lambda v_i=1$ for every $i\le k$.
The empty prefix fits, and $\Lambda$ may be singular.

As $d\to\infty$,

$$
\boxed{\displaystyle
\frac{N_d-\left(\frac{d(d+1)}4-\frac{352}{225\pi^2}\,d\right)}{d}
\xrightarrow{\mathrm{law}}
\mathcal N\!\left(0,\frac4{\pi^2}-\frac14\right).}
$$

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
The [proof map](https://sofia.lc/blog/ellipsoid_blueprint/) uses the
machinascript’s statement numbers to connect Lean declarations to the proof.
The earlier development remains available in the checkout for comparison.

## Reading off fitting probabilities

Write $\mu_d=\delta_d-\kappa d$ for the center in the formula, where $\delta_d=d(d+1)/4$
and $\kappa=352/(225\pi^2)$, and $\sigma^2=4/\pi^2-1/4$. The machinascript states the
same theorem as $(N_d-d^2/4)/d\Rightarrow\mathcal N(1/4-\kappa,\sigma^2)$.
The probability that $m$ points fit is exactly $\Pr(N_d\ge m)$.
So if $(m-\mu_d)/d\to x$, this probability tends to $\Phi(-x/\sigma)$,
where $\Phi$ is the standard normal CDF. In particular, rounding $\mu_d$
to the nearest integer gives limiting probability $1/2$. If the normalized
offset tends to $-\infty$ or $+\infty$, the probability tends to $1$ or $0$,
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

The proof reserves the last $r$ points and exposes the first $j$. The constraints
from the exposed points define a cone of possible fits. Its statistical dimension,
compared with $r$, gives the dimension surplus $Z_d$, whose sign predicts
whether a fit survives the reserved block. Tracking that dimension gives the
centering correction and the Gaussian fluctuations.

- [Machinascript](research/manuscript/machinascript.pdf) gives the full proof with [LaTeX source](research/manuscript/machinascript.tex).
- [Proof guide](docs/critical-clt.md) explains how the estimates fit together.
- [Lean dependency guide](docs/overview.md) explains where the formal argument takes a different route.
- [Module index](docs/module-index.md) links the Lean files used by the proof.

## Credit

The project draws on the Gaussian fitting model and semidefinite methods of
S. de la Cerda, A. Potechin, M. Tulsiani and J. Xu,
[*Sharp Phase Transition for Ellipsoid Fitting*](https://arxiv.org/abs/2608.12415)
([November 2026 text](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/193.pdf)).
It also uses comparison methods of Koehler and Sohn developed in
[ellipsoid](https://github.com/SofiaSL/ellipsoid).
