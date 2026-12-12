# Limits of the method

Write $g(d)$ for the additive half-width of the window around $d^2/4$ and $\delta(d)=g(d)/d^2$ for
the relative slack. [`main.lean`](../../main.lean) proves $g(d)=d^{2-1/67}$. This note
proves three lower bounds on what the certificates can deliver. They bound how narrow the window can
be made by tuning parameters alone, and show where a better result would need a new idea. None of them is a lower bound on the fitting transition itself: the true width of the
transition is open.

| | Obstruction | Consequence |
|---|---|---|
| 1 | gap of any degree-$D$ nonnegative activation | $\delta\ge 1/[2052(D+1)^3]$ |
| 2 | the uniform absolute-coefficient graph estimate | degree $D=O(\sqrt{\log d})$, so $g\ge d^2/[2052(\log d)^{3/2}]$ for that proof |
| 3 | operator norm of the projected identity $\Pi^\perp I$ | a dual certificate of this shape needs $g(d)/d^{3/2}\to\infty$ |

The polynomial window of [What is proved](results.md) gets around the second obstruction by keeping
the Wick weights of the actual witnesses instead of summing absolute coefficients. The first
obstruction ties the exponent to the degree the estimates can reach: degree $d^\kappa$ costs
$\delta\gtrsim d^{-3\kappa}$. The third alone would still allow $g$ as small as $d^{3/2}$.
[What fixes the exponent](exponent-budget.md) records what currently stops the exponent at $2-1/67$.

## 1. The activation gap is inverse-cubic in the degree

Let $\mu$ be the variance-one semicircle law. Take a polynomial $p$ of degree at most $D$,
nonnegative on $[-2,2]$, whose coefficient of $U_1(x/2)=x$ in the semicircle Chebyshev basis is one.
Put $A=\int p^2\,d\mu-1$ and $F(x)=2\max(x,0)$. The normalization gives the identity

$$
A-1=\int (p-F)^2\,d\mu+4\int \max(-x,0)\,p(x)\,d\mu.
$$

The second term is nonnegative. Beyond degree $D$, the coefficients of $p$ vanish. On the $D+1$ even
modes from $2D+2$ to $4D+2$, each squared coefficient of $F$ is at least $1/[256(D+1)^4]$. Bessel's
inequality therefore gives $A-1\ge 1/[256(D+1)^3]$. The positive activation used in the proof
achieves the matching upper order $O(K^{-3})$ at degree at most $12K+2$.
[Gap identity](../../quantitative/activation.lean) ·
[Chebyshev lower bound](../../quantitative/activation.lean) ·
[Matching activation](../../quantitative/localized_positive.lean)

Before integer rounding, the ideal primal and dual sample sizes are $m_-^*=d^2/[2(1+A)]$ and
$m_+^*=A d^2/[2(1+A)]$. Their common distance from the center satisfies

$$
\frac{d^2}{4}-m_-^*=m_+^*-\frac{d^2}{4}
=\frac{d^2(A-1)}{4(1+A)}
\ge \frac{d^2}{2052(D+1)^3}.
$$

So the calibration leaves a gap even with exact graph evaluations: no choice of activation of degree `D` gives a window narrower than `d²/[2052(D+1)³]`.
[Calibration separation](../../quantitative/activation.lean)

## 2. The uniform graph estimate limits the degree

The proof bounds a sum of absolute word coefficients before applying the Wick weights. Fix an aspect ratio
$0<\gamma\le 3/4$ and an integer $n\ge 1$. Take a coefficient vector $f$ supported on one proper
tree with $V=6n+1$ vertices. Giving it coefficient $\gamma^{-n}$ makes its leading variance one. At
word length $48n$, the absolute sum exceeds the coefficient allowance
$\max(1,\lVert f\rVert_1)^{3V}$ by a factor of at least $(4/3)^{24n^2}$. Absorbing this factor in
$d^b$ for fixed $b>0$ requires $24n^2\log(4/3)\le b\log d$. This example tests the uniform estimate
over admissible inputs.
[Single-tree construction and word bound](../../graph/threshold_obstruction.lean)

For the actual witness the uniform proof takes a size cutoff $S=\lceil cK\rceil$ with fixed $c>0$. The
coefficient factor used there is at least $\exp(765S^2)$. Even requiring $d^{-1/2}$ times that
factor to be at most one forces $1530(cK)^2\le\log d$. This bounds the degree budget by
$O(\sqrt{\log d})$. With $(D+1)^2\le\log d$, the calibration inequality above gives
$g(d)\ge d^2/[2052(\log d)^{3/2}]$. The polynomial-degree proof uses
a different graph estimate that retains the Wick weights of the actual witness at the higher degree. [Coefficient factor and degree bound](../../graph/threshold_obstruction.lean)

The loss also occurs with the actual primal and dual coefficients. A family of binary combs in
each retained witness gives $\lVert f\rVert_1\ge 2^K/6$. For every coefficient budget $A$
and vertex budget $V$ covering that witness, the collision moment factor is at least $2^{K^2}$
for all sufficiently large $d$. At any degree $K\ge d^\alpha$ with fixed $\alpha>0$,
this factor exceeds every fixed power of $d$. This rules out obtaining a polynomial window
by tightening the inputs to the same absolute-coefficient estimate. [Actual-witness obstruction](../../graph/polynomial/collision.lean)

## 3. The projected identity limits the dual certificate

Let $R=\Pi^\perp I$, where $\Pi^\perp$ is Frobenius projection onto the orthogonal complement of the
span of the sample matrices $v_i v_i^\top$. Set $s_i=\lVert v_i\rVert^2$ and
$T_{ij}=(v_i^\top v_j)^2-s_i s_j/d$. Whenever $d>0$ and $T$ is invertible,

$$
\lVert R\rVert_F^2\bigl(1+s^\top T^{-1}s/d\bigr)=d.
$$

Suppose $1/4\le 2m/d^2\le 3/4$. On the Gram events used in the proof, the parenthesized factor is
at most $601d$. Hence $d\lVert R\rVert_{\mathrm{op}}^2\ge\lVert R\rVert_F^2\ge 1/601$. For all
sufficiently large $d$, uniformly in this range of $m$, the Gaussian sample satisfies

$$
\Pr\!\left[\lVert R\rVert_{\mathrm{op}}\le \frac{1}{25\sqrt d}\right]\le \frac{5}{16d^2}.
$$

Thus a radius $r(d)$ that bounds the norm with probability tending to one must eventually exceed
$1/(25\sqrt d)$. The dual certificate also requires $r=o(\delta)$. Together these imply
$d^{-1/2}=o(\delta)$, or equivalently $d^{3/2}=o(g)$. Even a sharper graph estimate would face this
constraint as long as the certificate controls $R$ separately in operator norm. Attainability
of half-widths between this necessary scale and the proved order $d^{2-1/67}$ remains open.
[Projection identity and norm bound](../../graph/projection_obstruction.lean) ·
[Probability bound and sample-slack corollary](../../proof/projection_obstruction_probability.lean)
