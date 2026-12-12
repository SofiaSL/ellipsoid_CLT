# Delocalization of dual certificates for the capped cone

Let $g_i$ be independent standard Gaussian vectors in $\mathbb R^d$, and set
$$
 a_i=\frac{g_i g_i^\top-(1-4/d)I}{\sqrt2},\qquad
 (AS)_i=a_i:S,\qquad K_0=\{S\succeq0:\|S\|_{\rm op}\le10\operatorname{tr}S/d\}.
$$
Here the colon denotes the Frobenius inner product. Put $p=\log d$ and
$L=p^{1000}$. Suppose
$$
 d^2/5\le m\le d^2/4+d^2p^{-5000}.
$$

**Theorem.** With probability tending to one, every $y\in\mathbb R^m$
with $\|y\|_1=1$ and
$$
 y^\top AS\le0 \quad\text{for every }S\in K_0                         \tag{1}
$$
satisfies, for any fixed $a>0$ and sufficiently large $d$,
$$
 \boxed{\displaystyle\sum_{i:\,|m y_i|>a\sqrt L}|y_i|\le p^{-2000}.}     \tag{2}
$$
The same conclusion holds for the opposite inequality by changing the
sign of $y$. In fact the proof works simultaneously for all
$a\ge p^{-100}$. As $p^{-2000}=o(1/(L\log^2 L))$, the estimate implies
the tail bound needed for the pilot argument. The theorem does not
assert that a certificate exists.

We use the sparse coordinate decomposition and Gaussian comparison from
[Misiakiewicz and Wen, §3](https://arxiv.org/html/2608.10184v1#S3).
The point here is to compare only the dual directions with atypically
large entries. Their Gaussian width is strictly smaller than the full
width by enough to absorb the errors even at $m=d^2/4+O(d)$.

## 1. Removing sparse coordinates

Use $\theta=p^{-10000}$ and $R=20002$. For each $y$ with $\|y\|_1=1$,
start with $H=\varnothing$. Write $T=H^c$ and $r=\|y_T\|_2$.
Stop if $r\le d^{-2}$ or if $\|y_T\|_\infty\le\theta r/\sqrt d$.
Otherwise add to $H$ all coordinates in $T$ exceeding
$\theta r/(2\sqrt d)$ in absolute value. Each round removes at most
$4d/\theta^2$ coordinates. If the new norm is at least half the old
norm, the next test stops. Thus $O(\log d)$ rounds suffice and
$|H|\le dp^R$ for all large $d$.

We need the following high probability bounds, uniform over these $H$.
In what follows $C,c$ denote positive absolute constants that may change
from line to line. The norm of $A$ is the Frobenius-to-Euclidean norm.
$$
 cd^2 I\preceq AA^\top\preceq Cd^2 I,\qquad
 \max_{i\ne j}|a_i:a_j|\le Cdp,\qquad
 \max_i|\|g_i\|^2-d|\le C\sqrt{dp},\qquad
 \left\|\sum_{i\in H}g_i g_i^\top\right\|_{\rm op}\le Cdp^{R+1}.     \tag{3}
$$
The first estimate for the centered rows
$W_i=(g_i g_i^\top-I)/\sqrt2$ follows from
[Misiakiewicz and Wen, Proposition 2.8](https://arxiv.org/html/2608.10184v1#S2.SS3).
Adding the deterministic row $\mu=4I/(d\sqrt2)$ to all rows perturbs
singular values by at most $\sqrt m\|\mu\|_F=O(\sqrt d)$.
Chi-square concentration gives the radius bound and, by conditioning
on one vector and using the Gaussian tail, $\max_{i\ne j}|g_i^\top g_j|
\le C\sqrt{dp}$ with high probability. Expansion gives the second bound.
For the last estimate take a $1/4$-net of the Euclidean unit sphere with
at most $9^d$ points. At a fixed vector and fixed $H$ the quadratic
form has a chi-square law with $|H|$ degrees of freedom. The log of
the total number of tests is $O(dp^{R+1})$, so the chi-square upper
tail and the net bound prove the estimate.

For any vector $v$ on $H$ there is a symmetric $\Delta$ such that
$$
 A_H\Delta=v,\qquad
 \|\Delta\|_{\rm op}\le C d^{-1}p^{2R+2}\|v\|_\infty.                \tag{4}
$$
For empty $H$ use zero. Otherwise write
$\alpha=(A_H A_H^\top)^{-1}v$ and $\Delta=A_H^\top\alpha$.
The lower edge in (3) gives $\|\alpha\|_2\le
Cd^{-2}\sqrt{|H|}\|v\|_\infty$. Isolating the diagonal in each
equation gives
$$
 \|\alpha\|_\infty\le Cd^{-2}
 \left(\|v\|_\infty+dp\sqrt{|H|}\|\alpha\|_2\right)
 \le Cd^{-2}p^{R+1}\|v\|_\infty.
$$
Now bound the signed sum of rank-one matrices by
$\|\alpha\|_\infty\|\sum_Hg_i g_i^\top\|_{\rm op}$ and its scalar
part by $C|H|\|\alpha\|_\infty$.

For a certificate (1) put $b_d=d p^{-(2R+5)}$. Apply (4) to
$v=b_d\operatorname{sgn}(y_H)-A_H I$. The radius bound in (3) gives
$\|v\|_\infty\le 2b_d$ eventually. Hence $S=I+\Delta$ belongs to
$K_0$, since $\|\Delta\|_{\rm op}=o(1)$. The inequalities
$0\ge y^\top AS\ge b_d\|y_H\|_1-r\|A\|\|S\|_F$ yield
$$
 \|y_H\|_1\le C\sqrt d\,p^{2R+5} r.                                 \tag{5}
$$
In particular $r\le d^{-2}$ is impossible, as then
$\|y_T\|_1\le\sqrt m\,r$ and the two masses could not sum to one.
Thus $z=y_T/r$ is a unit vector with $\|z\|_\infty\le\theta/\sqrt d$.

## 2. Gaussian widths of the two sets

For each $H$ of size at most $dp^R$, define
$$
 \begin{aligned}
 \mathcal D_H&=\{S\in K_0:\|S\|_F=1,\ A_H S=0\},\\
 \mathcal Y_H&=\left\{z\in\mathbb R^T:\|z\|_2=1,\
       \|z\|_\infty\le\theta/\sqrt d,\
       \|z\|_1\le d/10\ \text{or}\
       \sum_{i:|z_i|\ge p^{100}/d}z_i^2\ge p^{-2200}\right\}.
 \end{aligned}                                                       \tag{6}
$$
In $\mathcal Y_H$ the norm and coordinate bounds apply to both alternatives.
These sets are compact. For a set $\mathcal U$ of unit vectors in a
Euclidean space use $w(\mathcal U)=\mathbb E\sup_{u\in\mathcal U}G:u$
with $G$ standard Gaussian in that space, and use zero for the empty
set.

**Dual width.** Uniformly over $H$,
$$
 w(\mathcal Y_H)\le\sqrt m-cd p^{-2200}.                            \tag{7}
$$
Let $g$ be standard in $\mathbb R^T$ and $u=g/\|g\|_2$.
With probability tending to one uniformly in the size of $H$,
$\|g\|_2\ge d/3$, $\|u\|_1\ge d/5$, and
$\|u\|_\infty\le p^2/d$. Indeed $|T|/d^2\ge1/5-o(1)$, so the first
two estimates follow by the law of large numbers and the last by a
Gaussian union bound. For a vector $z$ satisfying the first alternative,
$\|u-z\|_2\ge(d/10)/\sqrt{|T|}$. For the second alternative,
$|u_i|\le |z_i|/2$ on its specified coordinates and
$\|u-z\|_2^2\ge p^{-2200}/4$. Since
$g\cdot z=\|g\|_2(1-\|u-z\|_2^2/2)$, taking expectations proves (7).

**Primal width.** With probability tending to one over the data,
simultaneously for all $H$ under consideration,
$$
 w(\mathcal D_H)\ge d/2-dp^{-2500}.                                 \tag{8}
$$
To see this take a standard Gaussian symmetric matrix $G$, independent
of the data, and let $S_0=G_+/\|G_+\|_F$ when defined. Except with
probability $\exp(-\Omega(d))$,
$$
 \|G\|_F\le2d,\quad
 \left|\|G_+\|_F-d/2\right|\le d^{3/4},\quad
 \lambda_{\max}(G)\le2\sqrt d,\quad
 \operatorname{tr}(S_0)/\sqrt d\ge 1/2 .
$$
The mean and concentration of the positive part are given in
[the trace and diameter calculation](signed-angular-diameter.md#trace-localization).
For the largest eigenvalue, the increment variance of $v^\top Gv$
on unit vectors is $2-2(v^\top w)^2\le4(1-v^\top w)$ for the pair
$v,w$. Gaussian comparison with $\sqrt2 g^\top v$ for a standard
$d$-vector $g$ gives $\mathbb E\lambda_{\max}(G)\le\sqrt{2d}$.
Gaussian concentration gives the stated tail. These bounds imply
$\|S_0\|_{\rm op}\le4.5/\sqrt d$ for large $d$.

Set $S_1=S_0+d^{-3/4}I$. Conditional on a good $G$, with failure
probability smaller than every fixed inverse power of $p$ we have
$\max_i |a_i:S_1|\le p^2$. For example, diagonalize $S_1$ and use
the centered chi-square moment generating function. For $\|S_1\|_F\le2$
it gives $\mathbb E\exp(t W_i:S_1)\le\exp(Ct^2)$ for $|t|\le c$,
and $\mu:S_1=O(d^{-1/2})$. A union bound proves the claim.

On these joint events and (3), for all $H$ apply (4) to $-A_H S_1$.
The correction has operator norm at most $Cd^{-1}p^{2R+4}=o(d^{-3/4})$.
Thus $S_1+\Delta$ is positive definite, still satisfies the strict
operator cap in $K_0$, and is within $O(d^{-1/4})$ of $S_0$ in
Frobenius norm. Normalizing it to unit Frobenius norm gives
$S_H\in\mathcal D_H$ with $G:S_H\ge d/2-O(d^{3/4})$.

To pass to conditional widths, first require the data event (3).
By Markov's inequality, with probability tending to one over the data
the conditional probability of failure of the other joint tests over
$G$ is at most $p^{-6000}$. On such data all sets are nonempty, and
the exceptional contribution to each width is bounded in absolute
value by $O(dp^{-3000})$ by Cauchy–Schwarz. This proves (8).
For each particular $H$ the width test (8) only uses the rows in $H$,
even though the simultaneous proof used the whole sample.

## 3. Positive margin for every exceptional tail

We now prove that with high probability simultaneously for every such
$H$ with nonempty $\mathcal Y_H$,
$$
 \min_{z\in\mathcal Y_H}\max_{S\in\mathcal D_H}
 \sum_{i\in T} z_i(a_i:S)>0.                                        \tag{9}
$$
Fix $H$ and condition on its rows satisfying the width test (8).
Everything below until the final union bound is uniform over these
realizations. In particular the rows on $T$ retain their original
independent laws.

Use Euclidean nets $\mathcal Y\subseteq\mathcal Y_H$,
$\mathcal D\subseteq\mathcal D_H$ of mesh $\rho=p^{-3000}$.
The log cardinalities are at most $C d^2\log p$. For a row array $B$
on $T$ let
$$
 \begin{aligned}
 b_{zS}(B)&=\sum_{i\in T}z_i(B_i:S),\qquad \beta=dp^{3000},\\
 L_z(B)&=\beta^{-1}\log\sum_{S\in\mathcal D}
                       \exp(\beta b_{zS}(B)),\\
 F(B)&=-\beta^{-1}\log\sum_{z\in\mathcal Y}\exp(-\beta L_z(B)).
 \end{aligned}
$$
The absolute difference between $F$ and the minimum over $\mathcal Y$
of the maximum over $\mathcal D$ is at most
$C d^2\log(p)/\beta=o(d p^{-2200})$. The net error for either
Gaussian width is at most $\rho$ times the expected norm of the
test Gaussian, hence $O(d\rho)$.

### Gaussian comparison

Let $G_i$ be independent Frobenius-standard Gaussian matrices.
For clarity, the expectation comparison used here can be proved directly
on the two nets. Compare the arrays
$$
 U_{zS}=b_{zS}(G_i)+\xi,\qquad V_{zS}=g\cdot z+G:S,
$$
where $\xi$ is an independent standard scalar and $g,G$ are independent
standard Gaussian probes. Their covariance difference for entries
$(z,S)$ and $(z',S')$ is $(1-z\cdot z')(1-S:S')\ge0$.
It vanishes when $z=z'$. For $z\ne z'$ the mixed second derivative of
the smooth minimum of smooth maxima in the two entries is
$\beta\pi_z\pi_{z'}\pi_{S|z}\pi_{S'|z'}\ge0$, using the corresponding
normalized exponential weights. Interpolate the arrays by
$\sqrt t\,U+\sqrt{1-t}\,V$ with independent copies. Gaussian
integration by parts gives half the covariance difference contracted
with the expected Hessian, which is nonnegative. The common scalar
adds its mean zero to the expectation on the $U$ side.
On the $V$ side the hard min-max separates. Therefore by (7)–(8)
and $\sqrt m\le d/2+O(dp^{-5000})$,
$$
 \mathbb E F(G_i)\ge w(\mathcal D_H)-w(\mathcal Y_H)-o(dp^{-2200})
 \ge c d p^{-2200}.                                                \tag{10}
$$

### Transferring the margin to centered quadratic rows

Interpolate $B_i(t)=\sqrt t\,W_i+\sqrt{1-t}\,G_i$, where $W_i$
are the centered quadratic rows from Section 1.
By [the one-row formula in the diameter calculation, equation (3)](signed-angular-diameter.md#transfer-to-the-quadratic-measurements),
$$
 \frac{d}{dt}\mathbb E F(B(t))
 =\frac{\sqrt t}{4\sqrt2}\sum_{i\in T}
  \mathbb E\sum_{j,l=1}^d D_i^3F(B(t))[U_j,U_l,E_{jl}],
$$
where $U_j=e_j g_i^\top+g_i e_j^\top$ in row $i$ and
$E_{jl}=(e_j e_l^\top+e_l e_j^\top)/2$. Here $F$ has at most linear
growth with bounded derivatives of orders one through three in each
fixed dimension, which suffices for the integration by parts.

For each realization and row, $D_i^3F$ is a linear combination of
tensors $S_1\otimes S_2\otimes S_3$ from the inner net with total
absolute coefficient at most
$$
 C\beta^2\sum_{z\in\mathcal Y}\pi_z|z_i|^3 .                        \tag{11}
$$
Indeed the first three derivatives of $L_z$ are $z_i$ times the
conditional mean of $S$, $\beta z_i^2$ times its covariance, and
$\beta^2 z_i^3$ times its third centered moment, respectively. In
the outer derivative take the $\pi$-mean of the third derivative,
subtract $\beta$ times the three permutations of the covariance of
the first and second derivatives, and add $\beta^2$ times the third
centered moment of the first derivative. Expand all products of
means by independent draws. Products involving distinct $z$ draws are
bounded by (11) by Hölder's inequality.

The contraction of each tensor in the derivative is
$4(S_1g_i)^\top S_3(S_2g_i)$, bounded by
$4000\|g_i\|_2^2/d^{3/2}$ since each $S_j$ has operator norm at
most $10/\sqrt d$. The outer weights $\pi$ are common to all the
row derivatives at that realization. Hence one can sum (11) before
averaging using $\sum_i|z_i|^3\le\theta/\sqrt d$. As
$\mathbb E\max_i\|g_i\|_2^2=O(d)$, we obtain the uniform bound
$$
 \left|\frac{d}{dt}\mathbb E F(B(t))\right|
 \le C\beta^2 d^{-3/2}\frac{\theta}{\sqrt d}
                      \mathbb E\max_i\|g_i\|_2^2
 \le C d p^{-4000}.
$$
Integration and continuity at the endpoints transfer (10) to $W_i$.

### Uniform probability estimate

Replace every $g_i$ in the tail by its Euclidean projection onto the
ball of radius $2\sqrt d$, calling the centered rows $\overline W_i$.
The change in the expectation of $F$ is exponentially small. Indeed
the arrays coincide except with probability $\exp(-\Omega(d))$,
and $F$ changes by at most the maximum absolute change of an input
entry $b_{zS}$, bounded by the Frobenius norm of the row array
difference, whose second moment has polynomial growth.

For clipped vectors $x,x'$ and $S\in\mathcal D$ one has
$|x^\top Sx-(x')^\top Sx'|\le40\|x-x'\|_2$.
Euclidean projection is nonexpansive. Since $\|z\|_2=1$, every
clipped $b_{zS}$ is Lipschitz in the full array of underlying Gaussian
vectors with an absolute constant, and the same holds for $F$.
Gaussian concentration thus gives
$$
 \Pr\{F(\overline W_i)<c' d p^{-2200}\mid (g_i)_{i\in H}\}
 \le \exp(-c''d^2p^{-4400})
$$
for suitably small constants whenever (8) holds for this $H$.
There are at most $\exp(O(dp^{R+1}))$ possible heads, so a union bound
makes this conclusion simultaneous except with probability $o(1)$.
Clipping can now be removed on the single event that all original
radii are at most $2\sqrt d$, of probability tending to one.

On (3), the centered feature operator norm on any tail is $O(d)$.
The error from returning from the two nets to the two compact sets
is therefore $O(d\rho)$. Restoring the row shift $\mu$ changes any
payoff by at most $\sqrt m\|\mu\|_F=O(\sqrt d)$. These errors and
the approximation by smooth extrema are all $o(d p^{-2200})$,
which proves (9).

## 4. Applying the margin

Take a certificate and its decomposition from Section 1. Its normalized
tail $z$ cannot belong to $\mathcal Y_H$, since a witness in (9)
annihilates $A_H$ and would give a positive value against $y$.
Hence $\|z\|_1>d/10$ and
$$
 \sum_{i\in T:\,|z_i|\ge p^{100}/d} z_i^2<p^{-2200}.
$$
The first inequality implies $r\le10/d$. Thus (5) gives
$\|y_H\|_1=O(p^{2R+5}/\sqrt d)=o(p^{-2000})$.
For $a\ge p^{-100}$, each tail index with $|m y_i|>a\sqrt L$
has $|z_i|>p^{400}/(mr)\ge p^{100}/d$ for all sufficiently large
$d$. By Cauchy–Schwarz, its entire set contributes at most
$r\sqrt m\,p^{-1100}=O(p^{-1100})$ to the mass. Using the threshold
itself improves this to
$$
 \sum_{i\in T:\,|m y_i|>a\sqrt L}|y_i|
 \le \frac{m r^2}{p^{400}}
       \sum_{i\in T:\,|z_i|\ge p^{100}/d}z_i^2
 \le C p^{-2600}.
$$
Adding the head proves (2).
