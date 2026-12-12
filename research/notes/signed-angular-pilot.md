# Completing a narrow pilot cone with independent rank-one rows

This note gives a conditional one-sided estimate for the last $r$
rows. It requires width, diameter and two Gaussian moment estimates on
the cone left by the earlier rows, and delocalization of large entries
of a separating vector. It does not establish all those inputs or
identify the limiting fitting probability.

Use the Frobenius inner product $A:X$, write $\|\cdot\|$ for the
Frobenius or Euclidean norm, and write $\|\cdot\|_*$ for the nuclear norm.
Let
$$
 a_i=(g_i g_i^\top-(1-4/d)I)/\sqrt2,\qquad
 K_0=\{X\succeq0:\|X\|_{\rm op}\le10\operatorname{tr}(X)/d\},
 \qquad K_j=K_0\cap\bigcap_{i=1}^j a_i^\perp,
$$
where $g_i$ are independent standard Gaussian vectors in $\mathbb R^d$.
A nonzero element of $K_m$ gives a fit at a positive common level for
$d>4$. A standard Gaussian $G$ in the symmetric space has independent
upper triangular entries of variances 1 on and $1/2$ off the diagonal.
Write $\delta(K)=\mathbb E_G\|\Pi_K G\|^2$.

Put $H=\sqrt{2/d}\,G$, $P_2(G)=\sqrt{d/2}(H^2-I)/3$, and
$P_3(G)=\sqrt{d/2}(H^3-2H)/4$. For a cone $K$ write
$$
 b_K(D)=\sup_{X\in K,\ \|X\|\le 1}D:X=\|\Pi_K D\|.
$$

**Conditional pilot estimate.** Suppose $m\sim d^2/4$.
Take $r=\lfloor d(\log d)^{1000}\rfloor$, $L=r/d$, and $K=K_{m-r}$.
For every fixed $\epsilon>0$ there are constants $\gamma,a>0$ such
that the following simultaneous event has probability tending to zero.

1. The full cone $K_m$ contains only zero. The normalized strict
   separator $y$ chosen in Section 1 satisfies
   $\sum_{|my_i|>a\sqrt L}|y_i|\le1/(L\log^2 L)$.
2. $\delta(K)\ge r+\epsilon d$ and
   $\operatorname{diam}(K\cap S)\le L^{-3}$, with $S$ the unit sphere.
3. With $V=\Pi_K G/\|\Pi_K G\|$ on nonzero projections and zero
   otherwise, one has, conditionally on $K$,
   $$
        |\mathbb E_G V:P_j(G)|\le\gamma\sqrt{\delta(K)},\qquad j=2,3.
                                                                    \tag{1}
   $$

The separator bound in item 1 is a stronger requirement than (3)
below. It follows in the critical window from the
[dual certificate estimate](signed-angular-dual.md), which allows
arbitrary fixed positive multiples of the threshold despite rounding
of $r$. Item 2 uses the [diameter bound](signed-angular-diameter.md),
while (1) is the last-index case of
[the mixed moment estimate in Section 5](signed-angular-sections.md),
up to the scaling of $G$ and its polynomials. Whenever the separator
bound holds with high probability on failure, items 2–3
suffice for the last $r$ rows to admit a nonzero fit outside an event
of probability $o(1)$. One can replace $\delta(K)$ in the lower bound
of item 2 by $\|\Pi_K G\|^2$ for an independent $G$, with a smaller
positive $\epsilon$ in the proof. This follows by Gaussian concentration
of $\|\Pi_K G\|$ and $\sqrt{r+\epsilon d}-\sqrt{r+\epsilon d/2}\to\infty$.
For (1) it suffices that for some fixed $t>0$,
$\mathbb E_G b_K(G\pm tP_j(G))\le(1+\gamma t/2)\sqrt{\delta(K)}$
for both signs. Indeed,
$b_K(G\pm tP_j(G))\ge b_K(G)\pm t V:P_j(G)$, and
$\mathbb E_G b_K(G)\ge\sqrt{\delta(K)-1}$ by the Gaussian Poincaré
inequality.

We use the standard Gaussian concentration and Sudakov–Fernique
inequalities in [Vershynin, *High-Dimensional Probability*, Chapters 5 and 7](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-2.pdf).
All estimates below are for $d$ sufficiently large. The letters $c,C$
in inequalities denote positive absolute constants and can change
from line to line.

## 1. Spread of a certificate

Write $H_y=\sum_{i=1}^m y_i(g_i g_i^\top-I)$ and define the norm
$$
 N(y)=\inf_{u+v=y}\{\|u\|_1+\sqrt d\|v\|\}.
$$
Let $T$ consist of the $s=\lfloor\alpha d\rfloor$ largest entries of
$|y|$ with fixed sufficiently small $\alpha>0$. Then
$$
 N(y)\asymp\|y_T\|_1+\sqrt d\|y_{T^c}\|.
$$
Indeed $\|y_T\|_1\le\|u\|_1+\sqrt s\|v\|$, and the best $s$-term
approximation error of $y$ in Euclidean norm is at most
$\|v\|+\|u\|_1/\sqrt s$, by keeping the largest entries of $u$.

With probability tending to one, uniformly in $y$,
$$
 c d N(y)-C\sqrt d\|y\|_1\le\|H_y\|_*\le C d N(y).                \tag{2}
$$
Here are details of the uniformity.

* First truncate all $g_i$ by projection on the ball of radius
  $2\sqrt d$. The truncated and original samples agree with probability
  $1-O(m e^{-cd})$. For fixed $y$ the nuclear norm of the truncated
  sum is $4\sqrt d\|y\|$-Lipschitz, by factoring the difference of two
  outer products. Its mean is $O(d^{3/2}\|y\|)$ by the Frobenius second
  moment and Cauchy–Schwarz. Truncation costs an exponentially small
  multiple of $\|y\|_1$ in this expectation. A $1/2$-net of the
  Euclidean sphere and Gaussian concentration, choosing the constant
  large enough for $m=O(d^2)$, give
  $\|H_y\|_*\le C d^{3/2}\|y\|$ simultaneously. The column bound
  $\|H_y\|_*\le C d\|y\|_1$ gives the claimed upper bound by decomposition.

* Uniformly for ordered lists of at most $s$ distinct columns, perform
  Gram–Schmidt and denote the unit residuals by $u_j$. For any prefix
  of length $\ell$, the sum of the squared projections of the columns
  on their respective preceding spans is $\chi^2_{\ell(\ell-1)/2}$.
  Conditional on the preceding columns the next projection has the
  stated chi-square law with $j-1$ degrees of freedom. For $\alpha$
  small the probability of exceeding $d\ell/10$ is at most
  $\exp(-c d\ell)$, enough for the at most $m^\ell$ lists. Also
  $\min_i\|g_i\|^2\ge0.9d$ with high probability. In decreasing order
  of $|y_j|$, summation by parts gives a weighted projection loss at
  most $d\|y_T\|_1/10$. Test $H_{y_T}$ against
  $\sum_{j\in T}\operatorname{sign}(y_j)u_j u_j^\top$, of operator
  norm at most one. Each column contributes at least its squared norm
  minus twice its projection loss, in units of $|y_j|$, before
  subtracting the trace term of size at most $s\|y_T\|_1$. Thus
  $\|H_{y_T}\|_*\ge c d\|y_T\|_1$.

* For a fixed $y$ supported on at most $\gamma d^2$ indices, write
  $w=y_{T^c}$. If $\sqrt d\|w\|\le c_0\|y_T\|_1$ for small enough
  $c_0$, the preceding two bounds give $\|H_y\|_*\ge cdN(y)$.
  Otherwise $\|w\|_\infty\le C\|w\|/\sqrt d$. Condition on the top
  columns and take an independent copy of the rest. By the triangle
  inequality the conditional mean of $\|H_y\|_*$ is at least
  $\mathbb E\|H_w-H_w'\|_*/2$. For $D=H_w-H_w'$, the bounds
  $$
    \mathbb E\operatorname{tr}D^2\gtrsim d^2\|w\|^2,\qquad
    \mathbb E\operatorname{tr}D^4\lesssim d^3\|w\|^4
  $$
  follow by expansion. Each centered summand without its weight has
  mean square $(d+1)I$ and expected fourth trace $O(d^4)$. The two-pair
  terms are $O(d^3)$ before weights by independence and
  $|\operatorname{tr}(ABAB)|\le\operatorname{tr}(A^2B^2)$.
  The single-index terms use $\sum w_i^4\le C\|w\|^4/d$.
  Hölder interpolation of first, second and fourth absolute moments
  in the joint eigenvalue and sample integral gives
  $\mathbb E\|D\|_*\gtrsim d^{3/2}\|w\|$. The same lower bound holds
  after truncation, by the exponentially small expected change.
  Concentration conditional on the top columns, now with Lipschitz
  constant $4\sqrt d\|w\|$, gives failure probability $e^{-cd^2}$.

* On each support of size $\lfloor\gamma d^2\rfloor$ take a sufficiently
  fine constant net of its $N$-unit sphere in $N$. The log of the total
  number of points is $O(\gamma\log(C/\gamma)d^2)$ by volume comparison.
  Choose $\gamma$ small. The uniform upper bound extends the lower
  bound on the nets to all such supports. For general $y$ keep the
  largest $\lfloor\gamma d^2\rfloor$ entries. The omitted part has
  Euclidean norm at most $C\|y\|_1/d$, and hence $N$-norm at most
  $C\|y\|_1/\sqrt d$. This proves (2).

On $K_m=\{0\}$ the compact convex image of $\{X\in K_0:\operatorname{tr}X=1\}$
under the measurement map excludes zero. Strict separation yields $y$
with $\|y\|_1=1$ and $\sum y_i a_i:X>0$ for every nonzero $X\in K_0$.
We can choose $y$ measurably and equivariantly under row permutations
by normalizing the nearest image point. The operator ball of radius
$1/2$ about $I$ lies in $K_0$. Testing its elements shows
$\|\sum y_i a_i\|_*\le2\operatorname{tr}(\sum y_i a_i)$.
Consequently
$$
 \|H_y\|_*\le C\big(1+\sum |y_i|\,|\|g_i\|^2-d|\big).
$$
Write $Z_i=(\|g_i\|^2-d)/\sqrt d$. With high probability
$\max |Z_i|\le C\sqrt{\log d}$ and, for any $\xi>0$, a large fixed
$B$ gives $\|Z\mathbf1_{|Z|>B}\|\le \xi d$ with high probability, by
the uniformly bounded fourth moments and independence. Therefore the
right side is bounded by
$C\sqrt d(1+B+C\sqrt{\log d}\|y_T\|_1+\xi d\|y_{T^c}\|)$.
Taking $\xi$ sufficiently small and absorbing in (2) gives
$$
 \|y_T\|_1\le C/\sqrt d,\qquad \|y_{T^c}\|\le C/d.                 \tag{3}
$$

## 2. Sampling the last rows

Use a uniform random permutation to designate the last $r$ rows,
preserving the sample law. For this sampling argument set $y=0$ on
success, failure of (3), or failure of the tail bound in item 1.
Otherwise retain the certificate. Put $u_i=-m y_i$ and let $v$ be
the last $r$ entries of $u$ divided by $\sqrt r$. Use $T$ on these
sampled coordinates to mean intersection with the previous top set.
Off $T$ the population second moment of $u$ is bounded by (3).
On the event of interest, outside events of probability $o(1)$,
$$
 \frac{\|v\|_1}{\sqrt r}=1+o(1),\quad \|v_{T^c}\|\le C,\quad
 \|v_T\|_1\le L,\qquad
 \frac{1}{\sqrt r}\sum_{|v_i|>a/\sqrt d}|v_i|
     =o_{\mathbb P}\big(1/(L\log L)\big).                       \tag{4}
$$
For the last assertion the expected sample average is at most
$1/(L\log^2 L)$. For the others, off $T$ the sample mean of $|u_i|$
has conditional variance at most $C/r$ by sampling without replacement,
and the sample second moment has conditional expectation at most $C$.
To see a fixed high-probability upper bound for the latter, note
$\max_{i\notin T}|y_i|\le C/(s\sqrt d)$ by (3), so
$\max_{i\notin T}u_i^2\le C d$ and the conditional variance of that
sample second moment is $O(d/r)=o(1)$. The expected sample contribution
from $T$ to the first moment is $O(1/\sqrt d)$. Multiplying by
$\sqrt r$ gives $\mathbb E\|v_T\|_1=O(\sqrt L)$, so the stated bound
follows by Markov. No independence of the certificate from either
group of rows is used.

## 3. A lower bound for the mean support in flat directions

Let $C$ be any deterministic compact convex subset of the Frobenius
unit ball containing zero, and let $h_C(D)=\max_{U\in C}D:U$.
Write $W=\mathbb E h_C(G)$. If $\theta\in\mathbb R^r$ has norm one
and $\max_i\sqrt d|\theta_i|\le a_0$ for a sufficiently small absolute
constant $a_0$, let
$$
 q=\sqrt d\sum_i\theta_i^3,\qquad p=d\sum_i\theta_i^4.
$$
For the independent last rows, relabeled from 1 to $r$, uniformly over
these deterministic weights,
$$
 \mathbb E h_C\left(\sum_i\theta_i a_i\right)
 \ge (1-C_1(|q|+p+L^{-2})) W-O(1+\sqrt L).                     \tag{5}
$$
Only the expectation is compared here. In particular we will not need
a uniform spectral law over random choices of the weights.

### The empirical spectrum

Put $w_i=\sqrt d\,\theta_i$, $b_i=g_i/\sqrt d$ and
$$
 S_w=\sum_i w_i(b_i b_i^\top-I/d),\qquad
 K(s)=\frac1s+\frac1d\sum_i\frac{w_i^2 s}{1-w_i s}
     =\frac1s+s+q s^2+\sum_{j\ge4} c_j s^{j-1}.
$$
Here $c_j=d^{-1}\sum_i w_i^j$, so $|c_j|\le p a_0^{j-4}$. In this
section $K(s)$ denotes a scalar function, distinct from the pilot cone.
We record an elementary resolvent argument
because the weights can have either sign. Write $\beta=|q|+p$.
The inverse branch of $K$ at infinity is the Cauchy transform
$m_*(z)=\int(z-u)^{-1}d\nu(u)$ of a compactly supported law $\nu$.
All its quantiles differ from those of the standard semicircle
$\mu$ on $[-2,2]$ by $O(\beta)$.

To prove these assertions, in the lower half-plane write
$s=R\exp(-i\vartheta)$, $u=\cos\vartheta$. For $R\le5/4$,
$$
 \frac{\Im K(s)}{\sin\vartheta}
  =R^{-1}-R-2qR^2u-\sum_{j\ge4} c_j R^{j-1}
                       \frac{\sin((j-1)\vartheta)}{\sin\vartheta}.
$$
The perturbation and its first derivatives in $R,u$ are $O(\beta)$
uniformly, since the sine quotients are Chebyshev polynomials of the
second kind with polynomial bounds in $j$ on $[-1,1]$ for their values
and derivatives. Thus this expression strictly decreases in $R$ to its
unique zero $R_*(u)=1+O(\beta)$ in this range, with
$R_*'=O(\beta)$. At this zero the real value
$x(u)=K(R_*(u)e^{-i\vartheta})=2u+O(\beta)$ has derivative
$2+O(\beta)$, by the corresponding cosine polynomial bounds.

On the lower domain $0<R<R_*(u)$, $K$ maps into the upper half-plane.
The map is proper there as the boundary maps into the extended real
line. The number of preimages counted with multiplicity is constant
by the argument principle, and is one for large positive imaginary
arguments by the simple pole at zero. Hence the inverse is analytic.
On the two real boundary segments, $K$ decreases from or to the pole
and maps onto the two exterior intervals. This follows also from the
sign of $\Im K$ immediately inside the segments, or the displayed
formula at $u=\pm1$. Thus the inverse extends continuously to the
boundary away from infinity, with imaginary part
$-R_*(u)\sqrt{1-u^2}$ at $x(u)$. Schwarz reflection off
$[x(-1),x(1)]$ and the Cauchy integral formula on a contour around this
interval give the asserted transform with density
$R_*(u)\sqrt{1-u^2}/\pi$ at $x(u)$. Its mass is one by the expansion
at infinity. In the $u$ variable the density is within a factor
$1+O(\beta)$ of $2\sqrt{1-u^2}/\pi$. The same relative error holds
for each tail. On the upper half, the reference upper tail is comparable
to $(1-u)^{3/2}$ with derivative in magnitude comparable to
$(1-u)^{1/2}$, and similarly on the lower half. It follows by inversion
that the quantile errors in $u$ are $O(\beta)$, proving the claim.

For clarity we give quantitative details of convergence to this
deterministic law. Throughout, any fixed power of $L$ is $d^{o(1)}$.
With failure probability $O(d^{-10})$ the empirical CDF of $S_w$
is within $L^{-8}$ of that of $\nu$. To see this take
$z=E+i\eta$ on $|E|\le10$, $L^{-40}\le\eta\le10$, and put
$s=d^{-1}\operatorname{tr}(zI-S_w)^{-1}$. Let
$D_i=(zI-S_w+w_i b_i b_i^\top)^{-1}$ and $t_i=b_i^\top D_i b_i$.
Uniformly on this rectangle,
$$
 \max_i |t_i-s|\le d^{-1/4}
$$
except with probability $O(d^{-10})$. In fact rank-one interlacing
bounds the change in normalized trace by $\pi/(d\eta)$, by integrating
the derivative of $(z-x)^{-1}$. Conditional on $D_i$, diagonalization
and expansion of even moments bound the $2j$-th centered moment of
$t_i$ by $C_j d^{-j}\eta^{-2j}$. Use a $d^{-2}$-mesh grid and a large
fixed $j$, then the resolvent derivative bound $\eta^{-2}$ and
$\max_i\|b_i\|\le2$ to extend to the rectangle.

While $|s|\le5/4$, the denominators $1-w_i t_i$ stay bounded away
from zero and the rank-one inverse formula gives
$$
 (z+d^{-1}\sum_i w_i)s-1
   =d^{-1}\sum_i \frac{w_i t_i}{1-w_i t_i},
 \qquad
 zs=1+\frac1d\sum_i\frac{w_i^2s^2}{1-w_i s}+O(d^{-1/4}\sqrt L).
$$
The latter estimate bounds $|s|$ away from zero on the rectangle,
so $K(s)=z+O(d^{-1/4}\sqrt L)$ has positive imaginary part. Also
$\Im s<0$. Hence $s$ lies inside the lower domain just constructed,
and $s=m_*(K(s))$. In particular $|s|\le1+O(\beta)<5/4$, so continuity
from $\eta=10$ justifies the bound everywhere. The derivative of
$m_*$ is at most $4\eta^{-2}$ on the line segment to $K(s)$, giving
$|s-m_*(z)|\le d^{-1/5}$ there for large $d$.

To deduce the CDF estimate, convolve both measures with a Cauchy density
of scale $L^{-40}$. Their convolved densities differ by $O(d^{-1/5})$
on $[-10,10]$. The deterministic convolved mass outside this interval
is $O(L^{-40})$ since its original support is in $[-3,3]$, so the
empirical convolved mass outside is $O(L^{-40}+d^{-1/5})$. Removing the
convolution by shifting each CDF argument by $\pm L^{-20}$ costs
$O(L^{-20})$ by the Cauchy tail and bounded deterministic density.
This proves the estimate.

The same empirical CDF bound against the semicircle holds for
$S_G=\sqrt{2/d}\,G$. Indeed, deleting each row and column and taking
its Schur complement gives diagonal resolvent entries
$(z-s+O(d^{-1/4}))^{-1}$ on the same grid, by the identical Gaussian
quadratic form bound, interlacing and the diagonal entry tails.
Since $\Im(z-s)\ge\eta$, averaging gives $zs=1+s^2+O(d^{-1/5})$
while $|s|\le5/4$. The same argument with $K(s)=1/s+s$ finishes.
Here we also have $\|S_G\|_{\rm op}\le2+L^{-8}$ outside an event of
probability $O(d^{-10})$. For the upper extreme, Sudakov–Fernique
compares $x^\top S_G x$ on the unit sphere to $2g^\top x/\sqrt d$
for a standard Gaussian vector $g$, since
$4(1-(x^\top y)^2)/d\le4\|x-y\|^2/d$. The latter supremum has mean
at most 2. Apply Gaussian concentration and use symmetry for the other
extreme.

### From spectra to support functions

Order the eigenvalues decreasingly. Center each spectrum by subtracting
its sample mean. With failure probability $O(d^{-10})$ this changes
each eigenvalue by $O(L^{-8})$ in both models, since the normalized
traces have $2j$-th moments $O_j(d^{-2j})$ by the Gaussian moments.
The empirical bounds imply that for $i\le d/2$ the $i$-th eigenvalue
of $S_w$ is at least the corresponding eigenvalue of $S_G$ minus
$C(\beta+L^{-2})$. For the smallest half use the reverse inequality.
Indeed shifting a semicircle quantile by $L^{-8}+1/d$ in probability
costs $O((L^{-8}+1/d)^{2/3})$ in location. At the first and last
indices only the Gaussian exterior edge bounds are needed.
Consequently every prefix sum of the centered spectrum of $S_w$
is at least the Gaussian one minus
$C(\beta+L^{-2})\min(i,d-i)$, using the bottom tail for long prefixes.
The Gaussian prefix sums are bounded below by $c\min(i,d-i)$ by the
CDF estimate and the positive upper-half average. This is majorization
of the centered Gaussian spectrum multiplied by $1-C_1(\beta+L^{-2})$,
where $a_0$ can be chosen small enough for positivity.

Both matrices have orthogonally invariant laws. Averaging
$h_C(\sqrt{d/2}\,U\operatorname{diag}(\lambda) U^\top)$ over Haar
$U$ gives a symmetric convex positively homogeneous function of
$\lambda$. Such a function increases under majorization, since the
smaller vector is a convex combination of permutations of the larger.
Couple the spectra independently. The exceptional events cost $o(1)$
on the Gaussian side by Cauchy–Schwarz and $\mathbb E\|G\|^2=O(d^2)$,
and $h_C\ge0$ on the other side. Removing the centering costs $O(1)$
in mean in Frobenius norm by the normalized trace second moment.
Finally, the deterministic $4I/d$ shift in $\sum_i\theta_i a_i$
has Frobenius norm $O(\sqrt L)$ by Cauchy–Schwarz. This proves (5).

### A more precise comparison in flat directions

The crude error $O(p)$ in (5) is too large when $p\asymp L^{-1}$.
We retain the first two perturbations of the semicircle instead.
Write $b=\max|w_i|$. The quantile of $\nu$ corresponding to the
semicircle quantile $x$ is
$$
 x+q(x^2-1)/3+p(x^3-2x)/4+O(bp+q^2),                           \tag{6}
$$
uniformly up to both edges. Here are details for the uniform remainder.
Multiply the perturbation $K(s)-s-1/s$ by $v\in[0,1]$. The preceding
implicit construction of $R_*$ and $x(u)$ gives first and second
$v$-derivatives of sizes $O(\beta)$ and $O(\beta^2)$, also after
differentiating a fixed number of times in $u$. This follows by
implicit differentiation, since the radial derivative is bounded
away from zero and the perturbation series and its derivatives are
$O(\beta)$. The law in $u$ has density $\sqrt{1-u^2} f_v(u)$ with
$f_v$ bounded away from zero and the same derivative bounds. Its
quantiles have first and second $v$-derivatives
$O(\beta(1-|u|))$ and $O(\beta^2(1-|u|))$. In fact, differentiate
the nearer tail at its quantile. At fixed $u$, the differentiated
tail integrals are $O(\beta^j(1-|u|)^{3/2})$ for $j=1,2$, while
the density derivative in $u$ is $O((1-|u|)^{-1/2})$. This gives
the asserted estimates successively. The quantiles in the original
coordinate therefore have second derivative $O(\beta^2)$ uniformly.

For the first derivative at $v=0$, a perturbation $s^{j-1}$ in $K$
contributes $s^{j+1}/(1-s^2)$ to its inverse by implicit differentiation.
On the upper bank of the real interval $x=2\cos\vartheta$ this is
$e^{-ij\vartheta}/(2i\sin\vartheta)$, since $s=e^{-i\vartheta}$.
The CDF derivative at $x$ is $-\sin(j\vartheta)/(j\pi)$, obtained by
integrating the density derivative $\cos(j\vartheta)/(2\pi\sin\vartheta)$.
One can differentiate the integral first away from the edges and then
take limits. In the $u$ parametrization the boundary term is bounded
by a constant times $\sqrt{1-u^2}$ and the density derivative in $x$
is locally bounded by a constant times $(1-u^2)^{-1/2}$ at $v=0$.
Hence the quantile derivative is
$\sin(j\vartheta)/(j\sin\vartheta)$. The terms with $j=3,4$ give the
displayed polynomials, and the tail is bounded by $\sum_{j\ge5}|c_j|
=O(bp)$. Since $p\le b^2$, $\beta^2=O(q^2+bp)$, proving (6).

Repeat the prefix argument for (5), comparing now to the centered
spectrum of $G+qP_2(G)+pP_3(G)$ in the original scaling. Before
centering this applies the polynomial displayed in (6) to $S_G$.
It is increasing on $[-3,3]$ for small $a_0$. Its semicircle mean
is zero, and on the empirical and edge events the centering correction
in the scaled variables is $O(L^{-8})$ by integrating the empirical
CDF error on the bounded interval. Removing the centering in mean
costs $O(1)$ in the original Frobenius norm. Indeed the normalized
traces of powers 1, 2 and 3 of $S_G$ have standard deviations $O(1/d)$
by Gaussian Poincaré, and the normalized second trace has expectation
$1+1/d$ by direct computation. The operator norms have bounded fixed
moments by the Gaussian edge bound. The resulting estimate is
$$
 \mathbb E h_C(A^\top\theta)
 \ge (1-C_2(bp+q^2+L^{-2}))
        \mathbb E h_C(G+qP_2(G)+pP_3(G))-O(1+\sqrt L),           \tag{7}
$$
where $A^\top\theta=\sum_i\theta_i a_i$.

## 4. A uniform lower bound allowing large entries

Condition on the first $m-r$ rows and suppose items 2 and 3 hold.
Let $Y_0\in K\cap S$ be a measurable pilot direction, for example
$\Pi_K I$ normalized. Put
$$
 C=\{Y-Y_0:Y\in K,\ \|Y\|\le1,\ Y:Y_0\ge1-L^{-6}/2\}.
$$
This is compact convex, contains zero, and $R=\sup_{U\in C}\|U\|\le
L^{-3}$. It includes $Y-Y_0$ for every unit direction $Y$ of $K$.
In particular $W=\mathbb E_G h_C(G)$ differs from
$\mathbb E_G b_K(G)$ by at most $O(d e^{-c r})$ since on
$\{b_K(G)>0\}$ the two supports differ by $G:Y_0$, and the
complement has probability at most $e^{-cr}$ by Gaussian concentration.
Using $V-Y_0$ as a test point on that event in (7), and using (1)
and Cauchy–Schwarz on the exceptional event, gives
$$
 \mathbb E h_C(A^\top\theta)
 \ge \sqrt{\delta(K)}
 \big[1-C_3\{\gamma(|q|+p)+bp+q^2+L^{-2}\}\big]-O(1+\sqrt L).    \tag{8}
$$
Here $\|\mathbb E P_2(G)\|=O(1)$ and $\mathbb E P_3(G)=0$,
and $\mathbb E b_K(G)\ge\sqrt{\delta(K)-1}$.

Write $z=AY_0$. For $v$ satisfying (4), round coordinatewise toward
zero to a lattice vector $\widehat v$ with mesh $\eta/\sqrt r$,
$\eta=L^{-3}$. Then $\|\widehat v\|_1\le2\sqrt r$ and
$\|\widehat v\|\le2L$. Partition indices into
$J=\{i:|\widehat v_i|>a/\sqrt d\}$ and its complement, and write
$w=\widehat v_{J^c}$ (extended by zero on $J$). By (4),
$$
 \|w\|\ge\|w\|_1/\sqrt r\ge1-o(1),\qquad \|w\|\le C+o(1).
$$
The upper bound uses $\|w_T\|^2\le(a/\sqrt d)\|v_T\|_1$.
We prove a concentration bound simultaneously over the indicated
lattice vectors.

Freeze the rows in $J$ and set $D=A^\top\widehat v_J$. In the remaining
Gaussian columns the function $h_C(A^\top w+D)$ is $C_4 R a\sqrt L$-
Lipschitz on the event that their data matrix has operator norm at
most $C_5\sqrt r$. Indeed for each $U\in C$ the gradient norm
is bounded by
$\sqrt2\|w\|_\infty(\sum_{i\notin J}\|Ug_i\|^2)^{1/2}
 \le\sqrt2(a/\sqrt d) R C_5\sqrt r$.
The domain is convex. Extend Lipschitzly to all columns by composing
with Euclidean projection onto the operator norm ball. All these
extensions agree with their original functions on the single event
that the full data matrix has operator norm at most $C_5\sqrt r$,
which fails with probability $e^{-cr}$ by Gaussian nets. For each
deterministic choice of light indices the conditional means change
by at most $\operatorname{poly}(d)e^{-cr/2}$, uniformly in $D$, by
the support Lipschitz bound applied to the change of the light sum.
The lattice has at most $(C_6/\eta)^r$ points in this $\ell_1$ ball
by counting nonnegative integer compositions and signs. Gaussian
concentration and a union bound give error
$O(R\sqrt{Lr\log L})=o(\sqrt r/L)$ from the conditional means.

For the mean choose a measurable maximizer $U$ for the light sum alone,
as a function of $A^\top w$ (the minimum-norm maximizer suffices).
With $\bar U_w$ its expectation,
$$
 \mathbb E_{\rm light} h_C(A^\top w+D)
 \ge \mathbb E h_C(A^\top w)+D:\bar U_w.
$$
The possible $\bar U_w$ depend only on the multiset of the light
coefficients, so there are at most $(r+1)^{O(1+\sqrt L/\eta)}$ such
matrices. Each is deterministic after conditioning on the pilot,
with norm at most $R$. For each fixed one,
$\|A\bar U_w\|\le C_7 R\sqrt r$ except with probability
$O(\exp(-c r^{1/8}))$. For example the scalar entries divided by $R$
have uniformly bounded moments and exponential tails by diagonalizing
the Gaussian quadratic form. The case $R=0$ is immediate. Truncate
magnitudes at $r^{1/8}$ and apply Hoeffding to the squared entries.
This allows a union bound over the multisets. Thus
$|D:\bar U_w|\le C_8 LR\sqrt r=o(\sqrt r/L)$, using
$\|\widehat v\|\le 2L$. We obtain
$$
 h_C(A^\top\widehat v)\ge
        \mathbb E h_C(A^\top w)-o(\sqrt r/L)
$$
uniformly with high probability. For each deterministic $w$ the
expectation here draws all the last rows afresh.

To remove rounding, the maximum of $h_C(A^\top y)$ on the cube
$|y_i|\le1/\sqrt r$ is attained at a vertex. At each vertex the
upper mean is $O(W+1+\sqrt L)$. Indeed for these weights
$\|S_w\|_{\rm op}=O(1)$ with failure probability $e^{-cd}$ by a
$1/4$-net in dimension $d$ and the chi-square moment generating
function for each signed scalar sum (here $S_w$ uses the normalization
of Section 3). The centered prefix sums are bounded above by
$C\min(i,d-i)$, which gives the reverse majorization with a constant
factor against the typical centered Gaussian spectrum. Exceptional
weighted spectra cost $o(1)$ by Cauchy–Schwarz, as before. The same
Lipschitz extension and concentration argument over the $2^r$
vertices bounds the cube maximum by $O(W+1+\sqrt L+R\sqrt r)$.
By subadditivity, with $\theta=w/\|w\|$,
$$
 h_C(A^\top v)\ge\|w\|\sqrt{\delta(K)}
 \big[1-C_9\{\gamma(|q|+p)+bp+q^2+L^{-2}\}\big]-o(\sqrt r/L),    \tag{9}
$$
by (8), provided $b=\sqrt d\max|\theta_i|\le2a\le a_0$. The
$O(\eta W)$ loss is included in the $L^{-2}$ term. This estimate is
simultaneous over the vectors satisfying the bounds used above.

## 5. Alignment and contradiction

Given $Y_0$, the entries of $z$ have variance one, mean
$O(d^{-1/2})$, bounded fixed moments and third moment $O(d^{-1/2})$.
Indeed $\|Y_0\|_{\rm op}\le10/\sqrt d$ and the third centered moment
of the quadratic form is $2\sqrt2\operatorname{tr}Y_0^3$. The same
diagonalization and chi-square moment generating function give
$\Pr(|z_i|>t)\le C\exp(-c\min(t^2,t\sqrt d))$ for $t\ge1$.
With high probability,
$$
 \frac{\|z\|}{\sqrt r}=1+o(1/L),\qquad \max_i |z_i|\le C\sqrt{\log d},
 \quad\theta_*=-z/\|z\|,\qquad
 \left|\sqrt d\sum_i\theta_{*,i}^3\right|=o(1/L),
 \qquad d\sum_i\theta_{*,i}^4\le C/L.
$$
For the third and fourth moments apply Chebyshev to the empirical
moments, using their bounded variances and $L=d^{o(1)}$.

Terms discarded from $\widehat v$ cost $o_{\mathbb P}(\sqrt r/L)$
in the pairing with $z$. On $T$ use $\|v_T\|_1\le L$ and the maximum
bound. Off $T$ use (4) for $|z_i|\le\log L$ and Cauchy–Schwarz with
$\|v_{T^c}\|\le C$ for $|z_i|>\log L$, since
$\|z\mathbf1_{|z|>\log L}\|=o_{\mathbb P}(\sqrt r/L)$ by the tail
bound. The lattice rounding itself costs at most $\eta\|z\|$. Thus
with $D_*=\|\theta-\theta_*\|$,
$$
 z\cdot v=-\|w\|\sqrt r(1-D_*^2/2)+o_{\mathbb P}(\sqrt r/L).       \tag{10}
$$

The small signed third moment of $\theta_*$ is essential. Expanding
the cube at $\theta_*$ and using Cauchy–Schwarz on its linear term
gives
$$
 |q|\le o(1/L)+C D_*/\sqrt L+C a D_*^2,\qquad
 p\le C/L+C a^2 D_*^2 .
$$
Indeed $\sqrt d\|\theta-\theta_*\|_\infty\le 2a+o(1)$ since
$L\gg\log d$. For the fourth moment use $(x+y)^4\le8x^4+8y^4$.
Given any fixed $\epsilon>0$, choose $a$ and $\gamma$ sufficiently
small. Then the total relative error subtracted inside the brackets
in (9) is at most
$$
 D_*^2/8+\epsilon/(12L)
$$
for all large $d$. To see this, use $D_*\le2$,
$q^2\le o(1/L)+C D_*^2/L+C a^2 D_*^2$, and
$2D_*/\sqrt L\le D_*^2+1/L$. As the brackets stay positive, we can
lower bound $\sqrt{\delta(K)}$ by $\sqrt{r+\epsilon d}$, which is
at least $(1+\epsilon/(3L))\sqrt r$ for large $d$. Adding (9) and
(10) proves
$$
             h_C(A^\top v)+z\cdot v>0
$$
with probability tending to one on the simultaneous event in the
statement, in the sense that its exceptions have probability $o(1)$.
But the left side maximizes $v\cdot AY$ over the nonzero pilot
matrices in the cap defining $C$. On those matrices the first
$m-r$ measurements vanish. The chosen $v$ is a negative multiple
of the restriction of a strict positive separator. The maximum must
therefore be strictly negative by compactness, a contradiction.
