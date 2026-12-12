# A test for failure on a deficit in the last block

The final rows test a pilot cone concentrated around a single direction
$S_0$. In the direction of the measurement errors of $S_0$, the maximum
correction achievable by the cone is its Gaussian width to within
$o_{\mathbb P}(\sqrt r/L)$. This precision distinguishes a deficit of
order $d$ in the statistical dimension. The reference direction can lie
outside the cone.

## Statement

Set $\ell=\log d$, $r=\lfloor d\ell^{1000}\rfloor$ and $L=r/d$. Use
$X:Y=\operatorname{tr}(XY)$ and the Frobenius norm on symmetric matrices.
Condition on all the rows prior to the last $r$. Let $S_0$ be a fixed
symmetric matrix of norm one with $\|S_0\|_{\rm op}\le10/\sqrt d$.
Let $K$ be a closed cone of PSD matrices, and let $\mathcal S$ be its
nonempty set of unit directions. Suppose
$$
 \sup_{S\in\mathcal S}\|S-S_0\|\le R,\qquad R=L^{-3}.
$$
Write $b_K(D)=\sup_{S\in K,\ \|S\|\le1}D:S$ and
$\delta(K)=\mathbb E b_K(G)^2$, where $G$ is Frobenius-standard
Gaussian in the real symmetric matrices. For convex $K$ this is the
usual statistical dimension. Let
$$
 H=\sqrt{2/d}\,G,\qquad P_2(G)=\sqrt{d/2}\,(H^2-I)/3,\qquad
 P_3(G)=\sqrt{d/2}\,(H^3-2H)/4 .
$$
Assume $\delta(K)\asymp r$ and, uniformly for $|q|\le L^{-1}$ and
$0\le p\le 5/L$,
$$
 \mathbb E b_K(G+qP_2(G)+pP_3(G))
       =\sqrt{\delta(K)}+o(\sqrt r/L).                            \tag{1}
$$

For the last $r$ independent standard Gaussian vectors $g_i$ in
$\mathbb R^d$, put
$$
 a_i=(g_i g_i^\top-(1-4/d)I)/\sqrt2,\qquad
 t_i=(g_i^\top S_0 g_i-\operatorname{tr}S_0)/\sqrt2 .
$$
Then
$$
 \boxed{\displaystyle
 \sup_{S\in\mathcal S}
   -\sum_{i=1}^r\frac{t_i}{\|t\|}\,a_i:(S-S_0)
 =\sqrt{\delta(K)}+o_{\mathbb P}(\sqrt r/L).}                      \tag{2}
$$
The probability estimates are uniform over the conditioned data,
given uniform constants and a uniform error in (1). An upper bound
alone in (1) suffices for the upper bound in (2).

In particular, fix $\epsilon>0$. If $\delta(K)\le r-\epsilon d$,
with high probability no $S\in\mathcal S$ satisfies all the remaining
equations $a_i:S=0$. Indeed such a direction would give the left side
of (2) at least
$$
 \|t\|+\frac{4\operatorname{tr}S_0}{d\sqrt2}
               \frac{\sum_i t_i}{\|t\|}
 =\sqrt r+o_{\mathbb P}(\sqrt r/L).
$$
The $t_i$ are independent, centered, of variance one with bounded fourth
moments by diagonalization. Hence $\|t\|=\sqrt r+O_{\mathbb P}(1)$ and
$|\sum_i t_i|/\|t\|\le\sqrt r$. The trace bound
$|\operatorname{tr} S_0|\le\sqrt d$ makes the extra term $O(\sqrt L)$.
But $\sqrt{r-\epsilon d}\le\sqrt r(1-\epsilon/(2L))$. The same argument
excludes a common value of the $a_i:S$ of bounded magnitude, since
$\sum_i t_i/\|t\|=O_{\mathbb P}(1)$.

## 1. Decoupling the test direction

Let $\mathcal C$ be the convex hull of $\{0\}\cup\{S-S_0:S\in\mathcal S\}$.
Its support $h_{\mathcal C}$ is $R$-Lipschitz in Frobenius norm. For every $D$,
$$
 h_{\mathcal C}(D)=\left(\sup_{S\in\mathcal S}D:S-D:S_0\right)_+,\qquad
 |h_{\mathcal C}(D)-b_K(D)|\le |D:S_0|.                                     \tag{3}
$$
Thus no membership of $S_0$ in $K$ is needed. We first estimate the
positive part of the supremum in (2).

Introduce independent standard scalar Gaussians $w_i$, independent of
the rows. For each pair $(g,w)$ separately, solve for time $0\le s\le\pi/2$
the differential equations
$$
 \dot g=-w S_0 g/\sqrt2,\qquad
 \dot w=T(g),\qquad T(g)=(g^\top S_0g-\operatorname{tr}S_0)/\sqrt2 .
                                                                    \tag{4}
$$
The derivative of $\|g\|^2+w^2$ is $-\sqrt2 w\operatorname{tr}S_0$,
giving a bound on the change of $(1+\|g\|^2+w^2)^{1/2}$ on bounded
time intervals. The smooth flow is therefore complete in both directions.
Its ordinary divergence is $-w\operatorname{tr}S_0/\sqrt2$, equal to
the derivative of $(\|g\|^2+w^2)/2$. The Jacobian formula along each
trajectory shows that the product Gaussian measure is preserved.
In particular the final vectors $g_i'$ and the final scalars $w_i'$
are all independent standard Gaussians.

With high probability, simultaneously over all indices and times,
$$
 |w_i(s)|\le C_1\ell,\qquad
 |g_i(s)^\top S_0^2 g_i(s)-1|\le C_1\ell/\sqrt d.                  \tag{5}
$$
For fixed times this follows from Gaussian tails and the centered
chi-square moment generating function applied in an eigenbasis of $S_0^2$,
using $\operatorname{tr} S_0^2=1$, $\|S_0^2\|_F\le10/\sqrt d$ and
$\|S_0^2\|_{\rm op}\le100/d$. The failure probabilities are bounded by
$C\exp(-c\ell^2)$. Take a grid of mesh $d^{-3}$. All initial pair norms
are $O(\sqrt d)$ with high probability, so the growth bound above gives
this throughout the interval. On that event the two derivatives in (5)
are bounded by $O(\sqrt d)$ and $O(1)$, respectively, by (4) and
$\|S_0\|_{\rm op}\le10/\sqrt d$. This proves the uniform estimates.

By (4), $\ddot w+w=w(1-g^\top S_0^2g)$. Integrating against
$\sin(s-u)$ for $0\le u\le s$ and using (5), we obtain
$$
 \max_i |w_i'-t_i|=O(\ell^2/\sqrt d).
$$
For the original data matrix $B=[g_1,\ldots,g_r]$ and its final
version $B'$, we have $\|B\|_{\rm op},\|B'\|_{\rm op}=O(\sqrt r)$
with high probability. A fixed unit vector gives a $\chi_r^2$ law
for its squared image under either transpose, so a $1/4$-net suffices.
Moreover $g_i'=\exp(-\tau_i S_0)g_i$ with
$\tau_i=\int_0^{\pi/2}w_i(s)\,ds/\sqrt2$. Expanding the exponential,
$$
 B'-B=\sum_{k\ge1}\frac{(-S_0)^k}{k!}\,B\operatorname{diag}(\tau_i^k),
 \qquad \|B'-B\|_{\rm op}=O(\ell\sqrt{r/d}).
$$
Write $a_i'$ for the corresponding rows from $B'$. On these events
$$
 \begin{aligned}
 &\left\|\frac1{\sqrt r}\sum_i(t_i a_i-w_i'a_i')\right\|_{\rm op} \\
 &\quad\le \frac{C}{\sqrt r}
 \left[
   \frac{\ell^2}{\sqrt d}(\|B\|_{\rm op}^2+r)
   +\ell\|B'-B\|_{\rm op}(\|B\|_{\rm op}+\|B'\|_{\rm op})
 \right]\\
 &\quad=O(\ell^2\sqrt{r/d}).
 \end{aligned}
$$
Here the first term bounds the change of the weights, including the
scalar multiple of $I$. The second bounds the two products from
changing the data at fixed final weights. Multiplying by $\sqrt d\,R$
gives an $o(\sqrt r/L)$ support error. Consequently
$$
 h_{\mathcal C}\left(-\sum_i\frac{t_i}{\|t\|}a_i\right)
 =\frac{\|w'\|}{\|t\|}\,h_{\mathcal C}\left(\sum_i\theta_i a_i'\right)
       +o_{\mathbb P}(\sqrt r/L),\qquad \theta=-w'/\|w'\|.        \tag{6}
$$
The ratio is $1+O_{\mathbb P}(1/\sqrt r)$, and $\theta$ is independent
of the final data matrix.

## 2. Both spectral edges for signed weights

For a deterministic unit vector $\theta$ put
$$
 u_i=\sqrt d\,\theta_i,\quad b=\max_i |u_i|,\quad
 q=d^{-1}\sum_i u_i^3,\qquad p=d^{-1}\sum_i u_i^4.
$$
For the random $\theta$ in (6), with high probability
$$
 b\le C\sqrt{\ell/L},\qquad |q|\le1/L,\qquad 0\le p\le5/L .        \tag{7}
$$
Indeed $\max_i|w_i'|=O_{\mathbb P}(\sqrt\ell)$ with a fixed sufficiently
large constant outside probability $o(1)$, $\sum_i(w_i')^3=O_{\mathbb P}(\sqrt r)$,
$r^{-1}\sum_i(w_i')^4\to3$ in probability and $\|w'\|/\sqrt r\to1$.
In particular $q=O_{\mathbb P}(\sqrt d/r)$. For the rest of the
argument take any fixed weights satisfying (7), so $\sum u_i^2=d$.

For $M=d^{-1}\sum_i u_i(g_i'(g_i')^\top-I)$, we claim that
with probability $1-O(d^{-10})$,
$$
 \lambda_{\max}(M)\le 2+q+p+O(bp+d^{-1/4}),\qquad
 \lambda_{\min}(M)\ge-2+q-p-O(bp+d^{-1/4}).                      \tag{8}
$$
The second follows from the first with $-u$. To prove the first,
omit zero weights and write $v=(y,z)$ on the positive and negative
indices respectively. Completion of the square gives
$$
 \lambda_{\max}(M)+\frac1d\sum_i u_i
 =\max_{\|x\|=1,\,y}\ \min_z
 \left\{\frac2{\sqrt d}x^\top B'v-\sum_i\frac{v_i^2}{u_i}\right\}.
                                                                    \tag{9}
$$
For every fixed $x$ the optimizing coefficients are
$v_i=u_i g_i'{}^\top x/\sqrt d$. Truncate both $y,z$ to Euclidean
balls of radius 10 and denote the new optimum by $F(B')$. Equality
in (9) is preserved with high probability. Indeed at fixed $x$ the
squared coefficient norm is distributed as $\sum u_i^2 Z_i^2/d$
for independent standard $Z_i$. For $0<s\le d/(4b^2)$ its centered
log moment generating function is at most $C s^2 b^2/d$, by expanding
the logarithms of $1-2su_i^2/d$. Hence the chance of exceeding 25 is
at most $\exp(-c d/b^2)$ by a sufficiently small constant multiple of
$d/b^2$ for $s$. A $1/4$-net of at most $9^d$ points bounds the
operator norm of $\operatorname{diag}(u_i)(B')^\top/\sqrt d$ by
$5/(1-1/4)<10$ outside an event of probability $O(d^{-10})$.

Take independent standard Gaussians $\xi\in\mathbb R$, $f\in\mathbb R^r$,
$h\in\mathbb R^d$ independent of $B'$. Compare the centered processes
$$
 U_{xv}=x^\top B'v+\|v\|\xi,\qquad
 V_{xv}= f\cdot v+\|v\|h\cdot x.
$$
At two indices $(x,v),(\widetilde x,\widetilde v)$ the covariance of
$U$ minus that of $V$ is
$$
 (1-x\cdot\widetilde x)(\|v\|\|\widetilde v\|-v\cdot\widetilde v)\ge0.
$$
It vanishes when the outer indices $(x,y)$ agree. Thus the expected
truncated max-min for $U$ is at most that for $V$, using the same factor
$2/\sqrt d$ and the same deterministic quadratic terms as in (9).
For detail, on finite nets replace each minimum by the negative
logarithm of the sum of negative exponentials divided by the inverse
temperature, and the outer maximum by the positive log-sum-exp.
For distinct outer indices each mixed second derivative in the entries
is nonpositive, being minus the inverse temperature times the two
outer weights and the two conditional inner weights. The covariance
difference for entries in one outer group is zero. Differentiating
the expectation along $\sqrt t\,U+\sqrt{1-t}\,V$ by Gaussian
integration by parts gives half the expected Hessian contracted with
the covariance difference, hence a nonpositive derivative. Pass first
to the hard extrema, then to dense nets by continuity and dominated
convergence on the compact balls. Removing $\xi$ costs $O(d^{-1/2})$
in expectation by the truncation.

Use $2\|v\| h\cdot x/\sqrt d\le\|v\|^2+\|h\|^2/d$ for the upper
comparison. Enlarge the maximization in $y$ to all positive coordinates.
The minimizing negative coordinates for the resulting expression are
$v_i=u_i f_i/(\sqrt d(1-u_i))$. On the event that they fit the ball
the resulting bound for the max-min is
$$
 \frac{\|h\|^2}{d}+\frac1d\sum_i\frac{u_i f_i^2}{1-u_i}.
$$
On the exception, take $z=0$ instead. The omitted negative sum has
second moment $O(1+L)$ by $\sum |u_i|\le\sqrt{rd}$, and the exception
has probability $\exp(-c d/b^2)$ by the same weighted chi-square bound
since $1-u_i>1$ on those indices. We conclude that
$$
 \mathbb E F(B')-\frac1d\sum_i u_i
 \le 1+\frac1d\sum_i\frac{u_i^2}{1-u_i}+O(d^{-1/2})
 = 2+q+p+O(bp+d^{-1/2}).
$$
The truncated value $F$ is $20\sqrt2/\sqrt d$-Lipschitz in $B'$.
Gaussian concentration at distance $d^{-1/4}$ from its mean and the
high-probability identity in (9) prove (8).

## 3. Reverse comparison of the support functions

Define the perturbation
$$
 f_{q,p}(x)=x+q(x^2-1)/3+p(x^3-2x)/4,\qquad
 D_G=G+qP_2(G)+pP_3(G)=\sqrt{d/2}\,f_{q,p}(H).
$$
We use the two empirical CDF estimates and the quantile expansion
from [the last-block calculation, Section 3](signed-angular-pilot.md#the-empirical-spectrum).
In its notation the weights are $w_i=u_i$, the dimension parameter is
$L=r/d$, and $M=S_w$. To specify the exact inputs, let $Q$ be the
quantile function of the standard semicircle on $[-2,2]$, with
endpoints included. The law with inverse Cauchy transform
$$
 \mathcal K(s)=s^{-1}+\frac1d\sum_i\frac{u_i^2s}{1-u_i s}
$$
has quantile function $Q_*$ with
$$
 \sup_{0\le v\le1}|Q_*(v)-f_{q,p}(Q(v))|\le C(bp+q^2).
$$
This is equation (6) of that calculation. The empirical CDFs of $M$
and $H$ differ from those of their respective laws $Q_*,Q$ by at most
$L^{-8}$, outside probability $O(d^{-10})$. Also
$\|H\|_{\rm op}\le 2+L^{-8}$ there. The derivations use deterministic
unit weights with $\sqrt d\max_i|\theta_i|$ bounded by a sufficiently
small absolute constant. This condition holds uniformly in (7).

Take independent spectra and order both decreasingly. On the preceding
events and (8), every corresponding pair of eigenvalues of $M$ and
$f_{q,p}(H)$ differs by at most
$$
 C\Delta,\qquad \Delta=bp+q^2+L^{-2}=o(1/L).                      \tag{10}
$$
Indeed each empirical quantile in increasing order at index $k$ lies
between the comparison quantiles at $k/d\pm(L^{-8}+1/d)$ whenever
these arguments are interior. The semicircle quantile is uniformly
$2/3$-Hölder since its density vanishes as a square root at either
endpoint. The polynomial $f_{q,p}$ is increasing on $[-3,3]$ with
bounded derivative. Thus the error from changing the quantile argument
is $O((L^{-8}+1/d)^{2/3})$ after allowing the error in $Q_*$. At an
argument outside the interval, replace the missing one-sided bound by
the corresponding exterior bound from (8) for $M$ and the Gaussian
operator bound for $H$. This works since
$f_{q,p}(\pm2)=\pm2+q\pm p$. In particular this argument controls
the two extreme eigenvalues in both directions.

Center each spectrum by subtracting its own average. Bound (10)
continues to hold with twice the constant. Denote the resulting vectors
by $\lambda,\nu$ respectively. The first $k$ entries of $\nu$ sum to
at least $c\min(k,d-k)$ for every $1\le k<d$. In fact at
$k=\lfloor d/2\rfloor$ the sum divided by $d$ tends to the positive
semicircle upper-half integral, by the CDF and edge bounds and
$f_{q,p}(x)=x+o(1)$ uniformly on $[-3,3]$. Concavity of the prefix
sum as a function of $k$ proves the stated bound. The difference
between prefix sums of $\lambda$ and $\nu$ has absolute value at
most $C\Delta\min(k,d-k)$, using the complement for long prefixes.
Thus in the order of majorization
$$
 (1-C'\Delta)\nu\ \preceq_{\rm maj}\ \lambda\
             \preceq_{\rm maj}\ (1+C'\Delta)\nu.                  \tag{11}
$$

For a vector $\zeta$ let
$$
 \mathcal H(\zeta)=
 \mathbb E_O h_{\mathcal C}\big(\sqrt{d/2}\,O\operatorname{diag}(\zeta)O^\top\big)
$$
with $O$ Haar orthogonal. This is convex, permutation invariant and
positively homogeneous. The majorization inequalities transfer to
$\mathcal H$ since a majorized vector is a convex combination of
permutations of the majorizing vector. Both matrix laws are invariant
under orthogonal conjugation, so Haar averaging at fixed spectra gives
their support expectations. The exceptional contribution on either side
of (11) is $o(1)$ by Cauchy–Schwarz. Indeed the squared Frobenius
norms of $\sqrt{d/2}\,M$ and $D_G$ have expectations $O(d^2)$ by
independence and $\sum u_i^2=d$ for the former, and bounded Gaussian
operator moments of $H$ for the latter. Centering decreases these norms.

Undoing spectral centering costs $O(1)$ in mean Frobenius norm.
For $M$, the mean eigenvalue has variance $2/d^2$ by direct summation.
For $H$, the normalized traces of powers $k=1,2,3$ have variances
$O(d^{-2})$ by Gaussian Poincaré, since the squared gradient of
$d^{-1}\operatorname{tr}H^k$ with respect to $G$ is
$2k^2d^{-3}\operatorname{tr}H^{2k-2}$. Their expectations are
$0,1+1/d,0$. The same variance bound and an $O(1/d)$ mean therefore
hold for the normalized trace of $f_{q,p}(H)$. Finally
$$
 \sum_i \theta_i a_i'=\sqrt{d/2}\, M+
                \frac{4}{d\sqrt2}\left(\sum_i\theta_i\right)I,
$$
where the shift has Frobenius norm $O(\sqrt L)$. This proves the two-sided
version of the support comparison
$$
 \left|\mathbb E h_{\mathcal C}\left(\sum_i\theta_i a_i'\right)
                -\mathbb E h_{\mathcal C}(D_G)\right|
 \le C\Delta\,\mathbb E h_{\mathcal C}(D_G)+O(1+\sqrt L).                   \tag{12}
$$

## 4. Concentration and conclusion

By (3), $\mathbb E h_{\mathcal C}(D_G)=\mathbb E b_K(D_G)+O(1)$.
To verify the error, $\mathbb E H^2=(1+1/d)I$ and the odd powers
have mean zero, so $\|\mathbb E D_G\|_F=O(1)$. The derivative of
$G\mapsto D_G$ as a Frobenius-space operator has norm at most
$C(1+\|H\|_{\rm op}^2)$ by expanding the products. Gaussian Poincaré
then bounds $\operatorname{Var}(D_G:S_0)$ by a constant, since $S_0$
has norm one. With (1), (10) and (12), this yields
$$
 \mathbb E h_{\mathcal C}\left(\sum_i\theta_i a_i'\right)
                  =\sqrt{\delta(K)}+o(\sqrt r/L)
$$
uniformly on (7).

For fixed $\theta$, the gradient in $B'$ of the linear test
$(\sum_i\theta_i a_i'):U$ has norm
$$
 \left(2\sum_i\theta_i^2\|U g_i'\|^2\right)^{1/2}
 \le\sqrt2\,\|\theta\|_\infty R\,\|B'\|_{\rm op}
 \qquad(U\in\mathcal C).
$$
The supremum is locally Lipschitz with the same pointwise bound on
its local Lipschitz constant, by taking differences before the
supremum. Gaussian Poincaré and
$\mathbb E\|B'\|_{\rm op}^2=O(r)$ from the net estimate and its
integrated tail bound the standard deviation by
$O(R b\sqrt L)=o(\sqrt r/L)$. The estimates hold conditionally on the
independent random $\theta$ in (6) with probability tending to one.
Substituting in (6) proves (2) for the positive part of the supremum.
Since $\sqrt{\delta(K)}\asymp\sqrt r$, that part is strictly positive
with high probability, proving (2). If only the upper half of (1) is
known, the upper half of (12) and (3) give the asserted upper bound
directly.
