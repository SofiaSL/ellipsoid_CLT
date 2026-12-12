# Removing the operator cap at the pilot stage

Fix a real $\lambda$ and set $c=1-\lambda/d$. Use
$a_i=(g_i g_i^\top-cI)/\sqrt2$ with independent standard Gaussian $g_i$.
Write $n=d(d+1)/2$, $m=n/2+O(d)$, $p=\log d$,
$p^{1000}\le L\le p^{2000}$ and $j=m-\lfloor Ld\rfloor$.
Use the same rows in the two cones
$$
 U_l=\{X\succeq0:a_i:X=0,\ i\le l\},\qquad
 K_l=U_l\cap\{X:\|X\|_{\rm op}\le 10\operatorname{tr}(X)/d\}.
$$
Here $K_l$ is the capped cone $K_l(\lambda)$ of the
[fixed-level comparison](signed-angular-coupling.md).
For a closed convex cone $C$ put
$b_C(G)=\|\Pi_C G\|$, $F_C=b_C^2/2$,
$\delta(C)=\mathbb E_G b_C(G)^2$, with $G$ standard Gaussian in
the symmetric matrices for the Frobenius inner product.
All unmarked matrix norms are Frobenius norms. Put $H=G/\sqrt d$ and
$$
 R_2(G)=\sqrt d\,(H^2-I/2),\qquad R_3(G)=\sqrt d\,(H^3-H).
$$

**Claim.** For the fixed level above,
$$
 0\le\delta(U_j)-\delta(K_j)=o_{\mathbb P}(d).                    \tag{U1}
$$
For each $i=2,3$, with probability tending to one in the rows,
simultaneously for $|t|\le p^{-80}/4$,
$$
 \mathbb E_G b_{U_j}(G+t R_i(G))
 \le\sqrt{\delta(U_j)}\big(1+C p^{-25}|t|\big).                  \tag{U2}
$$

This is an extension of the argument in the
[successive-sections manuscript](signed-angular-sections.md).
Numbers without a U refer to that manuscript. We use its estimates
for $K_l$ at the indicated fixed level. In (6) this means replacing
$2\sqrt2\,\tau A$ in $P$ by $(\lambda/\sqrt2)\tau A$.
The other terms through order $1/d$ are unchanged, as is seen directly
in the determinant calculation there. The proof below compares the two
losses on the same histories, so the exact value of the resulting
bulk correction $D_*(\lambda)$ cancels.

## 1. Comparing the two projections

Write $D_l=n/2-l$, $\delta_l=\delta(U_l)$,
$\Delta_l=\delta_l-\delta(K_l)\ge0$. Work up to the first index
$l\le j$ at which
$$
 |\delta(K_l)-D_l|>dp^{70}\quad\text{or}\quad \Delta_l>dp^{70}.    \tag{U3}
$$
We always stop by $j$. Below, a step is taken on a history on which
these tests have not yet failed. Define
$$
 \rho=\sqrt{\delta_l}/d,\qquad
 \eta=1/(\sqrt d\,\rho),\qquad e=p^{36}\eta.
$$
Thus $\rho\asymp\sqrt{D_l}/d$, $\eta\le p^{-490}$, $d^{-1/2}\le\eta$.
All estimates concerning fresh Gaussian probes hold conditionally on
such a history. Negligible probabilities are $O_N(d^{-N})$ for all $N$.

For $X=\Pi_{U_l}G$, $X_0=\Pi_{K_l}G$ one has
$\|X-X_0\|^2\le\|X\|^2-\|X_0\|^2$ by the projection variational
inequality and inclusion. Both lengths are within $O(p)$ of the
corresponding square roots of statistical dimensions, except with
negligible probability, by Gaussian concentration and Poincaré.
It follows that for $S=X/\|X\|$ and $S_0=X_0/\|X_0\|$,
$$
 \|S-S_0\|\le C e,\qquad \|S_0\|_{\rm op}\le 10/\sqrt d.         \tag{U4}
$$
Use zero when a normalization is undefined. The squared bound before
normalization is $O(dp^{70})$.

We also need shifted objectives. Take an independent Gaussian $G_0$
and let $R_i^c$ be the centered, smoothly clipped version of $R_i$
used in Section 5 there, clipping the spectrum of $G_0/\sqrt d$ outside
$[-5,5]$ at absolute value 6. Set $Z=G_0+s R_i^c(G_0)$,
$|s|\le p^{-80}$, $0\le q\le1$ and $Y=G+qZ$.
Now use $S$ for the normalized projection of $Y$ on $U_l$ and
$S_0$ for the normalized projection of $G+qG_0$ on $K_l$. Then
$$
 \|S-S_0\|\le C\omega,\qquad
 \omega=e+\sqrt{q|s|}.                                           \tag{U5}
$$
Indeed, the supremum of $|R_i^c(G_0):B|$ over unit $B\in U_l$
is $O(d\rho)$ off a negligible event. Its mean has this bound by
the majorization argument of (4), treating the scalar trace by its
$O(1)$ mean absolute Frobenius norm. It is Lipschitz with constant
$O(1)$ since the spectral function is clipped. Thus the shifted
projection length is comparable to $d\rho$, and $S$ loses at most
$C q|s|d\rho$ on the unshifted objective $G+qG_0$. For a probe $M$
with positive support $b=b_{U_l}(M)$ and maximizing unit direction
$B_*=\Pi_{U_l}M/b$, polarity gives
$M:B\le b(B_*:B)$ for unit $B\in U_l$. Consequently the squared
distance to $B_*$ is at most twice the support loss divided by $b$.
Combining with (U4) for the rescaled unshifted probe proves (U5).

## 2. One-row expansion for a direction near the capped section

The following details quantify what changes in (6). Write
$V=\sqrt d S$, $\tau=\operatorname{tr}/d$, $r=b_{U_l}(Y)/d$,
$v=\tau(VH)$, $x=T/\sqrt d$, $A=zV-TH$.
The unshifted case uses $Y=G$ and $\omega=e$. We have the spectral
and linear estimates (4) with $U_l$ throughout. Their proofs need
only unit Frobenius norm and Gaussian width for the test set in the
second bound. In particular $|v|\le C\rho$ off a negligible event
by concentration of both $b_{U_l}(\pm G)$.
For $|z|\le 2p$, $|T|\le p/\rho$, we claim the expansion
$$
 \mathbb E_a e^{a:A/\sqrt d-T^2\|a\|^2/(2d^2)}
 =e^J\left[1+\frac{P}{\sqrt d}+\frac{R+P^2/2}{d}
              +O\big(p^{30}(\eta^3+\omega^5)\big)\right]         \tag{U6}
$$
on the above probe events. Here $J,P,R$ are the polynomials of
Section 3 there, with the stated adjustment to $P$. In particular
$J$ uses $v$, and the quartic $R$ is unrelated to the perturbations
$R_i$. The bounds on the coefficients after setting $T=y/r$ are
$$
 \frac{|P|}{\sqrt d}\le C p^6(\eta+\omega^3),\qquad
 \frac{|R|}{d}\le C p^8(\eta^2+\omega^4)                         \tag{U7}
$$
also when evaluated at the above $z,T$.

To verify this, the logarithm of the determinant in Section 3 uses
$I-\sqrt2 zS+\sqrt2 xH+x^2I$. Its perturbation from $I$ has operator
norm $O(p(\omega+\eta))=o(1)$ by (U5). For $k\ge2$,
$$
 \operatorname{tr}S^k\le C^k(d^{1-k/2}+\omega^k).
$$
This follows by the triangle inequality in Schatten $k$ norm and
$\operatorname{tr} S_0^k\le\|S_0\|_{\rm op}^{k-2}$. In any trace
word with $k$ copies of $S$, the trace absolute value is bounded
by this same estimate times the product of the other operator norms,
by Schatten Hölder. In particular the terms of total degree at least
five with at least two copies of $S$ in the log determinant sum to
$O(p^5(\eta^3+\omega^5))$. Indeed a degree $a$ term with $k$ copies
costs at most $(Cp)^a\eta^{a-k}(\eta^{k-2}+\omega^k)$, allowing
exponentially many terms in $a$. The terms with zero or one $S$
use exactly the cancellations in (4) and the semicircle resolvent,
costing $O(p^{10}\eta^3)$ as in (6).
At degree three, the terms with two and three copies cost
$O(p^3\eta)$ and $O(p^3(\eta+\omega^3))$. At degree four, the
corresponding bounds with two, three and four copies are
$O(p^4\eta^2)$, $O(p^4\eta(\eta+\omega^3))$ and
$O(p^4(\eta^2+\omega^4))$. The remaining terms of (U7) follow
as in (6) from (4), including cancellation of the pure semicircle
terms.

For the residual integral over the centered radius in Section 3,
the covariance $\Sigma$ still has operator norm at most 2.
Expanding the resolvent to first order in $z$ leaves a trace error
$O(|z|^2)$ by two Frobenius factors of $S$. Similarly
$\tau\Sigma^2=1+O(p^3\eta)$ by the resolvent identity,
$\|S\|=1$ and normalized trace Cauchy–Schwarz. Thus both estimates
for the tilted mean and variance of the radius there are unchanged.
The scalar normal integral gives the same remainder
$O(p^{20}\eta^3)$, since the inverse precision bound and
$\tau V^2=1$ suffice for the complex Gaussian tail. Exponentiation
using (U7) proves (U6), with products such as
$\eta\omega^4+\eta^2\omega^3$ bounded by $C(\eta^3+\omega^5)$.

In Fourier inversion the tail $|u|>p$, $z=\pm(1+iu)$, remains
negligible. In the determinant bound at the end of Section 3, for
the auxiliary scalar normal of magnitude at most $20p$ the squared
eigenvalues of $D/\sqrt d$ sum to at least $c_1u^2$ and are each
bounded by $C u^2\omega^2$. These follow from $\|S\|=1$,
$\|S\|_{\rm op}\le C\omega$, the two-sided real precision bounds
and $|x|\le p\eta$. By concavity of the logarithm the determinant
factor is at most
$(1+c_2u^2\omega^2)^{-c_3/\omega^2}$.
At $|u|=p$ this is $\exp(-\Omega(p^2))$, since $p\omega=o(1)$,
and the Fourier weight $(1+u^2)^{-1}$ is integrable. The real tilt
costs at most $\exp(Cp)$, also for the auxiliary normal tail.

## 3. A first bound on the gap

Let $\mathcal D$ be the functional (8) applied to $R+P^2/2$.
Use $E$ for the unshifted typical conditions (4), (U4), the operator
norm bound for $H$, and $r=\rho+O(p/d)$. With
$D_C(a)=\mathbb E_G[F_C(G)-F_{C\cap a^\perp}(G)]$, one has
$$
 \mathbb E_a D_{U_l}(a)\ \ge\
 \tfrac12+\frac1d\mathbb E_G[\mathbf1_E\mathcal D(V,H,r)]
       -O(p^{60}\eta^3).                                         \tag{U8}
$$
Indeed the integrand in (3) for $f(x)=x$ is nonnegative. Retain
only $G\in E$ and $0\le T\le p/\rho$. On this region $v=r$.
Insert (U6), for which $e^5\le \eta^3$ and $e^4\le\eta^2$.
The two signs cancel $P$. For the correction the factor
$\exp[(T^2/2)(\tau H^2-n/d^2)]$ differs from 1 by $O(p^3\eta^2)$,
so (U7) allows its removal at the stated cost. The leading integral
agrees to this precision with that of a standard Gaussian row on
the same region, by its exact transform in (6). Extending the
polynomial integrals gives (8), with negligible tail. Indeed after
$y=Tr$ the upper cutoff is at least $p/2$, and the inverse integrals
of the monomials are the derivatives of $h_1$ in (8).

For clarity, the Gaussian reference contributes $1/2$ up to negligible
error. Its full loss is $(1-v_0(U_l))/2$ by the intrinsic volume
shift in Section 7, and $v_0(U_l)$ is negligible by concentration.
The truncation at $p/\rho$ costs negligibly as in Section 4. Under
the change of variables a Gaussian objective displaced by
$\pm (p/\rho)a_0/d$ is still isotropic Gaussian, with variance
$1+(p/\rho)^2/d^2$. Hence $r\ge0.9\rho$ and the scalar trace tests
of (4) hold there outside negligible probability. The exponential
test with $z=\pm p/2$ for the derivative sign in Section 4 then
gives $\exp(-\Omega(p^2))$ by the exact Gaussian transform.
For all smaller displacements the variance change is $O(\eta^2/d)$,
so the displaced probe also satisfies $E$ with negligible exception
by rescaling and enlarging absolute tolerances. In the original
variables the loss and truncated integrands have polynomial second
moments, sufficient by Cauchy–Schwarz. No exceptional-probe estimate
under a rank-one displacement is needed for (U8).

Since (U7) with $\omega=e$ bounds
$|\mathcal D|/d\le C p^{16}\eta^2$, (U8) and (7) for the capped
cone imply
$$
 \mathbb E[\Delta_{l+1}-\Delta_l\mid\text{first }l\text{ rows}]
 = 2\mathbb E_a[D_{K_l}(a)-D_{U_l}(a)]
 \le C p^{60}d/D_l .
$$
The initial gap is exponentially small by the Gaussian PSD projection
test in Section 5. Summing up to the bounded stopping time (U3)
gives expected stopped gap $O(dp^{61})$.
The gap is nonnegative, so by Markov its chance of stopping on the
gap test is $o(1)$. The capped test fails with probability $o(1)$
by (10). In particular the bounds used so far hold through $j$ with
probability tending to one.

## 4. Perturbing the Gaussian probe

Use the shifted objective of Section 1 above with $s=\pm p^{-80}$.
Define
$$
 u_l(q)=\mathbb E_{G,G_0}F_{U_l}(G+qZ),\qquad
 s_l(q)=\mathbb E_{G,G_0}G:\Pi_{U_l}(G+qZ)=2u_l(q)-qu_l'(q).
$$
As in Section 5 of the manuscript, $u_l(q)\asymp D_l$,
$0\le u_l'(q)\lesssim D_l$ and $u_l'$ is $O(d^2)$-Lipschitz.
These use only convexity, centering, the Gaussian width bound on the
perturbation in (U5) and projection nonexpansiveness. In particular,
$|Z:\Pi_{U_l}(G+qZ)|\le\max_\pm b_{U_l}(\pm Z)b_{U_l}(G+qZ)$.
Concentration gives $r=\sqrt{2u_l(q)}/d+O(p/d)$ and
$v/r=s_l(q)/(2u_l(q))+O(pd/D_l)$ as there.

Let $I_l(q,a)$ be the truncated loss at $p/\rho$ in the shifted
objective. The following version of (12) holds on the good histories,
with $u=u_l(q)$,
$$
 \mathbb E_a I_l(q,a)\ \ge\
 1+q^2-\frac{(1+q^2)^2}{2}\frac{s_l(q)}{2u}
      -O\big(p^{60}d/D_l+p^{40}q^2s^2\big).                       \tag{U9}
$$
To see this, retain only the typical probe events in (3) by
nonnegativity. On these events use (U6) and the cancellation of $P$
between signs. The relative error in the transform after summing
the two signs is bounded by $C p^{30}(\eta^2+\omega^4)$.
Here $\omega^4\le C(\eta^2+q^2s^2)$, using (U5).
If $s_l(q)/(2u)\ge1/10$, then $v/r$ is bounded below by $1/11$
on the typical set, so the modulus of the leading exponential in
the Fourier integral is bounded by $C e^{-u'^2/2-Tr/11}$ for
$z=1+iu'$. The integral of this bound against $r\,dT\,du'$ is
bounded. Thus the absolute error is absorbed in (U9). The leading
term $2r\int_0^{p/\rho}h_1(-Tv)\,dT$ equals
$1/(2(s_l(q)/(2u)))+O(pd/D_l)$ up to negligible error.
Taking the tangent at $1/(1+q^2)$ gives (U9).
If $s_l(q)/(2u)<1/10$, integrate only up to $30/r$ on the typical
set as in (12). The same error estimate holds since $|v|\le C\rho$
and $r\asymp\rho$. The lower bound $2\int_0^{30}h_1(-y/9)\,dy>3$
suffices since $s_l(q)\ge0$ by Gaussian integration by parts.
The restriction to typical probes has negligible cost in the leading
lower bounds in both cases.

For any terminal index $l_*\le j$ put $D_*=D_{l_*}$ in this
section only. Choose $q_{l_*}=1$ and
$q_{l+1}=q_l+q_l(1+q_l^2)/(2D_l)$ backwards. Thus
$q_l\le C\sqrt{D_*/D_l}$, $\sum_{l<l_*}q_{l+1}^2=O(pD_*)$
and $\sum_{l<l_*} q_l/D_l=O(1)$. For
$w_l=u_l(q_l)-D_l(1+q_l^2)/2$, Taylor expansion as in (13)
and the lower bound (U9) on the mean truncated loss at $q_{l+1}$
give
$$
 \begin{aligned}
 w_{l+1} &\le
 \left(1+\frac{q_l(1+q_l^2)u_l'(q_l)}{2D_l u_l(q_l)}\right)w_l
 +\xi_{l+1}\\
 &\qquad+O\left(p^{60}d/D_l+d^2/D_l^2+p^{40}q_{l+1}^2s^2\right).
 \end{aligned}
$$
The centered negative truncated losses $\xi_{l+1}$, set to zero
after stopping, have conditional $L^k$ norms $O(kp)$ for $k\ge2$
by the truncated convexity bound and the Gaussian quadratic-form
moments. The latter only require Frobenius control. Hence the same
truncation, Azuma and Abel summation as for (14) bound their
weighted sums by $O(dp^5)$ with negligible exception, simultaneously
for all $l_*$ and both choices of sign and polynomial. In detail the
products of subsequent multipliers are decreasing in the starting
index and bounded by $\exp(C\sum q_l/D_l)$. Partial sums of the
stopped terms are bounded by $dp^5$ with negligible exception after
truncating at $p^3$ and recentering, using the moment bound for
the discarded terms. Consequently, on histories passing (U3),
$$
 w_{l_*}\le C(w_0)_+ + O(dp^{61}+p^{41}D_*s^2)                  \tag{U10}
$$
apart from an event of probability $o(1)$. The factor $q^2$ in
(U9) is essential for this summation.

Suppose $\sqrt{D_*}/d\le 2p^{-100}$. The initial estimate after
(14) holds for $U_0=\mathrm{PSD}$, giving
$(w_0)_+\le C D_*(s^2+|s|p^{-100})+o(1)$.
Indeed at $s=0$ the initial energy is exactly $D_0(1+q_0^2)/2$,
and the derivative in $s$ is bounded by
$C(q_0^3d^2+q_0^2d)$ by Gaussian regression, with negligible clipping
error. The second order remainder is $O(q_0^2s^2d^2)$ by
nonexpansiveness. Using $q_0\le C\sqrt{D_*}/d$ gives the estimate.
Since $u_{l_*}(1)$ at $s=0$ is $\delta_{l_*}$ and
$D_*\gtrsim dp^{1000}$, (U3) and (U10) give
$$
 \mathbb E_{G,G_0}F_{U_{l_*}}(G+G_0+sR_i^c(G_0))
   \le\delta_{l_*}+O(D_*p^{-119}).
$$

Condition on $W=(G+G_0)/\sqrt2$. Gaussian regression gives
$$
 \mathbb E[R_i^c(G_0)\mid W]=2^{-i/2}R_i(W)+B_i(W),
 \qquad \mathbb E\|B_i(W)\|^2=O(1).
$$
For the quadratic this uses the constant mean of bounded Frobenius
norm. For the cubic use its linear Gaussian component
$\sqrt d\, [3H/(2d)+(\operatorname{tr}H)I/(2d)]$, of bounded
$L^2$ Frobenius norm as well, and the remaining third chaos.
The clipping effect is negligible. Jensen for $b_{U_{l_*}}$, its
1-Lipschitz property and Cauchy–Schwarz now give
$$
 \mathbb E_W b_{U_{l_*}}(W+2^{-(i+1)/2}sR_i(W))
 \le\sqrt{\delta_{l_*}}\,(1+O(p^{-119}))+O(|s|).
$$
Interpolate by convexity with the bound $\sqrt{\delta_{l_*}}$ at
zero, separately on the two sides. This proves (U2) with $j$ replaced
by every such $l_*$, since $\sqrt{\delta_{l_*}}\gg p^{25}$.

For the unshifted normalized optimizer $S$ we have
$b_{U_l}(G+tR_i)\ge b_{U_l}(G)+t S:R_i(G)$, including the
zero-projection convention. As $\mathbb E b_{U_l}(G)\ge
\sqrt{\delta_l-1}$, using $t=\pm p^{-80}/4$ in (U2) yields
$$
 |\mathbb E_G\tau(V P_i(H))|\le C p^{-25}\rho,\qquad
 P_2(H)=H^2-I/2,\quad P_3(H)=H^3-H.                             \tag{U11}
$$
Indeed $S:R_i(G)=d\,\tau(VP_i(H))$ and
$p^{80}/\delta_l=o(p^{-25})$. By the concentration estimate
following (14), the traces themselves differ from their conditional
means by $O(p/(d\rho))=o(p^{-25}\rho)$ except with negligible
probability. This estimate uses only the Lipschitz bound for
normalizing the projection away from zero and the bounded operator
norm of $H$.

## 5. Summing the drift difference

We return to the unshifted losses. Along with (U3), impose the
good-history conditions of Section 6 of the manuscript for $K_l$
and (U11) for $U_l$ at the applicable indices. Use sufficiently
large fixed constants as tolerances. These tests are all measurable
before drawing the next row. By the preceding estimates and the
capped results their joint failure probability by $j$ is $o(1)$.
We show that the total upper drift of the stopped gap is $o(d)$.

For $l<d^2 p^{-200}$ the crude bound $O(p^{60}d/D_l)$ per step
already sums to $o(d)$. For the bulk,
$d^2p^{-200}\le l\le d^2/4-d^2p^{-200}$, we have
$\rho\gtrsim p^{-100}$, so (U4) gives $\|S-S_0\|\le
C p^{136}/\sqrt d$. The mixed moment estimates for $S_0$ extend
to $S$ through degree four with negligible additional error on the
logarithmic scale. In detail $\|\sqrt d S\|_{\rm op}=O(p^{136})$,
and replacing one $\sqrt d S$ factor by $\sqrt d(S-S_0)$ in a
normalized trace costs at most $O(p^{408})\|S-S_0\|$ by
Cauchy–Schwarz. The support lengths on both cones also give
$r=\sqrt{1-4l/d^2}/2+O(p^{300}/\sqrt d)$ on the typical sets.
Thus the polynomial substitution in (15)–(16), with the same
fixed $\lambda$ for both cones, gives
$\mathbb E_G[\mathbf1_E\mathcal D]=D_*(\lambda)+o(1)$
uniformly on the bulk histories. Exceptional probes have negligible
effect by the bound (U7). By (9) for $K_l$ and (U8) for $U_l$, the
bulk drift of the gap is bounded above by $o(1/d)+O(p^{60}\eta^3)$
per row. In (9) take $f(x)=x$, so the capped reference loss is
$1/2$ up to negligible error, as for (U8).

Finally, for the late range $\rho\le 2p^{-100}$, (5) for $S_0$
and (U4) imply
$$
 |\tau V^2 H|+|\tau V^2 H^2-1/2|
 +|\tau VHVH-(\tau V)^2/2|\le C(p^2\rho+e)
$$
on the joint typical events. Indeed the trace differences with two
$V$ factors cost $O(e)$ by two Frobenius norms and the operator
bound on $H$. For the terms with just one $V$ use (U11) directly.
For clarity, after $T=y/r$ the cubic coefficients of $P/\sqrt d$
in order of increasing $z$-degree are bounded in absolute value by
a constant times
$$
 p\eta^3,\qquad p^{-25}\eta,\qquad
 (p^2\rho+e)\eta,\qquad d^{-1/2}+e^3 .
$$
The linear terms cost $O(p\eta/d+d^{-1/2})$. The five quartic
coefficients of $R/d$ in this order are bounded by a constant times
$$
 p\eta^4,\qquad p^{-25}\eta^2,\qquad
 (p^2\rho+e)\eta^2,\qquad
 \eta(d^{-1/2}+e^3),\qquad d^{-1}+e^4 .
$$
In particular the coefficient of $z^2T^2$ before the substitution
and division by $d$ is
$2\tau V^2H^2+\tau VHVH-1-(\tau V)^2/2$.
For the highest $z$-degrees we used the Schatten bounds of Section 2.
Since $d^{-1/2}=\rho\eta$ and $e=p^{36}\eta$, applying (8)
gives $|\mathcal D|/d\le C p^{-18}\eta^2$ off negligible exceptions.
The coarser bound (U7) controls their contribution inside $E$.
This proves the same late estimate as for $K_l$.

The sums of $\eta^2$ and $\eta^3$ over the steps before stopping
are $O(dp)$ and $O(d/\sqrt L)$, respectively. Hence the total
upper drift is $o(d)$ as claimed. The nonnegative stopped gap has
expectation $o(d)$, and the probability of early stopping tends
to zero. Markov's inequality proves (U1). The argument applies
simultaneously to any fixed finite collection of levels by a union
bound.
