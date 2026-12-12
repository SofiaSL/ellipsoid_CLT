# A counterexample to signed angular–ghost balance

**Research manuscript.** This argument is on paper and has no Lean
certification. The [combined PDF](signed-angular-counterexample.pdf) includes
the proofs of the diameter and mixed moment estimates, the dual
certificate estimate, and the estimate for the last block of rows.

Let $P_T(d,m)$ denote the probability that $m$ independent standard
Gaussian vectors $g_i$ in dimension $d$ admit $X\succeq0$ with
$g_i^\top Xg_i=1$ for every $i$. Write $\Phi$ for the standard normal
CDF. In the notation of the [question](signed-angular-ghost-balance.pdf),
take $\kappa=16/(9\pi^2)$, $\sigma^2=4/\pi^2-1/4$ and
$m=d(d+1)/4-(\kappa+\alpha)d+o(d)$.

**Theorem.** The signed sum in the conjecture has strictly positive
limit inferior at every fixed offset. At $\alpha=0$ its limit inferior
is at least $0.0218719$. The proof uses a lower bound from a restricted
fitting problem. Put $n=d(d+1)/2$, $b=2\sqrt2/(3\pi)$, so $\kappa=2b^2$.
In the Frobenius space of real symmetric matrices put
$$
 C=\{X\succeq0:\|X\|_{\rm op}\le10\operatorname{tr}(X)/d\},\qquad
 a_i=(g_i g_i^\top-c I)/\sqrt2,\qquad c=1-4/d
$$
with independent standard normal vectors $g_i$. Let $K_l=C\cap
\bigcap_{i\le l}a_i^\perp$. For $d>4$ a nonzero member of $K_m$ gives a genuine fit
after division by $c\operatorname{tr}X$. We will prove
$$
 \liminf P_T(d,m)\ \ge\ \Phi((\alpha+3\kappa/25)/\sigma).
 \tag{1}
$$
The one-leg probability $P_J$ tends to $\Phi(\alpha/\sigma)$.
Section 8 proves (1) from the intermediate distribution and the
accompanying estimates. Section 9 gives the Gaussian calculation and
connects the strict gap to the signed sum. We do not identify the
exact limiting value of $P_T$.

Write $p=\log d$ throughout and $L\in[p^{1000},p^{2000}]$.
We analyze $l\le j=m-\lfloor Ld\rfloor$. The strategy is to track
the projection energy until just before the last block of rows.
The one-row change has an exact Gaussian integral. Its first signed
correction survives summation. Near the transition several terms in
this integral become large individually. Section 5 controls them by
varying the Gaussian objective. The proof for the last block uses
separating vectors and does not expand the projection energy down
to a zero-dimensional cone. For a closed convex cone $K$ put
$$
 F_K(G)=\tfrac12\|\Pi_K G\|^2,\qquad \delta(K)=2\mathbb E_G F_K(G),
 \qquad \rho_K=\sqrt{\delta(K)}/d .
$$
Here $G$ is a Frobenius-standard Gaussian, independent of the rows.
Unsubscripted matrix norms are Frobenius norms. The intermediate claim is
$$
 (\delta(K_j)-Ld)/d\ \Rightarrow\
 \mathcal N(\alpha+3\kappa/25,\sigma^2).                          \tag{2}
$$
All estimates leading to (2) are uniform for deterministic choices of $L$ in
the indicated range. To pass from (2) to (1) we use the
[diameter estimate](signed-angular-diameter.md) and the
[last block argument](signed-angular-pilot.md).

## 1. An exact formula for the change in projection energy

For a fixed $K\subset C$, a vector $a$ and a differentiable scalar test $f$,
put $X=\Pi_K G$. By polarity and closure of the sum in the formula for
the polar of an intersection,
$$
 F_{K\cap a^\perp}(G)=\inf_{t\in\mathbb R} F_K(G+t a/d).
$$
The function on the right is convex in $t$ with derivative
$a:\Pi_K(G+t a/d)/d$. From $t=0$ integrate along both half-lines
as long as the energy decreases. Write $s_+=\max(s,0)$.
For $f$ with bounded derivative, shifting the Gaussian integration
variable then gives
$$
 \mathbb E_G[f(F_K)-f(F_{K\cap a^\perp})]
 =\int_0^\infty\sum_{\pm}\mathbb E_G
 f'(F_K)\left(\pm a:X/d\right)_+
 \exp(\mp T a:G/d-T^2\|a\|^2/(2d^2))\,dT.                        \tag{3}
$$
Absolute integrability follows by first taking $f(s)=s$.
Truncating at $T_0$ computes the loss when the infimum is restricted to
$[-T_0,T_0]$. For a shifted objective $G+Z$ independent of $a$ with $Z$
fixed relative to the Gaussian integration, simply replace the argument
of $F$ and of $\Pi$ by $G+Z$ while keeping $G$ in the exponential.

Here and below set
$$
 H=G/\sqrt d,\qquad r=\|X\|/d,\quad V=\sqrt d X/\|X\|,\quad
 \tau(B)=\operatorname{tr}(B)/d,\quad v=\tau(VH).
$$
If $X=0$ set the loss integrand to zero. Otherwise $\tau V^2=1$,
$\|V\|_{\rm op}\le10$. With no shift, $v=r$ by orthogonality.
For shifted objectives take $X=\Pi_K(G+Z)$ in these definitions.

## 2. Typical Gaussian data

In Sections 2–5 assume $\rho=\rho_K\ge p^{490}/\sqrt d$.
We give details of uniform error bounds because a pointwise expansion
for fixed $\rho$ would be insufficient. Constants in big O are absolute
unless a fixed test is specified. We use Gaussian concentration, Sudakov's
inequality and Gaussian comparison in the forms given in
[Vershynin, Chapters 5 and 7](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-2.pdf). Exceptional probabilities described
as negligible are $O_N(d^{-N})$ for every fixed $N$.

With negligible exception $\|H\|_{\rm op}\le 5$, and $\| \Pi_K G\|$
is within $O(p)$ of $d\rho$ by Gaussian concentration and the variance
bound for a 1-Lipschitz function. We use the following trace estimates,
for the semicircle law $\mu$ of variance $1/2$.
$$
 |\tau f(H)-\mu(f)|=O(p/d),\qquad
 \sup_{V\in\sqrt d(K\cap S)}|\tau V(f(H)-\mu(f)I)|=O(p\rho).      \tag{4}
$$
They hold simultaneously for powers up to degree 8, and for the
resolvents $(I+\sqrt2 xH+x^2 I)^{-1}$ and their logarithms on a fixed
small complex disk about zero, say $|x|\le 1/40$. $S$ is the unit sphere.
The estimates also apply to each fixed Taylor remainder divided by the
corresponding power of $x$ on the half disk, by Cauchy's formula.

Here are proofs. Clip eigenvalues to $[-6,6]$ for the concentration and
expectation calculations. For the first estimate one may compare the
tridiagonal GOE to its deterministic version. Successive Householder
reflections fixing the preceding coordinate directions give independent
diagonal $N(0,1/d)$ and off-diagonals $\chi_{d-i}/\sqrt{2d}$.
Indeed the new first column below its diagonal is isotropic Gaussian,
independent of the lower block, whose law is invariant under the chosen
rotation. Replace the diagonal by zero and those off-diagonals by
$\sqrt{(d-i)/(2d)}$. Their mean absolute **biases** sum to $O(1)$
by $\sqrt{k}-\mathbb E\chi_k=O(1/\sqrt{k})$, and the sum of entry
variances is $O(1)$. Taylor expansion of the trace of a smooth function
has second-order remainder bounded by $\|f''\|_\infty$ times the squared
Frobenius perturbation, using the divided differences of $f'$. Use a
smooth bounded extension off $[-5,5]$. Thus the expected trace changes
by $O(1)$. For power $s$ the deterministic normalized trace differs by
$O(2^{2s}(s+1)^2/d)$ from the average of the return walk weights for
constant off-diagonal $\sqrt{(1-u)/2}$, $0\le u\le1$. Each closed path
crosses each edge an even number of times, so the squared edge weights
change by at most $s/(2d)$ along the path. At most $2s$ starting points
are boundary points. The average is zero for odd $s$ and
$\binom{2i}{i}/[2^i(i+1)]$ for $s=2i$, the semicircle moments.
The analytic series in (4) converge with these error bounds.
The Lipschitz constant for the clipped normalized trace as a function
of $G$ is $O(1/d)$. Use Gaussian concentration and a polynomial grid
on the disk with mesh $d^{-3}$.

For the second estimate center the eigenvalues of $f(H)$ by their
empirical mean. Conditional on the spectrum the eigenvectors are Haar.
For any bounded real zero-sum spectrum its decreasing partial sums
are at most $C\min(i,d-i)$. Those of the expected decreasing eigenvalues
of $H$ are at least $c_0\min(i,d-i)$, by concavity, the semicircle law
and uniform integrability at the midpoint. Majorization, convexity of
a supremum of linear functions, Haar invariance and Jensen therefore
bound the expected absolute supremum by a constant times its Gaussian
counterpart, at most $2\rho$ before the constant. Apply the same bound
to real and imaginary parts. The supremum for clipped $H$ has Lipschitz
constant $O(1/d)$, so the same grid works.

We will also need, simultaneously for all these $V$,
$$
 |\tau V^2 H|+|\tau V^2 H^2-1/2|
 +|\tau VHVH-(\tau V)^2/2|=O(p^2\rho).                           \tag{5}
$$
For fixed $V$ the means are as stated up to $O(1/d)$ by the Gaussian
covariance. After clipping $H$, increments of the centered processes
are subgaussian in the distance $\|V-V'\|/\sqrt d$ divided by $d$.
Indeed the differences have Lipschitz constants bounded by this
quantity times an absolute constant, by expanding products and using
the operator bounds. To see the supremum estimate directly, take nets
of radii $2^{-i}$ in this distance down to $d^{-2}$. Sudakov's inequality
bounds the logarithms of the covering numbers by $C d^2\rho^2 2^{2i}$
since the Gaussian width on the unit sphere is at most $d\rho$.
Union bounds on successive net differences cost $O(\rho+p2^{-i}/d)$
per scale. The final discretization error is $O(d^{-2})$ by the
operator bounds. This proves (5).

## 3. The tilted row integral

We record the expansion for the plus sign in (3). For the minus sign
replace $(z,T)$ by $(-z,-T)$ in the transform below. With
$A=zV-TH$, $x=T/\sqrt d$ and $\eta=(\sqrt d\,\rho)^{-1}$ put
$$
 \begin{aligned}
 J&=z^2/2-zTv+(T^2/2)(\tau H^2-n/d^2),\\
 P&=2\sqrt2\,\tau A+\sqrt2\,\tau A^3/3-T^2\tau A/\sqrt2,\\
 R&=\tau A^4/2-T^2\tau A^2+T^4/4-T^2(\tau A)^2/2 .
 \end{aligned}
$$
For $|T|\le p/\rho$, $z=\pm(1+iu)$, $|u|\le p$, on the events (4)–(5),
$$
 \mathbb E_a \exp(a:A/\sqrt d-T^2\|a\|^2/(2d^2))
 = e^J\left[1+\frac P{\sqrt d}+\frac{R+P^2/2}{d}
       +O(p^{50}\eta^3)\right].                                \tag{6}
$$
The same expansion holds for $z=0$ and for real $|z|\le p$, using
the bounds below. At $z=0$ no $V$ is needed.
For a standard Gaussian row in the full symmetric space the same
expansion holds with $P=R=0$. The Gaussian case follows by completing
the square, since $T^2/d^2=O(p^2\eta^2/d)$ and
$T^4/d^2=O(p^4\eta^4)$.

To justify the uniformity in (6), write
$\Delta=(\|g\|^2-d)/\sqrt{2d}$. Then
$$
 \|a\|^2=n+\sqrt{2d}(d-c)\Delta+d(\Delta^2-1)+d(c-1)^2/2 .
$$
First keep the term linear in $\Delta$ with coefficient $-x^2\sqrt{d/2}$
in the exponent. Its Gaussian integration gives log transform
$$
 B=-nx^2/(2d)+dx^2/2-c\,\operatorname{tr}A/\sqrt{2d}
   -\tfrac12\operatorname{tr}\log(I-\sqrt{2/d}A+x^2 I).
$$
The transform is $e^B$ times the normalized Gaussian integral with covariance
$\Sigma=(I-\sqrt{2/d}A+x^2 I)^{-1}$ of
$$
 \exp\{x^2/2-x^2(c-1)^2/4-x^2\Delta^2/2+c x^2\Delta/\sqrt{2d}\}.
$$
Complex covariances here are understood by the Gaussian determinant
identity continued from positive real precision matrices.

Expand $B$ through degree four in $z/\sqrt d,x$, retaining the
linear correction from $c$. This gives
$J+P/\sqrt d+(R+T^2(\tau A)^2/2)/d$. For pure $x$ terms of degree
at least five use
$$
 \int\frac{d\mu(y)}{1+\sqrt2 xy+x^2}=1,\qquad
 \int\log(1+\sqrt2 xy+x^2)\,d\mu(y)=x^2/2 .
$$
These follow by integrating the semicircle density or using its
moments. Thus the pure remainder is $O(p|x|^5)$ by (4).
The part linear in $z$ left over is
$O(\sqrt d\,|z|p\rho |x|^4)$ by the second estimate of (4) applied
to the resolvent. For $z$-degree $i=2,3,4$ the bounds are
$O(d(|z|/\sqrt d)^i |x|^{5-i})$, and degrees at least five cost
$O(d(|z|/\sqrt d)^5)$. All are $O(p^{10}\eta^3)$.

For the remaining factor we have
$$
 \mathbb E_\Sigma\Delta=\frac{\operatorname{tr}(\Sigma-I)}{\sqrt{2d}}
   =\tau A+O(p^6\eta),\qquad
 \mathbb E_\Sigma(\Delta-\mathbb E_\Sigma\Delta)^2=\tau\Sigma^2
   =1+O(p^3\eta).
$$
For the first estimate, expand the resolvent in $z$ to
first order. The pure $x$ term after its constant and linear terms is
$O(p x^2/\sqrt d)$ by (4) and the semicircle integral. The other
errors are $O(|z x|+|z|^2/\sqrt d)$. In particular $|\tau A|=O(p^2)$.
The remaining factor is $1-x^2(\tau A)^2/2+O(p^{20}\eta^3)$.
For rigor with complex $z$, complete the square in $\Delta$ and write
the resulting Gaussian exponential as the characteristic function
of an independent scalar normal $s$ evaluated at
$x(\Delta-c/\sqrt{2d})$. On $|s|\le 20p$ expand its conditional
determinant using
$$
 \log\mathbb E_\Sigma e^{it\Delta}
 =it\,\mathbb E_\Sigma\Delta-t^2\tau\Sigma^2/2
       +O(|t|^3/\sqrt d),\qquad t=sx ,
$$
since $\|\Sigma\|_{\rm op}\le2$. Integrate the second-order expansion.
The omitted Gaussian tail is negligible even after division by the
complex integral, since passing to real $z$ before taking absolute
values loses at most $\exp(2p^2)$ from the determinant, by
$\tau V^2=1$ and the inverse precision bound.

Finally (4) and cancellation of the pure semicircle terms give
$|P|/\sqrt d=O(p^6\eta)$ and $|R|/d=O(p^8\eta^2)$.
For example the $T^2z$ term in $P$ is
$\sqrt2 T^2 z\tau V(H^2-I/2)$, and the $T^3z$ term in $R$ is
$-2T^3 z\tau V(H^3-H)$ up to a multiple of $T^3z\tau V\tau H$.
The exponential expansion proves (6).

For the positive-part inversion below we may discard $|u|>p$
with negligible error for the plus sign when $Tv\ge0$ or $|Tv|\le C p$, and likewise for the simultaneous negation of $z,T$.
In the scalar-normal representation just used, the real tilt
with $\operatorname{Re}z=\pm1$ has normalizer $O(\exp(Cp))$.
The integrand in modulus acquires the determinant factor
$\det(I+2D^2/d)^{-1/4}$ for
$D=\Sigma_{\rm real}^{1/2}(\pm u V+s x I)\Sigma_{\rm real}^{1/2}$,
where $\Sigma_{\rm real}$ denotes the covariance for the real tilt.
For $|s|\le20p$ and $|u|\ge p$, $\|D\|\gtrsim |u|\sqrt d$ and
$\|D\|_{\rm op}\lesssim |u|$. A fixed fraction of the eigenvalues
have magnitude at least a constant times $|u|$. This gives a bound
$(1+c_1u^2/d)^{-c_2d}$, sufficient even at infinity. The $s$ tail
uses only the real normalizer.

## 4. Consequences for one step

Write $D_K(a)=\mathbb E_G(F_K-F_{K\cap a^\perp})$.
First consider unshifted $G$, for which $r=v=\rho+O(p/d)$ on typical
data. Put $T_0=p/\rho$. The omitted part in (3) costs negligibly after
averaging over $a,G$. Indeed a strictly smaller minimum outside the truncated
interval requires
$\pm a:\Pi_K(G\mp T_0 a/d)>0$. For $\Pi_K G=X$ in the shifted integral,
estimate the indicator of $\pm a:X>0$ by $\exp(\pm p\,a:V/(2\sqrt d))$.
Equation (6) applies also for $z=\pm p/2$, by the same real estimates.
For the respective signs its leading exponent is $p^2/8-p T_0 r/2+o(1)\le-p^2/4$.
Exceptional $G$ after the shift must be treated with care.
Under the shifted law $G$ is a fresh GOE plus $\pm T_0a/d$.
The operator norm change of $H$ is $O(p\eta)$ with negligible
exception by chi-square concentration, and this perturbation is rank
one plus a scalar of order $O(p\eta/d)$. Consequently the scalar
trace estimates (4) still hold by the trace-norm bound.
For the supremum estimate in (4) use $\|V\|_{\rm op}\le10$ and the
same trace-norm bound on each power or resolvent difference. The
projection length changes by at most $O(T_0)$, so
$r/\rho=1+O(p/(d\rho^2))=1+o(1)$, which is all the exponent needs.
For a Gaussian row use the exact transform, or note that after the
shift $G$ is Gaussian with variance $1+T_0^2/d^2$.
Cauchy–Schwarz with $F_K(G)\le\|G\|^2/2$ now bounds the loss tail.

For the truncated integrals, atypical $G$ after the shift can likewise
be discarded. In the unshifted case we wish to retain the tighter
$r=\rho+O(p/d)$ under the tilted law. To see this, for $0\le T\le T_0$
apply (6) with $z=0$ on the spectral events just discussed. The real
normalizer there is $1+o(1)$ uniformly, so the tighter estimate follows
from ordinary Gaussian concentration on those events. The same argument
applies to (5), which is not needed to justify (6). The absolute
integrands on the complement are controlled in the original variables
by polynomial moments as $T_0$ is at most polynomial.

Use
$$
 y_+=\frac1{2\pi}\int_{\mathbb R}
       \frac{\exp((1+iu)y)}{(1+iu)^2}\,du
$$
on the factor $\pm a:V/\sqrt d$ in (3).
The plus and minus signs cancel $P$ in (6). To leading order each
remaining sign gives $r\,h_1(-Tv)$ with
$h_1(w)=\mathbb E(Z+w)_+$ for $Z\sim\mathcal N(0,1)$.
For unshifted $G$ this integrates in sum to $1/2$, since
$2\int_0^\infty h_1(-s)\,ds=1/2$. Keeping
$\exp[(T^2/2)(\tau H^2-n/d^2)]$ costs $O(p^4\eta^2)$ in this calculation.
Thus
$$
 \mathbb E_a D_K(a)=1/2+O(p^{60}\eta^2),\qquad
 \mathbb E_a D_K(a)^2=O(p^2).                                   \tag{7}
$$
For the second estimate the truncated loss is bounded by
$T_0 |a:X|/d$ by convexity in the original variables, and
$\mathbb E_a(a:X)^2\le(1+8/d)\|X\|^2$. The tail estimate above applies
also to the second moment.

For a precise comparison with a full Gaussian row $a_0$ let
$\mathcal D(V,H,r)$ be the image of $R+P^2/2$ for $A=zV-TH$ under
the linear functional defined on monomials by
$$
 z^i T^j\longmapsto
 2r^{-j}\int_0^\infty s^j h_1^{(i)}(-s)\,ds .                    \tag{8}
$$
Here $j$ denotes a monomial exponent only. For $i=0$ use $h_1$ itself.
Substitution in (3), using the inverse integral and then $s=Tr$,
gives for $\|f'\|_\infty\le1$
$$
 \mathbb E_{G,a,a_0}[f(F_{K\cap a_0^\perp})-f(F_{K\cap a^\perp})]
 =\frac1d\mathbb E_G[\mathbf1_E f'(F_K)\mathcal D(V,H,r)]
   +O(p^{60}\eta^3),                                            \tag{9}
$$
where $E$ imposes the typical bounds including $r=\rho+O(p/d)$.
In the correction the omitted scalar exponential costs
$O(p^{12}\eta^4)$ by the estimates after (6). Extending polynomial
integrals beyond $T_0$ costs negligibly by Gaussian decay.
In particular $|\mathcal D|\le C p^{15}/\rho^2$ on $E$.

## 5. Following the width up to the last block

Let $D_l=n/2-l$ and $\delta_l=\delta(K_l)$. At $l=0$ the cap changes
Gaussian PSD projection only with exponentially small probability.
Indeed $\operatorname{tr}G_+/d^{3/2}\to b$ with Gaussian concentration
and $\|G\|_{\rm op}/\sqrt d\le 5/2$ except with exponentially small
probability, by the tridiagonal representation and chi tails.
Thus $\delta_0=n/2+o(1)$. Stop the process at the first
$|\delta_l-D_l|>d p^{70}$ or after $j$. Until stopping,
$\rho_{K_l}\asymp\sqrt{D_l}/d$, within the range of (7).
The total bias in (7) for the stopped process is at most
$C p^{60}\sum_{l<j} d/D_l=O(dp^{61})$ and its martingale has variance
$O(p^2d^2)$. Doob's inequality yields
$$
 \Pr\{\max_{l\le j}|\delta_l-D_l|\le dp^{70}\}\to1.                \tag{10}
$$

Two averages need sharper control near the end of this process. For
$P_2(H)=H^2-I/2$ and $P_3(H)=H^3-H$ we will show, with probability
tending to one in the rows, for every
$l\le j$ with $\sqrt{D_l}/d\le p^{-100}$,
$$
 |\mathbb E_G\,\tau(VP_i(H))|\le C p^{-20}\rho_{K_l}
 \qquad(i=2,3),                                                 \tag{11}
$$
where $V=0$ at a zero projection. The distinction between $O(\rho)$
in (4) and (11) is important for summing (9).

### A comparison of shifted widths

Take independent standard $G,G_0$ and write $H_0=G_0/\sqrt d$.
Use $Z=G_0+\lambda\sqrt d\,P_i(H_0)$ with
$\lambda=\pm p^{-25}$. For Lipschitz estimates one can smoothly clip
$H_0$ at operator norm 6, with no change on $[-5,5]$ in its spectrum,
and subtract the scalar mean of $P_i$ (of order $1/d$). In this
paragraph use this centered, clipped perturbation and retain the
linear term $G_0$ unchanged. For $0\le q\le1$ define
$$
 u_l(q)=\mathbb E_{G,G_0}F_{K_l}(G+q Z),\qquad
 s_l(q)=\mathbb E_{G,G_0}\,G:\Pi_{K_l}(G+qZ)=2u_l(q)-q u_l'(q).
$$
The derivative in $q$ is Lipschitz with constant $O(d^2)$ by nonexpansiveness.
On (10), $D_l/C\le u_l(q)\le C D_l$. The lower bound is Jensen.
For the upper bound use subadditivity of the norm of the projection
(as a support function), and (4) with the sharper expectation estimate
$O(\rho)$ from majorization. Its second moment has the same order by
concentration. The norm of this projection is Lipschitz with absolute
constant in $(G,G_0)$ by the Frobenius Lipschitz property of spectral
functions. Hence on typical data, for $X=\Pi_{K_l}(G+qZ)$,
$$
 r=\sqrt{2u_l(q)}/d+O(p/d),\qquad
 G:X=s_l(q)+O(pd).
$$
For the second estimate restrict the arguments to balls of radius
$C d$ and extend the $O(d)$-Lipschitz function, then use Gaussian
concentration. In particular $|v|\le C\rho$ on typical data, since
$|G:X|\le\|X\|\max_\pm\|\Pi_{K_l}(\pm G)\|$.

Let $I_l(q,a)$ be the loss in $u_l(q)$ truncated as in (3) at
$T_0=p/\rho$, $\rho=\rho_{K_l}$. Its conditional second moment in $a$
is $O(p^2)$ as in (7). For a deterministic number $0\le q\le1$, with
$u=u_l(q)$, $s=s_l(q)$, we claim
$$
 \mathbb E_a I_l(q,a)
 \ \ge\ (1+q^2)-\frac{(1+q^2)^2}{2}\frac{s}{2u}
          -O\!\left(p^{60}d/D_l\right).                          \tag{12}
$$
Indeed, when $s/(2u)\ge 1/10$, the expansion for the loss on typical
data is $2r\int_0^{T_0} h_1(-Tv)\,dT+O(p^{60}\eta^2)$.
Here $v/r=s/(2u)+O(pd/D_l)$, so the main term is
$1/[2(s/(2u))]+O(p^{60}d/D_l)$. Use the tangent line to $1/(2x)$ at
$x=1/(1+q^2)$. If $s/(2u)<1/10$, integrate only up to $T=30/r$
on typical shifted data in (3). This is within the fixed truncation
and gives a lower bound since the integrand is nonnegative.
In this range $v/r\le 1/9$. Also $s\ge0$ by Gaussian integration
by parts for the convex potential. Thus the leading lower bound
$2\int_0^{30} h_1(-t/9)\,dt>3$ suffices. Both arguments use only
ordinary typical data after the change of variable, discarding the
rest by nonnegativity.

Fix a terminal index $l_*\le j$ and set $q_{l_*}=1$.
Define $q_l$ backwards for $l<l_*$ by
$$
 q_{l+1}=q_l+\frac{q_l(1+q_l^2)}{2D_l}.
$$
Then $q_l\le C\sqrt{D_{l_*}/D_l}$ by multiplying the inequalities
$q_{l+1}\ge q_l(1+1/(2D_l))$. This implies
$\sum_{l<l_*}q_l^2/D_l=O(1)$. Put
$w_l=u_l(q_l)-D_l(1+q_l^2)/2$. Taylor expansion, (12), and the fact
that the actual loss dominates the truncated one give
$$
 w_{l+1}\le
 \left(1+\frac{q_l(1+q_l^2)u_l'(q_l)}{2D_l u_l(q_l)}\right)w_l
 +\xi_{l+1}+O\left(\frac{p^{60}d}{D_l}+\frac{d^2}{D_l^2}\right), \tag{13}
$$
where $\xi_{l+1}$ is the centered negative truncated loss at $q_{l+1}$.
To see the use of (12) at $q_{l+1}$, first Taylor expand $u_l(q_{l+1})$.
In the lower bound (12) one can then replace $q_{l+1}$ by $q_l$
at cost $O(1/D_l+d^2/D_l^2)$ since
$|u_l'(q)|\lesssim D_l$ by the support bound
$|Z:X|\le\|X\|\max_\pm\|\Pi_{K_l}(\pm Z)\|$.
Also $u_l'(q)\ge0$ by centeredness of $Z$ and convexity.
The multiplier in (13) is between 1 and $1+C q_l/D_l$, with product
bounded by an absolute constant.

The stopped martingale terms have conditional $L^s$ norm $O(s p)$ for
every $s\ge2$, since for each $X$ the Gaussian quadratic form with deterministic
shift $a:X$ has $L^s$ norm at most $C s\|X\|$ including its mean.
Use Minkowski over the Gaussian probes in the truncated loss bound.
Consequently with negligible exception all partial sums have magnitude
at most $d p^5$, uniformly over terminal indices. For example truncate
and recenter at $p^3$, apply Azuma and a union bound, and sum the
exponentially small tail expectations. Abel summation along each path
bounds the corresponding weighted sums in (13) by $O(dp^5)$ as well,
since the products of subsequent multipliers decrease with the index.
Thus on an event of probability tending to one,
$$
 w_{l_*}\le C(w_0)_+ + O(dp^{61}).                               \tag{14}
$$

For $\lambda=0$, $u_0(q_0)=(1+q_0^2)\delta_0/2$ exactly.
The derivative at zero with respect to $\lambda$ is bounded by
$C q_0^3 d^2+O_N(d^{-N})$. Indeed condition on
$W=(G+q_0G_0)/\sqrt{1+q_0^2}$. The Gaussian regression of the centered
quadratic polynomial in $G_0$ gains a factor
$q_0^2/(1+q_0^2)$. In the cubic use the third Gaussian chaos, plus
a linear term of operator norm $O(1/d)$ on the traceless subspace
and a bounded coefficient on the one-dimensional trace space.
Explicitly the linear projection of $H_0^3-H_0$ is
$3H_0/(2d)+(\operatorname{tr}H_0)I/(2d)$, by the covariance of
the symmetric Gaussian. Its contribution is $O(q_0^2d)$.
Thus the derivative bound above may include this additional
$O(q_0^2d)$, which is absorbed by $O(q_0^3d^2)$ since
$q_{l+1}\le q_l(1+1/D_l)$ gives $q_0\gtrsim D_{l_*}/D_0\ge p^{900}/d$
for large $d$.
The clipping error is negligible. The second derivative in the sense
of a Lipschitz first derivative is bounded by $C q_0^2 d^2$ by
nonexpansiveness. For $\sqrt{D_{l_*}}/d\le p^{-100}$ this gives
$$
 (w_0)_+\lesssim D_{l_*}(\lambda^2+|\lambda|p^{-100})+o(1).
$$

At $q_{l_*}=1$, convexity in $\lambda$ and the two signs in (14)
bound the absolute derivative at zero by
$C(D_{l_*}p^{-25}+dp^{86})$ since $u_{l_*}(1)$ at zero is $\delta_{l_*}$
and (10) holds. Regress $G_0$ on $(G+G_0)/\sqrt2$ once again. The
degree two and three factors are now fixed nonzero constants, so,
after allowing $O(d)$ for the lower-degree or scalar terms, this bounds
$$
 \left|\mathbb E_G \big[\sqrt d P_i(H):\Pi_{K_{l_*}}G\big]\right|
 \le C(D_{l_*}p^{-25}+dp^{86}).
$$
Replacing the projection length by $d\rho_{K_{l_*}}$ here costs at most
$O(d)$ by Cauchy–Schwarz and the variance bound for the length.
This proves (11). Moreover on $E$, $\tau(VP_i(H))$ is within
$O(p/(d\rho))$ of its conditional mean except with negligible
probability. Indeed restrict to $\|\Pi_KG\|\ge d\rho/2$ and
$\|H\|_{\rm op}\le5$. Normalizing the projection is
$4/(d\rho)$-Lipschitz there. Extend the scalar function and use Gaussian
concentration and polynomial moments on the complement.

## 6. Summing the signed correction

Let $h=\sqrt{1-4l/d^2}$. In the range
$d^2p^{-200}\le l\le d^2/4-d^2p^{-200}$, the
[mixed moment bound](signed-angular-diameter.md#mixed-trace-moments-below-the-transition)
applies to $S=X/\|X\|$ on (10) with typical $G$, because
$G:S=\|X\|\ge dh/2-p^{300}\sqrt d$. In particular the moments of
$(V,H)$ through degree four are within $p^{-500}$ of those of
$$
 V=2W_+,\qquad H=hW+\sqrt{1-h^2}\,W',
$$
in normalized trace, with $W,W'$ independent limiting GOE variables of
variance $1/2$. These moments only require semicircle integration and
the Gaussian covariance, as detailed in the linked proof.
The estimates hold with probability tending to one over rows,
simultaneously in $l$ with conditional exceptional probability
$O(\exp(-c_2d))$ over $G$, by Markov and the union bound.
Also $r=h/2+O(p^{300}/\sqrt d)$ by (10). The replacements cost $o(1)$
in (8), uniformly here. To check the power count first put $T=t/r$.
Each coefficient of $R$ loses at most $O(p^{400})$ and each coefficient
of $P$ at most $O(p^{300})$ on a moment error. The substituted limiting
coefficients of $P$ are bounded, so squaring preserves the $o(1)$ error.

Using $\mu(x_+)=b$, $\mu(x_+^2)=1/4$, $\mu(x_+^3)=4b/5$ and
$\mu(x_+^4)=1/4$, direct substitution gives
$$
 \begin{aligned}
 P(z,t/r)&=\sqrt2 b\left(4z+\frac{32}{15}z^3
                  -\frac{32}{5}z^2t+\frac{12}{5}zt^2\right),\\
 R(z,t/r)&=2 z^2(z-2t)^2-8b^2 z^2t^2 .
 \end{aligned}                                                   \tag{15}
$$
For example
$\tau V^2 H=16hb/5$,
$\tau V H^2=b+3h^2 b/5$,
$\tau V^2H^2=(1+h^2)/2$ and
$\tau VHVH=h^2+2(1-h^2)b^2$.
The $zt^3$ term cancels since $\tau VH^3=\tau VH$ in the limit.
The normalized trace of $H$ is zero in this calculation.

After $T=t/r$, the functional in (8) sends $z^i t^j$ to
$\mathbb E[Z^j \mathrm{He}_{i-2}(Z)]$ for $i\ge2$ and even total degree,
where $\mathrm{He}_k$ are the probabilists' Hermite polynomials.
This follows by differentiating $h_1''=\phi$.
For total degrees two, four and six the lists starting at $i=2$ are
$(1)$, $(1,1,0)$ and $(3,3,2,0,0)$. Thus $R$ contributes $-8b^2$.
The linear square, cross term and cubic square in $P^2/2$ contribute
$16b^2,-32b^2,(688/25)b^2$, respectively. The resulting constant is
$$
                         D_*=\frac{88}{25}b^2.                  \tag{16}
$$

For $l<d^2 p^{-200}$ the crude bound in (9) suffices.
For the late range $l>d^2/4-d^2p^{-200}$ the proof of (11) applies
unchanged with $2p^{-100}$ in its hypothesis. Use (4), (5), (11) and
the concentration following (11). In $P(z,t/r)$ the coefficients of
$t^3$ and $zt^2$ are bounded by $O(p/(d\rho^3))$ and
$O(p^{-20}/\rho)$, respectively. The $z^2t$ coefficient is $O(p^2)$.
The term linear in $t$ is $O(p/(d\rho))$. In $R(z,t/r)$ the pure
fourth coefficient is $O(p/(d\rho^4))$, that of $zt^3$ is
$O(p^{-20}/\rho^2)$ by (11), and that of $z^2t^2$ is $O(p^2/\rho)$
by (5). The remaining coefficients are $O(1/\rho)$.
Consequently $|\mathcal D|\le C p^{-18}/\rho^2$ there except with
negligible conditional probability.

It follows on histories of probability tending to one that
$$
 \frac1{d^2}\sum_{l<j}\mathbb E_G
 \big[\mathbf 1_E|\mathcal D-D_*|\big]=o(1),\qquad
 \frac{p^{60}}{d}\sum_{l<j}\eta_l^3=o(1),
 \quad \eta_l=1/(\sqrt d\,\rho_{K_l}).
 \tag{17}
$$
Indeed $\sum_{l<j}\rho_{K_l}^{-2}=O(d^2\log d)$ and
$\sum_{l<j}\eta_l^3=O(d/\sqrt L)$.
All the good-history conditions used here can be tested at step $l$
before drawing $a_{l+1}$, by taking conditional probabilities with
respect to independent Gaussian test matrices.

## 7. Recovering the distribution

For a closed convex cone $K$ write
$\psi(K)=\mathbb E_G\exp(iu\,2F_K(G)/d)$ for fixed real $u$, and
$z_d=(1-2iu/d)^{-1/2}$ with the branch near one.
The [master Steiner formula](https://arxiv.org/pdf/1308.5265)
gives $\psi(K)=\sum_s v_s(K)z_d^s$ in terms of the conic intrinsic
volumes. For an independent Gaussian row $a_0$,
$\mathbb E_{a_0}v_s(K\cap a_0^\perp)=v_{s+1}(K)$ for $s\ge1$.
For the pointed cones here this follows directly by applying
[Crofton's formula](https://arxiv.org/pdf/1303.6672) first conditionally
and then unconditionally to additional independent Gaussian equations.
For zero additional equations use conic Gauss–Bonnet on a nonzero
pointed cone, with both sides zero for the zero cone. Subtract the
two parity tails starting at $s$ and $s+2$.
Thus
$$
 \mathbb E_{a_0}\psi(K\cap a_0^\perp)
 = z_d^{-1}\psi(K)+(1-z_d^{-1})v_0(K).
$$
The last term is negligible before the stopping time, since
$v_0(K)=\Pr_G(\Pi_KG=0)$ and the projection length concentrates.

Take $f(s)=\exp(2ius/d)$ in (9), scaling the error by $2|u|/d$.
Equations (16)–(17) show that the conditional recursion is
$$
 \mathbb E[\psi(K_{l+1})\mid K_l]
   =\left(z_d^{-1}-2iu D_*/d^2\right)\psi(K_l)+e_l ,
$$
where the sum of absolute errors up to a stopping time is bounded by
a deterministic $o(1)$ and the probability of stopping by $j$ tends
to zero. Explicitly stop on failure of (10), the conditional mixed
moment estimates, or the two bounds (11), using their displayed
tolerances at the current step. The absolute powers and reciprocal
powers of the multiplier up to $j$ are $O_u(1)$. Divide by its successive
powers and take stopped expectations. On the stopping event the
normalized variable is bounded, so
$$
 \mathbb E\psi(K_j)=
 z_d^{-j}\exp(-2iu D_* j/d^2)\,\psi(C)+o(1).
$$
The initial cap may again be removed with negligible error.
For the ordinary PSD cone the intrinsic index $V_d$ satisfies
$(V_d-n/2)/d\Rightarrow\mathcal N(0,\sigma^2)$ by
[McCoy and Tropp, §6.2](https://arxiv.org/pdf/1308.5265) and
[Goldstein, Nourdin and Peccati, Theorem 1.1](https://arxiv.org/pdf/1411.6265).
Since $V_d-j=O_{\mathbb P}(dL)$, $L=o(d)$ and
$\log z_d=iu/d+O_u(d^{-2})$, the factor $z_d^{V_d-j}$ can be replaced
in expectation by $\exp(iu(V_d-j)/d)$, using the bounded modulus.
Also $2F_{K_j}(G)-\delta_j=o_{\mathbb P}(d)$ by (10) and concentration
of the projection length, since $dL=o(d^2)$. Centering at $Ld$
now gives (2) by the continuity theorem, as
$$
 \kappa+\alpha-D_*/2
 =\kappa+\alpha-\frac{44}{25}b^2
 =\alpha+\frac3{25}\kappa.
$$

## 8. A surplus gives a fit

Fix $\epsilon>0$. Take $L=p^{1000}$, $r_0=\lfloor Ld\rfloor$ and
$j=m-r_0$. Apply the [last block estimate](signed-angular-pilot.md)
with its parameter $r=r_0$ and $L_{\rm pilot}=r_0/d$. We check
its hypotheses.

* A strict separator on failure of the full restricted problem has,
  with probability tending to one, the required bound on its large
  entries by the [dual estimate](signed-angular-dual.md). Its
  hypotheses on $m$ hold eventually for every fixed $\alpha$.
  The rounding in $L_{\rm pilot}$ only changes the fixed positive
  threshold by a factor tending to one.
* With probability tending to one
  $\operatorname{diam}(K_j\cap S)\le p^{-3000}\le L_{\rm pilot}^{-3}$
  by the [diameter estimate](signed-angular-diameter.md) with $M=3000$.
  Indeed $d^2/4-j=O(dp^{1000})$.
* For its two polynomial tests, write $S_G=V/\sqrt d$, set to zero
  when the projection vanishes. With the present $H=G/\sqrt d$, the
  contractions used in the last block estimate are
  $(\sqrt2/3)d\,\tau(VP_2(H))$ and $d\,\tau(VP_3(H))/2$.
  By (11) their conditional expectations are $o(\sqrt{\delta_j})$
  on an event of probability tending to one.

Consequently
$$
 \Pr(K_m=\{0\},\ \delta_j\ge r_0+\epsilon d)=o(1).
$$
No independence of these two events is required. From (2),
$$
 \liminf_{d\to\infty} P_T(d,m)
 \ \ge\ \Phi\left(\frac{\alpha+3\kappa/25-\epsilon}{\sigma}\right).
$$
Letting $\epsilon\downarrow0$ proves (1).

## 9. The surrogate and the signed sum

For completeness we calculate the surrogate limit directly. In the
one-leg model let $R_i,R_i'$ be independent $\chi_d^2$ variables,
$e=I/\sqrt d$, $T_i=(R_i-d)/\sqrt{2d}$ and
$s_i=\sqrt{R_i R_i'}/d$. Use independent standard traceless Gaussian
matrices $B_i$. A fit means that $T_i e+s_iB_i$ have a common inner
product with a nonzero PSD matrix. Adding a common matrix and scaling
all rows by the same nonzero number leaves this event unchanged. The
affine rows in the question are $I+\sqrt2(T_i e+s_i B_i)$.

Normalize $e:X=1$, divide each equation by $s_i$, eliminate the
intercept by projecting off $(1/s_i)_i$, and rotate the remaining
$k=m-1$ coordinates to align the target with the first axis.
Independence and orthogonal invariance of the Gaussian rows give
$$
 P_J=\mathbb E g(\sqrt S),\qquad
 S=\min_z\sum_i s_i^{-2}(T_i-z)^2,\quad
 g(t)=\Pr\left(\max_{\substack{X\succeq0,\ e:X=1\\
                       B_i:X=0,\ 2\le i\le k}} B_1:X\ge t\right).
$$
The rotated rows in $g$ are independent of the radii. Attainability
of a nonnegative target up to the maximum follows by interpolation
with $e$.

Put $W=s^{-2}$. Weighting by $W/\mathbb E W$ changes both degrees
of freedom to $d-2$. Thus
$\mathbb E W=d^2/(d-2)^2$, the weighted center is
$z_*=-\sqrt{2/d}$, and $\mathbb E W(T-z_*)^2=d/(d-2)$.
The independent summands $W(T-z_*)^2$ converge in law to $\chi_1^2$
with bounded fixed moments for large $d$. This follows by Hölder,
the inverse gamma moments and the moment expansion of a standardized
sum of independent centered squares. Their variances tend to two.
Completing the square subtracts
$(\sum_i W_i(T_i-z_*))^2/\sum_i W_i=O_{\mathbb P}(1)$
from the sum of those energies. The triangular array CLT and the
square-root expansion give
$$
 \sqrt S-\sqrt k\Rightarrow\mathcal N(1/2,1/2).
$$
The same holds for $(1+1/d)\chi_k-\sqrt k$. The common continuous
limit implies convergence of the Kolmogorov distance to zero, so the
monotone function $g$ gives
$P_J=\mathbb E g((1+1/d)\chi_k)+o(1)$.

The latter expectation is the probability that a Haar subspace of
codimension $k$ meets the PSD cone stretched by $1+1/d$ along $e$
nontrivially. Indeed rotate the Gaussian trace coordinates of the
$k$ defining rows to the negative first axis as above. Let $C'$ be
this stretched cone. For a full Gaussian $G=G_+-G_-$,
$$
 \|\Pi_{C'}G\|^2-\|G_+\|^2
 =-\frac2d(G_+:e)(G_-:e)+O(d^{-2}\|G\|^2).
$$
To see the error, set $T=I+(e\otimes e)/d$ as an operator and
maximize $2G:TY-\|TY\|^2$ over $Y\succeq0$. At $G_+$ the gradient
for the unstretched problem has nonpositive pairing with all feasible
displacements. The new gradient differs by $O(\|G\|/d)$ and the
quadratic decrease dominates the squared norm of the displacement.
Completing the square proves the displayed estimate.
By the semicircle law and the Frobenius moment bound,
$(G_\pm:e)/d\to b$ in every fixed $L^q$. The difference of projection
energies divided by $d$ therefore converges to $-\kappa$ in $L^2$.
It follows that $\delta(C')=n/2-\kappa d+o(d)$ and the intrinsic
variance divided by $d^2$ still tends to $\sigma^2$.
Here we used the projection variance identity
$\operatorname{Var}(V_K)=\operatorname{Var}(2F_K(G))-2\delta(K)$
and the PSD variance calculation in
[McCoy and Tropp](https://arxiv.org/pdf/1308.5265).
The intrinsic variance to statistical dimension ratio has a strictly
positive limit. The [intrinsic CLT](https://arxiv.org/pdf/1411.6265)
and [Crofton interlacing](https://arxiv.org/pdf/1303.6672) now yield
$P_J\to\Phi(\alpha/\sigma)$ since both bounding tails at $k,k+1$
have this limit.

For the signed sum take a background of $k$ true affine rows
$g_i g_i^\top$ and $m-k-1$ one-leg affine rows, omitting row $k$
with indices starting at zero. For $M=T,J,F$ let $p_k(M)$ be the
joint probability that the background average is at least $I/2$
in PSD order and that after inserting the independent affine row $M$
there is a PSD fit at level one. The fluxes in the question are
$a_{d,m,k}=p_k(T)-p_k(F)$ and $j_{d,m,k}=p_k(J)-p_k(F)$.
The same reference probability $p_k(F)$ cancels at each index.
When the average of the remaining affine measurements is at least
$I/2$, any nonzero PSD witness for a common level can be rescaled
to level one. Thus away from the bad backgrounds the difference is
the change in the common-level probability, which telescopes from
$P_J$ to $P_T$. For the true rows the original Gaussian points span
almost surely when $m\ge d$, so the common level is positive.
Scaling every point by $1/\sqrt d$ as in the production theorem does
not affect existence.

For a direct bound on bad backgrounds, at any fixed unit vector the
centered true affine measurement has law $\chi_1^2-1$. A centered
one-leg affine measurement is $(R/d-1)I$ plus a traceless Gaussian
with scale $\sqrt{2RR'}/d$. Clip both radii at $2d$ in the Gaussian
coefficient only. This costs $O(m e^{-c_3d})$ per background by
chi-square concentration. At any fixed unit vector the clipped,
centered measurements have moment generating functions bounded by
$\exp(C t^2)$ for $|t|\le c_4$, by conditioning on the radii.
A $1/4$-net of size $9^d$ and the exponential Markov bound give
bad probability $O(9^d e^{-c_5(m-1)}+m e^{-c_3d})$. Summing over
all replacements costs $o(1)$. This reduction is also proved in
[the Lean transfer file](../../roadmap/ellipsoid_clt_transfer.lean)
independently of the disputed lemma.

Hence, writing $a_{d,m,k}$ and $j_{d,m,k}$ for the two fluxes,
$$
 \liminf_{d\to\infty}\sum_{k=0}^{m-1}(a_{d,m,k}-j_{d,m,k})
 \ \ge\
 \Phi\left(\frac{\alpha+3\kappa/25}{\sigma}\right)
   -\Phi\left(\frac{\alpha}{\sigma}\right)>0 .
$$
In particular the single integer schedule
$m_d=\lfloor d(d+1)/4-\kappa d\rfloor$ has $\alpha=0$ and gives
the lower bound $\Phi(3\kappa/(25\sigma))-1/2\approx0.0218719205$.
This contradicts the asserted convergence to zero.
