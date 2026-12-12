# Coupling the pilot dimensions at different levels

The same Gaussian points produce the same leading random fluctuation
at every fixed level in a finite list. The change in the deterministic
term is quadratic. This note proves the coupling using the one-step
estimates in [Successive sections](signed-angular-sections.md) and the
[escape estimate](signed-angular-diameter.md#escape-for-a-general-set).
The argument is on paper.

## 1. Statement

Write $p=\log d$, $n=d(d+1)/2$, $b=2\sqrt2/(3\pi)$,
$\kappa=2b^2=16/(9\pi^2)$ and $\sigma^2=4/\pi^2-1/4$. Fix
$m=n/2-(\kappa+\alpha)d+o(d)$ and
$j=m-\lfloor Ld\rfloor$ for deterministic
$p^{1000}\le L\le p^{2000}$. With independent standard Gaussian vectors
$g_i\in\mathbb R^d$, put
$$
 \begin{aligned}
 C&=\{X\succeq0:\ d\|X\|_{\rm op}\le10\operatorname{tr}X\},\\
 c_\lambda&=1-\lambda/d,\qquad
 a_i(\lambda)=(g_i g_i^\top-c_\lambda I)/\sqrt2,\\
 K_l(\lambda)&=C\cap\bigcap_{i=1}^l a_i(\lambda)^\perp,\qquad
 \delta_l(\lambda)=\mathbb E_G\|\Pi_{K_l(\lambda)}G\|^2 .
 \end{aligned}
$$
Here $G$ is an independent Frobenius-standard symmetric Gaussian matrix.
We use the Frobenius norm and inner product $A:B=\operatorname{tr}(AB)$
on symmetric matrices.

**Coupling theorem.** For any finite set $\Lambda$ of fixed real numbers
containing $4$, define
$$
 D_*(\lambda)=b^2\left[\frac{88}{25}+(\lambda-4)^2\right].
$$
On the common sample,
$$
 \max_{\lambda\in\Lambda}\max_{0\le l\le j}
 \frac1d\left|\delta_l(\lambda)-\delta_l(4)
        +\frac{2l}{d}\big(D_*(\lambda)-D_*(4)\big)\right|
 \xrightarrow{\mathbb P}0.                                      \tag{1}
$$
In particular, with $Z_d=(\delta_j(4)-Ld)/d$, jointly on this list,
$$
 \frac{\delta_j(\lambda)-Ld}{d}
    =Z_d-\frac{\kappa}{4}(\lambda-4)^2+o_{\mathbb P}(1),
 \qquad Z_d\Rightarrow\mathcal N(\alpha+3\kappa/25,\sigma^2).     \tag{2}
$$
The convergence of $Z_d$ is [the pilot law, §§6–7](signed-angular-sections.md#6-summing-the-signed-correction).
For (2) use $j/d^2\to1/4$ in (1). One can choose the list
$4,4-h,4+h$ for any fixed $h>0$ and then let $h$ decrease after
passing to the dimension limit.

The coefficient of $d$ subtracted from $n/2$ in the fixed-level
pilot calculation is therefore
$$
 \frac{D_*(\lambda)}2
 =\kappa\left[\frac{22}{25}+\frac{(\lambda-4)^2}{4}\right].
 \tag{3}
$$
Its unique minimum, at $4$, is $352/(225\pi^2)$, a gain of
$16/(75\pi^2)$ over the one-leg center per dimension.
Passing to a freely chosen level or removing the cap requires
additional arguments. Only finite lists are needed in (1).

## 2. Conditional drift at a fixed level

Write $\mathcal F_l=\sigma(g_1,\ldots,g_l)$, $D_l=n/2-l$ and
$\rho=\sqrt{\delta_l(\lambda)}/d$. With $K=K_l(\lambda)$ and a new
row $a=a_{l+1}(\lambda)$, set
$$
 Y_{l+1}(\lambda)=D_K(a)=\mathbb E_G[F_K(G)-F_{K\cap a^\perp}(G)],
 \qquad F_K(G)=\tfrac12\|\Pi_KG\|^2 .
$$
Thus $\delta_{l+1}(\lambda)=\delta_l(\lambda)-2Y_{l+1}(\lambda)$.
We first show
$$
 \sum_{l<j}\left|\mathbb E[Y_{l+1}(\lambda)\mid\mathcal F_l]
                    -\frac12-\frac{D_*(\lambda)}d\right|
       =o_{\mathbb P}(d).                                       \tag{4}
$$

Here are the changes to the [tilted row calculation](signed-angular-sections.md#3-the-tilted-row-integral).
Use the notation there, with $H=G/\sqrt d$, $X=\Pi_KG$,
$r=\|X\|/d$, $V=\sqrt d X/\|X\|$ at a nonzero projection, and
$\tau=\operatorname{tr}/d$. For $A=zV-TH$, the polynomials in
equation (6) become
$$
 \begin{aligned}
 P_\lambda&=\lambda\,\tau A/\sqrt2+
        \sqrt2\,\tau A^3/3-T^2\tau A/\sqrt2,\\
 R&=\tau A^4/2-T^2\tau A^2+T^4/4-T^2(\tau A)^2/2 .
 \end{aligned}                                                   \tag{5}
$$
Indeed the linear term of the logarithmic determinant combines with
$-c_\lambda\operatorname{tr} A/\sqrt{2d}$ to give
$\lambda\,\tau A/\sqrt{2d}$. With $x=T/\sqrt d$ and
$\Delta=(\|g\|^2-d)/\sqrt{2d}$ the other occurrences of $c_\lambda$
in the exponent are $-x^2(c_\lambda-1)^2/4$ and
$c_\lambda x^2\Delta/\sqrt{2d}$. Their contributions to the normalized
Gaussian integral are within the stated cubic error of (6), since
$|x|\le p\eta$, $\eta=1/(\sqrt d\,\rho)$, $d^{-1/2}=O(\eta)$
and the tilted first moment of $\Delta$ is $O(p^2)$ there.
The same determinant tail bound applies because the precision matrix
is unchanged and $c_\lambda$ stays bounded.

For clarity, the estimates used from §§4–6 of that argument are
unchanged in the following respects.

* The projection and trace bounds there apply to any fixed cone in $C$.
  The truncation at $T=p/\rho$ and the normalizer estimates use the same
  leading exponent. The perturbation after shifting $G$ is rank one
  plus a scalar of the same order for all the indicated levels.
  The odd term $P_\lambda$ cancels on adding both signs. For fixed $X$,
  $\mathbb E(a:X)^2=\|X\|^2+\lambda^2(\operatorname{tr}X)^2/(2d^2)$,
  and the $L^s$ bound for the shifted quadratic form is
  $O_\Lambda(s\|X\|)$ for $s\ge2$. Thus (7), (9)–(14) there apply
  with the new $P_\lambda$ and constants allowed to depend on the list.
  In particular with probability tending to one,
  $|\delta_l(\lambda)-D_l|\le dp^{70}$ for all $l\le j$.
* In the [mixed moment estimate](signed-angular-diameter.md#mixed-trace-moments-below-the-transition),
  a unit $S\in K_l(\lambda)$ satisfies
  $|a_i(4):S|\le |\lambda-4|/\sqrt{2d}$ for $i\le l$.
  Its empirical loss for the rows at 4 is $O_\Lambda(1/d)$,
  below the exclusion threshold $c p^{-6606}$ in the proof of that
  estimate. Thus the same exceptional sets are avoided, with the
  same tolerances. The bulk moment substitution remains valid.
* Near the final block the extra term in $P_\lambda(z,t/r)$ is a
  fixed multiple of $z\tau V-(t/r)\tau H$. Its coefficients are
  $O(1)$ and $O(p/(d\rho))$. These are exactly the orders already used
  for the linear terms there. The bounds on $\mathcal D$ and the
  summable remainder in (17) are consequently unchanged, with the
  limiting constant computed below.

Indeed after $T=t/r$ the bulk moments give
$$
 P_\lambda=\sqrt2 b\Big(\lambda z+\frac{32}{15}z^3
             -\frac{32}{5}z^2t+\frac{12}{5}zt^2\Big),\qquad
 R=2z^2(z-2t)^2-8b^2z^2t^2 .
$$
The monomial functional in (8) there takes $z^it^k$ to
$\mathbb E[Z^k\mathrm{He}_{i-2}(Z)]$ for $i\ge2$ and even $i+k$.
Here $Z$ is standard normal and $\mathrm{He}_j$ denotes a probabilists'
Hermite polynomial. The weights in increasing order of $i$, starting
at $2$, are $(1)$, $(1,1,0)$ and $(3,3,2,0,0)$ for total degrees
$2,4,6$. After dividing by $b^2$, the image of $R$ is $-8$, the degree-two
part of $P_\lambda^2/2$ contributes $\lambda^2$, the degree-four
part contributes $-8\lambda$, and the degree-six part contributes
$$
 2\left[\left(\frac{32}5\right)^2+
        2\frac{32}{15}\frac{12}5\right]
 -6\frac{32}5\frac{12}5+3\left(\frac{12}5\right)^2
 =\frac{688}{25}.
$$
Their sum is $(\lambda-4)^2+88/25$.

For an independent standard Gaussian row $a_0$ the corresponding
mean of $D_K(a_0)$ is $(1-v_0(K))/2$ by the intrinsic-volume recursion
in [§7](signed-angular-sections.md#7-recovering-the-distribution).
Indeed the positive indices shift down one, and
$\delta(K)=\sum_s s v_s(K)$. The probability $v_0(K)$ is negligible
on the width event by Gaussian concentration. Applying (9) there
to the identity test adds $d^{-1}\mathbb E_G[\mathbf 1_E\mathcal D]$
to that Gaussian mean. Its total error is $o(d)$ by (17), and that
same estimate bounds the sum of the absolute errors from replacing
the conditional integrals by $D_*(\lambda)$, after division by $d$.
This proves (4).

## 3. Closeness of the coupled projections

For the martingale comparison it suffices to work on the smaller range
$$
 \mathcal I=\{l:\ d^2p^{-10}\le l\le d^2/4-d^2p^{-10}\}.
$$
Set $h_l=\sqrt{1-4l/d^2}$ there, so $h_l\ge2p^{-5}$.
Except on histories of probability tending to zero, uniformly over
$l\in\mathcal I$ with $l<j$, we have
$$
 \|X_\lambda(G)-X_4(G)\|\le d p^{-295},
 \qquad X_\lambda(G)=\Pi_{K_l(\lambda)}G.                        \tag{6}
$$

with negligible conditional failure probability over $G$, meaning
smaller than every fixed inverse power of $d$.

To see this, use the exceptional set of directions
$\mathcal B(G)$ in the [width argument](signed-angular-diameter.md#width-of-the-exceptional-directions).
It excludes in particular any unit $S\in C$ with
$G:S\ge dh_l/2+dp^{-600}$ whose empirical loss for the first
$l$ rows at level 4 is below $c p^{-6606}$.
The joint failure probability is exponentially small in $d$.
Markov's inequality and a union bound over $l$ give the corresponding
conditional assertion except on a set of histories of probability
tending to zero. The width estimates above and Gaussian concentration
give, for each $\lambda$,
$$
 \big|\|X_\lambda(G)\|-dh_l/2\big|
 \le O(p^{76})
$$
with negligible conditional error, since
$|\delta_l(\lambda)-(dh_l/2)^2|\le dp^{70}+d/4$.

Let $S_\lambda=X_\lambda/\|X_\lambda\|$ for these nonzero projections
and $U=(S_\lambda+S_4)/2$. Positivity gives $\|U\|\ge1/\sqrt2$.
Thus $U/\|U\|\in C$ still has loss $O_\Lambda(1/d)$ at level 4.
Since $G:S_\lambda=\|X_\lambda\|$, the exceptional-set bound implies
$$
 dh_l/2-O(p^{76})\le G:U
   \le \|U\|(dh_l/2+dp^{-600}).
$$
Consequently $\|S_\lambda-S_4\|^2=4(1-\|U\|^2)=O(p^{-595})$.
Multiplying back by the lengths proves (6).

## 4. Coupling the next loss

Fix a history satisfying the conditional estimates of §3 and the width
bounds at the current $l\in\mathcal I$. In this section all expectations
condition on this history. Let $g=g_{l+1}$, $a_\lambda=a_{l+1}(\lambda)$
and $T_*=4p/h_l\le2p^6$. This is at least $p/\rho$ for all the levels
for large $d$, and is $O(p/\rho)$. For $s=\pm1$ write
$$
 w_\lambda=\exp\left(-sT a_\lambda:G/d
                   -T^2\|a_\lambda\|^2/(2d^2)\right),\qquad
 B_\lambda=(s a_\lambda:X_\lambda(G)/d)_+ .
$$
The loss $Y_{l+1}(\lambda)$ truncated to the minimum over
$[-T_*,T_*]$ in the variational formula is exactly
$$
 \sum_{s=\pm1}\int_0^{T_*}\mathbb E_G[w_\lambda B_\lambda]\,dT.   \tag{7}
$$
The omitted nonnegative part has negligible mean over $g$ by the
[truncation estimate](signed-angular-sections.md#4-consequences-for-one-step).
It is at most $\delta_l(\lambda)/2\le n/2$, so its fourth moment is
negligible too. Convexity bounds the truncated loss in the original
variables by $T_*\mathbb E_G|a_\lambda:X_\lambda(G)|/d$.
The fourth moment bound for a fixed quadratic form and Minkowski's
inequality therefore give
$$
 \|Y_{l+1}(\lambda)\|_{L^4(g)}\le C_\Lambda p .                  \tag{8}
$$

We compare (7) inside the integrals. Restrict to $\|g\|^2\le2d$
and to matrices $G$ satisfying
$$
 \begin{gathered}
 \|G\|\le2d,\quad \|H\|_{\rm op}\le6,\quad
 |\operatorname{tr}G|\le p^2\sqrt d,\quad
 |\tau H^2-n/d^2|\le p^8/d,\\
 \max_{\lambda\in\Lambda}\|X_\lambda(G)-X_4(G)\|
       \le d p^{-290}.
 \end{gathered}                                                   \tag{9}
$$
The discarded integrals have negligible expectation. In fact for
each sign and level the measure $w_\lambda\,d\mathbb P_G\,d\mathbb P_g$
is the law of $(G_0-sTa_\lambda/d,g)$ with $G_0$ an independent
standard Gaussian matrix. With negligible exception
$\|g\|^2\le 2d$, so the displacement is $O(p^6)$ in Frobenius norm.
At $G_0$ use (6), the usual operator bound, and
$|\operatorname{tr}G_0|\le p\sqrt d$,
$|\|G_0\|^2-n|\le Cpd$ from Gaussian and chi-square tails.
The explicit trace
$\operatorname{tr}a_\lambda=(\|g\|^2-d+\lambda)/\sqrt2$
bounds the change in trace by $O(p^6)$. The squared norm changes by
$O(dp^6)$, and each projection changes by at most $O(p^6)$ by
nonexpansiveness. Thus (9) holds after the shift. Polynomial second
moments of $B_\lambda$ under this law and Cauchy–Schwarz justify
the discard uniformly in $s,T$.

For fixed $G$ in (9) we claim the bound, for every symmetric $U$,
$$
 \mathbb E_g[w_\lambda|a_\lambda:U|]
       \le C_\Lambda(1+T)\|U\|,\qquad
 \mathbb E_g w_\lambda\le C_\Lambda.                            \tag{10}
$$
To prove it, put $x=T/\sqrt d$ and
$M=I+s\sqrt{2/d}\,T H+x^2I$. In the real Gaussian integral of
[§3 of Successive sections](signed-angular-sections.md#3-the-tilted-row-integral)
take $A=-sTH$. Completing the square in $\Delta$ bounds the residual
exponential by $\exp(x^2/2+c_\lambda^2 x^2/(4d))$. The remaining
measure is Gaussian with covariance $\Sigma=M^{-1}$, multiplied by
the exponential of
$$
 -nx^2/(2d)+dx^2/2+c_\lambda sT\operatorname{tr}H/\sqrt{2d}
     -\tfrac12\operatorname{tr}\log M .
$$
Expansion to second order in $M-I$ gives
$$
 (c_\lambda-1)sT\operatorname{tr}H/\sqrt{2d}
 +\frac{T^2}2(\tau H^2-n/d^2)+O((1+T)^3/\sqrt d)=o(1)
$$
uniformly by (9) and $T\le2p^6$. Indeed
$\|M-I\|_{\rm op}=O(T/\sqrt d)$, controlling the trace remainder.
We have $\|\Sigma\|_{\rm op}\le2$ and
$\|\Sigma-c_\lambda I\|\le C_\Lambda(1+T)$.
Under this Gaussian the mean of $a_\lambda:U$ is
$(\Sigma-c_\lambda I):U/\sqrt2$ and the variance is
$\|\Sigma^{1/2}U\Sigma^{1/2}\|^2$. This proves (10).

On the restriction above,
$$
 |\log w_\lambda-\log w_4|\le C_\Lambda(Tp^2+T^2)d^{-3/2},
$$
using $a_\lambda-a_4=(\lambda-4)I/(d\sqrt2)$ and
$\big|\|a_\lambda\|^2-\|a_4\|^2\big|=O_\Lambda(\sqrt d)$.
Also
$$
 |B_\lambda-B_4|
 \le |a_\lambda:(X_\lambda-X_4)|/d
       +\|a_\lambda-a_4\|\|X_4\|/d.
$$
Apply (10) with $U=X_\lambda-X_4$ and then with $U=X_4$,
using $\|X_4\|\le2d$. The expectation over $g$ of
$|w_\lambda B_\lambda-w_4 B_4|$ on the restriction is at most
$$
 C_\Lambda(1+T)\left[p^{-290}+d^{-1/2}+p^{12}d^{-3/2}\right].
$$
After integrating over $G,T$ and summing the two signs, (7) gives
$\mathbb E_g|Y_{l+1}(\lambda)-Y_{l+1}(4)|=O_\Lambda(p^{-270})$.
By (8) and Hölder interpolation,
$$
 \mathbb E_g |Y_{l+1}(\lambda)-Y_{l+1}(4)|^2
       =O_\Lambda(p^{-170}) .                                   \tag{11}
$$
In particular the conditional second moments of these differences
tend to zero uniformly on the indicated histories.

## 5. Summation

Let $U_{l+1}=Y_{l+1}(\lambda)-Y_{l+1}(4)$.
Use an $\mathcal F_l$-measurable indicator $I_l$ that the width
bounds of §2 hold at $l$ and, if $l\in\mathcal I$, the conditional
exceptional-set estimate in §3 holds there. For the latter one can
require conditional failure probability at most $\exp(-c d)$ for a
sufficiently small fixed $c>0$. All other conditional tails in §3
follow from the width bounds by concentration. We have
$\Pr(\min_{l<j} I_l=1)\to1$.
The martingale with differences
$$
 I_l\left(U_{l+1}-\mathbb E[U_{l+1}\mid\mathcal F_l]\right)
$$
has terminal second moment $o(d^2)$. Indeed (11) handles
$\mathcal I$. There are only $O(d^2p^{-10})$ indices outside it,
each contributing $O_\Lambda(p^2)$ by (7) of
[Successive sections](signed-angular-sections.md#4-consequences-for-one-step).
By Doob's inequality the maximum absolute partial sum is
$o_{\mathbb P}(d)$. The indicators can thus be removed in probability.

Now apply (4) at $\lambda$ and 4. Their accumulated conditional
means differ by $l(D_*(\lambda)-D_*(4))/d+o_{\mathbb P}(d)$ uniformly
in $l\le j$. The initial cones coincide, and the dimension changes
by minus twice the loss. This gives (1), simultaneously for the
finite list by a union bound.
