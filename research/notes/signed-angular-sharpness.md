# From three fixed levels to an unrestricted upper bound

This is a proposed proof of sharpness. It uses the estimates in the
[fixed-level coupling](signed-angular-coupling.md), the
[comparison with the full PSD cone](signed-angular-uncapping.md) and the
[last-block upper estimate](signed-angular-last-upper.md). The disproof
of zero balance in the [original argument](signed-angular-sections.md)
is independent of this extension.

Put $p=\log d$, $r=\lfloor d p^{1000}\rfloor$, $L=r/d$ and $j=m-r$.
The first $j$ points are the pilot sample. Define
$$
 W_i=(g_i g_i^\top-I)/\sqrt2,\qquad
 a_i^\lambda=W_i+\lambda I/(d\sqrt2),\qquad
 U_\lambda=\{X\succeq0:a_i^\lambda:X=0,\ i\le j\}.
$$
Let $K_\lambda$ denote the same cone with the additional constraint
$dX\preceq10\operatorname{tr}(X)I$. Write $\delta_\lambda=\delta(U_\lambda)$,
$e=I/\sqrt d$, and $\tau_0=4\sqrt2/(3\pi)$. Set
$\kappa_J=16/(9\pi^2)$ and $\sigma^2=4/\pi^2-1/4$.
We take $m=d(d+1)/4-(\kappa_J+\alpha)d+o(d)$ at fixed $\alpha$.

We seek to show that for each fixed $\epsilon>0$,
$$
 \Pr\big\{\text{an unrestricted fit exists},\
          \delta(K_4)<r-\epsilon d\big\}\ \longrightarrow\ 0.       \tag{S1}
$$
The level $\lambda$ of a fit can depend on every row. We will use a
single linear functional of the last $r$ measurements and concavity
of its maximum on trace-normalized slices to control **all** real levels
by its values at just three deterministic ones.

## 1. Diameter without an operator cap

With probability tending to one, simultaneously for all $S\succeq0$
of Frobenius norm one satisfying the pilot equations at some
$\lambda\in[3,5]$,
$$
                 |e:S-\tau_0| < p^{-8000}.                       \tag{S2}
$$
In particular any two such directions differ by at most $L^{-3}$
in Frobenius norm. Indeed their normalized sum also satisfies equations
at a level in the same interval, by taking a trace-weighted average.
The midpoint calculation of the [diameter proof](signed-angular-diameter.md)
gives squared distance at most $16p^{-8000}/\tau_0$.

Here are the details of (S2). The bounded-loss comparison in the
diameter proof requires a small operator norm. We separate a possible
large-eigenvalue part before applying it, keeping the measurements of
that part as independent offsets. Write
$$
 \zeta=p^{-8000},\qquad \eta=p^{-20000},\qquad M=p^{200000}.
$$
All fixed powers of $p$ below are $d^{o(1)}$.
Write $S=T+B$ by putting the eigenvalues above $M/\sqrt d$ into
$T$. Then $T\succeq0$ has rank $k\le d/M^2$, $B\succeq0$ lives in
the orthogonal complement of its range, and
$\|B\|_{\rm op}\le M/\sqrt d$.

For every $k$ take a $d^{-5}$-net in Frobenius norm of orthonormal
$k$-frames and a $d^{-5}$-net of their nonnegative eigenvalue lists
of Euclidean norm at most one. Allow the empty frame. By the volume
bound, the log cardinality of the union is
$O(d^2p/M^2+p)=o(j\eta^{12})$.
Replace $T$ by a net choice on the new frame and compress $B$ to
the complement of this frame. The two changes in Frobenius norm are
$O(d^{-5})$ by expanding products, since the projector changes in
operator norm by $O(d^{-5})$. For brevity continue to write $T,B$ for
the new matrices. If (S2) fails, for some net choice one obtains $B$
in the deterministic compact set $\mathcal B$ of PSD matrices in this
complement for which
$$
 \|B\|_{\rm op}\le M/\sqrt d,\quad
 \big|\|B\|^2+\|T\|^2-1\big|\le d^{-3},\qquad
 |e:(T+B)-\tau_0|\ge\zeta/2 .
$$
Moreover on the high probability event $\max_{i\le j}\|g_i\|\le2\sqrt d$
all $|W_i:(T+B)|=O(d^{-1/2})$, including the effect of the omitted
level term. Thus the empirical mean of $\phi(x)=1-\exp(-x^2)$ on
these measurements is $O(d^{-1})$.

For a fixed net choice with nonempty $\mathcal B$, put $t=\|T\|$.
We first claim that its Gaussian width satisfies
$$
 w(\mathcal B)=\mathbb E\sup_{B\in\mathcal B} G:B
       \le d/2-c\zeta^2 d                                         \tag{S3}
$$
for an absolute $c>0$. The compression of the full Gaussian $G$
is standard on the complement, so we can use the full PSD projection
$G_+$ in the proof. For $t\ge\zeta/8$,
$\|B\|\le\sqrt{1-t^2+d^{-3}}$ gives the claim by Cauchy–Schwarz.
Otherwise $|e:B-\tau_0|\ge3\zeta/8$. As proved in the trace localization
argument for the capped cone, outside a set of probability
$\exp(-\Omega(\zeta^2 d^2))$,
$\|G_+\|\ge d/3$ and $|e:(G_+/\|G_+\|)-\tau_0|\le\zeta/8$.
Consequently $\|B-G_+/\|G_+\|\|\ge\zeta/4$ there, giving
$G:B\le\|G_+\|(1-c'\zeta^2)$ by expansion of the square.
Use $\mathbb E\|G_+\|\le d/2+O(1)$ and Cauchy–Schwarz on the
exception. This proves (S3).

Condition on the components of the sample in the net frame. The
offsets $z_i=W_i:T$ are fixed under this conditioning. Before
conditioning they are independent with second moment $t^2$ and
fourth moment at most $15t^4$, by the centered chi-square moments
in an eigenbasis. Except with probability $\exp(-\Omega(j\eta^4))$
one has, for every $J$ deleting at most $\lfloor j\eta^6\rfloor$
coordinates,
$$
                   \|z_J\|^2\ge j(t^2-C\eta).                     \tag{S4}
$$
Indeed truncate $z_i^2$ at $\eta^{-1}$, losing at most $15\eta$
in expectation, apply Hoeffding's inequality at tolerance $\eta$,
and charge $\eta^5 j$ for the deleted terms.

Replace the remaining quadratic rows by standard Gaussian rows
$\Gamma_i$ on the symmetric matrices of the complement. For each $J$
as in (S4), the Gaussian comparison with offsets gives
$$
 \mathbb E\inf_{B\in\mathcal B}\|\Gamma_J B+z_J\|
 \ \ge\ \mathbb E\inf_{B\in\mathcal B}
            \|\,\|B\|h+z_J\|-w(\mathcal B)-O(1),                 \tag{S5}
$$
where $h$ is a standard vector of length $|J|$ and $\Gamma_J B$
has entries $\Gamma_i:B$. To verify it, take the minimum over $B$
and maximum over unit $v$ of $v^\top\Gamma_J B+\xi\|B\|+v^\top z_J$
with an independent standard scalar $\xi$. Compare to
$\|B\|h^\top v+G:B+v^\top z_J$. Covariance of the first centered
process minus that of the second equals
$(1-v^\top v')(\|B\|\|B'\|-B:B')\ge0$ and vanishes within each
fixed $B$ block. Hence the first expected minimum-maximum is larger.
For finite nets this follows by interpolating the covariance of
the soft minimum of the soft maxima. Its mixed second derivatives
between distinct minimum blocks are nonnegative products of Gibbs
weights times the inverse temperature. Take the hard limits and then
dense nets by continuity and Gaussian integrability. Removing the
scalar term costs at most $2\mathbb E|\xi|$. Finally separate off
$\inf_B G:B$ to get (S5).

For $k'=|J|$ one has, uniformly for $0\le u\le2$,
$$
 \|u h+z_J\|\ge\sqrt{k'u^2+\|z_J\|^2}
     -2\big|\|h_\perp\|-\sqrt{k'}\big|-2|h_\parallel|,
$$
by resolving $h$ along $z_J$ and perpendicular to it (use any axis
if $z_J=0$). The mean cost is bounded. Since
$\|B\|^2\ge 1-t^2-d^{-3}$, the first term at $u=\|B\|$
is at least $\sqrt j(1-O(\eta))$. Thus (S3)–(S5) give a lower bound
$c''\zeta^2 d$ for the left side of (S5) for all large $d$.
The infimum is 2-Lipschitz as a function of the Gaussian array.
Concentration and a union bound over the
$\exp(O(j\eta^6\log(1/\eta)))$ choices of $J$ give, except with
probability $\exp(-\Omega(\zeta^4 d^2))$, residual norms at least
$\eta d$ for every $B,J$. If more than $\lfloor j\eta^6\rfloor$
residuals have magnitude above one, their mean loss is at least
$\phi(1)\eta^6$. Otherwise delete them and use
$\phi(x)\ge\phi(1)x^2$ on $[-1,1]$. The expected infimum of the
Gaussian mean loss is therefore at least $c_1\eta^6$.

The bounded-loss interpolation from the diameter proof now applies
conditionally. The random coordinates perpendicular to the frame are
independent standard Gaussians even after fixing the offsets. In that
proof replace the deterministic row shift by the additive scalar $z_i$
in the $i$th loss. Its first three derivatives stay bounded independently
of $z_i$. Use a Frobenius $d^{-3}$-net of $\mathcal B$ with log size
$O(d^2p)$ and inverse temperature $\beta=\eta^{-12}p$.
The net and soft minimum errors are $O(d^{-2}+\eta^{12})$.
The third derivative contraction is bounded in expectation by
$C(1+\beta^2)M^3/\sqrt d=o(\eta^6)$, since each of its three matrix
factors has operator norm at most $M/\sqrt d$.
Thus the conditional expected infimum for the true rows is at least
$c_1\eta^6/2$. Bounded differences give failure probability
$\exp(-\Omega(j\eta^{12}))$ for a lower bound $c_1\eta^6/4$.
Combining this with (S4) and taking the union over all net choices
contradicts the $O(d^{-1})$ mean loss obtained from a violation.
This proves (S2).

## 2. A common random test at three levels

Fix $0<h\le1$ independent of $d$. Use only the three levels
$\lambda=4,4-h,4+h$ in this section. Put $Z_d=(\delta(K_4)-r)/d$.
With $L_0=p^{1000}$ in the pilot estimates, $r=\lfloor dL_0\rfloor$
and $|L-L_0|<1/d$. The pilot law, the fixed-level coupling (2) and
the comparison (U1) give
$$
 \begin{aligned}
 Z_d &\Rightarrow \mathcal N(\alpha+3\kappa_J/25,\sigma^2),\\
 \delta_\lambda
   &=r+d\left(Z_d-\kappa_J(\lambda-4)^2/4+o_{\mathbb P}(1)\right).
 \end{aligned}                                                    \tag{S6}
$$
All these statements use the same pilot rows. In particular the three
cones have nonzero unit directions with high probability. On that event
choose $S_0$ by projecting $I$ on $K_4$ and normalizing, which is
well-defined since the inner product of $I$ with every nonzero PSD
matrix is positive. Else use $S_0=e$. This choice uses only the pilot.
It is measurable, for example by optimizing the continuous strictly
concave projection objective on the closed graph intersected with the
ball of radius $2\|I\|$. Maxima over closed restrictions have closed
superlevel sets by compactness, and uniqueness gives measurability of
the maximizer. We have $\|S_0\|_{\rm op}\le10/\sqrt d$. By (S2), with
high probability every unit direction of each $U_\lambda$ is within
$L^{-3}$ of $S_0$.

We verify the shifted-width hypothesis in the last-block upper estimate.
Use $R_i$ as in (U2). The polynomials in that hypothesis are
$P_2=(\sqrt2/3)R_2$ and $P_3=R_3/2$. For $|a|\le1/L$, $|b|\le5/L$
define
$$
 B(a,b)=\mathbb E_G b_{U_\lambda}(G+aP_2(G)+bP_3(G)).
$$
Convexity bounds $B(a,b)$ by the average of $B(2a,0)$ and $B(0,2b)$.
The estimate (U2) gives the upper bound
$\sqrt{\delta_\lambda}(1+O(p^{-25}/L))$. It applies to both signs
since $10/L=o(p^{-80})$. Also
$B(0,0)\ge\sqrt{\delta_\lambda-1}$ by Gaussian Poincaré and
$B(a,b)\ge2B(0,0)-B(-a,-b)$. Together these estimates prove
$B(a,b)=\sqrt{\delta_\lambda}+o(\sqrt r/L)$ uniformly on the rectangle
on events of probability tending to one, since $\delta_\lambda/r\to1$
in probability.

Use the final $r$ rows to define
$$
 t_i=W_i:S_0,\qquad \theta_i=-t_i/\|t\|,\qquad
 D=\sum_{i>j}\theta_i W_i .
$$
The zero denominator event has probability zero. Conditionally on the
pilot, $t_i$ are independent, centered and of variance one with bounded
fourth moments. Hence $\|t\|=\sqrt r+O_{\mathbb P}(1)$,
$\sum\theta_i=O_{\mathbb P}(1)$ and $D:S_0=-\|t\|$.
The last-block upper estimate (2) applies simultaneously for the
three cones by a union bound. Its deterministic shift of $W_i$ can
be removed at cost $O(\sqrt L)=o(\sqrt r/L)$ using
$|\sum\theta_i|\le\sqrt r$. Consequently
$$
 \sup_{S\in U_\lambda,\ \|S\|=1}
 \left(D:S+\frac{\lambda\, e:S}{\sqrt{2d}}\sum_{i>j}\theta_i\right)
 =\sqrt{\delta_\lambda}-\sqrt r+o_{\mathbb P}(\sqrt r/L).
                                                                    \tag{S7}
$$
Here too the explicit scalar term costs at most $O(\sqrt L)$.
The point of using one $S_0$ for all three tests is that $D$ is now
the **same** random matrix throughout.

## 3. Concavity removes the free level

For every real $\lambda$ define the extended-real maximum
$$
 f(\lambda)=\max_{X\in U_\lambda,\ e:X=1}
       \left(D:X+\frac{\lambda}{\sqrt{2d}}\sum_{i>j}\theta_i\right),
$$
with value $-\infty$ for an empty slice. The nonempty slices are compact.
The pilot constraints on that slice read $W_i:X=-\lambda/\sqrt{2d}$.
Thus the feasible pairs $(X,\lambda)$ form a convex set and the objective
is affine in the pair. Convex combinations of optimizers prove that
$f$ is concave on its interval of finiteness.

At the three fixed levels, (S2) allows each unit direction in (S7)
to be divided by $e:S=\tau_0+O(\zeta)$ to enforce $e:X=1$.
In detail, if $A$ is the supremum in (S7), the new supremum lies between
the smaller and the larger of $A/(\tau_0\pm\zeta)$, by testing a
maximizer and bounding all feasible ratios. This applies to either
sign of $A$. By (S6), $A=O_{\mathbb P}(\sqrt r/L)$. Since
$\sqrt{r+d x}-\sqrt r=(\sqrt r/L)(x/2+o(1))$ uniformly for bounded
$x$, we get
$$
 F(\lambda):=\frac{2\tau_0 L}{\sqrt r} f(\lambda)
    =Z_d-\frac{\kappa_J}{4}(\lambda-4)^2+o_{\mathbb P}(1),
       \qquad \lambda=4,\,4-h,\,4+h.                              \tag{S8}
$$
In particular both differences $c_\pm=F(4)-F(4\pm h)$ are positive
with high probability, and each equals $\kappa_J h^2/4+o_{\mathbb P}(1)$.
Outside $[4-h,4+h]$ the outer secants bound $F$ by $F(4)$.
For $0\le x\le h$ concavity gives
$F(4+x)\le F(4)+xc_-/h$ using the opposite neighbor, and
$F(4-x)\le F(4)+xc_+/h$. We conclude that
$$
 \sup_{\lambda\in\mathbb R}F(\lambda)
 \le Z_d+\kappa_J h^2/4+o_{\mathbb P}(1).                         \tag{S9}
$$

If $Y\succeq0$ solves $g_i^\top Yg_i=1$ for every row, put
$X=Y/(e:Y)$ and $\lambda=d(1-1/\operatorname{tr}Y)$.
Then $e:X=1$ and $a_i^\lambda:X=0$ on **all** rows. The last block
makes its objective exactly zero, so $F(\lambda)\ge0$.
Choose $h>0$ fixed with $\kappa_J h^2/4<\epsilon/2$. Equation (S9)
excludes a fit on $\{Z_d<-\epsilon\}$ except with probability $o(1)$.
This proves (S1). The argument uses neither a net over random
levels nor any independence between the chosen level and the sample.

## 4. The coefficient

The completion estimate in the original argument shows that
$\Pr(\text{no fit},\,Z_d\ge\epsilon)=o(1)$.
Combining it with (S1) bounds the disagreement probability between
fitting and $\{Z_d\ge0\}$ by $\Pr(|Z_d|\le\epsilon)+o(1)$.
Apply (S6) and then send $\epsilon$ to zero. This gives
$$
 \lim P_T(d,m)=\Phi\!\left(\frac{\alpha+3\kappa_J/25}{\sigma}\right).
$$
Writing the proposed center as $d(d+1)/4-\kappa_T d$ therefore gives
$$
 \boxed{\displaystyle \kappa_T=\frac{22}{25}\kappa_J=\frac{352}{225\pi^2}.}
$$
The coefficient of $d$ when expanding about $d^2/4$ is
$1/4-\kappa_T$. The two conventions have different numerical values.
