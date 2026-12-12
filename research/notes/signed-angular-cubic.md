# The cubic angular correction at the Gaussian endpoint

Let $p_d(a)$ be the probability of a common level on a nonzero PSD
matrix for the independent affine rows
$$
 \frac{R_i}{d}\left[I+b_F
  \left(\sqrt{1-a^2}\,H_i+aQ_i\right)\right],\qquad
 b_F=\sqrt{\frac{2d}{d+2}},\qquad
 Q_i=\sqrt{\frac{d(d+2)}2}\left(u_i u_i^\top-\frac Id\right).
$$
Here $R_i\sim\chi^2_d$, $u_i$ is uniform on the unit sphere, and $H_i$
is standard Gaussian in the traceless symmetric space $V$ with the
Frobenius inner product. All draws are independent. Thus $p_d(0)=P_F$
and $p_d(1)=P_T$ in the [three measurement models](signed-angular-ghost-balance.pdf).

Write $D=\dim V=d(d+1)/2-1$, $k=m-1$, $e=I/\sqrt d$, $A^0=A-(A:e)e$,
$\kappa=16/(9\pi^2)$ and $\sigma^2=4/\pi^2-1/4$. Assume
$m=d(d+1)/4-(\kappa+\alpha)d+o(d)$. Denote the standard normal density
and CDF by $\phi,\Phi$.

**Result.** The first two derivatives of $p_d$ at zero vanish. The
third derivative, including the optimization over the PSD witness, satisfies
$$
 \boxed{\displaystyle
 \lim_{d\to\infty}\frac{p_d'''(0)}{6}
 =\frac{32\kappa^2}{5\sigma}\,\phi\left(\frac{\alpha-\kappa}{\sigma}\right).}
 \tag{1}
$$
The ghost correction satisfies
$$
 \lim_{d\to\infty}(P_J-P_F)
 =\Phi\left(\frac{\alpha}{\sigma}\right)
  -\Phi\left(\frac{\alpha-\kappa}{\sigma}\right).                 \tag{2}
$$
These formulas concern different quantities. In particular, at
$\alpha=\kappa$ the cubic term strictly exceeds the whole ghost correction.
Section 6 gives the resulting constraint on any proof by interpolation.
The argument is on paper.

## 1. A common Gaussian crossing

Normalize $e:X=1$, so $\operatorname{tr}X=\sqrt d$. Set
$w_i=d/R_i$, $p=w/\|w\|$, $P=I-pp^\top$, and
$$
 r=\sqrt d\,\|P\mathbf 1\|/b_F,\qquad v=-P\mathbf 1/\|P\mathbf 1\|.
$$
Condition on the radii. The common level is eliminated by projection onto
$p^\perp$. At $a=0$, in an orthonormal row basis beginning with $p,v$,
the first row is unused. Relabel the remaining independent Gaussian rows
$H_1,\ldots,H_k$. For $z\in\mathbb R^k$ let
$$
 f_z(H)=\mathbf1\{\exists X\succeq0,\ e:X=1,\ H_j:X=z_j\ (1\le j\le k)\},
 \qquad G(z)=\mathbb E f_z(H).
$$
The event is closed by compactness of the trace slice. Rotating the rows
shows that $G(z)=g(\|z\|)$, where
$$
 M=\max\{H_1:X\mid X\succeq0,\ e:X=1,\ H_j:X=0\ (2\le j\le k)\},
 \qquad g(s)=\Pr(M\ge s).
$$
Indeed, $e$ is feasible at zero and the attainable first coordinates
form an interval. In particular $P_F=\mathbb E g(r)$.

For all sufficiently large $d$, $k<D$. Write $H_1=LB$, where
$L\sim\chi_D$ is independent of the direction $B$ and the remaining
rows. We have $M=LN$, where $N$ is the maximum with $B$ replacing $H_1$.
It is positive almost surely since $B$ has nonzero projection on the
homogeneous kernel and $e$ is positive definite.
With $\ell_D$ the $\chi_D$ density, for $s>0$,
$$
 h(s)=-g'(s)=\mathbb E[\ell_D(s/N)/N],\qquad
 \sup_{s>0}s h(s)=O(d),\qquad \sup_{s>0}s^2|g''(s)|=O(d^2).     \tag{3}
$$
Indeed $x\ell_D(x)$ has maximum $O(\sqrt D)$ at $\sqrt D$ by Stirling,
and its ratio to this maximum is at most $\exp(-(x-\sqrt D)^2/2)$
by log concavity with second derivative at most $-1$ for its logarithm.
Use $x^2\ell_D'(x)=(D-1-x^2)x\ell_D(x)$. These bounds also justify the
differentiations locally on $(0,\infty)$.

## 2. Trace loads and calibration

For $J$ and the auxiliary rows $U_i=(R_i/d)(I+\sqrt2 H_i)$ put
$$
 T_i=(R_i-d)/\sqrt{2d},\qquad
 W_i^J=\frac{d^2}{R_iR_i'},\quad W_i^U=\frac{d^2}{R_i^2},\qquad
 S_A=\min_b\sum_i W_i^A(T_i-b)^2.
$$
Here $R_i'$ are independent copies. Subtract $I$ from every row, divide
by $\sqrt2$, then divide each equation by its Gaussian coefficient and
project off the vector of reciprocal coefficients. The squared length of
the remaining right-hand side is $S_A$. Thus $P_A=\mathbb E g(\sqrt{S_A})$
for both laws, and $r^2=(1+2/d)S_U$.

Tilting the law by $R^{-j}$ changes its degrees of freedom to $d-2j$.
The population weighted centers are $b_J=-\sqrt{2/d}$ and
$b_U=-2\sqrt{2/d}$. For $Z_A=W^A(T-b_A)^2$ we get
$$
 \mathbb E Z_J=\mathbb E Z_U=d/(d-2),\qquad
 \|Z_J-Z_U\|_2=O(d^{-1/2}).
$$
Indeed $\mathbb E W^J=d^2/(d-2)^2$ and
$\mathbb E W^U=d^2/[(d-2)(d-4)]$ multiply tilted variances $(d-2)/d$
and $(d-4)/d$. The norm estimate follows by Hölder from bounded
fixed moments of $T$ and $\|d/R-1\|_q=O_q(d^{-1/2})$. For the latter
write $d/R-1=(1-R/d)d/R$ and use the inverse gamma moments.
Each $Z_A$ converges in law to $\chi_1^2$ with uniformly bounded fixed
moments for large $d$. With bars denoting sample means,
$$
 S_A=\sum_i Z_{A,i}-m\,\overline{W^A(T-b_A)}^{\,2}/\overline{W^A}.
$$
The subtracted term is $O_{\mathbb P}(1)$ by the variance bound and
$\overline{W^A}\to1$. Under this coupling $S_J-S_U=O_{\mathbb P}(\sqrt d)$
by independence across rows and equality of the two means. In particular
$$
 r-\sqrt{S_J}\ \xrightarrow{\mathbb P}\ 1/2,\qquad
 r-\sqrt k\ \Rightarrow\ \mathcal N(1,1/2).                      \tag{4}
$$
The second assertion follows by the triangular array CLT for $Z_U$,
whose variance tends to 2, followed by expanding the square root.
The mean of $(1+2/d)Z_U$ is $(d+2)/(d-2)$.

For completeness, calibrate $g$ by stretching the trace axis of the PSD
cone by $1+t/d$, for fixed real $t$. Write $C_t$ for this cone and
$\chi_k$ for an independent chi variable. A Haar subspace of codimension
$k$ meets $C_t$ nontrivially with probability
$\mathbb E g((1+t/d)\chi_k)$, by rotating the $k$ Gaussian trace
coordinates onto the negative first axis.

Here are the needed estimates of the statistical dimension and intrinsic
volume variance, with $n=D+1$. For a standard Gaussian symmetric $Z$
write $Z=Z_+-Z_-$ for the positive and negative parts and
$F_t=\|\Pi_{C_t}Z\|_F^2$. Then
$$
 F_t-F_0=-\frac{2t}{d}(Z_+:e)(Z_-:e)+O_t(d^{-2}\|Z\|_F^2).
$$
In fact write $T=I+(t/d)e\otimes e$ and maximize
$2 Z:TY-\|TY\|_F^2$ over $Y\succeq0$. At $Z_+$ the first variation
for $T=I$ is nonpositive along every feasible displacement. Changing
$T$ perturbs its gradient there by $O_t(\|Z\|_F/d)$ and the quadratic
loss is at least $\|Y-Z_+\|_F^2/4$ for large $d$. Completing the square
bounds the additional gain. The semicircle law at variance $1/2$ gives
$(Z_\pm:e)/d\to b=2\sqrt2/(3\pi)$ in every fixed $L^q$, by the
Frobenius moment bounds. Thus $(F_t-F_0)/d\to-2tb^2=-\kappa t$ in $L^2$.
By self-duality, the projection variance identity and the PSD variance
calculation in [McCoy and Tropp, Propositions 4.3–4.4 and §6.2](https://arxiv.org/pdf/1308.5265),
$$
 \delta(C_t)=n/2-\kappa td+o(d),\qquad
 \operatorname{Var}(V_{C_t})/d^2\to\sigma^2.
$$
Indeed $\operatorname{Var}(V_C)=\operatorname{Var}(\|\Pi_C Z\|_F^2)-2\delta(C)$
and the centered projection energies for $C_t,C_0$ differ by $o_{L^2}(d)$.

The variance divided by the statistical dimension has a positive limit.
Apply [Goldstein, Nourdin and Peccati, Theorem 1.1](https://arxiv.org/pdf/1411.6265)
and the [Crofton and interlacing formulas of Amelunxen, Lotz, McCoy and Tropp](https://arxiv.org/pdf/1303.6672).
The two bounding intrinsic volume tails at $k$ and $k+1$ have the same limit, so
$$
 \mathbb E g((1+t/d)\chi_k)\to
 \Phi((\alpha+\kappa-\kappa t)/\sigma).
$$
This also implies $M/d\to1/2$ in probability by taking $t$ arbitrarily
large of either sign and using $\chi_k/d\to1/2$.

Let $E_d=\{d/3\le r\le2d/3\}$ and $B_d(s)=\mathbb E[\mathbf1_{E_d}g(r-s)]$
for bounded $s$ and large $d$. The variables $r-s-\sqrt k$ and
$(1+(2-2s)/d)\chi_k-\sqrt k$ converge to the same continuous law
by (4), so their Kolmogorov distance tends to zero. Testing against the
monotone $g$ gives
$$
 B_d(s)\to \Phi((\alpha-\kappa+2\kappa s)/\sigma).
$$
Since (3) bounds $B_d''$ uniformly on each fixed compact interval,
difference quotients give
$$
 \mathbb E[\mathbf1_{E_d} h(r)]=B_d'(0)\to
 (2\kappa/\sigma)\phi((\alpha-\kappa)/\sigma).                    \tag{5}
$$
Finally $P_J=B_d(1/2)+o(1)$ by (3)–(4) and boundedness of $g$,
which proves (2).

## 3. Differentiating the angular law

Let $\beta_d=2\sqrt{2d(d+2)}/(d+4)$. The spherical moments give
$\mathbb E Q=0$, $\operatorname{Cov}(Q)=I_V$, and
$\mathbb E(Q:A)^3=\beta_d\operatorname{tr}(A^3)$ for $A\in V$.
For example, diagonalize $A$ and divide the Gaussian quadratic form's
third moment $8\operatorname{tr}(A^3)$ by $\mathbb E R^3=d(d+2)(d+4)$
before including the normalization of $Q$.

In fixed dimension the density of $\sqrt{1-a^2}H+aQ$ is smooth in
$a$ around zero in $L^1$, by the boundedness of $Q$ and Gaussian tails.
The first two derivatives vanish by moment matching. The third derivative
divided by the standard Gaussian density at $H$ is
$\beta_d\operatorname{tr}(H^3)$. Indeed the third Hermite polynomial
contracted with $\mathbb E Q^{\otimes3}$ gives
$\mathbb E_Q[(Q:H)^3-3\|Q\|^2(Q:H)]$, and $\|Q\|^2=D$.
Consequently the product law contributes a sum over rows without mixed
terms. This differentiates the probability for a bounded measurable test,
including the optimizer event.

For $z=r e_1$, where $e_1$ is the first coordinate vector in row space,
put
$$
 T_{abc}(z)=\mathbb E[f_z\,\operatorname{tr}(H_aH_bH_c)],\qquad
 U(r)=T_{111}(z),\qquad V_2(r)=T_{122}(z).
$$
The tensor is symmetric by cyclicity and transposition. Row reflections
and permutations fixing $e_1$ leave only $U,V_2$ and copies of $V_2$.
The unused Gaussian row along $p$ gives zero, since its mean is zero,
its mean square is scalar, and the other rows are traceless. Rotating back
to the original coordinates gives the conditional third derivative
$$
 \beta_d\left[A_d U(r)+3C_d V_2(r)\right],\quad
 A_d=\sum_i v_i^3,\qquad C_d=\sum_i v_i(1-p_i^2-v_i^2).         \tag{6}
$$

**Congruence identity.** For $r>0$,
$$
 U(r)+(k-1)V_2(r)=\frac{(D-k-r^2)g'(r)-r g''(r)}{\sqrt d}.       \tag{7}
$$
To verify this, regard $f_z$ as the indicator that the common kernel
of $H_a-z_a e$ meets the PSD cone nontrivially. All derivatives of the
indicator below may be taken in distributions in $(H,z)$. Adding
$t$ times row $b$ to row $a$ and differentiating the invariance gives,
after Gaussian integration by parts,
$$
 \mathbb E[f_z(H_b:H_a-D\delta_{ab})]=-z_b\partial_a G(z).
 \tag{8}
$$
For $P_0\in V$ use simultaneous congruence by $I+tP_0/2$. Its velocity is
$$
 \dot H_a=J_{P_0}H_a-z_aP_0/\sqrt d,\qquad
 \dot z_a=-H_a:P_0/\sqrt d,\qquad
 J_{P_0}H=((P_0H+HP_0)/2)^0.
$$
Multiply the invariance derivative by $H_b:P_0$ and sum over a
Frobenius orthonormal basis of $P_0$ in $V$. The divergence of $J_{P_0}$
is zero since its trace is a conjugation-invariant linear functional of
$P_0$. Also $\sum_{P_0}P_0:J_{P_0}H=0$ since $\sum_{P_0}P_0^2$ is scalar.
The Gaussian integration by parts in $H$ therefore gives
$$
 0=\sum_a T_{baa}
 -\frac1{\sqrt d}\sum_a z_a\mathbb E[f_z(H_b:H_a-D\delta_{ab})]
 -\frac1{\sqrt d}\sum_a\partial_a\mathbb E[f_z(H_b:H_a)].
$$
These integrations can first use compact cutoffs in $H$ and then remove
them by Gaussian decay. Substitute (8) and use $b=1$, $z=r e_1$ to obtain
(7). Pointwise evaluation away from zero is valid by continuity.
For fixed $z$ rotated to the first axis, $M=r$ has probability zero.
If $M>r$, interpolating with $e$ gives a positive definite witness and
the full row rank on $V$ allows small perturbations of $z$. If $M<r$,
compactness gives an open neighborhood of infeasibility. Dominated
convergence now applies to all polynomial moments above.

## 4. The optimizing Gaussian matrix

Let $X_*$ maximize the objective defining $M$. Conditional on the
homogeneous rows the support function is Lipschitz and differentiable
almost everywhere in $H_1$. Its gradient is $X_*^0$ there, which also
gives uniqueness because the trace is fixed. We claim
$$
 d^{-3/2}(H_1^2)^0:X_*\ \longrightarrow\ c=3\kappa/5
 \quad\text{in } L^1.                                          \tag{9}
$$

Write $A=H_1$. Choose deterministic $r_d/d\to1/2$ with
$\Pr(M\ge r_d)\to1$ as allowed by Section 2. A witness attaining at
least $r_d>0$ can be written $X=(Y+qe)/q$, with $Y\in V$ of Frobenius
norm one, $q=1/\|X^0\|_F>0$, and
$$
 Y+qe\succeq0,\qquad A:Y\ge r_d q,\qquad H_j:Y=0\quad(2\le j\le k).
 \tag{10}
$$
Given $A$, consider the subset of unit $Y$ obeying the first two
conditions for some $q\ge0$ and
$$
 \left|d^{-3/2}(A^2)^0:Y-cq\right|\ge\epsilon q.
$$
Call it $K_A$. The conditions imply $0<q\le\|A\|_F/r_d$ because a
traceless PSD matrix of unit norm is impossible. Thus $K_A$ is compact
when nonempty. We bound its Gaussian width for fixed $\epsilon>0$.

Take an independent standard $G_0\in V$. Uniformly on bounded intervals
of $q$, the semicircle law and nonexpansiveness of PSD projection give
$$
 \frac{\|(G_0+qA)_+\|_F}{d}=\frac{\sqrt{1+q^2}}{2}+o_{\mathbb P}(1),
 \qquad
 \frac{e:(G_0+qA)_+}{d}=b\sqrt{1+q^2}+o_{\mathbb P}(1).
$$
Indeed use finite grids, since both left sides are Lipschitz in $q$
with constant at most $\|A\|_F/d$. Removing a Gaussian trace coordinate
has vanishing effect at this scale. For candidate $Y,q$,
$$
 G_0:Y+r_d q^2
 \le (G_0+qA):(Y+qe)
 \le \|(G_0+qA)_+\|_F\sqrt{1+q^2}.
$$
Hence $G_0:Y/d\le1/2+o_{\mathbb P}(1)$ uniformly. Attaining
$1/2-o(1)$ on typical data forces
$$
 Y+qe=(2/d)(G_0+qA)_++o_F(1)
$$
by expanding the squared distance and using the lower bound on the
inner product with the positive part. Taking the trace coordinate forces
$q\to q_0$ where $q_0/\sqrt{1+q_0^2}=2b$.

For $W=(G_0+q_0A)/\sqrt{1+q_0^2}$ write
$A=(q_0W+G')/\sqrt{1+q_0^2}$ with $G'$ standard on $V$ independent
of $W$. Then
$$
 \frac{(A^2)^0:W_+}{d^{5/2}}
 \ \xrightarrow{\mathbb P}\
 \frac{q_0^2}{1+q_0^2}\left(\frac{4b}{5}-\frac b2\right).
$$
The two constants inside parentheses follow from the semicircle moments
$\int x_+^3\,d\mu=4b/5$, $\int x^2\,d\mu=1/2$ and $\int x_+\,d\mu=b$
for the density $\sqrt{2-x^2}/\pi$ on $[-\sqrt2,\sqrt2]$.
The terms linear in $G'$ and the centered square of $G'$ have mean zero
conditionally on $W$. Their variances averaged over $W$ are $O(d^3)$
by Gaussian Poincaré, since their gradients in $G'$ have norm bounded by
$C(\|W\|_{\rm op}+\|G'\|_{\rm op})\|W_+\|_F$.
Here and below Gaussian operator norms divided by $\sqrt d$ have bounded
fixed moments, as follows from a $1/4$-net of the unit sphere.

Since $\|(A^2)^0\|_F=O_{\mathbb P}(d^{3/2})$, near equality would give
$$
 \frac{(A^2)^0:Y}{d^{3/2}q}
 \ \longrightarrow\ \frac{2q_0}{\sqrt{1+q_0^2}}\frac{3b}{10}
 =\frac{6b^2}{5}=c.
$$
This contradicts membership in $K_A$. More explicitly, restrict to
events of probability tending to one where the uniform errors and the
mixed moment error are bounded by deterministic numbers tending to zero,
$\|A\|_F/d\le1$ and $\|A\|_{\rm op}/\sqrt d$ is bounded by a sufficiently
large constant. If there were no fixed gap on these events, choose a
subsequence of data and candidates approaching $1/2$. Compactness of
$q$ and the preceding calculation give the contradiction. Consequently
the supremum over $K_A$, taken as zero when empty, is at most
$(1/2-\eta)d$ with probability tending to one, for some $\eta>0$.

The supremum divided by $d$ is dominated in absolute value by
$\|G_0\|_F/d$, bounded in $L^2$. Taking conditional expectation of the
positive excess over $1/2-\eta$ shows that the conditional width is
at most $(1/2-\eta/2)d$ with probability tending to one over $A$.
The homogeneous Gaussian rows are independent of $A$ and
$\sqrt{k-1}/d\to1/2$. By [Gordon's escape bound, in Tropp, Proposition 3.3](https://tropp.caltech.edu/books/Tro14-Convex-Recovery-v3.pdf),
applied to the cone over $K_A$, with high probability no member lies
in their common kernel. This proves convergence in probability in (9).

For uniform integrability, discard the objective inequality in (10).
If $q\le\tau$ and $Y+qe\succeq0$ then
$\|Y\|_*\le2\tau\sqrt d$ by the triangle inequality for the nuclear
norm. The width of this subset of the unit sphere is at most
$2\tau\sqrt d\,\mathbb E\|G_0\|_{\rm op}\le C\tau d$. Choose fixed small
$\tau$. The same escape bound excludes such directions from the kernel
with failure probability $\exp(-\Omega(d^2))$. Outside this exception,
every trace-normalized PSD witness for the homogeneous rows has
$\|X\|_F\le\sqrt{1+\tau^{-2}}$. On the exception use $\|X\|_F\le\sqrt d$.
Together with the Gaussian moment bounds this proves (9).

## 5. Combining the derivatives

For the Gaussian vector field $(H_1^2)^0$ the ordinary divergence in $V$
vanishes, by the same basis sum as in Section 3. Its inner product with
$H_1$ is $\operatorname{tr}(H_1^3)$. Integration by parts gives
$$
 U(s)=\mathbb E[\delta(M-s)(H_1^2)^0:X_*].
$$
Precisely, test both sides with $\psi\in C_c^\infty(0,\infty)$ and use
the Lipschitz function $\int_0^M\psi(s)\,ds$. The gradient of $M$ is
$X_*^0$ almost everywhere. Since $X_*$ is independent of $L$ in the
representation $H_1=LB$, this says, for $W_*=d^{-3/2}(B^2)^0:X_*$,
$$
 U(s)/d^{3/2}=\mathbb E[\ell_D(s/N)(s/N)^2 W_*/N].
$$
Both sides are continuous on $(0,\infty)$ by the chi density bounds.
By conditioning (9) on $B,H_2,\ldots,H_k$, $D W_*\to c$ in $L^1$.
For $d/4\le s\le d$, the bound used for (3) gives
$$
 \sup_{x>0}\frac{x^3\ell_D(x)}{sD}=O(1),\qquad
 \sup_{x>0}\frac{x\ell_D(x)}s\left|x^2/D-1\right|=o(1).
$$
Therefore, uniformly in this interval,
$$
 U(s)/d^{3/2}=c h(s)+o(1).                                      \tag{11}
$$

For the row coefficients let $\rho$ be the sample standard deviation
of $w$ (divisor $m$) divided by $\bar w$. Write $w_i=\bar w(1+\rho x_i)$
with $\bar x=0$, $\overline{x^2}=1$. Then
$$
 v_i=\frac{x_i-\rho}{\sqrt{m(1+\rho^2)}},\qquad
 A_d=\frac{\overline{x^3}-3\rho-\rho^3}{\sqrt m(1+\rho^2)^{3/2}},
 \qquad \sum_i v_i=-\frac{\sqrt m\,\rho}{\sqrt{1+\rho^2}}.
$$
The coefficient of variation and skewness of $w$ in the population
are $\sqrt{2/(d-4)}$ and $4\sqrt{2(d-4)}/(d-6)$ by the inverse gamma
moments. In the sample $\rho$ differs from the former by
$O_{L^q}(d^{-3/2})$ and $\overline{x^3}$ from the latter by
$O_{L^q}(d^{-1})$ for each fixed $q$. To see this, standardize by the
population mean and standard deviation. The first three empirical
moments in those units have errors $O_{L^q}(m^{-1/2})$ by expanding
even moments of sums, using the fixed moment bounds from Section 2.
When the errors are smaller than a fixed small constant, the relative
coefficient of variation and the skewness are smooth functions of these
moments with uniformly bounded derivatives. The exceptional probability
decays faster than any fixed inverse power by taking sufficiently high
moments. There use $\rho\le\sqrt m$ by positivity and
$|\overline{x^3}|\le\sqrt m$. Since $|\sum_i v_i p_i^2|\le1$,
$$
 d^{3/2} A_d\to 2\sqrt2,\qquad C_d/\sqrt d\to-1/\sqrt2
 \quad\text{in }L^2.
$$

The complement of $E_d$ also has probability smaller than any fixed
inverse power, by $r=\sqrt{dm}\,\rho/(b_F\sqrt{1+\rho^2})$.
On this exception the conditional derivative is bounded by
$\beta_d m\,\mathbb E|\operatorname{tr}(H_1^3)|$, of polynomial size.
On $E_d$, (3) and $r/d\to1/2$ show that the right side of (7) divided
by $d^{3/2}$ tends to zero in $L^2$ after restriction to $E_d$.
Indeed $(D-k-r^2)/d^2\to0$ and $h,g''$ are uniformly bounded there.
Substitute (7) in (6). The effective coefficient
$d^{3/2}(A_d-3C_d/(k-1))$ tends in $L^2$ to $8\sqrt2$.
Since $\beta_d\to2\sqrt2$, (11) and (5) give
$$
 p_d'''(0)=32c\,\mathbb E[\mathbf1_{E_d}h(r)]+o(1).
$$
This proves (1).

## 6. The remainder required for balance

The exact remainder $\mathcal R_d=p_d(1)-p_d(0)-p_d'''(0)/6$ must
satisfy
$$
 \mathcal R_d\longrightarrow
 \Phi(\alpha/\sigma)-\Phi((\alpha-\kappa)/\sigma)
 -\frac{32\kappa^2}{5\sigma}\phi((\alpha-\kappa)/\sigma)          \tag{12}
$$
for the [signed balance](../../roadmap/ellipsoid_clt_transfer.lean) to hold.
At $\alpha=\kappa$ the first difference is strictly smaller than
$(\kappa/\sigma)\phi(0)$, and $32\kappa/5>1$. Thus a remainder
tending to zero at this offset would disprove the conjecture. The
required limiting value is approximately $0.176201-0.210223=-0.034022$.

There is an unconditional obstruction to truncating the series. Take
$\alpha=\kappa+2\sigma$. Since $p_d(1)\le1$,
$$
 \limsup_{d\to\infty}\mathcal R_d
 \le 1-\Phi(2)-\frac{32\kappa^2}{5\sigma}\phi(2)
 < \left(\frac12-\frac{32\kappa^2}{5\sigma}\right)\phi(2)<0.
$$
Here $1-\Phi(2)<\int_2^\infty x\phi(x)\,dx/2=\phi(2)/2$, and
$32\kappa^2/(5\sigma)>1/2$ follows, for instance, from $3.14<\pi<3.15$.
So in this window higher orders do contribute even without assuming
the conjecture. The Gaussian endpoint calculation gives no uniform bound on the
interpolation as $a$ approaches one. The later [successive-sections manuscript](signed-angular-sections.md)
gives a paper argument against (12). The [current roadmap](critical-clt.md)
records the hypotheses that still require verification.
