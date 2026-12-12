# Spectral margins for the signed row comparison

A good cavity with a sufficiently large block of eigenvalues above a small floor accepts an independent row of either type with high probability. At critical scale, the total contribution of these cavities to the signed replacement sum tends to zero. Lean verifies the finite conditioning identity, the rescaling of the spectral floor, and the deterministic insertion certificate. The sections on one-leg and true-row rejection give the verified probability bounds for the two row laws. [Conditioning proof](../../roadmap/ellipsoid_clt_transfer.lean) · [Spectral floor and chord proofs](../../roadmap/ellipsoid_clt_signed_interval.lean)

## Strict feasibility and the lower tail of the spectral floor

There is an independent scalar offset in every background equation, even for a mixed cavity. Fix any composition of $n=m-1$ true and one-leg rows, and write
$$
G_i=(R_i+R_i')/2,\qquad B_i=R_i/(R_i+R_i'),\qquad b_i=d/G_i.
$$
Both radii are independent $\chi_d^2$ variables. The change of variables $(R_i,R_i')=(2G_i B_i,2G_i(1-B_i))$ factors their density into that of $G_i\sim\operatorname{Gamma}(d,1)$ and $B_i\sim\operatorname{Beta}(d/2,d/2)$. Use the unused ghost radius also for a true row. The actual affine measurement matrix is $D_i/b_i$, where
$$
 D_i=2dB_i u_i u_i^\top\quad\text{(true)},\qquad
 D_i=2B_i I+2\sqrt{2B_i(1-B_i)}H_i^0\quad\text{(one-leg)} .
$$
Thus the $b_i$ are independent of all $D_i$, and $c_i=\langle D_i,I/d\rangle=2B_i$ in both cases. Put $LX=(\langle D_i,X\rangle)_i$. Conditional on $D$, the cavity is $\{X\succeq0:LX=b\}$. Its feasible right-hand sides form a measurable cone $K=L(\mathrm{PSD})$, a countable union of images of compact norm-bounded PSD sets.

For $0<h<1$, let $F_h$ be the event that this cavity has a witness $X\succeq hI/d$. The exact affine substitution $Y=(X-hI/d)/(1-h)$ gives
$$
 F_h=\{c+(b-c)/(1-h)\in K\},\qquad F_0=\{b\in K\}.
$$
Since $F_h\subset F_0$, the probability that all feasible witnesses lack this floor is bounded by the total variation distance of the two right-hand-side laws. In fact, for every $d\ge1$ and every row composition,
$$
 \Pr(F_0\setminus F_h)\le \frac{-\log(1-h)}2\sqrt{n(3+6/d)}. \tag{1}
$$
The good-cavity restriction can be dropped in this upper bound. In particular $\Pr(F_0\setminus\bigcup_{j\ge2} F_{1/j})=0$. Almost surely, every nonempty cavity admits a strictly positive definite witness.

Here is the density estimate. One coordinate of $b$ has density $p(x)=d^d x^{-d-1}e^{-d/x}/\Gamma(d)$ on $x>0$, extended by zero elsewhere. For $T_a(x)=c+e^a(x-c)$, the derivative of the pushed-forward density at $a=0$ is $-[p+(x-c)p']$. Its score on the positive half-line, with $g=G-d$, is
$$
 H_c=-1-(b-c)p'(b)/p(b)
      =(c-1-c/d)g+(c/d)(g^2-d).
$$
The centered gamma moments of orders two, three, four are $d,2d,3d^2+6d$. Hence $H_c$ has mean zero, and its second moment equals $I(c)=d(c-1)^2+4c^2-2c+3c^2/d$. Since $\mathbb E c=1$ and $\operatorname{Var}c=1/(d+1)$, $\mathbb E I(c)=3+6/d$. Given $D$, independence of the coordinates gives product score $\sum_i H_{c_i}$ with second moment $\sum_i I(c_i)$. The density is continuously differentiable at zero after extension, and both $p$ and $(x-c)p'$ are integrable. Along the affine flow the derivative of the product density is the pushforward of its derivative at zero, so its $L^1$ norm is constant and bounded by $\sqrt{\sum_i I(c_i)}$. Integrating in $a$ bounds total variation by $|a|\sqrt{\sum_i I(c_i)}/2$. Take $a=-\log(1-h)$ and apply Jensen's inequality over the angular data to obtain (1).

At $n\asymp d^2$ the bound is $O(dh)$ for $h\le1/2$. When $F_h$ occurs, every symmetric kernel perturbation $W$ with $\|W\|_{\rm op}\le h/d$ is feasible from the floor witness: $L(X+W)=b$ and $X+W\succeq0$. This gives an unconditional lower-tail estimate on the size of a ball in the affine slice around some witness. It leaves open the excursions from that witness to the exposed optimizers of individual insertion tests.

### Ranks of endpoint witnesses

Full-dimensional noise in $b$ yields a rank restriction for each fixed $D$. PSD matrices of rank $r$ form a manifold of dimension $s_r=dr-r(r-1)/2$. To see this, cover it by the finitely many choices of positive definite $r$-by-$r$ principal block $P$. In each chart the free entries are the symmetric $P$ and the $r$-by-$(d-r)$ cross block $V$, and the remaining block is $V^\top P^{-1}V$. If $s_r<n$, the chart's smooth image under $L$ has Lebesgue measure zero in $\mathbb R^n$, by a countable locally Lipschitz cover. Thus almost surely every witness satisfies $s_r\ge n$. An extreme witness also satisfies $r(r+1)/2\le n$. Otherwise some nonzero symmetric perturbation supported on its range lies in $\ker L$, and sufficiently small perturbations of both signs preserve positivity, contradicting extremality. For a nonempty compact cavity both linear endpoints admit extreme optimizers. At $n=d^2/4+O(d)$ their ranks lie between $(1-1/\sqrt2)d+O(1)$ and $d/\sqrt2+O(1)$. The finite-dimensional bounds hold for each hybrid index simultaneously by a finite union of null sets.

## Localization to cavities with small feasible spectral margins

The affine measurements fix level one. A sufficiently thick feasible spectral subspace permits almost every independent insertion of either type. The estimates below concern the unsmoothed crossing under the original row laws.

Let $a d^2\le n=m-1\le b d^2$. Given the background measurements $A_1,\ldots,A_n$, a witness $X\in C$, and a rank-$r$ spectral projector $P$ on which $X\succeq\lambda P$, put
$$
L_P=\{W=PWP : W=W^\top,\ \operatorname{tr}W=0,\ \langle A_i,W\rangle=0\ \forall i\},\qquad
h=\dim L_P\ge r(r+1)/2-n-1.
$$
For an inserted $A$ set $B=\operatorname{proj}_{L_P}A$. If $B\ne0$, the two matrices $X\pm\lambda B/\|B\|_F$ are feasible for the background. Indeed their perturbations are supported on $P$, satisfy every homogeneous measurement, and have operator norm at most $\lambda$. The two insertion measurements are $\langle A,X\rangle\pm\lambda\|B\|_F$. In particular the insertion strictly straddles level one whenever
$$
 |1-\langle A,X\rangle|<\lambda\|\operatorname{proj}_{L_P}A\|_F. \tag{2}
$$
The certificate holds for singular $X$ as well.

Here is a probability bound for its right side. For a true insertion $A=Ruu^\top$, $F(u)=\|\operatorname{proj}_{L_P}(uu^\top)\|_F$ is $2$-Lipschitz on the sphere, by $uu^\top-vv^\top=(u-v)u^\top+v(u-v)^\top$. The spherical fourth moment gives $\mathbb E F^2=2h/[d(d+2)]$. Spherical Lipschitz concentration gives $\operatorname{Var}F\le C/d$ by integrating its tails about its mean. Consequently, for $h\ge C_0d$, $\mathbb EF\ge c\sqrt h/d$ and $\Pr(F<c'\sqrt h/d)\le C\exp(-ch/d)$. The chi-square lower tail gives $R\ge d/2$ except with probability $e^{-cd}$. For a one-leg row, $\|B\|_F=\sqrt2 s\chi_h$, with the chi variate independent of the two radii. The identity part vanishes on $L_P$, and the canonical traceless Gaussian projects to a standard Gaussian there. The three lower tails give $\|B\|_F\ge c\sqrt h$ except with probability $C(e^{-ch}+e^{-cd})$. These statements are conditional on the frozen background and any fixed choice of $X,P$ in it. [Spherical concentration, Section 5.1](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-2.pdf)

For the left side of (2), the background has $\|n^{-1}\sum_i A_i-I\|_{\rm op}\le C/\sqrt d$ except with probability $Cne^{-cd}$, uniformly over replacement indices. For the true block use a $1/4$-net and the centered chi-square tail in each direction, with threshold $C n/\sqrt d$ for the sum. Its probability is at most $2\exp[-c\min(C^2 n/d,Cn/\sqrt d)]$ for each net point. For the surrogate scalar block the same estimate follows from its sum of independent $R_i/d-1$. For the surrogate angular block, all participating radii are at most $2d$ outside an event of probability $Cne^{-cd}$. Conditional on them the quadratic form in any fixed direction is centered Gaussian with variance at most $8n$. A net of size $9^d$ handles this block at the same threshold, choosing $C$ large enough depending on $a$. Thus every PSD witness satisfies $|1-\operatorname{tr}X|\le (C/\sqrt d)\operatorname{tr}X=O(d^{-1/2})$. The uniform bound on random hybrid witnesses also gives $\|X\|_F\le C/\sqrt d$ simultaneously on good cavities outside an exponentially small exceptional set. [Uniform witness bound](signed-angular-interpolation.md#a-uniform-bound-on-witnesses-for-the-random-hybrid-background)

For any fixed exponent $K$ choose $u=(K+3)\log d$. For the true insertion the centered Gaussian quadratic-form tail bounds $|\langle A,X\rangle-\operatorname{tr}X|$ by $2\|X\|_F\sqrt u+2\|X\|_{\rm op}u$ with exception probability $2e^{-u}$. Diagonalize $X$ and apply the scalar chi-square moment generating function to its independent weighted squares to obtain this bound. For the one-leg insertion the trace fluctuation is bounded by $C(\sqrt{u/d}+u/d)\operatorname{tr}X$ by the chi-square tail. The traceless term is a Gaussian of standard deviation at most $\sqrt2 s\|X\|_F$ conditional on both radii, and $s\le2$ except with probability $Ce^{-cd}$. Hence for each law, on each fixed regular background, $|1-\langle A,X\rangle|\le C_K\log d/\sqrt d$ with exception probability $O(d^{-K})$. [Gaussian quadratic-form concentration](https://arxiv.org/abs/1110.2842)

Combining the two sides, the insertion fails with probability $O(d^{-K})$ per law whenever a good, regular background admits $X,P$ satisfying
$$
 h\ge C_K d\log d,\qquad \lambda\sqrt h \ge C_K\log d/\sqrt d. \tag{3}
$$
For measurability one may replace $h$ by the deterministic lower bound $r(r+1)/2-n-1$ and take a union over the finitely many possible ranks $r$. Existence of such an $X$ is Borel. Fix the rank and floor and project the closed constraints with $X\succeq0$, $\operatorname{tr}X\le2$, and $\lambda_r(X)\ge\lambda$ over this fixed compact witness set. On each background in the event, choose any fixed witnessing matrix before drawing the independent row. No selection across backgrounds is required for the uniform conditional probability estimate.

At a fixed critical offset $n=d^2/4+O(d)$. For any fixed $0<\varepsilon<1-1/\sqrt2$, (3) holds if some witness has at least $(1/\sqrt2+\varepsilon)d$ eigenvalues above $C_{K,\varepsilon}\log d/d^{3/2}$. The signed sum restricted to these cavities is $o(1)$, by summing the two rejection bounds and the background exceptions over $m=O(d^2)$ terms, taking $K>2$. Empty and bad cavities have zero flux by definition. The remaining signed estimate concerns the good nonempty cavities for which every witness fails this spectral margin. The probability estimate leaves open how often the remaining cavities occur and how their signed discrepancies average.


### A common subspace for the remaining witnesses

A rank bound for individual witnesses also gives one subspace that captures most of the trace of every witness in a remaining cavity. Order the eigenvalues from largest to smallest. If $\lambda_{r+1}(X)\le\tau$ for all $X\in C$, the sum of the smallest $d-r$ eigenvalues is at most $(d-r)\tau$. By the variational characterization of this sum and compact convex minimax for the bilinear trace pairing,
$$
\min_{0\preceq Q\preceq I,\ \operatorname{tr}Q=r}\max_{X\in C}\operatorname{tr}((I-Q)X)
=\max_{X\in C}\min_{0\preceq Q\preceq I,\ \operatorname{tr}Q=r}\operatorname{tr}((I-Q)X)
\le(d-r)\tau.
$$
For a minimizing $Q$, take the spectral projector $E$ for its eigenvalues in $[1-\delta,1]$, with $0<\delta<1$. Its rank is at most $r/(1-\delta)$, and $I-Q\succeq\delta(I-E)$. Thus $\sup_{X\in C}\operatorname{tr}((I-E)X)\le (d-r)\tau/\delta$.

For an explicit tradeoff, put $v=d^{-1/5}(\log d)^{2/5}$ and let $r_0$ be the least integer with $r_0(r_0+1)/2\ge n+1$ and take $r=r_0+\lceil dv\rceil$. At critical scale $r/d=1/\sqrt2+O(v)$ and the dimension lower bound at rank $r+1$ is at least $c d^2v$. In (3) one can take $\tau=C_K\log d/(d^{3/2}\sqrt v)$. Discarding the cavities covered by (3) leaves $\lambda_{r+1}(X)\le\tau$ throughout $C$. Taking $\delta=v$ yields a background-dependent $E$ with
$$
\operatorname{rank}E\le d/\sqrt2+O(dv),\qquad
\sup_{X\in C}\operatorname{tr}((I-E)X)=O(v).
$$
This is an approximate common support. The signed response can still depend on how the inserted direction optimizes within it.

## Chords using pairs of unequal eigenvalues

Let $X$ be a feasible witness with eigenvalues $\lambda_1\ge\cdots\ge\lambda_d\ge0$. In an orthonormal eigenbasis let $V_a(X)$ be the space of symmetric matrices supported on pairs $(i,j)$ with $\lambda_i\lambda_j\ge a^2$, where $a>0$. Its dimension $N_a(X)$ counts these pairs with $i\le j$. The space includes entries joining a large eigenvalue to a smaller one.

For $W\in V_a(X)$ with $\|W\|_F\le a$, define $U_{ij}=W_{ij}/\sqrt{\lambda_i\lambda_j}$ on those pairs and zero elsewhere. Then $\|U\|_{\rm op}\le\|U\|_F\le1$ and $W=X^{1/2}UX^{1/2}$. Both $X+W$ and $X-W$ are positive semidefinite, including when $X$ is singular. Lean verifies this certificate after a change of basis, and proves that a background-null perturbation satisfying the measurement-width inequality certifies the insertion. [Spectral-product chord proofs](../../roadmap/ellipsoid_clt_signed_interval.lean)

Intersect $V_a(X)$ with the traceless matrices orthogonal to the $n$ background rows, and put $h=N_a(X)-n-1$. The intersection has dimension at least $h$. For $B$ the Frobenius projection of the inserted row onto it, the chord $W=aB/\|B\|_F$ has measurement half-width $a\|B\|_F$ whenever $B\ne0$. The spherical and Gaussian projection estimates leading to (3) hold on every fixed traceless subspace. Consequently a regular good background with any witness satisfying
$$
h\ge C_K d\log d,\qquad a\sqrt h\ge C_K\log d/\sqrt d \tag{4}
$$
rejects either insertion with probability $O(d^{-K})$. This statement is on paper. The witness event is Borel even when the cutoff varies. For each integer $h$ in the indicated range one may take $a=C_K\log d/\sqrt{dh}$, since decreasing $a$ preserves eligible pairs. Existence then imposes the closed condition $N_a(X)\ge n+1+h$ on the compact trace-bounded witness set. The union over the integer $h$ is finite. Summing the conditional rejection probabilities and the exponentially small background exceptions over $m=O(d^2)$ rows gives $o(1)$ for $K>2$.

For example, $N_a(X)\ge r(2s-r+1)/2$ whenever $r\le s$ and $\lambda_r\lambda_s\ge a^2$. This counts all pairs with first index at most $r$ and second at most $s$. At critical scale take $s=d$. If $r/d\ge1-1/\sqrt2+\varepsilon$ and $\lambda_r\ge c/d$ for fixed $c,\varepsilon>0$, then $h\ge c_{\varepsilon}d^2$ for large $d$. A smallest eigenvalue of size $C_{K,c,\varepsilon}(\log d)^2/d^2$ suffices for (4). To see the difference in scales, take $r=\lfloor2d/5\rfloor$, let $\ell=D(\log d)^2/d^2$, and give a trace-one witness $d-r$ eigenvalues equal to $\ell$ and $r$ equal to $(1-(d-r)\ell)/r$. For sufficiently large fixed $D$ this spectrum meets (4). Only $2d/5+O(1)$ eigenvalues reach the earlier block cutoff of order $\log d/d^{3/2}$. This example compares the criteria on a spectrum; its frequency in random cavities is unknown.

In the normalization of (1), the new full floor corresponds to $h$ of order $(\log d)^2/d$ there. The bound $O(dh)$ then exceeds one. Even if a different witness supplies the large eigenvalues, averaging the two feasible witnesses costs only a factor of two in the eigenvalue floors by positive semidefinite ordering. The same probability bound on the missing floor still applies. The row-deletion estimate controls the joint probability of a missing floor and a disagreement by the smaller of the two marginal upper bounds. It sums deletion losses over sample sizes at each mixing parameter, while cancellation is needed at a specified critical size after multiplication by the number of rows. These estimates alone leave the signed contribution on backgrounds failing (4) open. [Row-deletion bounds](../../roadmap/ellipsoid_clt_signed_interpolation.lean)

## A one-sided bound at a smaller spectral floor

For a fixed good cavity, let $X$ be a feasible witness with $X\succeq\lambda P$ for an orthogonal projection $P$. Suppose the traceless, symmetric matrices supported on $P$ and orthogonal to every background measurement contain an $h$-dimensional space $L$. Write $B=\operatorname{proj}_L H^0$ for the orthogonal projection of the inserted one-leg Gaussian angle. If $B\ne0$, the two cavity witnesses $X\pm\lambda B/\|B\|_{\rm op}$ have insertion measurements on opposite sides of their midpoint, with half-width
$$
\lambda\sqrt{2}\,s\,\frac{\|B\|_F^2}{\|B\|_{\rm op}}.
$$
The numerator has a $\chi^2_h$ law. Each unit-vector quadratic form of $B$ is Gaussian with variance at most one, and a Euclidean quarter-net of at most $9^d$ points controls the operator norm. Both estimates apply to the same inserted row. If $h\asymp d^2$, they give a ratio of order at least $d^{3/2}$ with exponentially high probability. [Gaussian projection bounds](../../roadmap/ellipsoid_clt_angular_tail.lean) · [Projection energy law](../../roadmap/ellipsoid_clt_tangent.lean)

More precisely, suppose $d\le h$, $256\log d\le d$, $d>1$, and $\|X\|_F\le v$. The finite-dimensional sufficient condition at the chosen thresholds is
$$
|1-\operatorname{tr}X|+
8\sqrt{\frac{\log d}{d}}\,|\operatorname{tr}X|+
12v\sqrt{\log d}
<\frac{\lambda h}{48\sqrt d}.
$$
Under this condition the one-leg rejection probability is at most $9/d^4$. For $h\ge c d^2$, $|1-\operatorname{tr}X|\le C/\sqrt d$, and $v\le C/\sqrt d$, a floor $\lambda\ge C'\sqrt{\log d}/d^2$ suffices for large $d$, with $C'$ depending on $c,C$. The bound is uniform in the frozen background. Redrawing the omitted row transfers it to the original hybrid sample even when the qualifying witness and subspace depend on the background. Summing over a critical schedule gives vanishing total probability of **true-only** crossings on the certified cavities. Lean also proves the resulting equivalence. The remaining signed sum compares true-only crossings outside the certified region with one-leg-only crossings on all backgrounds. [Finite rejection estimate and critical-scale theorem](../../roadmap/ellipsoid_clt_insertion_bound.lean)


## A certified bound for true-row rejection

Fix a good cavity and a witness $X\succeq rP$ with $\|X\|_F\le v$, where $v>0$. Let $E_1,\ldots,E_h$ be Frobenius-orthonormal traceless symmetric matrices supported on $P$ and orthogonal to every background measurement. For an independent standard Gaussian vector $g$, put
$$
S(g)=\sum_{j=1}^h(g^\top E_j g)^2,\qquad
F(g)=\frac{S(g)}{(d+\|g\|^2)^2}.
$$
The matrix $B=\sum_j(g^\top E_jg)E_j$ satisfies $\langle gg^\top,B\rangle=\|B\|_F^2=S(g)$. When $S(g)>0$, the two witnesses $X\pm r B/\sqrt{S(g)}$ give a measurement interval with half-width $r\sqrt{S(g)}$. The spherical fourth moment and radial independence give $\mathbb E F\ge h/(18d^2)$ for $d\ge64$. Bessel's inequality bounds the Euclidean gradient of $F$ by $8/\sqrt d$. Gaussian concentration then gives $\Pr(S(g)\le h/36)\le d^{-4}$ whenever $h>0$ and
$$
 4\log d\le
 \frac{2(h/(36d^2))^2}{\pi^2(8/\sqrt d)^2}.
$$
Every fixed $c>0$ with $h\ge c d^2$ meets this cutoff for sufficiently large $d$. [Projection, mean and lower-tail proofs](../../roadmap/ellipsoid_clt_true_projection.lean)

Write $q=\lceil 2\log d\rceil$. The centered quadratic-form moment bound gives $\Pr(|g^\top Xg-\operatorname{tr}X|\ge 4 e q v)\le d^{-4}$. Therefore, if
$$
 |1-\operatorname{tr}X|+4e qv < r\sqrt{h/36},
$$
the probability that the true row fails to fit is at most $2/d^4$. Both bounds concern the same Gaussian vector. A union bound suffices. For $h\ge c d^2$ and $|1-\operatorname{tr}X|,v\le C/\sqrt d$, a floor $r\ge C'\log(d)/d^{3/2}$ suffices for large $d$, with $C'$ depending on $c,C$. [Residual, feasible chord and rejection bound](../../roadmap/ellipsoid_clt_true_insertion.lean)

The bound transfers to the original hybrid. For $d\ge64$ the true-row margin also implies the one-leg margin, using $|\operatorname{tr}X|\le\sqrt d\,v$. Once $256\log d\le d$, the probability of a disagreement on a background with a true-row margin is at most $11/d^4$ per replacement. Summing over the $O(d^2)$ replacements costs $o(1)$. Thus both crossing probabilities in the signed sum can be restricted to **the same set of backgrounds**, those without a true-row margin. True-only crossings can also be restricted to the smaller set without a one-leg margin. Cancellation between the remaining probabilities is open. [Critical-scale equivalences](../../roadmap/ellipsoid_clt_true_insertion.lean)


## Narrow cavities and a common inverse radius

Concatenate the primary Gaussian vector and the ghost vector into a standard Gaussian point in $2d$ dimensions. Its squared length $S$ is independent of its direction and of the Gaussian matrix used in the one-leg row. Conditional on these, each inserted affine matrix has the form $S B$, with a different $B$ for each law. For a nonempty compact convex witness set $K$ the conditional fitting probability is exactly
$$
F_{2d}\!\left(\max_{X\in K}\langle B,X\rangle\right)
-
F_{2d}\!\left(\min_{X\in K}\langle B,X\rangle\right),
$$
where $F_{2d}$ is the CDF of $1/S$. Averaging the two CDF increments over the original background gives exactly the original signed flux difference at that replacement. Its mass on any interval of length $w$ is at most $2d\sqrt{d+1}\,w$. [Joint-radius identity](../../roadmap/ellipsoid_clt_joint_interval.lean) · [Density estimates](../../roadmap/ellipsoid_clt_radial.lean)

Suppose every witness in a good cavity lies in a Frobenius ball of radius $\eta$. For the true row, $\|B\|_F\le1$ because the primary vector has squared length at most one after joint normalization. For the one-leg row, an upper bound on $\|B\|_F$ has mean three. The measurement interval has length at most $2\eta\|B\|_F$. Thus the true and one-leg fitting probabilities are at most $4d\sqrt{d+1}\,\eta$ and $12d\sqrt{d+1}\,\eta$, respectively. These bounds also apply when there is no feasible spectral floor. At a replacement location the probability of a disagreement on such a cavity is at most $16d\sqrt{d+1}\,\eta$. At critical scale any $\eta_d=o(d^{-7/2})$ removes these crossings from the signed sum with vanishing total error. Taking $\eta_d=d^{-4}$ leaves the two crossing probabilities on backgrounds outside the true-row margin whose witnesses do not fit inside a ball of that radius, along with bad backgrounds already controlled by the cavity bound. Their cancellation remains open. [Narrow-cavity bounds and critical-scale reduction](../../roadmap/ellipsoid_clt_narrow_cavity.lean)

For compact convex cavities, perturbing the witness set by Frobenius Hausdorff distance $\eta$ changes its fitting probability by at most the same respective bounds. In particular the two rows agree pointwise on a set of scalar matrices because their affine measurements have the same trace. If every witness lies within $\eta$ of its scalar projection, the two fitting probabilities differ by at most $16d\sqrt{d+1}\,\eta$. [Stability and scalar-projection comparison](../../roadmap/ellipsoid_clt_narrow_cavity.lean)


## Excluding witnesses close to scalar matrices

The background law itself gives a bound independent of the cavity diameter. Suppose some witness has the form $X=aI+Z$ with $\|Z\|_F\le\eta$. For two background measurements $A,B$, their level-one equations eliminate $a$ and imply
$$
 |\operatorname{tr}A-\operatorname{tr}B|
 \le\eta\bigl(\|A\|_F\operatorname{tr}B+\|B\|_F\operatorname{tr}A\bigr).
$$
Condition on the joint direction and Gaussian matrix of each row, writing the measurements as $S_1 B_1,S_2 B_2$. Use the shape with larger trace as the reference. The inverse radius of the other row must fall in an interval with half-width at most $\eta(\|B_1\|_F+\|B_2\|_F)$. The ratio of shape traces is at most one, and both shape norms have expectation at most three. The inverse-radius density bound therefore gives a probability of at most $24d\sqrt{d+1}\,\eta$ for compatibility of a pair.

A single witness must satisfy this condition on **every** pair among $\lfloor(m-1)/2\rfloor$ disjoint background pairs. The pair events are independent for every mixture of true and one-leg rows. Consequently the probability that any feasible witness lies within $\eta$ of any scalar matrix is at most
$$
 \bigl(24d\sqrt{d+1}\,\eta\bigr)^{\lfloor(m-1)/2\rfloor}.
$$
With $\eta=1/(128d\sqrt d)$ the base is at most $1/2$. Summing over the critical number of replacement indices gives $o(1)$. This excludes backgrounds with even one such witness. Together with the spectral and narrow-cavity bounds it leaves a signed comparison among cavities without a true-row margin, outside the $d^{-4}$ radius test, and with every witness farther than $1/(128d\sqrt d)$ from the scalar matrices. [Independent-pair exclusion and signed reduction](../../roadmap/ellipsoid_clt_scalar_exclusion.lean)
