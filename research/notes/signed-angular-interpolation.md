# An exact Hessian formula for the signed replacement sum

These identities measure the signed gap in the [current roadmap](critical-clt.md). The [successive-sections manuscript](signed-angular-sections.md) gives a positive lower bound on its limit inferior at every fixed critical offset. The tests for a vanishing signed gap below describe the historical balance conjecture.

A separate [calculation at the Gaussian endpoint](signed-angular-cubic.md)
evaluates the first nonzero angular derivative of the optimized fitting
probability. It also exhibits a critical offset where truncating at third
order would give a probability greater than one.

The signed comparison can be reduced to a second derivative of a smooth test of the inserted matrix. The reduction below gives an explicit, vanishing error for the **sum** of the smoothing errors at critical scale. What remains is a signed expectation of a Hessian against a tangent-space projection. The matrix-valued Hessian identity is on paper. Lean verifies the endpoint probability bounds and the error in averaging the crossing over a scalar level window. The finite crossing identity and the binomial interpolation of the replacement indices have Lean proofs. [Crossing identity](../../roadmap/ellipsoid_clt_signed_interval.lean) · [Binomial interpolation](../../roadmap/ellipsoid_clt_signed_interpolation.lean)

## Averaging out a thin boundary

Fix a good, nonempty level-one cavity $C$ in dimension $d\ge2$. It is compact and convex, and every $X\in C$ satisfies $X\succeq0$ and $\operatorname{tr}X\le2$. For a symmetric inserted affine measurement $A$ define

$$
L_C(A)=\min_{X\in C}\langle A,X\rangle,\quad
U_C(A)=\max_{X\in C}\langle A,X\rangle,\quad
f_C(A)=\mathbf 1_{\{L_C(A)\le1\le U_C(A)\}}.
$$

Use zero for the test on an empty or bad cavity. Each extremum is 2-Lipschitz in Frobenius norm since $\|X\|_F\le\operatorname{tr}X\le2$. Take a nonnegative smooth mollifier of total mass one supported in the Frobenius ball of radius $\eta$ in the space of **all** symmetric matrices, and let $f_{C,\eta}$ be its convolution with $f_C$. All derivatives are bounded in each fixed dimension, uniformly over $C$ at fixed $d,\eta$. Convolution changes the test only when one of the two extrema lies in $[1-2\eta,1+2\eta]$. The crossing event is jointly Borel in the background and inserted rows. Indeed, it is existence of an $X\succeq0$ satisfying finitely many continuous equations, and restricting $X$ to compact balls and taking their countable union gives a Borel projection.

For either inserted law let $R\sim\chi_d^2$ be its primary squared radius. Conditional on the other inserted variables, every witness has measurement

$$
h_X(r)=r c_X+\sqrt r\,q_X,\qquad c_X\ge0.
$$

For a true row, $c_X=u^\top X u,\ q_X=0$, with $u$ uniform on the sphere. For a one-leg row, $c_X=\operatorname{tr}X/d$ and $q_X=\sqrt{2R'}\langle H^0,X\rangle/d$. In both cases $R$ is independent of the conditioned variables and the cavity. For $s\ge1$,

$$
h_X(s^2r)-s h_X(r)=(s^2-s)r c_X\ge0.
$$

The inequality passes to both extrema. If an extremum belongs to $[1-\delta,1+\delta]$ at two positive radii $r_1\le r_2$, then $\sqrt{r_2/r_1}(1-\delta)\le1+\delta$. Thus for $0<\delta<1$ its band occupies a set of log-radii of diameter at most $2\log((1+\delta)/(1-\delta))$. With $a=d/2$, the density of $\log R$ has maximum $a^a e^{-a}/\Gamma(a)\le C_0\sqrt d$, by Stirling's formula with an absolute constant for $a\ge1$. This gives, for **each** extremum and either inserted law,

$$
\Pr\{|L_C(A)-1|\le\delta\mid C,\text{ other inserted variables}\}
\le C_1\sqrt d\,\delta\qquad(0<\delta\le1/2)
$$

and the same bound for $U_C$. In particular ties at level one have probability zero. Summing the two band estimates bounds the expected error from replacing $f_C$ by $f_{C,\eta}$ by $O(\sqrt d\,\eta)$, uniformly over good cavities. For $m\asymp d^2$, choosing $\eta=d^{-3}$ gives total error $O(d^{-1/2})$ over all replacements and both row laws.

For either row and every nonempty compact fixed cavity the probability that its minimum or its maximum lies within $\delta$ of one is bounded, for each endpoint, by $\sqrt d\log((1+\delta)/(1-\delta))$. Simultaneous positive scaling of the primary and ghost points scales every measurement by the same factor. Thus the same independent joint radius controls even an optimizing witness. Moving both endpoints by at most $\delta$ costs at most twice this probability. Averaging the *target level* uniformly over $[1-d^{-3},1+d^{-3}]$ in both good-cavity insertion tests gives a signed sum that differs from the original by $o(1)$ on every critical schedule. This scalar smoothing has a Lean proof. Equation (2) below uses matrix smoothing and is on paper. [Endpoint bounds](../../roadmap/ellipsoid_clt_joint_radius.lean) · [Critical-scale scalar smoothing](../../roadmap/ellipsoid_clt_level_smoothing.lean)

## A uniform bound on witnesses for the random hybrid background

Independent background rows give a stronger Frobenius bound than the deterministic trace bound. Fix constants $a,b>0$, let $n=m-1$ with $ad^2\le n\le bd^2$, and fix any replacement index. Write $A_i$ for the remaining affine measurements, $R_i$ for their primary squared radii, and $\|M\|_*$ for the sum of the absolute eigenvalues of a symmetric $M$. With probability at least $1-Ce^{-cn}$,
$$
\|M\|_F\le \frac{C}{\sqrt d}\|M\|_*+
             \frac Cn\sum_{i=1}^n |\langle A_i,M\rangle|
\qquad\text{for every symmetric }M. \tag{4}
$$
The constants can be chosen uniformly over the number and positions of the true rows. The small-ball argument below also shows that, on the good-cavity event, every witness has $\|X\|_F\le C/\sqrt d$ outside an event of probability at most $Ce^{-cn}$ per cavity. This proof adapts the small-ball method to the two independent row laws. [Tropp, Sections 5 and 8](https://tropp.caltech.edu/books/Tro14-Convex-Recovery-v3.pdf)

**Small-ball estimate.** Fix $\|M\|_F=1$ and put $Z=\langle A_i,M\rangle$, $t=\operatorname{tr}M$. For a true row, diagonalization gives $Z=t+\sum_j\lambda_j(g_j^2-1)$, where $\sum\lambda_j^2=1$. Its second moment is $t^2+2$, and the fourth central moment is $12+48\sum\lambda_j^4\le60$. For a one-leg row,
$$
Z=(R/d)t+\sqrt2\,sG,\qquad
G\sim N(0,1-t^2/d),\quad s=\sqrt{RR'}/d,
$$
with $G$ independent of the radii. Since $\mathbb E s^2=1$ and $\mathbb E(R/d)^2=1+2/d$, its second moment is again $t^2+2$. The chi-square moments give $\mathbb E(R/d)^4=(1+2/d)(1+4/d)(1+6/d)\le105$ and $\mathbb E s^4=(1+2/d)^2\le9$. Using $(x+y)^4\le8(x^4+y^4)$, both laws obey $\mathbb E Z^4\le840(t^2+2)^2$. The Paley–Zygmund inequality for $Z^2$, with threshold half its mean, gives $\Pr(|Z|\ge1)\ge p_0=1/3360$.

**Uniformity over matrices.** Let $\epsilon_i$ be independent fair signs. For independent rows of either type,
$$
\mathbb E\Big\|\sum_i\epsilon_i A_i\Big\|_{\rm op}
\le C(\sqrt{nd}+d). \tag{5}
$$
For the true block and fixed unit $v$, each signed quadratic form is $\epsilon_i g^2$ for a scalar standard Gaussian $g$. Its moment generating function $[(1-2\lambda)^{-1/2}+(1+2\lambda)^{-1/2}]/2$ is bounded by $\exp(C\lambda^2)$ on $|\lambda|\le1/4$ by Taylor's theorem. On a $1/4$-net of size $9^d$ the maximum absolute sum has expectation at most $\log(2\cdot9^d)/\lambda+Cn\lambda$. Minimizing over $0<\lambda\le1/4$ and multiplying by two to pass to the operator norm gives (5) for that block. The signed surrogate scalar part has expected absolute value at most $\sqrt{3n}$ by its second moment. Conditional on the radii and signs, the angular part has law $\sqrt{2\sum_i s_i^2}\,H^0$. Each $v^\top H^0v$ is centered Gaussian with variance at most one. The same net bounds $\mathbb E\|H^0\|_{\rm op}$ by $2\sqrt{2\log(2\cdot9^d)}$. Use $\mathbb E\sqrt{\sum_i s_i^2}\le\sqrt n$ and add the three estimates.

Take $\psi(z)=\min(1,\max(0,2|z|-1))$ and $\mathcal T=\{M:\|M\|_F=1,\ \|M\|_*\le\tau\sqrt d\}$. The supremum of the absolute difference between the empirical and mean averages of $\psi(\langle A_i,M\rangle)$ is measurable by compactness and continuity. Symmetrization with independent row copies and the Rademacher contraction inequality for this 2-Lipschitz function vanishing at zero bound its expectation by
$$
\frac{8\tau\sqrt d}{n}\,\mathbb E\Big\|\sum_i\epsilon_i A_i\Big\|_{\rm op}.
$$
Here the last step uses nuclear/operator norm duality. For $n\ge ad^2$, (5) lets us fix $\tau>0$ depending only on $a$ so that this expectation is at most $p_0/4$. Changing a single row changes the supremum by at most $1/n$. McDiarmid's inequality then bounds the probability that the supremum exceeds $p_0/2$ by $\exp(-np_0^2/8)$. Off this exception, every $M\in\mathcal T$ has empirical average of $\psi$ at least $p_0/2$, hence average $|\langle A_i,M\rangle|$ at least $p_0/4$. For a nonzero $M$ with $M/\|M\|_F\notin\mathcal T$ the nuclear term alone bounds $\|M\|_F$. Homogeneity proves (4).

**Witness spread and smoothing.** Differences of two witnesses lie in the measurement kernel, so (4) forces every nonzero difference $W$ to satisfy $\|W\|_*/\|W\|_F\ge c\sqrt d$. To bound a single witness, set $M=X-I/d$. On a good cavity, $X\succeq0$ and $\operatorname{tr}X\le2$, giving $\|M\|_*\le3$. Both row laws have trace $R_i$, hence $\langle A_i,M\rangle=1-R_i/d$. The independent $R_i\sim\chi_d^2$ satisfy $n^{-1}\sum_i|R_i/d-1|\le C/\sqrt d$ with failure probability at most $e^{-cn}$. For a fixed $0<\lambda\le1/8$, the chi-square mgf bounds $\mathbb E e^{\lambda |R_i-d|/\sqrt d}$ by an absolute constant, and Markov's inequality applies to the product. Now (4) and $\|I/d\|_F=1/\sqrt d$ give the claimed uniform bound on $\|X\|_F$. A union bound costs at most $Cm e^{-cn}$ over all replacement indices.

Conditioning on each such good background, both measurement extrema are $C/\sqrt d$-Lipschitz in the inserted matrix. The preceding radial band estimate at $\delta=C\eta/\sqrt d$ bounds the expected smoothing error by $C\eta$ per row. On exceptional backgrounds the error is at most one. Thus for the sum one obtains $O(m\eta+m e^{-cn})$. In particular $\eta=d^{-2}/\log d$ suffices at critical scale. This improvement concerns the smoothing error in (2). Controlling the signed Hessian integral there still requires information about which feasible directions the inserted row selects.

For the true portion of the background there is also an exact finite-dimensional exclusion. Almost surely every `d` of the Gaussian vectors span. If two cavity witnesses have difference $ab^\top+ba^\top$, each true background row obeys $(g_i^\top a)(g_i^\top b)=0$. Among $2d-1$ such rows at least $d$ annihilate the same vector, forcing $a=0$ or $b=0$. Taking $a=(v-w)/2$ and $b=v+w$ excludes two distinct witnesses with difference $vv^\top-ww^\top$, including the rank-one extremes of the block examples. This exact exclusion and the simultaneous spanning event are proved in Lean. Estimate (4) and the improved smoothing bound are on paper. [Witness differences](../../roadmap/ellipsoid_clt_signed_interval.lean)

The linear constraints still leave directions that correlate strongly with an inserted row. Let $L$ be the kernel of the $n$ background measurements restricted to traceless symmetric matrices. At critical scale its dimension is at least $d(d+1)/2-1-n$, of order $d^2$. Writing $P_L$ for orthogonal projection in Frobenius norm and $u$ for an independent uniform direction, the spherical fourth moment gives
$$
\mathbb E_u\|P_L(uu^\top)\|_F^2=\frac{2\dim L}{d(d+2)}.
$$
For some $u$ this squared norm is at least its mean. The Frobenius-normalized matrix $M=P_L(uu^\top)/\|P_L(uu^\top)\|_F$ in $L$ then satisfies $u^\top M u=\|P_L(uu^\top)\|_F$, bounded below by a positive constant. Thus a uniform small operator norm relative to Frobenius norm cannot hold throughout the kernel. Feasibility also depends on how far a witness can move in such a direction while staying positive semidefinite. [Spherical projection calculation](../../proof/polynomial/angular.lean)

## The angular derivative

Let $V$ be the traceless symmetric matrices with Frobenius inner product, and $I_V$ its identity operator. Condition on the cavity and independent squared radii $r,r'>0$. Take independent $u$ uniform on the unit sphere and $H^0$ standard Gaussian in $V$. On $V$ put

$$
Q(u)=r(uu^\top-I/d),\qquad
G=\sqrt{2rr'}/d\ H^0,\qquad
M_t=(r/d)I+\sqrt t\,Q(u)+\sqrt{1-t}\,G.
$$

The two endpoints have the required conditional affine row laws. Write $P_u=I-uu^\top$. Let $\Pi_u$ be the orthogonal projection in $V$ onto the $d-1$ dimensional subspace of matrices $(uw^\top+wu^\top)/\sqrt2$, $w\perp u$. For any smooth bounded $f$ with bounded first two derivatives, define $D_V^2f$ by restricting its Hessian to $V$. Then

$$
\mathbb E[f(M_1)-f(M_0)\mid C,r,r']=
\frac12\int_0^1\mathbb E\!\left[
\left(\frac{r^2}{d}\Pi_u-\frac{2rr'}{d^2}I_V\right):D_V^2 f(M_t)
\,\middle|\, C,r,r'\right]dt. \tag{1}
$$

Here $S:T=\operatorname{Tr}_V(ST)$. For a proof choose a Frobenius orthonormal basis $E_j$ of $V$, and set $b_j=r\,u^\top E_j u$. Each $b_j$ is a degree-two spherical harmonic, so $\Delta_S b_j=-2d b_j$ and $\nabla_S b_j=2rP_uE_j u$. These follow from the Euclidean Laplacian and gradient of the traceless quadratic polynomial. Spherical integration by parts gives $\mathbb E[b_j h]=(2d)^{-1}\mathbb E[\nabla_S b_j\cdot\nabla_S h]$. The map $w\mapsto(uw^\top+wu^\top)/\sqrt2$ is an isometry on $u^\perp$, with adjoint $E\mapsto\sqrt2 P_u E u$. Consequently

$$
\frac{1}{2d}\nabla_S b_j\cdot\nabla_S b_l
=\frac{r^2}{d}\langle E_j,\Pi_u E_l\rangle .
$$

Differentiate $\mathbb E f(M_t)$ for $0<t<1$. Apply this spherical identity to the derivative involving $Q$, and ordinary Gaussian integration by parts to the derivative involving $G$. The factors $\sqrt t$ and $\sqrt{1-t}$ from differentiating the test cancel the denominators from differentiating the path. This gives the integrand in (1). The bounded Hessian, finite Gaussian moments, and continuity at both endpoints justify integration over the closed interval. Conditioning fixes a possibly data-dependent test $f=f_{C,\eta}$ independent of the inserted angular variables.

For a check on the normalization, the spherical fourth moment gives
$\mathbb E_u\Pi_u=2I_V/(d+2)$. Equivalently, for traceless $E,F$, use $\mathbb E[(u^\top Eu)(u^\top Fu)]=2\langle E,F\rangle/[d(d+2)]$ and $\mathbb E[(Eu)\cdot(Fu)]=\langle E,F\rangle/d$ in the adjoint formula. The two terms of the operator in (1) have identical unconditional mean since $\mathbb E R^2=d(d+2)$ and $\mathbb E RR'=d^2$. Its contraction with a constant Hessian therefore vanishes exactly. The Hessian of the crossing test depends on the same direction and radii as the operator.

### Which angular correlations enter the integral?

Fix the radii, cavity and Gaussian noise. Let $H(u)$ denote the Hessian in (3) as a function of the remaining uniform direction. Only its spherical harmonics of degrees two and four contribute to the centered angular term. Here is the calculation for $d\ge2$.

For traceless symmetric probes $A,B$, put $Q_A(x)=x^\top A x$, $S=(AB+BA)/2$, $c=\operatorname{tr}(AB)/d$, and $R=x^\top x$. The entry $\langle A,\Pi_u B\rangle$ is $2(Q_S(u)-Q_A(u)Q_B(u))$. Its mean is $2\langle A,B\rangle/(d+2)$. Write $P_2,P_4$ for the following bilinear forms on probes, evaluated on the sphere $R=1$.
$$
 (P_2)_{AB}=\frac{2d}{d+4}(Q_S-cR),\qquad
 (P_4)_{AB}=-2\left(Q_AQ_B-\frac{4R}{d+4}(Q_S-cR)-\frac{2cR^2}{d+2}\right).
$$
They sum to the centered entry. Both polynomials are harmonic. Indeed $D=Q_S-cR$ is harmonic and the Euclidean Laplacians of $Q_AQ_B$, $RD$, and $R^2$ are $8Q_S$, $2(d+4)D$, and $4(d+2)R$, respectively. Harmonics of different degrees on the sphere are orthogonal. Lean verifies the bilinear entry formula for the mean, the centered decomposition, and both zero means under the model's Gaussian direction law. The harmonicity and norm calculations here are on paper. [Lean angular moment proofs](../../roadmap/ellipsoid_clt_tangent.lean)

Write $H_2,H_4$ for the corresponding entrywise orthogonal projections of $H$. With normalized spherical measure and the Hilbert–Schmidt norm on operators on $V$,
$$
\big|\mathbb E_u[(\Pi_u-2I_V/(d+2)):H(u)]\big|
\le \sqrt{\frac{(d-1)(d-2)}{d+4}}\,\|H_2\|_{L^2}
 +\sqrt{\frac{4(d-1)(d+1)}{(d+2)(d+4)}}\,\|H_4\|_{L^2}.
$$
For the constants, let $F=uu^\top-I/d$. The operator $P_2$ is $2d/(d+4)$ times the compression to $V$ of $B\mapsto(FB+BF)/2$. In an eigenbasis of $F$ with eigenvalues $f_i$, the latter operator on all symmetric matrices has eigenvalues $f_i$ on diagonal basis elements and $(f_i+f_j)/2$ off diagonal. Summing their squares gives $(d+2)\|F\|_F^2/4$. Removing the trace direction from the domain and range subtracts $2\|F\|_F^2/d$, since $I/\sqrt d$ maps to $F/\sqrt d$ with zero trace. Using $\|F\|_F^2=(d-1)/d$ gives the first squared coefficient. The total squared norm of $\Pi_u-2I_V/(d+2)$ is $d(d-1)/(d+2)$ from its rank $d-1$ and $\dim V=(d-1)(d+2)/2$. Subtraction gives the second coefficient by orthogonality.

The degree-two contribution can survive even when the radial trace term vanishes. For the diagnostic polynomial $f(A)=\operatorname{tr}((A-\operatorname{tr}(A)I/d)^3)$, the Hessian on $V$ is six times the compressed map $B\mapsto(A^0B+BA^0)/2$. This operator has trace zero. After averaging the independent Gaussian noise, $M_t^0$ becomes $r\sqrt t F$. In a basis with first axis $u$, each of the $d-1$ tangent basis matrices pairs with the compressed map for $F$ on its diagonal by $(1-2/d)/2$. Thus the centered angular contraction for this test has mean $3r\sqrt t(d-1)(d-2)/d$. All the polynomial moments used here are finite. The example isolates the dependence on the cavity crossing test needed for further cancellation.

## Coupling the two radial weights exactly

The radial part of (1) has a coupling that preserves the sum of the two squared lengths. Fix $t$ and a smooth test independent of the inserted noise. Write $H_t(r,s)=D_V^2 f(M_t(r,s))$ and use the same $u,H^0$ to evaluate it at different pairs of squared radii. Let $R,R'$ be independent $\chi_d^2$ and let $U,W$ be two further independent $\chi_2^2$ variables, independent of all the other noise. Put

$$
h_1=H_t(R+U+W,R'),\qquad h_2=H_t(R+U,R'+W).
$$

After averaging over both radii, the integrand in (1), **including its factor $1/2$**, is exactly

$$
\frac{d+2}{2}\,\mathbb E\!\left[
\left(\Pi_u-\frac{2}{d+2}I_V\right):h_1\right]
+\mathbb E\!\left[\operatorname{Tr}_V h_1-\operatorname{Tr}_V h_2\right]. \tag{3}
$$

Indeed, multiplying the $\chi_d^2$ density by $r/d$ gives the $\chi_{d+2}^2$ density, and multiplying by $r^2/[d(d+2)]$ gives the $\chi_{d+4}^2$ density. The first matrix term in (1) therefore evaluates at $(R+U+W,R')$ with prefactor $(d+2)/2$. The second evaluates at $(R+U,R'+W)$ with prefactor one and a minus sign. Adding and subtracting $\mathbb E\operatorname{Tr}_V h_1$ gives (3).

This isolates two correlations the smooth test must capture. The first term vanishes for a Hessian independent of $u$ after fixing the other variables. In particular it vanishes at $t=0$. The second term transfers exactly the same increment $W$ between the two radii. It vanishes whenever the trace of the Hessian, at fixed angular variables, depends on the radii only through their sum. Neither property is known for the cavity test throughout the interpolation. Equation (3) retains the signs of both terms, so a proof may use cancellation between them.

### A bound for transferring two radial coordinates

Write $E_{p,q}$ for expectation over independent squared radii $R\sim\chi_p^2$ and $S\sim\chi_q^2$. For positive $p,q$ and $T\in L^2(E_{p,q})$, weighting the first radius by $R/p$ or the second by $S/q$ gives the exact identity
$$
E_{p+2,q}T-E_{p,q+2}T=E_{p,q}\big[(R/p-S/q)T\big].
$$
The score $R/p-S/q$ has mean zero and second moment $2/p+2/q$. Cauchy–Schwarz therefore bounds the absolute difference by $\sqrt{2/p+2/q}\,\|T\|_{L^2(E_{p,q})}$. Any bounded measurable function $g(R+S)$ contributes zero to the difference, since both shifted sums have the same $\chi^2_{p+q+2}$ law. Thus one may apply the bound to $T-g(R+S)$ as well. [Lean proofs of the transfer identity, sum invariance, and bound](../../roadmap/ellipsoid_clt_signed_interpolation.lean)

In (3) take $p=d+2$, $q=d$ and condition on the other variables. The prefactor is asymptotic to $2/\sqrt d$. Since the replacement sum has order $d^2$ terms, this bound would control the trace contribution if the averaged residual norm were $o(d^{-3/2})$. Such a rate for the cavity Hessian is unproved. The centered tangent-projection term in (3) also needs control, or cancellation against the trace term.

A two-sided feasible chord in a sufficiently large spectral subspace accepts either insertion law with high probability. Summed over the replacement indices, the signed contribution of these cavities vanishes. [Spectral margin and localization proof](cavity-spectral-margins.md)

## The signed gap as a Hessian integral

Let $K$ be uniform on the $m$ replacement locations, independently of the hybrid row noises. Average (1) over the $K$-th cavity and over both radii, using the zero test on empty or bad cavities. Write $S_{d,m}$ for the signed sum [`signedResponse`](../../roadmap/ellipsoid_clt_transfer.lean). The crossing identity, followed by the band estimate, gives for $m\asymp d^2$, $\eta=d^{-3}$,

$$
S_{d,m}
=\frac m2\int_0^1\mathbb E\!\left[
\left(\frac{R^2}{d}\Pi_u-\frac{2RR'}{d^2}I_V\right):
D_V^2 f_{C_K,\eta}(M_t)\right]dt+O(d^{-1/2}). \tag{2}
$$

For the link with the Lean inverse-radius definition, draw the independent test radius after the angular variables. At $y=1/R>0$ the true linear test lies below $y$ exactly when $\langle Ruu^\top,X\rangle<1$. The one-leg linear test at $y$ gives the same equivalence with $\langle(R/d)I+\sqrt{2RR'}H^0/d,X\rangle<1$. The complementary weak inequalities hold as well. Convexity identifies straddling with feasibility up to ties, whose mass vanishes by the band estimate. Thus (2) can be obtained directly from the definition of the fluxes without assuming a CLT for either endpoint.

Balance would require the **signed integral** in (2) to be $o(1/m)$. Under the manuscript’s lower bound and one-leg limit, multiplying the integral by $m/2$ gives a strictly positive limit inferior. Smoothing at this bandwidth gives finite derivative bounds for each dimension, but those bounds grow as the bandwidth shrinks. Taking an operator norm before averaging discards the cancellation. Even small operator norms for all the witnesses allow order-one conditional discrepancies on some good cavities. [Conditional counterexamples](signed-angular-cavities.md)

## Gaussian averaging at a fixed critical width

Let $S_d(n)=\sum_{k<n}(A_k-J_k)$ be the original signed response. Given the proposed one-leg profile, the following condition is equivalent in Lean to signed balance along **every** critical schedule. For every fixed $x\in\mathbb R$ and $Z\sim N(0,1)$,
$$
\mathbb E\, S_d\!\left(\lfloor c_d+\sigma d(x-Z)\rfloor_{\mathbb N}+1\right)\longrightarrow 0,
\qquad c_d=\operatorname{center}(d).
$$
Here $\lfloor\cdot\rfloor_{\mathbb N}$ is the nonnegative integer floor used by `crossingIndex`. The standard deviation in row count is asymptotically $\sigma d$, comparable to the critical window itself. One fixed smoothing width suffices, with every center $x$ tested.

To prove the equivalence, first project $S_d(n)$ onto $[-1,1]$, the range of an actual probability difference. At each fixed offset, the CDF of the standardized last fitting prefix plus this bounded response converges to the proxy CDF by the vanishing comparison error. Dominated convergence transfers the relation to Gaussian averages. The smoothed threshold laws have characteristic functions sharing the nonzero factor $e^{-t^2/2}$, so division and Lévy's theorem recover the original limit.

The clipping can be removed in $L^1$. The finite cavity estimate bounds $|S_d(n)|$ by two uniformly for $d^2/8\le n-1$ and $n\le d^2$ once $d$ is sufficiently large. Outside that range, the randomized count is bounded by an integrable quadratic function of the Gaussian shift, uniformly in $d$ for each fixed center. The contribution of the clipping error therefore tends to zero. Under the manuscript’s bounds, Fatou’s lemma applied to the clipped response gives a strictly positive limit inferior for the displayed average at every $x$. [Signed Gaussian averaging equivalence](../../roadmap/ellipsoid_clt_smoothed_transfer.lean) · [Gaussian deconvolution](../../roadmap/ellipsoid_clt_gaussian_smoothing.lean)

## Averaging the comparison over a Poisson row count

Poisson averaging permits a comparison on the full critical row-count scale. Put
$c_d=\operatorname{center}(d)$ and $\lambda_d(\alpha)=c_d-\alpha d$, which is positive eventually for each fixed $\alpha$. Let $h_d(a,b)$ be the common-level fitting probability with $a$ true and $b$ one-leg rows. For $\lambda>0$ and $0\le t\le1$, take independent $A\sim\operatorname{Pois}(\lambda t)$ and $B\sim\operatorname{Pois}(\lambda(1-t))$. Set $F_d(\lambda,t)=\mathbb E h_d(A,B)$. The finite-intensity add-one formula gives
$$
\partial_t F_d(\lambda,t)=\lambda\,\mathbb E\big[h_d(A+1,B)-h_d(A,B+1)\big]. \tag{4}
$$
The derivative is one-sided at the two endpoints. To verify (4), condition on $N=A+B$. Given $N=n$, the true count is binomial with parameters $(n,t)$. Differentiating the degree-$n$ Bernstein mixture gives $n$ times the signed increment averaged over a binomial background of size $n-1$. The derivative has absolute value at most $n$ throughout $[0,1]$. Since $\mathbb E N=\lambda$, summation commutes with differentiation. If $p_n=\Pr(N=n)$, the identity $np_n=\lambda p_{n-1}$ turns the resulting average into (4). Integrating in $t$ compares the two pure laws at the same Poisson row count. On the true side the all-true common-level probability equals the actual fitting probability for $N\ge d$. The difference on $N<d$ vanishes at these intensities since $\lambda_d\sim d^2/4$.

Suppose the one-leg fitting probability has a continuous limiting profile $G(x)$ at each critical offset $x$. The original conjecture would follow if (5) held at **every fixed** $\alpha$. Draw $(A,B)$ at $\lambda=\lambda_d(\alpha)$ in the integrand.
$$
\int_0^1 \mathbb E\big[h_d(A+1,B)-h_d(A,B+1)\big]\,dt
=o(\lambda_d^{-1})=o(d^{-2}). \tag{5}
$$
Indeed, define the nondecreasing actual profile $g_d(x)$ as the fitting probability at $\max(0,\lfloor c_d-xd\rfloor)$ rows. If $N\sim\operatorname{Pois}(\lambda_d(\alpha))$, the offset $(c_d-N)/d$ has mean $\alpha$ and variance $\lambda_d(\alpha)/d^2\to1/4$. Its centered characteristic function is $\exp(\lambda_d(e^{-is/d}-1+is/d))\to e^{-s^2/8}$, so the offset converges in distribution to $\alpha+Z$, where $Z\sim N(0,1/4)$. At its sampled offsets $g_d$ gives exactly the fitting probability at $N$.

From any subsequence, Helly selection gives a further subsequence along which $g_d$ converges at all continuity points of a bounded monotone function $g$. For any sequence $x_d\to x$ at a continuity point of $g$, monotonicity also gives $g_d(x_d)\to g(x)$ by bracketing $x_d$ between fixed continuity points. Couple the offsets by their quantiles to obtain almost sure convergence to $\alpha+Z$. This variable avoids the countably many discontinuities of $g$. Bounded convergence now gives Poisson averages tending to $\mathbb E g(\alpha+Z)$, and the surrogate averages tend to $\mathbb E G(\alpha+Z)$ by the same argument. Equations (4) and (5) imply that these two Gaussian convolutions agree for every $\alpha$. Taking distributional derivatives and Fourier transforms gives
$$
e^{-s^2/8}\big(\widehat{dg}(s)-\widehat{dG}(s)\big)=0.
$$
The derivative measures are finite. Uniqueness of their Fourier transforms gives $dg=dG$, and the original convolution equality fixes the additive constant. Since $G$ is continuous, monotonicity gives $g=G$ everywhere. Every subsequence has this same limit, which also gives convergence along any moving offset $x_d\to x$.

Lean verifies the Poisson splitting identity, the add-one derivative for finite count cutoffs, the integrated comparison for the full Poisson law, and the finite-dimensional bound $\Pr(N<d)$ for the actual endpoint. The proof interchanges the count sum with the interpolation integral using the Poisson probabilities as a summable bound. The pointwise infinite-count derivative and de-Poissonization argument are on paper. [Poisson row-count lemmas](../../roadmap/ellipsoid_clt_signed_interpolation.lean#L322)

Under the manuscript’s lower bound and one-leg limit, (5) must fail. The same subsequence argument gives a strictly positive Gaussian average of the profile gap, which by (4) is the subsequential limit of the integral in (5) multiplied by $\lambda_d$.
