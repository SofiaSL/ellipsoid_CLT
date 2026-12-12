# Conditional counterexamples for the signed angular comparison

For a fixed normalized cavity, how much can the extension probability change when a true row is replaced by a one-leg surrogate row? Two-dimensional cavities give differences of either sign that stay bounded away from zero as $d\to\infty$. A cavity with a growing variable block gives a limiting gap of $\Phi(1/\sqrt2)-1/2$ even when **every** witness has trace one and operator norm $O(1/d)$. The examples admit linearly independent background measurements at the critical row count. Their implications concern conditional estimates. The probability of encountering these cavities under random sampling is a separate issue.

## From a cavity to two extension probabilities

Write $\langle A,X\rangle=\operatorname{tr}(AX)$ on real symmetric matrices. Given $n=m-1$ background rows with affine measurements $A_1,\dots,A_n$, define

$$
C=\{X\succeq0:\langle A_i,X\rangle=1\text{ for }1\le i\le n\},
\qquad
p_F(C)=\Pr\{\exists X\in C:\langle A_F,X\rangle=1\}.
$$

The inserted row is independent of the background. In the project's normalization its two laws are

$$
A_T=gg^\top,\qquad A_J=(R/d)I+\sqrt2\,sH^0,\qquad
s=\sqrt{RR'}/d,\qquad H^0=H-(\operatorname{tr}H/d)I .
$$

Here $g$ is standard Gaussian, $R,R'$ are independent $\chi_d^2$, and $H$ is independent of both radii. The diagonal entries of the symmetric $H$ are independent $N(0,1)$, and its upper off-diagonal entries are independent $N(0,1/2)$, independent of the diagonal. Conditional on a good cavity the common full-radial term cancels from the angular-minus-ghost discrepancy, leaving the sign convention $p_T(C)-p_J(C)$. The good-cavity test is $n^{-1}\sum_i A_i\succeq I/2$. [Row laws](../../roadmap/ellipsoid_clt_models.lean) · [Cavity and flux definitions](../../roadmap/ellipsoid_clt_transfer.lean)

We use replacement index $k=0$, so **all background rows come from the one-leg model**. Every symmetric $A$ of positive trace is in the topological support of this affine row law. Indeed, choose $R=\operatorname{tr}A$, $R'=d$ and $H^0=(A-(R/d)I)/(\sqrt2\,s)$. Gaussian input vectors and a symmetric raw Gaussian input array can realize these values. The input map is continuous and its law has full support. Thus every open neighborhood of any specified finite tuple of such matrices has positive probability. The exact tuple has probability zero.

## A rank-two cavity with either sign

Fix a rank-two orthogonal projection $P$ and a number $b>1/2$. Take background measurements $bI$ and $bI+\varepsilon(I-P)$ with $\varepsilon>0$. Both exceed $I/2$ strictly. Their equations give $\operatorname{tr}X=1/b$ and $\operatorname{tr}((I-P)X)=0$. For $X\succeq0$ the latter trace is $\|(I-P)X^{1/2}\|_F^2$, so $X=PXP$. Thus

$$
C_b=\{X\succeq0:X=PXP,\ \operatorname{tr}X=1/b\}.
$$

The image of $X\mapsto\langle A,X\rangle$ on $C_b$ is the interval between the extreme eigenvalues of the compression $PAP|_{\operatorname{ran}P}$ divided by $b$. All intermediate values follow by convexity. For $A_T$ the two eigenvalues are $0$ and $\|Pg\|^2\sim\chi_2^2$. Consequently $p_T(C_b)=e^{-b/2}$ exactly.

For $A_J$, the compressed matrix converges in law to $I_2+\sqrt2G_2$, where $G_2$ has the two-dimensional law of $H$. This follows from $R/d,s\to1$ and $\operatorname{tr}H/d\to0$ in probability. With independent standard normals $Z_0,Z_1,Z_2$, write

$$
\sqrt2G_2=
\begin{pmatrix}
Z_0+Z_1 & Z_2\\ Z_2 & Z_0-Z_1
\end{pmatrix},
\qquad U=\sqrt{Z_1^2+Z_2^2}.
$$

The limiting acceptance event is $|b-1-Z_0|\le U$. Its boundary has probability zero. Using $\Pr(U\ge t)=\exp(-t^2/2)$ for $t\ge0$ and completing the square,

$$
\lim_{d\to\infty}p_J(C_b)
=\mathbb E\exp[-(b-1-Z_0)^2/2]
=\frac{1}{\sqrt2}\exp[-(b-1)^2/4].
$$

The limiting discrepancy is $e^{-1/2}-1/\sqrt2<0$ at $b=1$, and $e^{-2}-e^{-9/4}/\sqrt2>0$ at $b=4$. Even a one-sided conditional ordering fails on good cavities.

## A cavity with uniformly large effective rank

Let $E$ have rank $r=\lfloor d/2\rfloor$, with $\operatorname{ran}P\subset\operatorname{ran}E$, and set $F=(E-P)/(r-2)$. Fix $a>0$, take $d$ large enough that $\delta=a/\sqrt r<1$ and $r>2$, and define

$$
C_d(a)=\{(1-\delta)F+\delta Y:
Y\succeq0,\ PYP=Y,\ \operatorname{tr}Y=1\}.
$$

Each witness has trace one. Orthogonality of the two blocks gives

$$
\|X\|_F^2=\frac{(1-\delta)^2}{r-2}+\delta^2\|Y\|_F^2
\le \frac{(1-\delta)^2}{r-2}+\frac{a^2}{r}.
$$

A rank-one $Y$ attains equality. Therefore the minimum effective rank $(\operatorname{tr}X)^2/\|X\|_F^2$ on this cavity is asymptotic to $r/(1+a^2)$. The largest possible eigenvalue of $X$ is $\max\{(1-\delta)/(r-2),\delta\}$, which tends to zero.

### True extension

Write $Q=\|(E-P)g\|^2/(r-2)$ and $S=\|Pg\|^2$. These are independent, with $(r-2)Q\sim\chi_{r-2}^2$ and $S\sim\chi_2^2$. As $Y$ varies, the measurements range from $(1-\delta)Q$ to $(1-\delta)Q+\delta S$. The CLT gives $\sqrt r(1-\delta)(Q-1)\Rightarrow W\sim N(0,2)$, independent of $S$. The limiting event is $W\le a\le W+aS$. Its boundary has probability zero. Conditioning on $W$ and integrating its normal density gives

$$
p_T(a):=\lim_{d\to\infty}p_T(C_d(a))
=\mathbb E[\mathbf1_{\{W\le a\}}\exp((W-a)/(2a))]
=\exp[-1/2+1/(4a^2)]\,\Phi((a-1/a)/\sqrt2).
$$

### One-leg extension

Let $t_d=\operatorname{tr}H/d$ and $\langle H,F\rangle$ be the average of the $r-2$ diagonal entries on $\operatorname{ran}(E-P)$ in an adapted orthonormal basis. The canonical Gaussian law is invariant under orthogonal conjugation since it is standard Gaussian for the Frobenius inner product. Define the common part of the scaled surrogate measurement by

$$
B_d=\sqrt r(R/d-1)+\sqrt{2r}\,s(1-\delta)\langle H^0,F\rangle .
$$

The two endpoints of $\sqrt r(\langle A_J,X\rangle-1)$ are $B_d+\sqrt2\,a s(\lambda_{\min}(G_2)-t_d)$ and its analogue with $\lambda_{\max}$. Here $G_2$ is the uncentered compression of $H$ to $P$.

To check the joint limit, $\|F-I/d\|_F^2=1/(r-2)-1/d$. Hence $\sqrt{2r}\langle H^0,F\rangle$ is Gaussian of variance $2r(1/(r-2)-1/d)\to1$. Its covariance with either diagonal entry of $G_2$ is $-\sqrt{2r}/d\to0$, and the off-diagonal covariance vanishes. Joint Gaussianity gives independence from $G_2$ in the limit. The independent radial term $\sqrt r(R/d-1)$ tends to $N(0,1)$ since $r/d\to1/2$. Finally $s\to1$, $1-\delta\to1$ and $t_d\to0$ in probability. Thus $(B_d,G_2)\Rightarrow (W,G_2)$ with $W\sim N(0,2)$ independent of $G_2$.

Using the two-by-two representation above, the limiting acceptance event is $|W+aZ_0|\le aU$. Its boundary has probability zero and $W+aZ_0\sim N(0,2+a^2)$ independently of $U$. The Rayleigh survival function gives

$$
p_J(a):=\lim_{d\to\infty}p_J(C_d(a))
=\mathbb E\exp[-(W+aZ_0)^2/(2a^2)]
=\frac{a}{\sqrt{2+2a^2}} .
$$

At **$a=1$**, $p_T(1)=e^{-1/4}/2$ and $p_J(1)=1/2$. The limiting discrepancy is approximately $-0.11060$, with minimum effective rank asymptotic to $d/4$. An estimate based only on good-cavity compactness, large effective rank, and small operator norm relative to trace therefore cannot control the signed response.

## A growing block with every eigenvalue of order at most $1/d$

The variable block can also contain many directions while carrying little trace. Keep $r=\lfloor d/2\rfloor$, change $P$ to rank $p=\lfloor\sqrt r\rfloor$, set $F=(E-P)/(r-p)$, and use the same definition of $C_d$ with **$\delta=a/(p\sqrt r)$**. Here $a>0$ is fixed. Every witness has unit trace and

$$
\|X\|_{\rm op}\le\max\{(1-\delta)/(r-p),\delta\}=O(d^{-1}),
\qquad
\|X\|_F^2=(1-\delta)^2/(r-p)+O(\delta^2)\sim 1/r
$$

uniformly, since $\|Y\|_F\le1$. Even $\|X\|_{\rm op}/\|X\|_F=O(d^{-1/2})$ for every witness. Yet the conditional gap has a strictly positive limit.

For the true insertion the lower endpoint is $(1-\delta)Q$, where $(r-p)Q\sim\chi_{r-p}^2$. The upper endpoint adds $\delta S$ with $S\sim\chi_p^2$ independent of $Q$. The lower endpoint uses $p\ge2$ so the rank-one compression has a zero eigenvalue. After centering at $1$ and scaling by $\sqrt r$, the endpoints converge jointly in distribution to $(W,W+a)$ for $W\sim N(0,2)$. Indeed $\sqrt r(Q-1)\Rightarrow W$, $\sqrt r\,\delta Q\to0$ and $\sqrt r\,\delta S=aS/p\to a$ in probability. Thus the true acceptance probability tends to $\Phi(a/\sqrt2)-1/2$.

For the surrogate the centered, scaled endpoints share the same $B_d$ as before with the new $F,\delta$. Its variance calculation uses $\|F-I/d\|_F^2=1/(r-p)-1/d$, so $B_d\Rightarrow W$. The two endpoint corrections now have absolute value bounded by $\sqrt2\,(a/p)s(\|G_p\|_{\rm op}+|t_d|)$ for the canonical compression $G_p$ of $H$. To see $\|G_p\|_{\rm op}=O_{\mathbb P}(\sqrt p)$, choose a $1/4$-net of the unit sphere of size at most $9^p$ by volume comparison. The spectral norm is at most twice the largest $|u^\top G_pu|$ on the net, and each $u^\top G_pu$ is standard normal. A union bound at $3\sqrt p$ gives a probability tending to zero. Hence both corrections converge to zero in probability and the endpoints converge jointly to $(W,W)$. The closed event that the two endpoints straddle zero then has limiting probability zero by $\Pr(W=0)=0$.

Taking $a=1$ gives a limiting signed gap of $\Phi(1/\sqrt2)-1/2\approx0.26025$. The gap here comes from optimizing over the directions inside the small block. A trace-$\delta$ witness can align that block with $Pg$.

## Realization with independent background measurements

Take $n=m-1$ with $m=d(d+1)/4+O(d)$, and let $D=d(d+1)/2$. Each example can have **$n$ linearly independent matrices** as its background rows. This implies independence of the $n-1$ row differences from a fixed background row. Here independence refers to linear rank of the measurements.

For $C_b$, let $V=\operatorname{span}C_b=\operatorname{Sym}(P)$, of dimension three. Choose $n-1$ linearly independent $L_i\in V^\perp$ beginning with $I-P$. This is possible for large $d$ because $\dim V^\perp=D-3$. Use $bI$ and $bI+\varepsilon_i L_i$ as the $n$ rows, with positive $\varepsilon_i$ small enough that every row exceeds $I/2$. The first two equations cut out $C_b$ and the others hold on it. The rows are linearly independent since $bI\notin V^\perp$.

For $C_d(a)$ write $X_*=(1-\delta)F+\delta P/2$ and $V=\operatorname{span}\{X_*\}+\operatorname{Sym}_0(P)$, again of dimension three. Here $\operatorname{Sym}_0(P)$ consists of traceless symmetric matrices supported on $P$. Let $\operatorname{Sym}(E)$ denote symmetric matrices supported on $E$. Take $I-E$ and a basis of $\operatorname{Sym}(E)\cap V^\perp$ as initial directions $L_i$. They are independent and belong to $V^\perp$. Their number is $1+r(r+1)/2-3$, which is less than $n-1$ for large $d$. Extend them to $n-1$ independent directions in $V^\perp$, and use the rows $I$, $I+\varepsilon_i L_i$ with positive $\varepsilon_i$ small enough to make every row strictly larger than $I/2$.

The equations first force trace one and support on $E$. The equations from $\operatorname{Sym}(E)\cap V^\perp$ then force $X\in V$. Inside $V$ the trace-one condition gives $X=X_*+Z$ with $Z\in\operatorname{Sym}_0(P)$. Positive semidefiniteness is exactly $P/2+Z/\delta\succeq0$, so this slice is exactly $C_d(a)$. The extra directions preserve all its witnesses. Linear independence of the rows follows from $I\notin V^\perp$.

For a block of rank $p$, replace $P/2$ by $P/p$ in this argument. Now $\dim V=p(p+1)/2$. The number of prescribed $L_i$ is $1+r(r+1)/2-p(p+1)/2\le n-1$, and $n-1\le D-p(p+1)/2$ for all sufficiently large $d$. Thus there is room to complete the background to full row rank in the growing-block example as well.

## Positive-probability neighborhoods at each fixed dimension

The exact constructions force support in a proper subspace of $\mathbb R^d$. The following perturbation shows that each discrepancy persists on an open set of background tuples, with full row rank and a positive-definite witness.

For fixed $d$ and $0<\eta<1$ let $T_\eta X=(1-\eta)X+\eta(\operatorname{tr}X)I/d$, and replace $A_i$ by $(T_\eta^{-1})^*A_i$, with adjoint in the Frobenius inner product. Invertibility preserves row rank. The background still exceeds $I/2$ row by row for sufficiently small $\eta$. Every $X$ in the old cavity has positive trace, so $T_\eta X$ is positive definite and satisfies all the new equations. The new cavities converge to the old cavity in Hausdorff distance as $\eta\downarrow0$. For the lower inclusion use $T_\eta X\to X$ uniformly on the old compact cavity. For the upper inclusion take convergent subsequences using the common trace bound $2$ and pass to the limit in the equations.

At any fixed, sufficiently small $\eta>0$ the cavity depends continuously in Hausdorff distance on all the background rows. For details, write $L$ for the surjective background measurement map and take a strictly feasible $X_0$. Nearby maps $L'$ have bounded right inverses $B'=(L')^*(L'(L')^*)^{-1}$. Given a feasible $X$, mix it with $X_0$ to obtain $X_t=(1-t)X+tX_0\succeq t\lambda_{\min}(X_0)I$. Correct $X_t$ to $X_t+B'(\mathbf1-L'X_t)$. For fixed $t>0$ this correction tends uniformly to zero on the trace-bounded cavity, so it preserves positive definiteness for $L'$ close enough to $L$. Letting $t\downarrow0$ gives the lower inclusion. Compactness gives the upper inclusion as before.

Finally $p_T$ and $p_J$ are continuous under these Hausdorff limits. For $A_T$, condition on $u=g/\|g\|$. The inserted inverse radius $1/\|g\|^2$ has a continuous CDF, and the interval of accepted inverse radii has endpoints equal to the minimum and maximum of $u^\top Xu$ over the cavity. For $A_J$, condition on $R',H$. The accepted inverse radii form the range on the cavity of the continuous function

$$
X\longmapsto \left(\frac{v+\sqrt{v^2+4\operatorname{tr}X/d}}{2}\right)^2,
\qquad v=\sqrt{2R'}\langle H^0,X\rangle/d .
$$

Indeed this is the unique positive solution of $y=\operatorname{tr}X/d+v\sqrt y$ for $y=1/R$. All the cavities here are compact and convex, contain only positive-trace witnesses, and give intervals by continuity. Minima and maxima of a continuous function converge under Hausdorff convergence inside a common compact set. Taking CDF increments and then bounded convergence proves the claimed continuity.

For each large fixed $d$, one can therefore choose $\eta$ and then an open neighborhood of the perturbed rows with discrepancy as close to that of the original cavity as desired. The minimum effective rank and the maximum operator norm relative to trace can likewise be kept arbitrarily close to their original values, by continuity on a compact neighborhood bounded away from trace zero. These open sets have positive product probability for one-leg background rows. Their probabilities may vanish arbitrarily fast as $d$ grows. The theorem asks for the signed sum **after averaging over each actual hybrid background**. Its conclusion remains open.
