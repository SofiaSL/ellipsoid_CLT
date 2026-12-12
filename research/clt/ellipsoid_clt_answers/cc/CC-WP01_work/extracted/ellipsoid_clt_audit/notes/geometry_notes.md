# Deep geometry audit of the ellipsoid critical-window heuristic

## Status and scope

This is an intermediate research note prepared on 8 December 2026. It audits the cached primary blog post at https://sofia.lc/blog/ellipsoid_sharpened and the local WP01 centering review. It does not prove a critical-window theorem for the original rank-one Gaussian measurement model.

The main new results derived here are:

1. An explicit exponentially small bound for the difference between the affine GOE surrogate and its homogeneous Haar-cone formulation.
2. A complete critical-profile theorem for a trace-axis deformation of the PSD cone of size \(1/d\), including the unchanged variance.
3. A regular independent-row model with exactly the same first two feature moments as the rank-one and GOE models, but with a rigorously shifted order-\(d\) transition. Its leading threshold is still \(d^2/4\).
4. A parameterized version of that example with an arbitrary limiting order-\(d\) centering shift, even though every standardized one-dimensional feature projection becomes Gaussian.
5. An explicit algebraic event distinguishing the actual contrast span from a Haar span with probability one.

The trace-cone proof, the chi-square radial example, and the general radial/capacity extension were independently checked by the sibling audit agent. These are new analytic derivations, not proof-assistant formalizations or an external peer review.

The mathematically justified message is precise: the Gaussian surrogate calculation in the blog is sound; transferring its *critical* center and variance to the rank-one model is an additional universality assertion. Matching first and second feature moments, even together with a first-order threshold theorem, does not make that assertion automatic.

## 1. Normalizations

Let
\[
\mathcal H_d=\operatorname{Sym}(d),\qquad
p=\frac{d(d+1)}2,\qquad
\mu_d=\frac p2.
\]
The inner product is \(\langle A,B\rangle=\operatorname{Tr}(AB)\).

Write
\[
e=I/\sqrt d,\qquad
P_I(B)=\frac{\operatorname{Tr}B}{d}I,\qquad
\mathcal H_d^0=e^\perp.
\]
A canonical Frobenius Gaussian \(H\) has independent standard normal coordinates in an orthonormal basis of \(\mathcal H_d\). Thus its diagonal entries have variance one and its off-diagonal entries have variance \(1/2\). The standard GOE matching \(gg^\top-I\) is \(\sqrt2 H\).

The normalized rank-one feature is
\[
Q=\frac{gg^\top-I}{\sqrt2},\qquad g\sim N(0,I_d).
\]
It has mean zero and covariance identity on \(\mathcal H_d\):
\[
\mathbb E\langle Q,A\rangle\langle Q,B\rangle
=\operatorname{Tr}(AB).
\]

Two constants recur:
\[
a_*=\frac{16}{9\pi^2}=0.180126548697489\ldots,
\qquad
\sigma^2=\frac4{\pi^2}-\frac14
=0.155284734569351\ldots.
\]
The standard deviation is \(\sigma=0.394061841047\ldots\).

For rows \(B_1,\ldots,B_m\in\mathcal H_d\), the common-level event is
\[
\exists X\succeq0,\quad X\ne0,\quad
\langle B_1,X\rangle=\cdots=\langle B_m,X\rangle.
\]
Equivalently, a nonzero PSD matrix lies in the orthogonal complement of the contrast span
\[
T=\operatorname{span}\{B_i-B_1:2\le i\le m\}.
\]
One may normalize a nonzero PSD witness to have trace one or trace \(d\); this does not change the event.

The critical sample count is
\[
m=\mu_d-\alpha d+o(d).
\]
A translated Gaussian profile is written
\[
\Phi\left(\frac{\alpha+b}{s}\right).
\]
Here \(b>0\) means greater feasibility and a transition location \(\mu_d+bd\).

## 2. The blog's affine GOE reduction is valid

### 2.1 Deterministic equivalence on a positive-average event

Let \(G_i=\sqrt2 H_i\), with independent canonical Frobenius Gaussian matrices \(H_i\), and consider the blog's affine equations
\[
\langle G_i,X\rangle=1-\operatorname{Tr}X,\qquad X\succeq0.
\]
Equivalently, \(\langle I+G_i,X\rangle=1\).

Let \(\overline G=m^{-1}\sum_iG_i\). If
\[
I+\overline G\succ0,
\]
then affine feasibility is exactly equivalent to the common-level contrast-kernel event.

The forward implication is immediate. Conversely, let \(X\succeq0\), \(X\ne0\), be orthogonal to every \(G_i-G_1\). All its affine measurements have the common value
\[
\langle I+\overline G,X\rangle>0.
\]
Divide \(X\) by that positive scalar to obtain an affine fit.

For the actual rank-one matrices \(A_i=g_i g_i^\top\), the corresponding average is positive definite almost surely once \(m\ge d\). Thus the actual affine-to-common-level equivalence is exact almost surely, without a high-probability approximation.

### 2.2 An explicit exponential error bound

The matrix \(\overline G\) has the law of \(G/\sqrt m\), where \(G\) is a standard GOE matrix with diagonal variance two and off-diagonal variance one.

Take a \(1/4\)-net of the unit sphere with at most \(9^d\) points. For every symmetric matrix \(M\),
\[
\|M\|_{\mathrm{op}}
\le 2\max_{u\text{ in the net}}|u^\top M u|.
\]
For each fixed unit \(u\),
\[
u^\top\overline G u\sim N(0,2/m).
\]
The union bound therefore gives
\[
\Pr(\|\overline G\|_{\mathrm{op}}\ge1)
\le 2\exp(d\log9-m/16).
\]
Consequently,
\[
\boxed{
\left|\Pr(\text{affine GOE fit})-\Pr(\text{Haar cone event})\right|
\le 2\exp(d\log9-m/16).
}
\]
At \(m\asymp d^2\), this is exponentially small in \(d^2\). It cannot generate an order-\(d\) centering correction.

### 2.3 Why the contrast kernel is exactly Haar

Choose an orthogonal matrix on the sample index space whose first row is \(m^{-1/2}\mathbf1^\top\). Applying it to the \(m\) independent Gaussian feature rows produces:

- the scaled sample mean \(\sqrt m\,\overline G\);
- \(m-1\) independent isotropic Gaussian contrasts.

These are independent. The contrast span is therefore Haar of dimension \(m-1\), and its orthogonal complement is Haar of codimension \(m-1\). The sample mean is independent of that subspace.

This is an exact Gaussian invariance statement. It is stronger than covariance isotropy.

## 3. Exact Haar offsets, intrinsic volumes, and the reference CLT

Let \(K_d=\operatorname{PSD}(d)\), and let \(V_d\) have its conic intrinsic-volume distribution. Write
\[
v_j=\Pr(V_d=j),\qquad
h_j=\sum_{\ell\ge j,\ \ell\equiv j\ (2)}v_\ell.
\]

For a Haar subspace of codimension \(m-1\), the conic Crofton formula gives
\[
q_H(d,m)=2h_m.
\]
Interlacing gives
\[
\Pr(V_d\ge m)\le q_H(d,m)\le\Pr(V_d\ge m-1).
\]

Self-duality implies \(\mathbb EV_d=p/2=\mu_d\), and the PSD variance asymptotic is
\[
\operatorname{Var}(V_d)
=\left(\frac4{\pi^2}-\frac14\right)d^2+o(d^2).
\]
The Goldstein--Nourdin--Peccati theorem gives
\[
\frac{V_d-\mu_d}{d}\Rightarrow N(0,\sigma^2).
\]
The two interlacing bounds therefore prove
\[
q_H(d,\mu_d-\alpha d+o(d))
\longrightarrow \Phi(\alpha/\sigma).
\]
Together with Section 2, this proves the same profile for the blog's affine GOE surrogate.

### 3.1 Exact reflection

Self-duality and conic Gauss--Bonnet imply
\[
\boxed{q_H(d,m)+q_H(d,p+2-m)=1.}
\]
The finite-dimensional reflection midpoint is
\[
\boxed{\mu_d+1,}
\]
not \(\mu_d\). The difference is only order one and disappears on the scale \(d\).

### 3.2 The sequential threshold

In an infinite independent row stream, let \(N_H\) be the largest feasible prefix. Almost surely \(1\le N_H\le p\), and
\[
q_H(d,m)=\Pr(N_H\ge m).
\]
The reflection identity gives
\[
N_H\overset d=p+1-N_H,\qquad
\boxed{\mathbb E N_H=\mu_d+\frac12.}
\]

There is also an exact distributional relation. Writing \(r_k=\Pr(N_H=k)\),
\[
r_k+r_{k+1}=2v_k.
\]
Thus, on a constructed coupling,
\[
V_d\overset d=N_H-B,\qquad
B\sim\operatorname{Bernoulli}(1/2)
\]
with \(B\) independent of \(N_H\). In particular,
\[
\boxed{\operatorname{Var}(N_H)=\operatorname{Var}(V_d)-\frac14.}
\]

### 3.3 The two Gaussian variances must not be confused

For a canonical Frobenius Gaussian \(H\), let
\[
F_0(H)=\|H_+\|_F^2.
\]
Its mean is \(\mu_d\), but its variance is
\[
\operatorname{Var}(F_0)
=\left(\frac4{\pi^2}+\frac14\right)d^2+o(d^2).
\]
The Master Steiner formula says that \(F_0\), conditional on \(V_d\), is chi-square with \(V_d\) degrees of freedom. Hence
\[
\operatorname{Var}(F_0)=\operatorname{Var}(V_d)+2\mathbb EV_d.
\]
The extra limiting variance is \(1/2\) after dividing by \(d^2\).

The blog's final constant is the correct intrinsic-volume constant. Its phrase that this is computed from the squared projection norm should be understood as including this deconvolution, not as asserting equality of the two variances.

## 4. What moment matching does not supply

The rank-one row law is invariant under conjugation by \(O(d)\):
\[
Q\overset d=UQU^\top.
\]
The GOE law is invariant under the full orthogonal group of the \(p\)-dimensional Frobenius space. Covariance identity does not promote the first invariance to the second.

Indeed, if the joint row array is fully \(O(p)\)-invariant and its contrast span has deterministic dimension \(m-1\), that span is Haar regardless of the radial row distribution. This explains why the Gaussian calculation is particularly clean. The rank-one distribution has much more structure.

### 4.1 A probability-one algebraic obstruction

For the actual rows,
\[
Q_i-Q_j=\frac{g_i g_i^\top-g_jg_j^\top}{\sqrt2}
\]
is a nonzero matrix of rank at most two almost surely. Therefore the actual contrast span contains such a matrix whenever \(m\ge2\).

Let \(T\) instead be Haar of dimension \(k=m-1\) in \(\operatorname{Sym}(d)\). If
\[
\boxed{k+(2d-1)\le p,}
\]
then almost surely \(T\) contains no nonzero symmetric matrix of rank at most two.

Here is a real-geometric proof. The manifold of symmetric matrices of rank exactly \(r\) has dimension
\[
r(d-r)+\frac{r(r+1)}2
=rd-\frac{r(r-1)}2.
\]
Intersecting with the unit Frobenius sphere reduces the dimension by one. For rank two this is \(2d-2\). For each unit rank-two matrix \(A\), the \(k\)-planes containing its line form a Grassmannian of dimension
\[
(k-1)(p-k).
\]
The incidence set consequently has dimension at most
\[
(2d-2)+(k-1)(p-k).
\]
This is strictly below \(\dim\operatorname{Gr}(k,p)=k(p-k)\) precisely under the displayed integer inequality. Cover the rank strata and incidence sets by countably many smooth charts. Their lower-dimensional images have zero Grassmannian volume. Rank one is handled by the same argument with smaller dimension.

At every fixed critical-window location, the inequality holds for all sufficiently large \(d\). Thus the rank-one contrast-span law and Haar law are mutually singular. Their Grassmannian total-variation distance is one.

This does not rule out universality of one particular cone-intersection event. It rules out replacing that task by a strong approximation of the entire random subspace.

### 4.2 Generic contrast rank

For the actual model, the contrast dimension is \(m-1\) almost surely when \(m\le p+1\). To see this, the following \(p+1\) rank-one matrices are affinely independent:
\[
0,\quad e_i e_i^\top\ (1\le i\le d),\quad
(e_i+e_j)(e_i+e_j)^\top\ (i<j).
\]
The nonzero matrices span all of \(\operatorname{Sym}(d)\). A suitable determinant minor is thus a nonzero polynomial in the sample coordinates. Gaussian absolute continuity makes its zero set null.

Common whitening preserves matrix rank and sends each contrast to a congruent rank-at-most-two matrix. The same obstruction survives in the whitened centered span.

## 5. A controlled trace-axis perturbation theorem

Define
\[
A_t=\operatorname{Id}+tP_I,\qquad C_{d,t}=A_tK_d,
\]
where \(t>-1\). These are closed convex cones because \(A_t\) is invertible. In general \(A_t\) is not induced by matrix congruence.

### Theorem 5.1: critical profile under a \(1/d\) deformation

Let
\[
t_d=\frac c d+o(d^{-1}),\qquad
m=\mu_d-\alpha d+o(d),
\]
where \(c,\alpha\) are fixed. For a Haar subspace \(L\) of codimension \(m-1\),
\[
\boxed{
\Pr(L\cap C_{d,t_d}\ne\{0\})
\longrightarrow
\Phi\left(\frac{\alpha-a_*c}{\sigma}\right).
}
\]
Moreover,
\[
\delta(C_{d,t_d})
=\mu_d-a_*cd+o(d),
\]
and the intrinsic-volume variance divided by \(d^2\) tends to \(\sigma^2\).

This is a controlled family with the same leading threshold \(d^2/4\) but an order-\(d\) center displacement. The proof follows.

### 5.1 A uniform deterministic expansion of Gaussian projection energy

For fixed \(H\), set
\[
F_t(H)=\|\Pi_{C_{d,t}}H\|_F^2
=\max_{X\succeq0}
\{2\langle H,A_tX\rangle-\|A_tX\|_F^2\}.
\]
Let \(X_t\) be the unique maximizer; \(X_0=H_+\).

For \(|t|\le1/2\), cone projection gives
\[
\|A_tX_t\|_F\le\|H\|_F,\qquad
\|X_t\|_F\le2\|H\|_F.
\]
The variational inequalities at \(X_t\) and \(X_0\) imply
\[
\|X_t-X_0\|_F
\le
4\bigl(|t|+|2t+t^2|\bigr)\|H\|_F
\le14|t|\|H\|_F.
\]
Indeed, with \(\Delta=X_t-X_0\), their sum yields
\[
\langle A_t^2\Delta,\Delta\rangle
\le
\langle (A_t-I)H-(A_t^2-I)X_0,\Delta\rangle,
\]
and the smallest eigenvalue of \(A_t^2\) is at least \(1/4\).

Write the maximized objective as
\[
f_t(X)=f_0(X)+tD_H(X)-t^2\|P_IX\|_F^2,
\]
where
\[
D_H(X)=2\langle H-X,P_IX\rangle.
\]
At \(X_0=H_+\),
\[
D_d(H):=D_H(H_+)
=-\frac2d\operatorname{Tr}(H_+)\operatorname{Tr}(H_-).
\]

Using \(X_0\) as a competitor gives the lower remainder bound
\[
F_t-F_0-tD_d(H)\ge-t^2\|H\|_F^2.
\]
For the upper bound, \(f_0(X_t)\le f_0(X_0)\), and
\[
|D_H(X_t)-D_H(X_0)|
\le
2(\|H\|_F+\|X_t\|_F+\|X_0\|_F)\|X_t-X_0\|_F
\le112|t|\|H\|_F^2.
\]
Therefore
\[
\boxed{
|F_t(H)-F_0(H)-tD_d(H)|
\le112t^2\|H\|_F^2,\qquad |t|\le1/2.
}
\]
The constant is deliberately loose; its dimension independence is what matters.

In particular, the finite-dimensional derivative is exact:
\[
\left.\frac d{dt}\delta(C_{d,t})\right|_{t=0}
=
-\frac2d\mathbb E[\operatorname{Tr}(H_+)\operatorname{Tr}(H_-)].
\]

### 5.2 Semicircle evaluation and \(L^2\) control

The empirical spectrum of \(H/\sqrt d\) converges to the semicircle law with density
\[
\frac1\pi\sqrt{2-x^2}\,\mathbf1_{|x|\le\sqrt2}.
\]
Its positive first moment is
\[
\int_0^{\sqrt2}\frac{x}{\pi}\sqrt{2-x^2}\,dx
=\frac{2\sqrt2}{3\pi}.
\]
Thus
\[
\frac{\operatorname{Tr}H_+}{d^{3/2}},
\frac{\operatorname{Tr}H_-}{d^{3/2}}
\longrightarrow
\frac{2\sqrt2}{3\pi}.
\]
This convergence holds in the moments needed here: the bound
\[
\frac{|\operatorname{Tr}H_\pm|}{d^{3/2}}
\le\frac{\|H\|_F}{d}
\]
and uniform moments of the chi-square norm give uniform integrability. Consequently,
\[
\boxed{\frac{D_d(H)}{d^2}\longrightarrow-a_* \quad\text{in }L^2.}
\]

Since \(\mathbb E\|H\|_F^4=O(d^4)\), the deterministic remainder gives
\[
\frac{F_{t_d}-F_0}{d}
\longrightarrow-a_*c
\quad\text{in }L^2.
\]
In particular, \((F_{t_d}-F_0-\mathbb E(F_{t_d}-F_0))/d\to0\) in \(L^2\). The known base PSD-energy variance asymptotic therefore yields
\[
\delta(C_{d,t_d})=\mu_d-a_*cd+o(d),
\qquad
\frac{\operatorname{Var}(F_{t_d})}{d^2}
\longrightarrow\frac4{\pi^2}+\frac14.
\]

### 5.3 Apply the general cone CLT

Let \(V_{d,t}\) denote the intrinsic-volume variable of \(C_{d,t}\). On the auxiliary coupling supplied by the Master Steiner formula,
\[
F_t\mid V_{d,t}\sim\chi^2_{V_{d,t}},
\]
and hence
\[
\operatorname{Var}(V_{d,t})
=\operatorname{Var}(F_t)-2\delta(C_{d,t}).
\]
It follows that
\[
\operatorname{Var}(V_{d,t_d})/d^2\to\sigma^2,
\qquad
V_{d,t_d}/d^2\to1/4
\]
in probability. In particular,
\[
\delta(C_{d,t_d})\to\infty,\qquad
\frac{\operatorname{Var}(V_{d,t_d})}{\delta(C_{d,t_d})}
\longrightarrow4\sigma^2>0.
\]
Theorem 1.1, Part 2, of Goldstein--Nourdin--Peccati (arXiv:1411.6265v1, printed page 5) applies to every sequence of nonempty closed convex cones satisfying exactly these two conditions. It therefore gives
\[
\frac{V_{d,t_d}-\mu_d}{d}
\Rightarrow N(-a_*c,\sigma^2).
\]
Crofton and interlacing now prove Theorem 5.1. This is the shortest proof: no additional cone-specific CLT or deconvolution theorem is needed.

### 5.3.1 Optional independent check by chi-square deconvolution

The base PSD-energy CLT and the \(L^2\) comparison also give
\[
\frac{F_{t_d}-\mu_d}{d}
\Rightarrow N\left(-a_*c,\frac4{\pi^2}+\frac14\right).
\]
This provides a separate characteristic-function verification of the variance subtraction.

For fixed real \(s\), uniformly in \(0\le V\le p\),
\[
(1-2is/d)^{-V/2}
=
\exp\left(
isV/d-s^2V/d^2+O_s(d^{-1})
\right).
\]
Therefore
\[
\mathbb E e^{is(F_{t_d}-\mu_d)/d}
=
e^{-s^2/4}
\mathbb E e^{is(V_{d,t_d}-\mu_d)/d}+o(1).
\]
Dividing the limiting characteristic function by \(e^{-s^2/4}\) proves
\[
\frac{V_{d,t_d}-\mu_d}{d}
\Rightarrow N(-a_*c,\sigma^2).
\]
This agrees with the direct application of the general cone CLT.

### 5.4 Monotonicity in the deformation

If \(t_2\ge t_1>-1\), then
\[
A_{t_1}^{-1}A_{t_2}
=
I+\frac{t_2-t_1}{1+t_1}P_I
\]
maps PSD matrices to PSD matrices. Hence
\[
C_{d,t_2}\subseteq C_{d,t_1}.
\]
This monotonicity permits random \(t_d=c/d+o_P(d^{-1})\), even when \(t_d\) depends on the Gaussian reference, to be squeezed between deterministic deformations on a high-probability event.

### 5.5 The Gaussian trace-margin calibration

For a Haar subspace \(L\), define
\[
\tau_L=\max\{\lambda_{\min}(X):X\in L,\ \operatorname{Tr}X=d\}.
\]
For \(s<1\),
\[
\{\tau_L\ge s\}
=
\{L\cap C_{d,s/(1-s)}\ne\{0\}\}.
\]
Indeed, a matrix of trace \(d\) with eigenvalues at least \(s\) has the form
\[
X=(1-s)Y+sI,\qquad Y\succeq0,\quad\operatorname{Tr}Y=d.
\]
Conversely, normalize a nonzero matrix in the deformed cone to trace \(d\).

Taking \(s=z/(a_*d)\) in Theorem 5.1 gives
\[
\boxed{a_*d\,\tau_L\Rightarrow N(\alpha,\sigma^2).}
\]
This is a statement about the Gaussian/Haar trace margin. It does not by itself calibrate a rank-one margin mean, and weak convergence alone is not a theorem about convergence of its mean.

## 6. A regular exactly moment-matched model with a shifted center

This section gives a concrete counterexample to the implication that exact first-two-feature-moment matching determines the critical profile.

Let \(R_i\sim\chi^2_d\), independently, and let \(H_i^0\) be independent canonical Gaussian vectors on \(\mathcal H_d^0\), independent of the radii. Define
\[
T_i=\frac{R_i-d}{\sqrt{2d}},\qquad
s_i=\frac{R_i}{\sqrt{d(d+2)}},
\qquad
B_i=T_ie+s_iH_i^0.
\]

### 6.1 Exact moment matching and regularity

One has
\[
\mathbb ET_i=0,\quad \mathbb ET_i^2=1,\quad
\mathbb Es_i^2=1.
\]
Thus
\[
\boxed{\mathbb EB_i=0,\qquad\operatorname{Cov}(B_i)=I_{\mathcal H_d}.}
\]
The cross covariance between trace and traceless coordinates vanishes because the conditional mean of \(H_i^0\) is zero.

The rows are independent, their law is invariant under matrix conjugation, and their law is absolutely continuous on a full-dimensional open subset of \(\mathcal H_d\). All fixed moments of \(\langle B_i,A\rangle\), uniformly over \(\|A\|_F=1\), are bounded independently of \(d\).

This construction preserves the actual radial coupling. If \(u\) is uniform on the unit sphere in \(\mathbb R^d\), put
\[
U=\sqrt{\frac{d(d+2)}2}\left(uu^\top-\frac Id\right).
\]
Then \(U\) is isotropic on \(\mathcal H_d^0\), independent of \(R\), and the actual rank-one feature decomposes exactly as
\[
Q=Te+sU.
\]
The new model replaces \(U\) by \(H^0\), retaining \(T\) and the dependence \(s=s(T)\).

### 6.2 Eliminate the reciprocal-radius intercept exactly

Write a candidate matrix as \(X=X_0+te\), with \(X_0\) traceless. The common-level equations for the \(B_i\) are
\[
\langle H_i^0,X_0\rangle+\frac{T_i}{s_i}t=\frac{\ell}{s_i}.
\]
Let
\[
a=\sqrt{\frac{d+2}{2}},\qquad z_i=1/R_i.
\]
Because
\[
\frac{T_i}{s_i}=a(1-dz_i),
\]
one can absorb the terms proportional to \(z_i\) into a new auxiliary scalar and rewrite the equations as
\[
\langle H_i^0,X_0\rangle+a t=c z_i.
\]
Projecting the sample space onto \(z^\perp\) leaves \(k=m-1\) constraints. Conditional on the radii, the projected traceless Gaussian design is still a \(k\)-by-\((p-1)\) iid Gaussian matrix, independent of the radii. The remaining trace column has squared norm
\[
\boxed{
S_d=\frac{d+2}{2}
\left[m-\frac{(\sum_iR_i^{-1})^2}{\sum_iR_i^{-2}}\right].
}
\]
By left orthogonal invariance of the Gaussian design, only this norm matters.

### 6.3 Expansion of the effective trace-column norm

Let
\[
\epsilon=\sqrt{2/d},\qquad
M_j=\frac1m\sum_iT_i^j,\qquad
V_2=M_2-M_1^2.
\]
Since \(R_i=d(1+\epsilon T_i)\), Taylor expansion of the sample reciprocal moments gives
\[
\begin{aligned}
\frac{S_d}{m}
={}&V_2
+\epsilon(-2M_3+4M_1M_2-2M_1^3)\\
&+\epsilon^2\bigl(
3M_4-6M_1M_3-4M_2^2
+11M_1^2M_2-4M_1^4+V_2
\bigr)
+O_P(\epsilon^3).
\end{aligned}
\]
For the standardized chi-square radius and \(m\asymp d^2\),
\[
M_1=O_P(d^{-1}),\quad
M_2=1+O_P(d^{-1}),\quad
M_3=2\epsilon+O_P(d^{-1}),\quad
M_4=3+O_P(d^{-1}).
\]
Therefore
\[
\boxed{
S_d=\sum_i(T_i-\overline T)^2+\frac{4m}{d}+o_P(d).
}
\]

For completeness, the Taylor remainder is controlled on
\(\max_i|\epsilon T_i|\le1/2\). The complement has vanishing probability by fixed high moments and the union bound. On this event, the scalar reciprocal expansions have remainders bounded by constants times \(\epsilon^5|T_i|^5\), the sample denominator stays bounded away from zero, and multiplying back by \(m/\epsilon^2\) leaves \(O_P(m\epsilon^3)=O_P(\sqrt d)=o_P(d)\).

The three deterministic contributions at order \(m/d\) are:
\[
+2m/d\quad\text{from the normalization factor},\qquad
-8m/d\quad\text{from radial skewness},\qquad
+10m/d\quad\text{from the fourth-moment terms}.
\]
Their sum is \(+4m/d\). Keeping just one of these terms would give the wrong answer.

### 6.4 Couple the leading term to a Gaussian trace-column norm

Quantile-couple \(T_d\) with \(Z\sim N(0,1)\). The standardized chi-square CLT and uniform higher moments imply
\[
\mathbb E(T_d^2-Z^2)^2\longrightarrow0.
\]
Also \(\mathbb E(T_d^2-Z^2)=0\) exactly.

Use independent copies of this coupling across the \(m\) rows. Then
\[
\sum_i(T_i^2-Z_i^2)=o_P(\sqrt m)=o_P(d).
\]
Subtracting sample-mean-square terms changes this by only \(O_P(1)\). Hence
\[
S_d=S_G+\frac{4m}{d}+o_P(d),
\qquad
S_G=\sum_i(Z_i-\overline Z)^2\sim\chi^2_{m-1}.
\]
The coupling is independent of the traceless Gaussian design.

Choose a uniform sample-space direction independently and use it for both trace columns. The reference column of length \(\sqrt{S_G}\) is a standard Gaussian vector. The new column equals that reference multiplied by
\[
\sqrt{S_d/S_G}
=1+\frac2d+o_P(d^{-1}).
\]

### 6.5 The critical profile

The full reference design with its standard Gaussian trace column has Haar row span. Scaling that trace column by \(1+2/d+o_P(d^{-1})\) corresponds to the cone deformation in Theorem 5.1 with \(c=2\).

The pointwise monotonicity from Section 5.4 permits a deterministic sandwich; independence of the random multiplier and the reference span is not needed.

Thus
\[
\boxed{
\Pr(\text{common-level PSD fit for the }B_i)
\longrightarrow
\Phi\left(\frac{\alpha-32/(9\pi^2)}{\sigma}\right).
}
\]
The center is
\[
\boxed{\mu_d-\frac{32}{9\pi^2}d+o(d),}
\]
and the variance parameter remains \(\sigma^2\).

At \(m=\mu_d+o(d)\), the limiting feasibility probability is approximately \(0.1803047073\), rather than \(1/2\).

This does not assert that the actual rank-one model has this shift. It proves that exact feature mean and covariance matching do not determine the critical center, even for independent, absolutely continuous, orthogonal-conjugation-invariant feature rows with uniformly controlled moments.

### 6.6 The corresponding affine problem

Let \(A_i=I+\sqrt2 B_i\). These matrices have the same first two moments as \(g_ig_i^\top\). Moreover,
\[
A_i=(R_i/d)I+\sqrt2\,s_iH_i^0.
\]
On the event \(d/2\le R_i\le2d\) for every \(i\), the mean identity coefficient is at least \(1/2\), while the conditional Gaussian fluctuation in \(\overline A\) has variance \(O(1/m)\). A sphere-net bound gives
\[
\Pr(\overline A\not\succ0)
\le O(m e^{-c d})+\exp(-c'm+O(d)).
\]
Therefore the affine system \(\langle A_i,X\rangle=1\), \(X\succeq0\), has the same limiting profile as the common-level event. The counterexample addresses the same affine-surrogate logic as the blog.

## 7. A tunable family: arbitrary critical center with exact covariance

The preceding argument generalizes cleanly. Assume a triangular array of independent radial variables \(T_d\) satisfies:

1. \(\mathbb ET_d=0\) and \(\mathbb ET_d^2=1\) exactly;
2. \(R_d=d+\sqrt{2d}\,T_d>0\) almost surely;
3. \(\sup_d\mathbb E|T_d|^8<\infty\);
4. \(T_d\Rightarrow N(0,1)\);
5. \(\sqrt d\,\mathbb ET_d^3\to\lambda\).

Define \(s_d=R_d/\sqrt{d(d+2)}\) and \(B_d=T_de+s_dH^0\) as before. Exact mean and covariance matching still hold.

The same reciprocal-moment expansion gives
\[
S_d
=
\sum_i(T_i-\overline T)^2
+\frac{(12-2\sqrt2\lambda)m}{d}
+o_P(d).
\]
Quantile coupling again matches the leading sample variance to \(\chi^2_{m-1}\) up to \(o_P(d)\). The effective trace-axis multiplier is
\[
1+\frac{6-\sqrt2\lambda}{d}+o_P(d^{-1}).
\]
Consequently,
\[
\boxed{
q_B(d,\mu_d-\alpha d+o(d))
\longrightarrow
\Phi\left(
\frac{\alpha-a_*(6-\sqrt2\lambda)}{\sigma}
\right).
}
\]

### 7.1 Explicit smooth construction

Fix any real \(a\). Choose a nonnegative even smooth cutoff \(\chi\) that equals one on \([-1,1]\), vanishes outside \([-2,2]\), and is strictly positive inside \((-2,2)\). Let \(Z_d\) have density proportional to
\[
e^{-z^2/2}\chi(z/d^{1/8}).
\]
Its law is symmetric and has a smooth compactly supported density. Its fixed moments differ from the corresponding Gaussian moments by an exponentially small quantity. Put
\[
W_d
=
Z_d+\frac a{\sqrt d}\bigl(Z_d^2-\mathbb EZ_d^2\bigr),
\qquad
T_d=\frac{W_d}{\sqrt{\operatorname{Var}(W_d)}}.
\]
Then the first two moments are exactly zero and one. All fixed moments are uniformly bounded; \(T_d\Rightarrow N(0,1)\); and its support ensures \(R_d>0\) for all sufficiently large \(d\).

A direct expansion gives
\[
\sqrt d\,\mathbb ET_d^3\longrightarrow6a.
\]
The resulting centering coefficient is
\[
\boxed{b(a)=-a_*(6-6\sqrt2\,a).}
\]
Every real \(b\) is obtained by an appropriate fixed \(a\).

For sufficiently large \(d\), the derivative of the quadratic map defining \(W_d\) is positive throughout the support of \(Z_d\), because it equals \(1+2az/\sqrt d\) and \(|z|\le2d^{1/8}\). The change of variables therefore preserves a smooth density, including smooth vanishing at the support boundary. The corresponding full matrix feature law is smooth on its support.

The assertion about all unit linear probes can be checked uniformly. Write a unit Frobenius test matrix as \(A=a_d e+A_0\), put \(b_d=\|A_0\|_F\), and note \(a_d^2+b_d^2=1\). Its feature projection has law
\[
a_d T_d+b_d s_d Z_1,
\]
where \(Z_1\) is standard normal independent of \(T_d\). Couple \(T_d\) to a standard normal \(Z_0\) with \(\mathbb E(T_d-Z_0)^2\to0\), keeping the pair independent of \(Z_1\). Since \(\mathbb E(s_d-1)^2\to0\), the squared \(L^2\) distance between this projection and \(a_dZ_0+b_dZ_1\) tends to zero uniformly over \(a_d^2+b_d^2=1\). The latter variable is exactly standard normal. Thus the conclusion is not restricted to a fixed set of test directions.

Thus the feature covariance is exactly identity for every dimension, all one-dimensional standardized feature marginals become Gaussian, and the leading threshold remains \(d^2/4\), while the critical center can be prescribed arbitrarily.

This is a controlled failure of the *inference from moment matching*, not a disproof of any particular assertion about the original rank-one model.

The matrices \(I+\sqrt2 B_i\) in these angular-Gaussian constructions need not be positive semidefinite. In particular, the examples do not satisfy the original rank-one support condition. They refute a proposed inference based on the listed moments and regularity conditions; they do not refute a universality theorem whose hypotheses retain additional rank-one or positive-semidefinite structure.

## 8. Exact whitening covariance and the opposite surrogate shift

For the actual Gaussian data matrix, let the normalized frame vectors satisfy
\[
\sum_{i=1}^m u_i u_i^\top=(m/d)I.
\]
Define
\[
E_i=u_i u_i^\top-I/d.
\]
Uniform-sphere moments give, for symmetric \(A,B\),
\[
\operatorname{Cov}(\langle E_i,A\rangle,\langle E_i,B\rangle)
=
\frac{2}{d^2(m+2)}
\bigl(m\operatorname{Tr}(AB)-\operatorname{Tr}A\,\operatorname{Tr}B\bigr).
\]
Let
\[
\kappa=\frac{2m}{d^2(m+2)},\qquad Z_i=E_i/\sqrt\kappa.
\]
Then
\[
\boxed{\operatorname{Cov}(Z_i)=\Sigma_d=I-\frac d m P_I.}
\]
Since \(\sum_iE_i=0\) deterministically and the rows are exchangeable,
\[
\operatorname{Cov}(Z_i,Z_j)=-\frac{\Sigma_d}{m-1}\qquad(i\ne j).
\]
The entire covariance array is
\[
\boxed{\frac m{m-1}P_{\mathbf1^\perp}\otimes\Sigma_d.}
\]

A jointly Gaussian array matching this full second-moment structure is a centered Gaussian sample array with matrix covariance \(\Sigma_d\). Its \(m-1\) orthonormal sample contrasts are independent Gaussians with covariance proportional to \(\Sigma_d\); the proportionality scalar does not affect their span.

Accordingly, the covariance-only Gaussian frame surrogate has exactly the cone deformation
\[
\Sigma_d^{1/2}
=
I+\left(\sqrt{1-d/m}-1\right)P_I.
\]
In the critical window,
\[
\sqrt{1-d/m}-1=-2/d+O(d^{-2}).
\]
Theorem 5.1 therefore proves its full profile:
\[
\boxed{
q_{\mathrm{frame\ covariance\ Gaussian}}(d,m)
\longrightarrow
\Phi\left(\frac{\alpha+32/(9\pi^2)}{\sigma}\right).
}
\]

This positive shift is valid even when the Gaussian replacement matches the cross-sample covariance and the deterministic sum-zero constraint. The missing information is higher joint dependence, not a forgotten second-moment centering factor.

Actual whitening is a common congruence and preserves the original event exactly. The covariance-only Gaussian replacement is a different ensemble. Its positive shift, the negative shift of the radial/angular-Gaussian surrogate, and the still-unknown actual rank-one shift are distinct quantities.

At \(m=d\), the trace covariance is degenerate and leverage scores are constant. The critical-window application has \(m>d\) for all sufficiently large \(d\), so \(\Sigma_d\) is positive definite.

## 9. Interpretation for the blog heuristic

The blog's Gaussian benchmark has the correct:

- homogeneous cone reduction;
- Haar contrast codimension \(m-1\);
- leading statistical dimension \(d(d+1)/4\);
- limiting intrinsic-volume variance \(4/\pi^2-1/4\).

The finite offset is \(\mu_d+1\) for the reflection midpoint and \(\mu_d+1/2\) for the sequential mean. Neither can explain an order-\(d\) discrepancy.

The unproved inference is that the rank-one and Gaussian ensembles agree at this second-order scale. The exact-moment examples above show why that inference is substantive. An order-\(d^{-1/2}\) radial skewness, coupled to the bulk scale, survives as an order-\(d\) center displacement after \(m=\Theta(d^2)\) constraints. First-order threshold results do not calculate or cancel this displacement.

A finite bias \(b\ne0\) would change the exact critical center and profile but would not invalidate the broader claim that slack \(d\,g(d)\), \(g(d)\to\infty\), recovers a zero-one law. Monotonicity and any nondegenerate fixed-width critical limit with a finite center already imply that latter statement.

The natural candidate \(b=-1/4\) means a center \(d^2/4+o(d)\), because
\[
\mu_d=d^2/4+d/4.
\]
Nothing in the controlled examples proves this candidate for the actual data.

## 10. What remains unresolved for rank-one data

The actual feature is \(Q=Te+sU\); the tractable counterexample is \(B=Te+sH^0\). Their radial law and trace/bulk covariance coupling agree exactly. Their angular tensor laws differ.

A useful next comparison could therefore retain the radii and compare \(U\) to \(H^0\), with an explicit allowance for order-\(d\) drift and variance corrections. It should not assume that this comparison is negligible. The exact rank-two contrast obstruction shows that full subspace-law approximation remains impossible.

The desired conclusion for the original model is still unknown here:
\[
q_R(d,\mu_d-\alpha d+o(d))
\stackrel{?}{\longrightarrow}
\Phi((\alpha+b_R)/\sigma_R),
\]
including whether the limit is Gaussian, whether \(b_R\) exists, and whether \(\sigma_R=\sigma\).

The reported WP01 data are relevant evidence for investigating \(b_R\), but without their code/data archive and certified numerical labels they remain reported evidence, not independently reproduced results or a proof.

## 11. Primary references checked

1. Sofia's cached blog, “Polynomial-sparing threshold for ellipsoid fitting,” https://sofia.lc/blog/ellipsoid_sharpened. The local HTML was read in full. Its Gaussian-surrogate paragraphs and critical-window conjecture are the objects audited here.
2. Goldstein, Nourdin, Peccati, “Gaussian Phase Transitions and Conic Intrinsic Volumes: Steining the Steiner Formula,” arXiv:1411.6265v1, 23 November 2014, manuscript dated 25 November 2014. Theorem 1.1, printed page 5; Section 3.2 and Theorem 3.2 for Master Steiner; Table 1, printed page 23, for the PSD mean and variance. URL: https://arxiv.org/pdf/1411.6265v1.
3. McCoy and Tropp, “From Steiner formulas for cones to concentration of intrinsic volumes,” manuscript revised 29 April 2014. Theorem 3.1; Proposition 4.4; Section 6.2, printed pages 13–14. URL: https://www.tropp.caltech.edu/papers/MT14-Steiner-Formulas-preprint.pdf.
4. Amelunxen, Lotz, McCoy, Tropp, “Living on the edge: Phase transitions in convex programs with random data,” manuscript revised 24 April 2014. Conic Crofton/interlacing statements and approximate kinematic formula. URL: https://tropp.caltech.edu/papers/ALMT14-Living-Edge-preprint.pdf.

Retrieved primary-source references in this agent's tools: turn397235953view0 (McCoy--Tropp), turn397235953view1 (ALMT), turn397235953view2 (GNP). The root agent must retrieve/open these itself before using these citation IDs in a final answer.

## 12. Audit record

- No supplied report was edited.
- The deterministic trace-deformation remainder, the semicircle constant, and the chi-square deconvolution were independently checked by another agent.
- The exact chi-square radial expansion and Gaussian quantile coupling were independently checked.
- The general tunable radial extension is an analytic derivation with hypotheses stated explicitly; it is not a theorem about the original data.
- No numerical simulation was used to infer the new shift constants.

## 13. A capacity representation and an exact-covariance width counterexample

This section gives a second way to finish the radial calculation. It also separates trace-column fluctuations from the Gaussian traceless design, making a variance correction explicit. Its input is the trace-deformation theorem proved in Section 5; it is not a replacement for that theorem.

### 13.1 A one-dimensional conditional capacity

Put \(N=p-1\) and \(k=m-1\). Let \(H:\mathcal H_d^0\to\mathbb R^k\) be a matrix with iid standard Gaussian coordinates in fixed orthonormal bases. In the critical window, \(0<k<N\) for all sufficiently large \(d\), so \(H\) is surjective almost surely. Define
\[
r_*(H)=\max\left\{s\ge0:\exists X\succeq0,\ \langle e,X\rangle=1,\ HX_0=-s e_1\right\},
\qquad X_0=X-\langle e,X\rangle e.
\]
The trace-normalized PSD cross-section is compact. Its traceless part contains a neighborhood of zero because \(e\succ0\). Its image under the surjective map \(H\) is therefore compact and contains a neighborhood of zero. Intersecting this image with the negative first coordinate ray shows
\[
0<r_*(H)<\infty\quad\text{almost surely},
\]
and the feasible values on that ray form precisely the interval \([0,r_*(H)]\).

For an arbitrary random vector \(v\in\mathbb R^k\) independent of \(H\), consider
\[
HX_0+\langle e,X\rangle v=0,\qquad X\succeq0,\quad X\ne0.
\]
Normalize \(\langle e,X\rangle=1\). Conditional on \(v\), choose an orthogonal rotation sending \(v\) to \(\|v\|e_1\). Left orthogonal invariance of \(H\) shows that the rotated \(H\) is still a Gaussian matrix independent of \(v\): its conditional distribution does not depend on \(v\). Consequently the event has the exact probability representation
\[
\boxed{\Pr(\text{PSD fit})=\Pr(S\le r_*^2(H)),\qquad S=\|v\|^2,\quad S\perp H.}
\]
The direction of \(v\) need not be uniform. This representation does not impose a Gaussian law on its length.

On this conditional representation there is also an exact formula for the trace-normalized margin:
\[
\boxed{\tau=1-\sqrt{S/r_*^2(H)}.}
\]
Indeed, for every \(s<1\), a matrix of trace \(d\) and minimum eigenvalue at least \(s\) has the form \(X=(1-s)Y+sI\), with \(Y\succeq0\) and \(\operatorname{Tr}Y=d\). Substitution into the constraints multiplies the effective trace column by \(1/(1-s)\). Thus \(\tau\ge s\) is equivalent to \(\sqrt S/(1-s)\le r_*(H)\). Solving these inequalities gives the formula, including the case \(S=0\), when \(\tau=1\).

### 13.2 Recovering the capacity CLT from the trace-deformation theorem

Let
\[
W_d=\frac d{2k}(r_*^2-k),\qquad
Z_d=\frac d{2k}(S_G-k),\qquad S_G\sim\chi^2_k,
\]
where \(S_G\) is independent of \(H\). Since \(k/d^2\to1/4\),
\[
Z_d\Rightarrow N(0,2).
\]
Define the exact ratio statistic
\[
C_d=d\left(\frac{r_*(H)}{\sqrt{S_G}}-1\right).
\]
For a fixed real \(c\) and all sufficiently large \(d\), its upper tail is exactly the trace-deformation event
\[
\{C_d\ge c\}=\{r_*^2\ge (1+c/d)^2S_G\}.
\]
Section 5 identifies this limiting tail as \(\Phi((\alpha-a_*c)/\sigma)\). Therefore
\[
C_d\Rightarrow N\left(\frac\alpha{a_*},\frac{\sigma^2}{a_*^2}\right).
\]
In particular \(C_d\) is tight. The exact algebraic relation
\[
W_d-Z_d=\frac{S_G}{k}\left(C_d+\frac{C_d^2}{2d}\right)
\]
and \(S_G/k\to1\) in probability imply
\[
W_d-Z_d\Rightarrow
N\left(\frac\alpha{a_*},\frac{\sigma^2}{a_*^2}\right).
\]
This also implies tightness of \(W_d\), because both \(W_d-Z_d\) and \(Z_d\) are tight.

The variables \(W_d\) and \(Z_d\) are independent. Their characteristic functions therefore factor. The limiting characteristic function of \(Z_d\) is \(e^{-t^2}\), which is never zero, so direct division yields
\[
\boxed{
W_d\Rightarrow
N\left(\frac\alpha{a_*},\frac{\sigma^2}{a_*^2}-2\right).
}
\]
The variance is positive. This is a genuine deconvolution of an independent Gaussian trace-column fluctuation; it does not assume a local limit theorem or uniform integrability of the capacities.

### 13.3 A fixed non-Gaussian trace coordinate changes the width

Let \(\xi\) have mean zero, variance one, and finite fourth moment \(\gamma=\mathbb E\xi^4\). Let
\[
B_i=H_i^0+\xi_i e,
\]
with independent iid copies of \(\xi\), independent Gaussian traceless rows \(H_i^0\). These independent full matrix rows have exactly mean zero and covariance identity. After projecting sample space onto \(\mathbf1^\perp\), the Gaussian traceless design remains iid Gaussian and the trace-column length is
\[
S_\xi=\sum_i(\xi_i-\bar\xi)^2.
\]
The ordinary iid CLT for \(\xi^2\), and \(m\bar\xi^2=O_P(1)\), give
\[
\frac d{2k}(S_\xi-k)\Rightarrow N(0,\gamma-1).
\]
This variable is independent of \(W_d\). The capacity comparison thus gives
\[
\boxed{
q_\xi(d,\mu_d-\alpha d+o(d))
\longrightarrow
\Phi\left(\frac{\alpha}{\sqrt{\sigma^2+a_*^2(\gamma-3)}}\right).
}
\]
In particular, exact feature covariance matching does not determine the critical width. The smallest possible fourth moment is \(\gamma=1\); even there the displayed variance \(\sigma^2-2a_*^2\) is positive. A continuous bounded symmetric distribution, such as the uniform law on \([-\sqrt3,\sqrt3]\), gives an absolutely continuous full-dimensional feature model and \(\gamma=9/5\). Smooth compactly supported symmetric densities give equally regular examples with a non-Gaussian width.

## 14. General radial proxy: center and width in one theorem

The Gaussian limit assumption on \(T_d\) in Section 7 can be relaxed. Assume instead:

1. \(\mathbb ET_d=0\), \(\mathbb ET_d^2=1\), and \(R_d=d+\sqrt{2d}\,T_d>0\) almost surely;
2. \(\sup_d\mathbb E|T_d|^8<\infty\);
3. \(\sqrt d\,\mathbb ET_d^3\to\lambda\) and \(\mathbb ET_d^4\to\gamma\).

Define \(B_d=T_de+s_dH^0\) and \(s_d=R_d/\sqrt{d(d+2)}\). Its mean and covariance remain exactly zero and identity. The exact elimination in Section 6.2 is unchanged. The sample expansion from Section 6.3, now using
\[
M_1=O_P(d^{-1}),\quad M_2=1+O_P(d^{-1}),\quad
M_3=\lambda/\sqrt d+o(d^{-1/2})+O_P(d^{-1}),\quad
M_4=\gamma+o_P(1),
\]
gives
\[
S_d=\sum_i(T_i-\bar T)^2+\frac{[6(\gamma-1)-2\sqrt2\lambda]m}{d}+o_P(d).
\]
The eighth-moment assumption suffices for all remainders: the union bound gives
\(\Pr(\max_i|\sqrt{2/d}T_i|>1/2)=O(d^{-2})\); the sample moments through degree four have the required concentration; and the reciprocal expansions have mean remainder controlled by the uniformly bounded fifth moment.

Write
\[
c=3(\gamma-1)-\sqrt2\lambda.
\]
The triangular-array CLT for the independent variables \(T_i^2\), using the uniform eighth-moment bound for Lindeberg, gives
\[
\frac d{2k}(S_d-k)\Rightarrow N(c,\gamma-1).
\]
If \(\gamma=1\), the centered variable converges to zero in probability by its variance, which is the degenerate case of the same statement.

Independence from the Gaussian traceless design and Section 13.2 now yield
\[
\boxed{
q_B(d,\mu_d-\alpha d+o(d))
\longrightarrow
\Phi\left(
\frac{\alpha-a_*[3(\gamma-1)-\sqrt2\lambda]}
{\sqrt{\sigma^2+a_*^2(\gamma-3)}}
\right).
}
\]
For the chi-square radial law, \(\gamma=3\) and \(\lambda=2\sqrt2\), so \(c=2\). This recovers the negative shift \(-2a_*=-32/(9\pi^2)\) and the unchanged width. For the asymptotically Gaussian tunable family in Section 7, \(\gamma=3\) and the arbitrary skewness coefficient \(\lambda\) changes the center while leaving the width unchanged.

This theorem concerns the constructed angular-Gaussian proxy. Its proof uses exact conditional Gaussianity of the traceless angular part. That property is absent for the actual rank-one angular feature \(U\).

## 15. Trace-margin calibration for the proxy models

The trace-margin statement in Section 5.5 extends to the tractable radial proxy. For any linear subspace \(L\) not contained in \(\mathcal H_d^0\), the slice \(\{X\in L:\operatorname{Tr}X=d\}\) is nonempty. On this slice, \(\lambda_{\min}(X)\to-\infty\) whenever \(\|X\|_F\to\infty\), because the trace stays fixed. The maximum defining \(\tau_L\) is therefore finite and attained.

For every \(s<1\), including negative \(s\), the exact event identity remains
\[
\{\tau_L\ge s\}=\{L\cap A_{s/(1-s)}K_d\ne\{0\}\}.
\]
The deformed cone has strictly positive trace on every nonzero element, since its trace multiplier is \(1/(1-s)>0\). This justifies normalization in both directions.

For the chi-square radial proxy, the Gaussian reference trace multiplier is
\(\rho_d=1+2/d+o_P(d^{-1})\). Composing the margin deformation with the reference coordinate transformation multiplies the trace by
\[
\frac{\rho_d}{1-s}.
\]
At \(s=z/(a_*d)\), this is
\[
1+\frac{2+z/a_*}{d}+o_P(d^{-1}).
\]
Theorem 5.1 and the same monotone sandwich imply
\[
\boxed{a_*d\,\tau_{\mathrm{radial\ proxy}}
\Rightarrow N(\alpha-2a_*,\sigma^2).}
\]

For the general radial proxy in Section 14, one may use the capacity formulation directly. The margin deformation multiplies the trace-column norm by \(1/(1-s)\); its normalized squared length therefore receives the additional deterministic shift \(ds=z/a_*+o(1)\). Thus
\[
\boxed{
a_*d\,\tau_{\mathrm{general\ radial\ proxy}}
\Rightarrow
N\left(\alpha-a_*c,\ \sigma^2+a_*^2(\gamma-3)\right).
}
\]
These calibrations identify distributions and medians. Any statement about convergence of the corresponding margin means still requires an additional uniform-integrability argument.

## 16. A covariance-only surrogate fails after congruence of an exact Gaussian reference

This further diagnostic shows why a covariance correction after whitening cannot, by itself, identify the original critical center. The example starts with a genuinely Gaussian reference whose feasibility probability is known exactly.

Let \(H_1,\ldots,H_m\) be iid canonical Frobenius Gaussian matrices and put
\[
Z_i=H_i-\bar H,\qquad E=\sqrt2\,\bar H,\qquad C=I+E.
\]
The sample mean \(E\) is independent of the Gaussian contrast array \((Z_i)\). Condition the mean on \(\|E\|_{\mathrm{op}}\le1/2\). This event has complement bounded by \(e^{-c d^2}\) in the critical regime. The conditioning leaves the contrast array unchanged and independent of the conditioned mean. It also preserves orthogonal-conjugation invariance and the symmetry \(E\overset d=-E\).

Define the transformed contrast rows
\[
D_i=C^{-1/2}Z_iC^{-1/2}.
\]
For every positive definite \(C\), common congruence gives
\[
\exists X\succeq0,\ X\ne0,\ \langle D_i,X\rangle=0\ \forall i
\quad\Longleftrightarrow\quad
\exists Y\succeq0,\ Y\ne0,\ \langle Z_i,Y\rangle=0\ \forall i.
\]
Thus the transformed ensemble has exactly the Haar feasibility probability for every \(d,m\), and its critical shift is exactly \(b=0\).

### 16.1 Compute the entire covariance array

For fixed test matrices \(A,B\), conditional Gaussianity and independence give
\[
\operatorname{Cov}(\langle D_i,A\rangle,\langle D_j,B\rangle)
=\left(\delta_{ij}-\frac1m\right)
\mathbb E\operatorname{Tr}(C^{-1}AC^{-1}B).
\]
Let \(M_d\) denote the matrix-coordinate covariance operator
\[
M_d(A)=\mathbb E[C^{-1}AC^{-1}].
\]
It is positive and orthogonal-conjugation-equivariant, hence scalar on the trace and traceless sectors.

Before the exponentially negligible conditioning correction, the exact Gaussian second moments are
\[
\mathbb E E^2=\frac{d+1}{m}I,\qquad
\mathbb E[EAE]=\frac1m(A+\operatorname{Tr}(A)I).
\]
Expand \((I+E)^{-1}\) on both sides of \(A\). Terms of odd total degree vanish by symmetry. The total-degree-two contribution is
\[
\mathbb E[E^2A+AE^2+EAE]
=\frac{2d+3}{m}A+\frac{\operatorname{Tr}(A)}m I.
\]
The remaining terms have Frobenius operator norm bounded by a constant times \(\mathbb E\|E\|_{\mathrm{op}}^4=O(d^{-2})\). This follows from the inverse bound \(\|C^{-1}\|\le2\), the convergent Neumann series, and a Gaussian sphere-net tail estimate. The conditioning corrections to the displayed second moments are exponentially small. Consequently,
\[
M_d(A)=\left(1+\frac{2d+3}{m}\right)A
+\frac{\operatorname{Tr}(A)}mI+R_d(A),
\qquad\|R_d\|_{F\to F}=O(d^{-2}).
\]
Its two eigenvalues therefore satisfy
\[
\lambda_0=1+\frac{2d+3}{m}+O(d^{-2}),\qquad
\lambda_I=1+\frac{3d+3}{m}+O(d^{-2}).
\]
After the scalar normalization by \(\lambda_0\), which does not affect a row span,
\[
\frac{M_d}{\lambda_0}
=I+\left(\frac d m+O(d^{-2})\right)P_I.
\]
The full sample/matrix covariance is \(P_{\mathbf1^\perp}\otimes M_d\). Thus even a jointly Gaussian replacement that matches every cross-sample second moment and the exact sum-zero constraint has trace multiplier
\[
\sqrt{\lambda_I/\lambda_0}=1+\frac2d+O(d^{-2}).
\]
The trace-deformation theorem proves that this covariance-matched jointly Gaussian surrogate has profile
\[
\boxed{\Phi((\alpha-2a_*)/\sigma),}
\]
while the exact transformed ensemble has profile \(\Phi(\alpha/\sigma)\).

### 16.2 What this example proves

The example has shared non-Gaussian dependence after a common random congruence. It is not an independent-row counterexample; Sections 6 and 7 already provide independent-row examples. Its purpose is to show directly that replacing a whitened ensemble using only its full covariance array can miss an order-\(d\) correction even when the untransformed problem is exactly Gaussian.

At the covariance level, the operation “apply a common random congruence” does not commute with “replace by a jointly Gaussian array.” Actual feasibility is congruence invariant, but covariance-based Gaussian replacement need not preserve its critical profile.

There is also an exact sign fact behind the calculation. For any orthogonal-conjugation-invariant positive definite random \(K=C^{-1}\), write
\(a=\mathbb E\operatorname{Tr}(K^2)\) and \(b=\mathbb E(\operatorname{Tr}K)^2\). The trace and traceless eigenvalues of \(A\mapsto\mathbb E[KAK]\) are
\[
\lambda_I=\frac a d,\qquad
\lambda_0=\frac{d b+(d-2)a}{d(d-1)(d+2)},
\]
and hence
\[
\lambda_I-\lambda_0
=\frac{d a-b}{(d-1)(d+2)}\ge0.
\]
The inequality is the pointwise Cauchy--Schwarz bound \((\operatorname{Tr}K)^2\le d\operatorname{Tr}(K^2)\). Thus a non-scalar common congruence produces a trace-expanded covariance surrogate, even though the underlying cone event is unchanged exactly.

## 17. A stronger symmetric counterexample with Gaussian trace and standard concentration

This is the simplest controlled counterexample to use in the main explanation. It keeps the trace coordinate exactly Gaussian, matches all first three feature-moment tensors exactly, and has standard dimension-free concentration bounds. The radial proxy in Section 6 remains useful because it preserves the actual Gaussian-point radial law.

### 17.1 Construction and theorem

Fix \(\eta\in\mathbb R\). Let \(T\sim N(0,1)\), let \(H^0\) be an independent canonical Gaussian on \(\mathcal H_d^0\), and set
\[
f(t)=1-\sqrt e\cos t,\qquad
\beta_d=\frac{2\eta}{d},\qquad
s_d(t)=\sqrt{1+\beta_d f(t)},\qquad
B_d=Te+s_d(T)H^0.
\]
For every fixed \(\eta\), the expression under the square root lies between \(1/2\) and \(3/2\) for all sufficiently large \(d\), uniformly in \(t\), because \(f\) is bounded. Finitely many smaller dimensions can be defined by the standard Gaussian model without affecting any limiting statement.

Gaussian characteristic-function differentiation gives
\[
\mathbb E\cos T=e^{-1/2},\qquad
\mathbb E[T^2\cos T]=0.
\]
Consequently,
\[
\mathbb Ef(T)=0,\qquad \mathbb E[T^2f(T)]=1.
\]

**Theorem.** For independent rows with this distribution and
\(m=\mu_d-\alpha d+o(d)\), their common-level PSD feasibility probability satisfies
\[
\boxed{
q_{\eta}(d,m)\longrightarrow
\Phi\left(\frac{\alpha+a_*\eta}{\sigma}\right).
}
\]
Thus the profile shift \(b=a_*\eta\) can be any prescribed real number. Its variance remains \(\sigma^2\).

The same model simultaneously has:

- independent, orthogonal-conjugation-invariant rows with a smooth, strictly positive density on all of \(\mathcal H_d\);
- exactly zero mean and identity covariance;
- exact central symmetry, so every third moment tensor is zero, matching the Gaussian reference;
- uniformly subgaussian unit linear projections;
- Wasserstein-2 distance at most \(C_\eta/d\) between every unit linear projection and a standard Gaussian;
- a Hanson--Wright bound for quadratic forms with constants depending only on fixed \(\eta\), not on \(d\).

These statements do not assert rank-one or PSD support of \(I+\sqrt2 B_d\).

### 17.2 Exact first three moments and linear-probe comparison

Since \(\mathbb Es_d(T)^2=1\), conditional Gaussianity gives mean zero and covariance identity. The function \(s_d\) is even, so replacing \((T,H^0)\) by \((-T,-H^0)\) sends \(B_d\) to \(-B_d\) without changing its distribution. Every odd feature moment therefore vanishes exactly.

For a unit test matrix \(A=ae+A_0\), put \(b=\|A_0\|_F\). Its projection has law
\[
aT+b s_d(T)Z,
\qquad a^2+b^2=1,
\]
where \(Z\) is an independent standard normal. Compare it using the same \((T,Z)\) to the exactly standard normal variable \(aT+bZ\). Since
\[
|s_d(T)-1|
=\frac{|\beta_d f(T)|}{\sqrt{1+\beta_d f(T)}+1},
\]
this coupling has squared error at most \(C_\eta/d^2\), uniformly over \(A\). The standard subgaussian bound follows as well: \(s_d\) is bounded uniformly, and conditional Gaussian moment generating functions reduce to those of \(T\).

Smoothness and positivity of the joint density follow directly from its conditional-density formula, with \(s_d(t)>0\) smooth everywhere.

### 17.3 Exact conditional capacity and effective trace variance

For a candidate \(X=X_0+te\), divide its common-level equations by \(s_i=s_d(T_i)\):
\[
\langle H_i^0,X_0\rangle+\frac{T_i}{s_i}t
=\frac\ell{s_i}.
\]
Let \(z_i=1/s_i\) and \(w_i=T_i/s_i\). Project onto \(z^\perp\). Conditional on all \(T_i\), the projected Gaussian traceless design is iid Gaussian and independent of the \(T_i\). Its trace column has squared norm
\[
\boxed{
S_d=\sum_i\frac{T_i^2}{s_i^2}
-\frac{(\sum_i T_i/s_i^2)^2}{\sum_i1/s_i^2}.
}
\]

The boundedness of \(f\) gives a uniform expansion
\[
\frac1{s_i^2}=1-\beta_d f(T_i)+O_\eta(d^{-2}).
\]
Hence
\[
\sum_i\frac{T_i^2}{s_i^2}
=\sum_iT_i^2-\beta_d\sum_iT_i^2f(T_i)+O_P(m/d^2)
=\sum_iT_i^2-\frac{2\eta m}{d}+O_P(1),
\]
because \(\mathbb E[T^2f(T)]=1\), its variance is finite, and \(m\asymp d^2\).

The variable \(T/s_d(T)^2\) is odd and centered, with uniformly bounded variance. Therefore \(\sum_iT_i/s_i^2=O_P(\sqrt m)\), while \(\sum_i1/s_i^2\asymp m\); the subtracted weighted-mean term is \(O_P(1)\). Since the usual Gaussian sample-mean correction is also \(O_P(1)\),
\[
\boxed{
S_d=S_G-\frac{2\eta m}{d}+O_P(1),\qquad
S_G=\sum_i(T_i-\bar T)^2\sim\chi^2_{m-1}.
}
\]
This is an exact coupling on the same \(T_i\)'s; no quantile approximation is required. Consequently the effective trace multiplier is
\[
\sqrt{S_d/S_G}=1-\frac\eta d+O_P(d^{-2}).
\]
The common independent-direction representation and monotone sandwich used in Section 6.5 now apply. The trace-deformation theorem with \(c=-\eta\) gives the claimed profile.

The mechanism is explicit: eliminating the common level reweights rows by their conditional bulk variance. This exposes \(\mathbb E[T^2/s_d(T)^2]\), whose order-\(1/d\) correction is invisible to the two unconditional identities \(\mathbb ET^2=1\) and \(\mathbb Es_d(T)^2=1\).

### 17.4 The precise leading fourth-moment defect

For traceless test matrices \(A,B\), the mixed fourth cumulant is exactly
\[
\kappa_4(T,T,s_dH_A^0,s_dH_B^0)
=\bigl(\mathbb E[T^2s_d^2]-1\bigr)\operatorname{Tr}(AB)
=\frac{2\eta}{d}\operatorname{Tr}(AB).
\]
The pure trace fourth cumulant is zero exactly because \(T\) is Gaussian. The pure traceless fourth cumulant is of order \(d^{-2}\): for four traceless test matrices it equals
\[
\beta_d^2\mathbb Ef(T)^2
\sum_{\mathrm{pairings}}
\operatorname{Tr}(A_iA_j)\operatorname{Tr}(A_kA_\ell).
\]
All cumulants of odd total order vanish. Thus cancelling every third moment still leaves an order-\(1/d\) mixed fourth tensor that produces an arbitrary order-\(d\) critical shift.

Using \(2f\) instead of \(f\) changes the displayed shift to \(b=2a_*\eta\) and the mixed fourth coefficient to \(4\eta/d\). These are merely two normalizations of the same example.

### 17.5 Dimension-free quadratic-form concentration

Identify \(B_d\) with the vector \(x=(T,s_d(T)H)\in\mathbb R^{1+N}\), \(N=p-1\). Let
\[
M=\begin{pmatrix}a&b^\top\\b&C\end{pmatrix}
\]
be an arbitrary deterministic symmetric matrix. The centered quadratic form decomposes exactly as
\[
\begin{aligned}
x^\top Mx-\operatorname{Tr}M
={}&a(T^2-1)+2T s_d(T)b^\top H\\
&+s_d(T)^2(H^\top C H-\operatorname{Tr}C)
+\beta_d\operatorname{Tr}(C)f(T).
\end{aligned}
\]
The first term is a one-dimensional Gaussian quadratic form. The second has the standard product-of-Gaussians tail, since \(s_d\) is bounded and \(T\) is independent of \(b^\top H\). Conditional on \(T\), the third satisfies the usual Gaussian quadratic-form bound uniformly in \(T\). Finally,
\[
|\beta_d\operatorname{Tr}(C)f(T)|
\le\frac{2|\eta|}{d}\sqrt N\,\|C\|_F\|f\|_\infty
\le C_\eta\|M\|_F,
\]
because \(\sqrt N/d\) is bounded. A union bound and rescaling of the tail parameter therefore yield a constant \(C_\eta\), independent of \(d\) and \(M\), such that for all \(t\ge1\),
\[
\boxed{
\Pr\!\left(
|x^\top Mx-\operatorname{Tr}M|
>C_\eta[\sqrt t\,\|M\|_F+t\,\|M\|_{\mathrm{op}}]
\right)\le2e^{-t}.
}
\]
Thus the example does not rely on unusually poor linear-probe tails or an anomalous quadratic-form concentration scale. It still does not satisfy every conceivable structural hypothesis: in particular, its coordinates share the trace-dependent scale \(s_d(T)\), and its shifted matrices do not have rank-one PSD support.

## 18. A weighted-moment theorem that shortens the proxy proofs

This section uses an exact weighted-variance identity to give a particularly short proof of the chi-square radial proxy by evaluating its inverse moments exactly. It supersedes the longer reciprocal expansion for that example, while the longer calculation remains an independent check.

### 18.1 General conditional-Gaussian theorem

For each dimension \(d\), let \((T_d,s_d)\) be any real/positive random pair, and let \(H_d^0\) be an independent canonical Gaussian on \(\mathcal H_d^0\). The pair may be dependent internally; in all preceding examples \(s_d\) is a function of \(T_d\). Take iid rows
\[
B_i=T_i e+s_iH_i^0.
\]
For fixed \(\alpha\), let \(m=\mu_d-\alpha d+o(d)\), \(k=m-1\), and define the population weighted moments
\[
a_d=\mathbb E[s_d^{-2}],\qquad
b_d=\mathbb E[T_ds_d^{-2}],\qquad
c_d=\mathbb E[T_d^2s_d^{-2}],
\]
\[
r_d=b_d/a_d,\qquad
\nu_d=c_d-b_d^2/a_d,\qquad
\psi_d=\frac{(T_d-r_d)^2}{s_d^2}-\nu_d.
\]
The notation \(b_d\) here denotes a weighted first moment, not a critical-profile shift.

Assume:

1. \(a_d\ge a_0>0\), and \(a_d,b_d,c_d\) are uniformly bounded;
2. for some \(\delta>0\), the vectors
   \(Y_d=(s_d^{-2},T_ds_d^{-2},T_d^2s_d^{-2})\)
   have uniformly bounded \((2+\delta)\)-moments;
3. \(\nu_d=1+\kappa/d+o(d^{-1})\) for a finite constant \(\kappa\);
4. \(\operatorname{Var}(\psi_d)\to v\), where \(v\ge0\).

Then the common-level PSD event has limit
\[
\boxed{
q_B(d,m)\longrightarrow
\Phi\left(
\frac{\alpha-a_*\kappa/2}
{\sqrt{\sigma^2+a_*^2(v-2)}}
\right).
}
\]
The denominator is positive: \(v\ge0\) and \(\sigma^2-2a_*^2>0\). No local central limit theorem, convergence of margin means, or Gaussian approximation of the full row span is assumed.

### 18.2 Exact reduction and weighted-variance proof

Conditional on all pairs \((T_i,s_i)\), project the equations
\[
\langle H_i^0,X_0\rangle+(T_i/s_i)t=\ell/s_i
\]
onto \(z^\perp\), where \(z_i=1/s_i>0\). Choosing any measurable orthonormal basis of \(z^\perp\) gives a \(k\)-by-\((p-1)\) standard Gaussian traceless matrix whose conditional law does not depend on the pairs. It is therefore independent of them. The trace column has squared norm
\[
S_d=m\,g(\hat a_d,\hat b_d,\hat c_d),\qquad
g(a,b,c)=c-b^2/a,
\]
where hats denote sample means. This identity is exact, and the denominator is strictly positive because every \(s_i>0\).

Write \(w_i=s_i^{-2}\). Completing the square around the deterministic weighted mean \(r_d\) gives the exact identity
\[
\boxed{
S_d=m\nu_d+\sum_{i=1}^m\psi_{d,i}
-\frac{\bigl(\sum_iw_i(T_i-r_d)\bigr)^2}{\sum_iw_i}.
}
\]
Since \(\mathbb E[w_i(T_i-r_d)]=0\), uniform second moments give \(\sum_iw_i(T_i-r_d)=O_P(\sqrt m)\). Also \(m^{-1}\sum_iw_i-a_d\to0\) in probability and \(a_d\ge a_0\). The last term is therefore nonnegative and \(O_P(1)\). No Taylor expansion of a random denominator is needed.

The uniform \((2+\delta)\)-moment bound implies Lindeberg for the independent triangular array. If \(v>0\),
\[
\frac1{\sqrt m}\sum_i\psi_{d,i}\Rightarrow N(0,v).
\]
If \(v=0\), the same statement with a degenerate normal follows from the variance bound. Since \(k/d^2\to1/4\),
\[
\frac d{2k}\sqrt m\to1,
\qquad
\frac d{2k}(m\nu_d-k)\to\kappa/2.
\]
Thus
\[
\boxed{\frac d{2k}(S_d-k)\Rightarrow N(\kappa/2,v).}
\]
By conditional left orthogonal invariance, this trace length can be compared to an independent capacity \(r_*(H)\) having the law in Section 13.2. That capacity obeys
\[
\frac d{2k}(r_*^2-k)
\Rightarrow N\left(\frac\alpha{a_*},\frac{\sigma^2}{a_*^2}-2\right).
\]
Independence holds in every dimension, so the difference converges to the difference of independent limiting normals. Its variance is positive, making zero a continuity point. The event \(S_d\le r_*^2\) therefore has the displayed limit.

### 18.3 Exact inverse moments for the chi-square radial proxy

Take
\[
R\sim\chi_d^2,\qquad
T=\frac{R-d}{\sqrt{2d}},\qquad
s=\frac{R}{\sqrt{d(d+2)}}.
\]
For \(d>4\), the standard gamma integral gives
\[
\mathbb E R^{-1}=\frac1{d-2},\qquad
\mathbb E R^{-2}=\frac1{(d-2)(d-4)}.
\]
Hence
\[
a_d=\frac{d(d+2)}{(d-2)(d-4)},
\]
\[
b_d
=\frac{d(d+2)}{\sqrt{2d}}
\left(\mathbb E R^{-1}-d\,\mathbb E R^{-2}\right)
=-\frac{2\sqrt{2d}(d+2)}{(d-2)(d-4)},
\]
\[
c_d
=\frac{d+2}{2}
\left(1-2d\,\mathbb E R^{-1}+d^2\mathbb E R^{-2}\right)
=\frac{(d+2)(d+4)}{(d-2)(d-4)}.
\]
These simplify exactly to
\[
\boxed{r_d=-2\sqrt{2/d},\qquad \nu_d=\frac{d+2}{d-2}.}
\]
In particular,
\[
\nu_d=1+4/d+O(d^{-2}),\qquad\kappa=4.
\]

All required inverse-moment bounds follow directly from the gamma density. For a fixed positive integer \(j\) and \(d>2j\),
\[
\mathbb E(d/R)^j
=\frac{d^j}{\prod_{\ell=1}^j(d-2\ell)},
\]
which is bounded uniformly for sufficiently large \(d\). The centered normalized chi-square variable \(T\) also has uniformly bounded moments of every fixed order. More explicitly, for \(j=0,1,2\), Hölder gives
\[
\mathbb E|T^js^{-2}|^3
\le (\mathbb E|T|^{6j})^{1/2}(\mathbb E s^{-12})^{1/2}.
\]
The first factor is uniformly bounded through \(j=2\), and the second is uniformly bounded, for example, for \(d\ge48\). This proves the required \((2+\delta)\)-moment bound with \(\delta=1\).

Furthermore \(T\Rightarrow N(0,1)\), \(s\to1\) in probability, \(r_d\to0\), and \(\nu_d\to1\). The same uniform higher-moment bounds give uniform integrability of \(\psi_d^2\), so
\[
\psi_d\Rightarrow Z^2-1,
\qquad \operatorname{Var}(\psi_d)\to2.
\]
There is also an exact variance calculation that independently verifies the limit. Since
\[
\psi_d+\nu_d
=\frac{d+2}{2}\left(1-\frac{d-4}{R}\right)^2,
\]
the inverse moments through order four give, for \(d>8\),
\[
\mathbb E(\psi_d+\nu_d)^2
=\frac{(d+2)^2(3d-8)}{(d-2)(d-6)(d-8)},
\]
and hence
\[
\boxed{
\operatorname{Var}(\psi_d)
=\frac{2(d+2)^2(d^2-16)}{(d-2)^2(d-6)(d-8)}
=2+\frac{44}{d}+O(d^{-2}).
}
\]
This finite-dimensional expression can be substantially larger than its limit at small \(d\); the limiting width should not be substituted blindly into small-dimensional proxy simulations.
The general theorem applies with \((\kappa,v)=(4,2)\), yielding
\[
\boxed{q_{\mathrm{radial\ proxy}}(d,m)\to
\Phi((\alpha-2a_*)/\sigma).}
\]
This proof uses exact inverse moments and an exact weighted-variance decomposition, and avoids any unverified expansion of rare near-zero radii.

### 18.4 The bounded even-function example as another immediate corollary

For Section 17, parity gives \(b_d=0\) exactly. Bounded \(f\) yields
\[
\nu_d=c_d
=\mathbb E\frac{T^2}{1+(2\eta/d)f(T)}
=1-\frac{2\eta}{d}+O(d^{-2}),
\]
because \(\mathbb E[T^2f(T)]=1\). The weighted moment conditions are immediate from boundedness of \(s\) and \(s^{-1}\), and \(\psi_d\to T^2-1\) in every fixed \(L^q\). Thus \((\kappa,v)=(-2\eta,2)\), yielding the shift \(b=a_*\eta\) once again.

## 19. Independent audit: uniform interpolation conditioning

The sibling agent proposed a singular-value coupling that closes a conditioning gap. This section independently verifies its rectangular rotations and primary spectral input. It does not compare PSD-intersection probabilities.

Fix \(m/d^2\to\rho\in(0,1/2)\), put \(N=d(d-1)/2\), and let \(A_{i,(a,b)}=g_{ia}g_{ib}\), \(a<b\). Let \(G\) be an independent iid standard Gaussian \(m\)-by-\(N\) matrix, and let \(s_i=\|g_i\|^2/\sqrt{d(d+2)}\). Then there are constants \(c_\rho,C_\rho>0\) such that, with probability tending to one,
\[
\inf_{0\le t\le\pi/2}\sigma_{\min}\!\left(\cos(t)A+\sin(t)\operatorname{diag}(s_i)G\right)\ge c_\rho d,
\]
and the supremum operator norm of this path is at most \(C_\rho d\).

**Primary spectral input.** The simplified tensor matrix in Kogan--Nandy--Huang, arXiv:2410.17515v1, is \(R_2=AA^\top/(d\sqrt m)\). Theorem 1.2(2a) gives its edges; Section 2, Case 2, printed PDF page 9 immediately after equation (2.4), gives its weak Marchenko--Pastur limit (the HTML converter labels the preceding display (2.5)). The diagonal is uniformly asymptotic to \(1/(2\sqrt\rho)\), also directly verified in the proof of Misiakiewicz--Wen Lemma 2.6. Hence \(AA^\top/d^2\) has the same limiting law, one-half times \(\mathrm{MP}_{2\rho}\), and edges as an iid Gaussian \(m\)-by-\(N\) Gram matrix divided by \(d^2\). The singular-value edges are
\[
1/\sqrt2-\sqrt\rho>0,\qquad1/\sqrt2+\sqrt\rho.
\]
The limiting singular-value CDF is continuous and strictly increasing on its compact support. Weak convergence plus convergence of both edges therefore implies uniform convergence of ordered singular values to its quantiles. One can prove this by a finite partition into arbitrarily short intervals with positive limiting mass, using endpoint convergence for the two tails.

**SVD coupling and its independence.** Take an independent iid Gaussian matrix \(H\) of the same shape. Choose measurable full SVDs \(A=U_AD_AV_A^\top\) and \(H=U_HD_HV_H^\top\). The preceding quantile statement gives
\[
\|D_A-D_H\|_{\mathrm{op}}=o_P(d).
\]
No special coupling is required. The rotated noise \(G'=U_A^\top G V_A\) is independent of \((A,H)\), because conditional on these matrices its Gaussian law is constant. The unweighted actual path has the same singular values as \(\cos(t)D_A+\sin(t)G'\). Its uniform operator-norm distance to \(\cos(t)D_H+\sin(t)G'\) is \(o_P(d)\).

Set \(G''=U_HG'V_H^\top\). Conditional on \(H\), this has a constant standard Gaussian law, so \(G''\) and \(H\) are independent. Rotating the entire reference path gives exactly \(\cos(t)H+\sin(t)G''\), simultaneously for every \(t\). Every fixed-\(t\) marginal is standard Gaussian. On \(\|H\|+\|G''\|\le Cd\), this path is \(Cd\)-Lipschitz in operator norm. A finite grid with sufficiently small dimension-independent mesh and the positive Gaussian rectangular lower edge give a uniform lower singular bound of order \(d\). Independence between grid points is unnecessary. Weyl's inequality transfers the bound to the unweighted actual path.

Finally, chi-square tails and a union bound give \(\max_i|s_i-1|=o_P(1)\). The weighted-noise perturbation is uniformly bounded by \(\max_i|s_i-1|\|G\|=o_P(d)\), so it preserves the lower bound. Dependence between \(A\) and the radii is harmless for this deterministic inequality.

**Consequence for the trace-normalized margin.** The off-diagonal block of the angular interpolation \(B_i(\theta)=T_i e+s_i(\sqrt\theta U_i+\sqrt{1-\theta}H_i^0)\) is this path, with \(\theta=\cos^2t\). For \(T_\theta=P_{\mathbf1^\perp}\mathcal A_\theta|_{\mathcal H_d^0}\) and \(z\in\mathbf1^\perp\), its off-diagonal coordinates alone give \(\|T_\theta^*z\|\ge c_\rho d\|z\|\), uniformly. Thus
\[
\sup_\theta\|T_\theta^\dagger\|=O_P(d^{-1}).
\]
The trace residual is fixed over \(\theta\): \(P_{\mathbf1^\perp}\mathcal A_\theta I=\sqrt d\,P_{\mathbf1^\perp}(T_i)_i\), of norm \(O_P(d^{3/2})\). A minimum-norm affine witness therefore has norm \(\|X-I\|=O_P(\sqrt d)\), uniformly. The deterministic regularization bridge with \(\lambda=1\), \(\mu=d^{-5}\), \(\beta=d^2\) consequently gives
\[
d\sup_{0\le\theta\le1}|V_{1,d^{-5},d^2}(B(\theta))-\tau_\theta|\to0
\quad\text{in probability}.
\]

The arbitrary right singular-vector rotations in this proof do not preserve the PSD cone. The argument proves conditioning and the bridge only; it does not imply optimizer flatness, stability under deletion of a constraint, or a critical-window feasibility comparison.

Primary-source locator checked here: https://arxiv.org/html/2410.17515v1, Theorem 1.2(2a), Section 2 Case 2, printed PDF page 9 after equation (2.4) (HTML numbering (2.5)); PDF https://arxiv.org/pdf/2410.17515v1. Tool references: turn761738971view0, turn761738971view1, turn262563321view0. The root should open the source itself before citing these references in a final response.

## 20. Uniform coarse optimizer and residual bounds

Use the regularized value
\[
V_\theta=\max_{\operatorname{Tr}X=d,\ z\in\mathbb R}
\left\{\operatorname{smin}_{d^2}(X)-\frac{d^{-5}}2\|X-I\|_F^2
-\frac12\|\mathcal A_\theta X+z\mathbf1\|^2\right\}.
\]
Let \(X_\theta\) be its unique optimizer, \(Y_\theta=X_\theta-I\), and let
\(r_\theta=P_{\mathbf1^\perp}\mathcal A_\theta X_\theta\) be its residual after eliminating \(z\). On the uniform Gram event of Section 19, the following bounds hold uniformly in \(\theta\):
\[
\|Y_\theta\|_F=O_P(d^{3/2}),\qquad
\|r_\theta\|_2=O_P(d^{-1}).
\]

For the first bound, every symmetric trace-zero \(Y\) satisfies
\[
\lambda_{\min}(I+Y)
\le1-\frac{\|Y\|_F}{\sqrt{d(d-1)}}.
\]
To verify it, put \(a=-\lambda_{\min}(Y)\ge0\). The eigenvalues of \(Y\) sum to zero and are at least \(-a\); maximizing their squared sum under these constraints gives \(\|Y\|_F^2\le d(d-1)a^2\). The minimum-norm exact affine witness from Section 19 has norm \(O_P(\sqrt d)\), uniformly, so evaluating the objective there gives \(\inf_\theta V_\theta\ge-O_P(\sqrt d)\). The objective at its optimizer is no larger than its smallest eigenvalue. The displayed coercive bound therefore forces \(\sup_\theta\|Y_\theta\|_F=O_P(d^{3/2})\).

For the residual bound, define
\[
\rho_\beta(X)=\frac{e^{-\beta X}}{\operatorname{Tr}(e^{-\beta X})},\qquad \beta=d^2.
\]
This matrix is PSD with trace one, hence Frobenius norm at most one. The trace-free KKT equation is
\[
T_\theta^*r_\theta=P_0\rho_\beta(X_\theta)-d^{-5}Y_\theta,
\]
where \(P_0=I-P_I\). Uniform injectivity of \(T_\theta^*\) gives
\[
\|r_\theta\|_2
\le\|T_\theta^\dagger\|\bigl(1+d^{-5}\|Y_\theta\|_F\bigr)
=O_P(d^{-1}).
\]
The exact row derivative from the envelope theorem is
\[
D_{i,0}V_\theta=-r_{\theta,i}\,P_0X_\theta.
\]
Repairing the regularized optimizer to the exact affine slice changes it by
\(T_\theta^\dagger r_\theta\), whose Frobenius norm is uniformly \(O_P(d^{-2})\).

These are coarse bounds. They do not show that \(\|X_\theta\|_{\mathrm{op}}\) is bounded, that its eigenvectors have small influence, or that the signed curvature fields have finite deterministic limits.

## 21. Why the simplest one-sided comparison routes fail

No one-sided bound on the actual order-\(d\) center is proved here. Two exact observations explain why covariance matching and convexity do not immediately supply one.

First, the angular feature has deterministic squared norm \(\|U\|_F^2=N=p-1\), while \(\|H^0\|_F^2\sim\chi_N^2\). Therefore
\[
\mathbb E\|U\|_F=\sqrt N>\mathbb E\|H^0\|_F,
\qquad
\mathbb E\|U\|_F^4=N^2<\mathbb E\|H^0\|_F^4=N(N+2).
\]
Both the norm and its fourth power are convex functions. Thus neither angular law dominates the other in convex order. A generic Jensen comparison cannot give the desired direction, even when the radial variables are held fixed.

Second, the spherical Stein defect \(\mathcal S_U-I\) has eigenvalue \(d/2\) on the tangent space and eigenvalue \(-1\) on the radial line and the remaining bulk subspace. Its contraction with the positive semidefinite operator \(P_t\) is positive, whereas its contraction with the positive semidefinite radial projection is negative. Thus even convexity of an observable would not supply a pointwise sign for its Stein response.

A valid one-sided theorem must use an optimizer-specific inequality between radial, tangent, and bulk curvature averages, or some comparably strong structural information. Uniform conditioning alone does not give such an inequality. Conversely, these failures do not prove that a signed optimizer inequality is impossible; they identify why the elementary comparison arguments do not establish it.

### 21.1 Even the actual margin has both pointwise response signs

There is an explicit two-dimensional example, stronger than the preceding arbitrary-Hessian observation. Take \(d=2,m=2\), and write the single contrast as \((b,c)\in\mathcal H_2^0\oplus\mathbb R\). On the trace-two slice, a traceless coordinate vector \(x\) gives eigenvalues \(1\pm\|x\|/\sqrt2\), while the constraint is \(b\cdot x+\sqrt2 c=0\). Consequently,
\[
\tau=1-\frac{|c|}{\|b\|},\qquad
K:=D_b^2\tau
=|c|\left(\frac I{\|b\|^3}-\frac{3bb^\top}{\|b\|^5}\right)
\]
whenever \(c\ne0\) and \(b\ne0\). Both row Hessians in the traceless coordinates equal this \(K\).

The actual angular vectors \(U_i\) range over a circle of radius \(\sqrt2\). Their Stein defects have eigenvalues \(-1\) radially and \(+1\) tangentially. If \(\phi_i\) is the angle between \(b\) and \(U_i\), then
\[
(\mathcal S_{U_i}-I):K
=\frac{3|c|}{\|b\|^3}\cos(2\phi_i).
\]
For the actual radial law in \(d=2\), \(T_i=\sqrt2 s_i-1\), so
\[
b=s_1U_1-s_2U_2,\qquad c=\sqrt2(s_1-s_2).
\]

Choose \(s_1=3s_2/4\). If the angle between \(U_1\) and \(U_2\) is \(60\) degrees, direct dot products give
\[
\cos(2\phi_1)=-11/13,\qquad
\cos(2\phi_2)=-1/26,\qquad
\tau=1-1/\sqrt{13}>0.
\]
Both row contractions are negative, and their positive-weighted sum \(\sum_i s_i^2(\mathcal S_{U_i}-I):K\) is negative. If instead \(U_2=-U_1\), both cosine factors are one, the sum is positive, and \(\tau=6/7>0\). These strict signs persist in open neighborhoods, which have positive probability under actual Gaussian points.

Thus there is no deterministic sign for the full unregularized angular margin response in general. This does not determine its expectation, its high-dimensional sign, or the regularized response in the critical window. It rules out a naive pointwise monotonicity proof while leaving an averaged, optimizer-specific theorem open.

## 22. A rigorous bounded-operator-norm calibration for the Gaussian reference

This theorem provides near-optimal bounded witnesses for the solved comparison models. It does not prove that a particular optimizer is bounded, and does not establish the analogous fact at the actual rank-one endpoint.

Fix
\[
L>3\pi/2,
\qquad
K_{d,L}=\{X\succeq0:X\preceq(L/d)\operatorname{Tr}(X)I\}.
\]
This is a closed convex cone, because both defining conditions are linear matrix inequalities. It contains \(I\) in its interior since \(L>1\), and it is a subcone of \(K_d\).

### 22.1 Gaussian projections lie in the capped cone

For a canonical Gaussian \(H\), the projection onto \(K_d\) is \(H_+\). The spectral edge and positive semicircle first moment give
\[
\frac{\lambda_{\max}(H_+)}{\sqrt d}\to\sqrt2,
\qquad
\frac{\operatorname{Tr}H_+}{d^{3/2}}\to\frac{2\sqrt2}{3\pi}.
\]
Their ratio tends to \(3\pi/2\). For every fixed larger \(L\), choose numbers \(a<2\sqrt2/(3\pi)\) and \(b>\sqrt2\) with \(b<La\). The map \(H\mapsto\lambda_{\max}(H)\) is 1-Lipschitz in Frobenius norm, and \(H\mapsto\operatorname{Tr}H_+\) is \(\sqrt d\)-Lipschitz. Their expectations have the displayed asymptotics. Gaussian concentration thus gives
\[
\Pr(\lambda_{\max}(H)>b\sqrt d)\le e^{-c d},
\qquad
\Pr(\operatorname{Tr}H_+<a d^{3/2})\le e^{-c' d^2}
\]
for all sufficiently large \(d\). Consequently
\[
\boxed{\Pr(H_+\notin K_{d,L})\le e^{-c_Ld}.}
\]

If the minimizer of distance to a closed convex set lies in a smaller closed convex subset, it is also the minimizer over that subset. Therefore the projection energies of \(K_{d,L}\) and \(K_d\) agree on the preceding event. Their absolute difference is always bounded by \(\|H\|_F^2\). Gaussian norm moments and Cauchy--Schwarz show that their energy difference is \(o_{L^2}(d)\), and their expectation difference is \(o(d)\). Thus the capped cone has statistical dimension \(\mu_d+o(d)\) and the same limiting intrinsic-volume variance \(\sigma^2d^2\). GNP's general cone theorem gives the same critical Haar profile.

### 22.2 Trace deformations preserve this calibration

Let \(t_d=c/d+o(d^{-1})\), and compare \(A_{t_d}K_{d,L}\) with \(A_{t_d}K_d\). In the variational representation of Section 5, the PSD-domain optimizer \(X_{t_d}\) satisfies
\[
\|X_{t_d}-H_+\|_F\le14|t_d|\|H\|_F.
\]
On \(\|H\|_F\le Cd\), this difference is bounded by a constant, uniformly when \(c\) ranges over a fixed compact interval. Choose intermediate constants with a strict gap in the inequality \(\lambda_{\max}(H_+)\le(L/d)\operatorname{Tr}H_+\). The operator-norm perturbation is \(O(1)\) and the trace perturbation is \(O(\sqrt d)\), whereas the available gap is of order \(\sqrt d\). Hence \(X_{t_d}\in K_{d,L}\) except on an event of probability at most \(e^{-c_Ld}\), for sufficiently large \(d\).

On that event the two deformed projection energies agree exactly. The same norm-moment argument gives an \(o_{L^2}(d)\) difference. Therefore
\[
\delta(A_{t_d}K_{d,L})=\mu_d-a_*cd+o(d),
\qquad
\operatorname{Var}(V_{A_{t_d}K_{d,L}})/d^2\to\sigma^2,
\]
and
\[
\boxed{\Pr(M\cap A_{t_d}K_{d,L}\ne\{0\})
\to\Phi((\alpha-a_*c)/\sigma)}
\]
for the same Haar subspace \(M\) of codimension \(m-1\).

The capped deformations are nested as well. Indeed, for \(\beta\ge0\), \(X\mapsto X+\beta(\operatorname{Tr}X/d)I\) preserves \(K_{d,L}\), because \(L+\beta\le L(1+\beta)\) when \(L\ge1\).

### 22.3 Capped-cone margin versus the full margin

Define the capped-cone margin
\[
\tau_{M,L}^{\mathrm{cone}}
=\sup\{s<1:\exists Y\in K_{d,L},\ \operatorname{Tr}Y=d,
\ (1-s)Y+sI\in M\}.
\]
Its event at level \(s<1\) is exactly \(\{M\cap A_{s/(1-s)}K_{d,L}\ne0\}\). It is at most the ordinary trace-normalized margin \(\tau_M\). The deformed-cone profile proves
\[
a_*d\tau_{M,L}^{\mathrm{cone}}\Rightarrow N(\alpha,\sigma^2),
\qquad a_*d\tau_M\Rightarrow N(\alpha,\sigma^2).
\]
Monotonicity and these equal marginal limits imply
\[
\boxed{d(\tau_M-\tau_{M,L}^{\mathrm{cone}})\to0\quad\text{in probability}.}
\]
For completeness, if \(X_n\ge Y_n\) are tight and both converge to the same distribution, choose a bounded strictly increasing continuous function such as \(\arctan\). The nonnegative quantity \(\mathbb E[\arctan X_n-\arctan Y_n]\) tends to zero. On a fixed bounded interval, a gap \(X_n-Y_n\ge\epsilon\) forces a fixed positive difference of the two arctangents. Tightness handles the complement. This proves convergence of the gap without assuming independence of the margins.

### 22.4 A hard operator-norm cap is a distinct domain

For a negative margin \(s\), the matrix \(X=(1-s)Y+sI\) need not be PSD, and its largest eigenvalue can exceed \(L\). Therefore \(K_{d,L}\) must not be identified with the hard domain \(\{\operatorname{Tr}X=d,\|X\|_{\mathrm{op}}\le L\}\) at negative margins.

To get a precise hard-domain statement, fix \(L_0>3\pi/2\) and choose \(L_1\) strictly between \(3\pi/2\) and \(L_0\). At \(s=\tau_{M,L_1}^{\mathrm{cone}}=O_P(d^{-1})\), a corresponding witness has
\[
\lambda_{\min}(X)\ge s,
\qquad
\lambda_{\max}(X)\le(1-s)L_1+s=L_1+O_P(d^{-1}).
\]
Thus \(\|X\|_{\mathrm{op}}\le L_0\) with probability tending to one. If
\[
\tau_{M,L_0}^{\mathrm{hard}}
=\max\{\lambda_{\min}(X):X\in M,\operatorname{Tr}X=d,
\|X\|_{\mathrm{op}}\le L_0\},
\]
with value \(-\infty\) when the domain is empty, then on this high-probability event
\[
\tau_{M,L_1}^{\mathrm{cone}}\le\tau_{M,L_0}^{\mathrm{hard}}\le\tau_M.
\]
Consequently the hard domain is nonempty with probability tending to one and
\[
\boxed{d(\tau_M-\tau_{M,L_0}^{\mathrm{hard}})\to0\quad\text{in probability}.}
\]
This is existence of bounded near-optimal witnesses. It does not state that every optimizer, or a preselected optimizer, has bounded operator norm.

### 22.5 Extension to the conditional-Gaussian proxies and remaining gap

Repeat Section 13's capacity construction with the trace-normalized cross-section of \(K_{d,L}\). Its capacity \(r_{*,L}(H)\) is positive, finite, and at most \(r_*(H)\). The identical deformed profiles just proved give the same capacity CLT by the same ratio-statistic and characteristic-function argument. Thus the two normalized capacities are ordered and have the same limiting law; their gap tends to zero in probability.

For every proxy in Section 18, the scalar norm satisfies \(S/k=1+O_P(d^{-1})\), independently of the capacities. The exact formulas
\[
\tau_{\mathrm{full}}=1-\sqrt S/r_*,
\qquad
\tau_{L}^{\mathrm{cone}}=1-\sqrt S/r_{*,L}
\]
then give \(d(\tau_{\mathrm{full}}-\tau_L^{\mathrm{cone}})\to0\) in probability. The intermediate-cap argument gives the same result for any hard cap \(L_0>3\pi/2\). In particular, neither the \(-2a_*\) radial-proxy shift nor the \(+a_*\eta\) bounded-even shift changes under such a hard cap.

At the actual endpoint this saturation statement is unproved. A bounded-domain comparison may build operator-norm control directly into the problem, but identifying it with the original critical event still requires a proof that the cap loses no near-optimal witnesses. Proving this existence statement is weaker than proving that an arbitrarily chosen optimizer is uniformly bounded.

