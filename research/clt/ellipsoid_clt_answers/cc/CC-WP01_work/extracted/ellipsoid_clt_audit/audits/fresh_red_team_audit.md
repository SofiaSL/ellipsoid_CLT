# Fresh adversarial audit of the three conditional-Gaussian results

## Scope and conclusion

I independently checked Sections 4–6 of `critical_center_report.tex`, the corresponding conic/capacity arguments in `geometry_deep_audit.md`, and the full local statement of Goldstein–Nourdin–Peccati Theorem 1.1. I did not treat earlier agents' status assessments as evidence. The checks below concern the trace-deformation lemma, the bounded-cosine moment-matched family, and the actual-radius Gaussian-angular proxy. They do not establish the original rank-one CLT.

**I found no counterexample, sign error, independence failure, or unresolved limit-interchange gap in these three results under their stated hypotheses.** The proofs are concise, but their main steps can be made rigorous without an additional probabilistic theorem beyond the cited conic results. This is an independent mathematical review, not a formal verification or a novelty claim.

## 1. Trace deformation

The variational objective is correct because `C_t = (Id + t P_I) PSD` is a closed convex cone. For `|t| <= 1/2`, its parameterized maximizer satisfies `||X_t||_F <= 2 ||H||_F`. Summing the variational inequalities gives

\[
\langle A_t^2(X_t-X_0),X_t-X_0\rangle
\le \langle (A_t-I)H-(A_t^2-I)X_0,X_t-X_0\rangle,
\]

so the displayed constant 14 is valid: the least eigenvalue of `A_t²` is at least 1/4, while `|t| + |2t+t²| <= 3.5 |t|`.

The derivative is

\[
D_d(H)=2\langle H-H_+,P_IH_+\rangle
=-\frac2d\operatorname{Tr}(H_+)\operatorname{Tr}(H_-).
\]

Its sign is negative. Stretching the trace axis narrows this cone. The remainder bound `112 t² ||H||_F²` follows for both signs of `t`: the lower bound uses `X_0` as a competitor, and the upper bound drops the nonpositive quadratic term and uses the Lipschitz bound on `X_t`.

For the specified canonical Gaussian normalization, the semicircle positive first moment is `2 sqrt(2)/(3 pi)`. Consequently `D_d/d² -> -16/(9 pi²) = -κ`. The passage to L² is justified, not merely inferred from weak spectral convergence: normalized traces have uniformly bounded moments of every fixed order by the Gaussian Frobenius norm bound. Thus the product defining `D_d/d²` is uniformly integrable in the required power. At `t = c/d + o(1/d)`, the normalized remainder has L² norm `O(1/d)`.

The centered projection-energy difference is therefore `o_L²(d)`. This transfers the energy variance asymptotic, and Master Steiner subtracts `2δ`, producing the stated intrinsic-volume variance. I checked the full GNP Theorem 1.1, Part 2: its requirements are exactly `δ -> infinity` and `liminf Var(V)/δ > 0`. Here the latter ratio tends to `4σ² > 0`. There is no extra regularity requirement on the deformed cones.

Crofton/interlacing then produces the sign

\[
\Phi((\alpha-\kappa c)/\sigma).
\]

The nesting statement is also correct for negative `t > -1`. It supports the random-perturbation sandwich even when the random multiplier and the Haar reference subspace are dependent. Independence is not needed in that particular step.

## 2. Exact scalar reduction and capacity

Conditional on all scalar pairs `(T_i,s_i)`, division by `s_i` leaves an iid Gaussian traceless design. An orthonormal projection onto `(1/s_i)^perp` and a subsequent rotation sending the projected trace column to `sqrt(S)e_1` depend only on those scalar pairs. The conditional law of the transformed Gaussian design is constant. This proves actual independence of the transformed design from the whole scalar data, not just equality of a covariance matrix.

The trace-normalized PSD section, after subtracting `e`, contains a neighborhood of zero in the traceless space. Its image under the almost surely surjective Gaussian map is compact, convex, and contains a neighborhood of zero. Its intersection with the negative first-coordinate ray is therefore exactly an interval `[0,r_*]`. Symmetry of this image is unnecessary. This establishes both the positivity/finiteness of `r_*` and the exact event `S <= r_*²`.

The margin identity is correct for negative as well as positive margins. For every `a < 1`, writing `X = a I + (1-a)Y` converts the margin event into `sqrt(S)/(1-a) <= r_*`. This yields `τ = 1 - sqrt(S)/r_*`, including `S=0`.

The capacity deconvolution is sound. Introduce `S_G ~ chi²_k` independently of the Gaussian design. Then the upper tail of `C_d = d(r_*/sqrt(S_G)-1)` is the trace-deformed Haar event with multiplier `1+c/d`. Moreover,

\[
W_d-Z_d=(S_G/k)(C_d+C_d^2/(2d)).
\]

Tightness of `C_d` and `S_G/k -> 1` justify this replacement. The variables `W_d` and `Z_d`, rather than `C_d` and `Z_d`, are independent. Their characteristic functions can therefore be divided pointwise by the nonvanishing Gaussian limit of `Z_d`. This proves the stated Gaussian capacity limit without assuming capacity uniform integrability or a local limit theorem. The residual variance `σ²/κ² - 2` is positive.

For the weighted variance identity, the stated uniform `2+epsilon` moments and positive lower bound on `Ew` imply that the centered numerator is `O_P(sqrt(m))` and the denominator is of order `m`. The remainder is therefore `O_P(1)`. They also give uniform `2+epsilon` moments for `ψ`, since the population weighted mean `r` is bounded. The triangular-array CLT is valid; if its limiting variance is zero, the same conclusion follows by Chebyshev. The normal difference used for feasibility has strictly positive variance even in that degenerate scalar case.

## 3. Bounded-cosine family

The exact identities `Ef(T)=0` and `E[T²f(T)]=1` are correct. Since `s` is even, central symmetry kills every third feature moment, while `Es²=1` gives exact isotropy. All these are joint feature-tensor statements, not only entrywise moment comparisons.

The reference trace-length coupling in the report is valid: after conditional rotations the Gaussian bulk is independent of `(S,S_G)`, and an independent uniform direction turns the exact chi-square length `sqrt(S_G)` into a standard Gaussian column. The resulting random multiplier can depend on that reference column; the conic nesting sandwich already handles this dependence.

There is also a shorter independent verification through the later weighted-capacity formula. Here the weighted population mean is exactly zero and, uniformly for fixed `η`,

\[
\nu=\mathbb E\frac{T^2}{1+2\eta f(T)/d}
=1-2\eta/d+O(d^{-2}),\qquad \operatorname{Var}\psi\to2.
\]

Thus `(γ,v)=(-2η,2)` yields `Phi((α+κη)/σ)` directly. This independently reproduces the claimed sign and coefficient without the same-`T_i` chi-square coupling.

The regularity assertions also survive scrutiny. Bounded positive `s` gives a smooth everywhere positive density, conjugation invariance, and uniform subgaussian linear probes. The displayed scalar coupling gives the uniform `W_2 = O_η(1/d)` bound. For the quadratic-form bound, the only additional term is `(2η/d) Tr(C) f(T)`; its deterministic magnitude is at most `C_η ||M||_HS` because the traceless dimension is of order `d²`. The other terms have the standard Gaussian quadratic/product tails. No unsupported concentration step is required.

## 4. Actual-radius proxy

The most dangerous potential error is the weighted sample-mean correction. Its **uncentered** contribution is order `d`, not `O_P(1)`, because the weighted population trace mean is `r=-2 sqrt(2/d)`. The report correctly retains it in `ν` and calls only the remainder centered at `r` order one.

Direct computation gives

\[
\mathbb E[wT^2]=\frac{(d+2)(d+4)}{(d-2)(d-4)},\qquad
\frac{(\mathbb E[wT])^2}{\mathbb Ew}
=\frac{8(d+2)}{(d-2)(d-4)}.
\]

Their difference is exactly `(d+2)/(d-2)`. At first order these are `1+12/d` and `8/d`, leaving `ν=1+4/d`. This independently checks the center-producing cancellation.

I also recomputed the variance symbolically from the inverse moments through order four:

\[
\operatorname{Var}\psi
=\frac{2(d-4)(d+2)^2(d+4)}{(d-8)(d-6)(d-2)^2}
=2+44/d+552/d^2+O(d^{-3}).
\]

This equals the report's expression. Hölder with fixed standardized chi-square moments and inverse moments verifies the Lyapunov assumptions for sufficiently large `d`; small dimensions with divergent inverse moments do not affect the asymptotic theorem. The pair `(γ,v)=(4,2)` therefore gives the proposed `-2κ` shift and unchanged width. The final square-root expansion for the margin follows from the two proved CLTs and has an `o_P(1)` error after multiplication by `d`.

## 5. Small exposition improvements

These are clarifications, not repairs to a false theorem.

1. Explicitly say the probe and quadratic-form concentration bounds concern deterministic probes and deterministic symmetric feature-space matrices. The bounds are not asserted for data-adaptive choices.
2. The affine level-one equivalence is currently asserted with little detail. A short proof is `||m^{-1} sum B_i||_op = O_P(sqrt(d/m)) = O_P(d^{-1/2})`: conditional on the scalars, the Gaussian bulk of the average has variance `sum s_i²/m²`, and `E s² = E T² = 1` in both examples. Thus `I + sqrt(2) average(B_i)` is positive definite with probability tending to one.
3. Keep the report's distinction between a conditional-Gaussian proxy theorem and the original rank-one law. No step in this audit justifies replacing the actual angular law by the Gaussian one at the critical scale.

## 6. Follow-up audit: uniform conditioning, value bridge, and KKT response

I independently checked the interpolation-conditioning lemma, the regularized value bridge, the coarse optimizer bounds, and the eliminated-intercept Hessian. I found no substantive gap. One notation clarification is necessary: throughout this argument,

\[
T_\theta:\operatorname{Sym}_0(d)\longrightarrow\mathbf1^\perp,
\qquad
T_\theta=P_{\mathbf1^\perp}\mathcal A_\theta|_{\operatorname{Sym}_0(d)}.
\]

Its least singular value means

\[
\inf_{z\in\mathbf1^\perp,\ \|z\|=1}\|T_\theta^*z\|.
\]

If instead represented as an `m`-row matrix with codomain all of `R^m`, it has a structural zero singular value from the all-ones direction. The proof correctly uses the restricted codomain; the displayed statement should declare it.

### Spectral input and the SVD coupling

I checked the primary KNH source directly: <https://arxiv.org/html/2410.17515v1>, Theorem 1.2(2a) and Section 2, Case 2, immediately after (2.5). Its hypotheses include the Gaussian coordinate law; the Bernoulli restriction introduced later in the paper does not apply to this theorem. For the square-free block `A_{i,(a,b)}=g_{ia}g_{ib}`, its normalization is `R_2=AA^T/(d sqrt(m))`. Combining the stated centered bulk/edges with the uniform diagonal estimate gives the limiting law `0.5 MP_(2ρ)` for `AA^T/d²` and singular-value edges `1/sqrt(2) ± sqrt(ρ)`. This agrees with the independent iid Gaussian matrix of shape `m` by `d(d-1)/2`.

Weak convergence to the same continuous, strictly increasing limiting singular-value CDF, together with both edge limits, really does give uniform convergence of ordered singular values to the deterministic quantiles. Both edges are needed here; weak bulk convergence alone would not suffice. Accordingly `||D_A-D_H||_op=o_P(d)` under any joint coupling, in particular the independent coupling used in the report.

For full rectangular SVDs, `G'=U_A^T G V_A` is independent of `(A,H)` because its conditional law is constant standard Gaussian. Next `G''=U_H G' V_H^T` is independent of `H` for the same reason. The equality of the reference singular-value processes holds simultaneously for the whole path, not just marginally. Every fixed-angle Gaussian combination has the correct iid law. A finite mesh and the high-probability bound `||H||+||G''|| <= C d` therefore establish the uniform positive edge. Independence between mesh points is unnecessary.

The off-diagonal normalization is also correct: in the orthonormal symmetric basis, the actual normalized quadratic feature has coordinate `g_a g_b`, while the canonical Gaussian coordinate has variance one. The actual path differs from the unweighted-noise path by at most `max_i |s_i-1| ||G||=o_P(d)`. Dependence of the radii and `A` does not affect this deterministic bound.

If `M_θ` is the entire traceless measurement matrix and `A_θ` its off-diagonal block, then

\[
M_\theta M_\theta^*\succeq A_\theta A_\theta^*\succeq c^2d^2 I_m.
\]

Restricting sample vectors to `1^perp` proves the claimed lower bound for `T_θ^*`. Every row-deleted Gram matrix is a principal submatrix of the full Gram matrix. Thus the same event controls every deletion and every subsequent contrast restriction, with no union bound over deletions.

### Deterministic and uniform value bridges

Residual repair is valid: if `r=P A X`, then `X'=X-T^dagger r` preserves trace and is exactly feasible. Weyl's eigenvalue inequality and `smin_β(X)<=λ_min(X)` give the upper error after maximizing `a r-r²/(2λ)`. The lower error follows by evaluating at a true max-margin optimizer and using

\[
\|X-I\|_F^2\le d(d-1)(1-\tau)^2.
\]

That eigenvalue bound is exact: shift every eigenvalue deviation by `1-τ`, obtaining nonnegative numbers whose sum is `d(1-τ)`, and bound their sum of squares by the square of their sum. Existence of the margin optimizer follows from the same compactness bound on every lower level set.

The trace residual is exactly fixed throughout the interpolation and has norm `O_P(d^(3/2))`. Uniform conditioning then gives an exact affine witness with traceless Frobenius norm `O_P(sqrt(d))`. Therefore `sup_θ (1-τ_θ)²=O_P(d)`. Substitution into the deterministic bridge yields the stronger useful rate

\[
\sup_\theta|V_{1,d^{-5},d^2}(B(\theta))-\tau_\theta|
=O_P(\log d/d^2).
\]

The coarse regularized-optimizer bound `sup_θ ||X_θ-I||_F=O_P(d^(3/2))`, the residual bound `sup_θ ||r_θ||=O_P(d^(-1))`, and the repaired-optimizer displacement `O_P(d^(-2))` also follow as claimed. None requires a margin CLT.

### Exact eliminated-intercept Hessian

After eliminating the common level, the residual is `r=P(a+B x)` and the traceless design is `Btilde=P B`. A perturbation of row `i` by `A` differentiates the residual by `(P e_i)<A,x>`. Its squared coefficient is `||P e_i||²=1-1/m`. Differentiating the optimization gradient produces

\[
\lambda^{-1}\{r_iA+\langle A,x\rangle\widetilde b_i\}.
\]

This independently yields the reported Hessian, including the **positive** inverse-Hessian response term. Expanding `M_i^*JM_i` gives all three signed contractions in the report with the stated signs. The hat matrix is PSD, annihilates `1`, and is at most the identity, hence is bounded above by `P_(1^perp)`; this proves `0<=ell_i<=1-1/m`.

The probability statements above must not be promoted to derivative moment bounds. The measurement operator has a large nullspace, on which the KKT inverse is controlled only by the soft-min curvature and `μ`. The conditioning proof provides neither useful uniform inverse-KKT moments nor optimizer flatness. Fixed-d polynomial domination does justify the exact integration-by-parts identities; it does not supply their dimension-uniform closure estimates.

## 7. Reusable result: global radial anti-concentration and endpoint sign transfer

**This is an additional analytic result, not merely an audit clarification. It is suitable for addition to the main report and handoff.** It removes a radial truncation exceptional event from the polar anti-concentration bound and proves transfer of the actual feasibility event to the regularized value without assuming a CLT.

### 7.1 A translation-equivariant density lemma

Let `C=(C_1,...,C_m)` have a differentiable density `p` on `R^m`, with integrable directional derivative `D_1 p = sum_i ∂_i p`. Assume that along almost every line parallel to `1`, the density is absolutely continuous and tends to zero at both ends. Let `F:R^m -> R` be finite measurable and satisfy

\[
F(c+t\mathbf1)=F(c)+t\qquad(c\in\mathbb R^m,t\in\mathbb R).
\]

Then `F(C)` has a density `q_F` satisfying

\[
\|q_F\|_\infty\le\frac12\int_{\mathbb R^m}|D_{\mathbf1}p(c)|\,dc.
\]

**Proof, including the coarea factor.** Write `c=z+t1` with `z` in `1^perp`, using Euclidean Lebesgue measure on that hyperplane. The exact Jacobian is

\[
dc=\sqrt m\,dz\,dt.
\]

Translation equivariance and the change of variable `y=F(z)+t` give

\[
q_F(y)=\sqrt m\int_{\mathbf1^\perp}
p\bigl(z+(y-F(z))\mathbf1\bigr)\,dz.
\]

For every absolutely continuous line density `g_z(t)=p(z+t1)` vanishing at both ends,

\[
\sup_t g_z(t)\le\frac12\int_{\mathbb R}|g_z'(t)|\,dt.
\]

Integrating this bound over `z` and applying the same Jacobian yields the result. In particular, if the coordinates are independent, with common location score `l'(C_i)` of mean zero and Fisher information `I_1=E[l'(C_i)^2]`, then

\[
\|q_F\|_\infty
\le\tfrac12\mathbb E\left|\sum_i l'(C_i)\right|
\le\tfrac12\sqrt{mI_1},
\qquad
\mathbb P\{|F(C)-z|\le\varepsilon\}\le\varepsilon\sqrt{mI_1}.
\]

No differentiability of `F` is required.

### 7.2 Apply the lemma to inverse chi-square radii

Let `R_i ~ chi²_d` independently and set

\[
C_i=\frac{d-2}{R_i},\qquad a=d/2,\quad b=a-1,\qquad d>2.
\]

Their density, extended by zero to the negative half-line, is

\[
p_1(c)=\frac{b^a}{\Gamma(a)}c^{-a-1}e^{-b/c}\mathbf1_{c>0}.
\]

The extension is smooth at zero, its derivative is integrable, and its location score is

\[
l'(c)=\frac b{c^2}-\frac{a+1}{c}.
\]

Using `b/C_i ~ Gamma(a,1)` gives `E l'(C_i)=0` and the exact identity

\[
I_1=\frac{a(a+1)(a+3)}{(a-1)^2}=O(d).
\]

I independently checked this expression by expanding the second moment using the four gamma moments. Thus every finite translation-equivariant `F` satisfies the global bound

\[
\sup_z\mathbb P\{|F(C)-z|\le\varepsilon\}
\le\varepsilon\sqrt{\frac{m a(a+1)(a+3)}{(a-1)^2}}.
\]

There is no radial exceptional event in this inequality.

### 7.3 The polar SDP is finite and translation equivariant

Condition on independent uniform directions `u_1,...,u_m` in `S^(d-1)`, independent of the radii. Let

\[
\mathcal L Z=(u_i^TZu_i)_{i=1}^m,
\qquad
f(c)=\max\{\lambda_{\min}(Z):\mathcal LZ=c\}.
\]

For `d<=m<=p=d(d+1)/2`, the map `L` is onto almost surely and the directions span `R^d` almost surely. For the onto assertion, the rank-one matrices from the vectors `e_a` and `(e_a+e_b)/sqrt(2)` form a spanning independent list of length `p`. They exhibit a nonzero minor for every `m<=p`; the corresponding polynomial cannot vanish identically on a product of spheres. The random rank defect therefore has probability zero.

The dual feasible set is

\[
\mathcal D_u=\left\{y\in\mathbb R^m:
\mathcal L^*y=\sum_i y_i u_i u_i^T\succeq0,\quad
\sum_i y_i=1\right\}.
\]

It is nonempty: each coordinate vector belongs to it, and the uniform vector has a positive definite image when the directions span. It is compact: `L*` is injective, while its feasible images are PSD matrices of trace one, a compact set. For every `c`, surjectivity provides a feasible `Z`; choosing a scalar `t<λ_min(Z)` provides strict feasibility in the SDP formulation maximizing `t` subject to `Z-tI` PSD. Standard finite-dimensional SDP duality consequently gives

\[
f(c)=\min_{y\in\mathcal D_u}y\cdot c.
\]

In particular `f` is finite and continuous for every `c`. Primal attainment also follows directly: with `K=sum_i u_i u_i^T` positive definite, every feasible sequence whose smallest eigenvalue is bounded below has bounded norm because `Tr(KZ)=sum_i c_i` is fixed.

Finally `L(I)=1`, so `Z -> Z+tI` gives `f(c+t1)=f(c)+t`. The density lemma applies conditionally on every such angular configuration, uniformly in the directions. Consequently

\[
\sup_z\mathbb P\{|f(C)-z|\le\varepsilon\mid u_1,\ldots,u_m\}
\le\varepsilon\sqrt{mI_1}
\]

almost surely, and the same bound holds without conditioning.

### 7.4 Convert to the original trace-d margin

Write `g_i=sqrt(R_i) u_i`, and let

\[
\tau=\max\{\lambda_{\min}(X):\operatorname{Tr}X=d,
\ g_i^TXg_i\text{ is constant in }i\}.
\]

Let `S=m^(-1) sum_i g_i g_i^T` and let `E` be the event

\[
\tfrac12I\preceq S\preceq2I.
\]

For `0<ε<1/12`, the following deterministic implication holds:

\[
E\cap\{|\tau|\le\varepsilon\}
\subseteq\{|f(C)|\le4\varepsilon\}.
\]

For the lower bound, choose a trace-d raw margin optimizer `X`, so `X>=-εI`. Its common point-measurement level is

\[
q=\langle S,X\rangle
\ge\tfrac12d-\tfrac32d\varepsilon\ge d/4.
\]

The matrix `Z=(d-2)X/q` is polar feasible, and hence `f(C)>=-4ε`. For the upper bound, if `f(C)>0`, a polar optimizer `Z` is PSD and obeys `Tr(SZ)=d-2`. Thus `Tr Z<=2(d-2)`. Normalizing `X=d Z/Tr Z` makes it raw feasible and gives `τ>=f(C)/2`. Therefore `τ<=ε` forces `f(C)<=2ε`. If `f(C)<=0`, this upper bound is automatic.

It follows that

\[
\mathbb P\{|\tau|\le\varepsilon\}
\le4\varepsilon\sqrt{mI_1}+\mathbb P(E^c).
\]

One may make the sample covariance error explicit without a new spectral theorem. A `1/4`-net of the sphere has at most `9^d` points. For every fixed unit vector, `m v^T S v` is chi-square with `m` degrees of freedom, so the elementary chi-square Chernoff bound at relative deviation `1/4`, followed by the standard symmetric-matrix net inequality, gives

\[
\mathbb P(E^c)
\le\mathbb P\{\|S-I\|_{\mathrm{op}}>1/2\}
\le 2\exp(d\log9-m/128).
\]

The right side can of course be replaced by its minimum with one. In the critical regime `m` is of order `d²`, this error tends to zero exponentially in `m`, while `sqrt(m I_1)=O(d^(3/2))`. The angular maps and the raw trace slice have the required generic ranks almost surely for all sufficiently large dimensions; equivalently one may use the already-proved conditioning event.

### 7.5 Endpoint sign transfer without a CLT

At the actual endpoint, the proved bridge gives

\[
|V_{1,d^{-5},d^2}-\tau|=O_P(\log d/d^2).
\]

Choose `ε_d=d^(-7/4)`. Then the bridge error exceeds `ε_d` with probability tending to zero, while the preceding anti-concentration bound gives `P(|τ|<=ε_d)=o(1)`; its explicit first term is `O(d^(-1/4))`. Therefore

\[
\mathbb P\bigl(\{V_{1,d^{-5},d^2}\ge0\}
\mathbin\triangle\{\tau\ge0\}\bigr)\longrightarrow0.
\]

This is a proved approximation of the actual feasibility predicate by the smooth regularized value. It does not establish the limiting probability, Gaussianity, a center, or optimizer flatness, and it does not assert the same anti-concentration bound at every interpolation point.

## 8. Final supplement audit: affine drift and the endpoint OU/Stein route

I independently checked new Sections 27–31 of `response_deep_audit.md`, particularly the affine-state drift closure and the fixed-endpoint Gaussian generator identity. Their factors, signs, regularity claims, and stated conditional implications are correct. These remain sufficient conditions awaiting response estimates, not a proof of the actual profile.

### 8.1 The affine integrating factor and sign law

From the exact identity

\[
\partial_\theta\mathbb E h(Z_\theta)
=\mathbb E[h'(Z_\theta)\mathfrak b_\theta
+\tfrac12h''(Z_\theta)\mathfrak c_\theta],
\]

approximate the drift by `a_d(theta) Z + ell_d(theta)`. The definitions

\[
r_d(\theta)=\exp\left(-\int_0^\theta a_d(u)du\right),\quad
B_d(\theta)=\int_0^\theta r_d\ell_d,\quad
C_d(\theta)=\int_0^\theta r_d^2c_d
\]

have the correct signs and weights. For `Y=rZ-B`, the explicit derivatives `r'=-ar` and `B'=r ell` cancel the affine drift. The surviving characteristic-function drift is `-q² r² c_d/2`, plus errors multiplied by bounded factors `r` or `r²`. The stated uniform L¹ bounds on the deterministic coefficients bound the variation-of-constants amplification even when `c_d` is signed.

The assumptions at the **moving frequencies** `q r_d(theta)` are appropriate. Merely asserting errors vanish for each fixed frequency would not automatically control this moving-frequency argument; the supplement correctly includes what the proof needs.

There is also no gap when `r_d(1)` fails to converge. The exact value bridge implies

\[
r_d(1)\,\kappa d\tau_{\rm actual}-B_d(1)
=Y_1+o_P(1),
\]

because `r_d(1)` is bounded. This rescaled raw variable has the stated normal limit. Since `r_d(1)>0`, the feasibility threshold is `-B_d(1)` for that variable, so the sign profile follows without a raw-margin weak limit. If `r_d(1)->r_*>0`, division gives the stronger raw-margin CLT with both mean and standard deviation divided by `r_*`.

Two interpretation requirements should remain explicit in the main report:

* The center-canceling target is the **weighted** integral `B_* = lim int r_d ell_d = 2κ`, not the unweighted integral of `ell_d`.
* To obtain a translated Gaussian profile with fixed center and width across the whole critical window, the appropriate weighted limits must have the asserted behavior for every fixed `alpha`. The closure theorem itself does not show their independence from `alpha`.

### 8.2 The latent Gaussian generator has the stated normalization

For `Q_A=(g^T A g-Tr A)/sqrt(2)`, direct differentiation under

\[
L_0=(\Delta_g-g\cdot\nabla_g)/2
\]

gives

\[
L_0Q_A=-Q_A,\qquad
\Gamma_0(Q_A,Q_C)=\tfrac12\nabla Q_A\cdot\nabla Q_C
=g^T(A\circ C)g.
\]

Thus on a full feature observable,

\[
L_0F=\sum_i\mathcal T_i:D_i^2F
-\sum_i\langle Q_i,D_iF\rangle.
\]

There is no missing factor of two. A simple calibration is `Z=Tr(Q)/sqrt(d)`: then `L_0 Z=-Z` and `Gamma_0(Z)=R/d`, whose expectation is one, agreeing with the exact variance of this standardized chi-square variable.

For the regularized value, the full-row envelope derivative is `D_iV=-y_i X`. Moreover,

\[
\sum_i\langle Q_i,D_iV\rangle
=-\sum_i y_i(r_i-z)
=-\lambda\sum_i y_i^2,
\]

using `r_i=lambda y_i` and `sum_i y_i=0`. This verifies the **plus** sign in

\[
A_d=L_0Z
=\kappa d\left[\sum_i\mathcal T_i:D_i^2V
+\lambda\|y\|^2\right].
\]

The carré du champ is

\[
C_d=\Gamma_0(Z)
=(\kappa d)^2\sum_i y_i^2 g_i^TX^2g_i\ge0.
\]

Therefore stationarity gives exactly `E[h'(Z) A_d+h''(Z) C_d]=0`, with no additional one-half in front of `C_d`. Full symmetric row derivatives are essential here; using only traceless derivatives would omit radial terms.

The full-row Hessian is also correct. A perturbation `A` changes the residual directly by `<A,X>`, while its derivative with respect to the traceless optimization variable is `P0 A`. Hence

\[
M_i(A)=r_iP_0A+\langle A,X\rangle\widetilde b_i.
\]

Contracting its response term with `T_i` gives the stated `z_i`, `v_i`, and `Tr[J(P0 T_i P0)]` formula. In particular the cross term has coefficient `2r_i/lambda²`, and the hat-matrix coefficient remains `1-1/m-ell_i`.

### 8.3 Regularity and the actual force of the normal criteria

The strengthened deterministic bound in Section 27 is valid:

\[
\mu\|X-I\|_F^2+\lambda^{-1}\|r\|^2
\le\lambda^{-1}\|P\mathcal A I\|^2.
\]

It uses the fact that `smin_beta` is maximized at `I` on the trace-d hyperplane. Consequently fixed-d polynomial growth bounds for the value derivatives apply globally, without a random conditioning event. They justify the endpoint generator identity, its Fourier version, and its application to an antiderivative of a Gaussian Stein solution by cutoff approximation. They do not by themselves prove dimension-uniform response estimates.

Under the supplement's separate L¹ errors

\[
\mathbb E|A_d+a_d(Z_d-m_d)|/a_d\to0,\qquad
\mathbb E|C_d-a_dv_d|/a_d\to0,
\]

with `a_d>0`, `m_d->m`, and `v_d->v>0`, the Gaussian Stein bound does imply Wasserstein-1 convergence of `Z_d` to `N(m,v)`. The Stein solutions for one-Lipschitz tests have uniformly bounded `f,f'` when the target variance stays in a compact positive interval. The normalization `a_d` need not converge. The first-moment finiteness needed for Wasserstein distance is available at each dimension from the polynomial bounds.

The bridge as presently proved transfers **weak convergence**, and the limiting sign probability, to `κd τ_actual`; it does not independently transfer Wasserstein-1 convergence to the raw margin. Likewise neither criterion as stated should be advertised as convergence of raw-margin variances or higher moments.

The weaker combined Fourier criterion also has the correct sign. Writing its residual as `R_d(t)`, stationarity gives

\[
\phi_d'(t)=(im_d-v_dt)\phi_d(t)+(i/a_d)R_d(t).
\]

The proposed integrated error on every compact frequency interval controls variation of constants and proves weak convergence. No uniform first-moment convergence in dimension is required for this argument, and none follows from this weaker hypothesis alone.

### 8.4 Margin scale is not feasibility-profile width

The new supplements correctly distinguish these notions. If the raw normalized margin converges to `N(ell(alpha+b), ell² s²)` with `ell>0`, the feasibility profile is `Phi((alpha+b)/s)`. Its width is `s`, although the raw-margin standard deviation is `ell s`. If the positive calibration oscillates with dimension, a sign-profile limit can exist while the raw normalized margin has no single weak limit at all.

Accordingly, the original probability conjecture does not require proving the exact Gaussian-reference normalization of the trace-d margin. The affine closure provides a legitimate weaker target. Conversely, neither the endpoint stationarity identity nor its affine-drift ansatz determines the center or width without the explicitly stated new estimates.

## 9. Final report/handoff consistency review

The final focused pass compared the current `critical_center_report.tex` and `build_critical_handoff.py` with the proof notes, including response Sections 27–33 and the anti-concentration argument. It checked claim scope, hypotheses, normalization, and status labels. The numerical section awaiting its final d=96 paragraph was outside this pass. This was a consistency review, not a fresh reproof of every auxiliary identity in the ledger.

The following corrections were identified and applied in the report/handoff during review:

| Item | Corrected statement |
|---|---|
| Dependence on the critical parameter | `B=2κ,C=0` is sufficient for the blog profile, and necessary for the entire profile if `B,C` are independent of `alpha`. In general the required condition is `(alpha-2κ+B(alpha))/sqrt(σ²+C(alpha))=alpha/σ`. |
| Deterministic hard-margin scaling | The hard-margin identity is stated for nonempty trace-d affine slices. The regularized-value identity remains valid for every array. |
| Affine Gaussian discrepancy | The proof gives an exponentially small **upper bound**, not an established matching exponential lower bound. |
| Bounded-cosine family | Its standalone construction fixes `eta` and takes all sufficiently large `d`, ensuring `s²>0`. |
| Affine response conclusion | The ledger calls it a Gaussian feasibility profile, without implying an unscaled raw-margin CLT when the final positive calibration does not converge. |

I also checked the new exact endpoint-chaos entry CC-C042. With the stated OU/2 convention, the subtraction

\[
\frac{2\kappa^2d\lambda^2}{m}(\mathbb E\|y\|^2)^2
\]

is exactly the degree-two Gaussian-chaos mass of `Z=κdV`. Relative to `2 Var(Z)`, degree two has coefficient minus one, degree four has coefficient zero, and even degrees at least six have nonnegative coefficients. The resulting Dirichlet inequality is an exact regularized-value identity and supports the `proved_in_this_audit` label. The optional conclusion `liminf a_d>=2` correctly retains variance convergence, vanishing degree-two mass, and normalized covariance-field closure as additional hypotheses.

The status separation is consistent: the proxy/conic reductions, exact identities, uniform value bridge, and endpoint sign transfer are analytic deductions; actual-model drift/diffusion closure and the critical profile remain conditional or open. No hard-margin L², Sobolev, or chaos assertion is inferred from the probability bridge. No Wasserstein or variance convergence of the hard margin is inferred from the weak transfer. Positive margin calibration remains distinct from probability-profile width.

No unresolved mathematical contradiction was found in the reviewed report/handoff statements after these corrections. For self-contained reading, it is also useful to keep the conditional-Gaussian law and independence assumptions local to the weighted-capacity summary, and the regime `m/d²->rho in (0,1/2)` local to the uniform-conditioning ledger entry; the proof notes already state these hypotheses.

## 10. Optional focused check: actual-endpoint nuclear/Frobenius small-ball bound

The proposed small-ball lemma has the correct scaling. I found no counterexample or omitted intercept cost. The following robust formulation follows from the same argument.

Let `Q_i=(g_i g_i^T-I)/sqrt(2)` with independent standard Gaussian `g_i`, and assume `m/d²->rho in (0,infinity)`. There are constants `K_rho,C_0,c_rho>0` such that, for all sufficiently large dimensions, with probability at least `1-exp(-c_rho m)`, simultaneously for every symmetric `X` and scalar `c`,

\[
\sqrt{\|X\|_F^2+c^2}
\le \frac{K_\rho}{\sqrt d}\|X\|_*
+C_0\left(\frac1m\sum_i(\langle Q_i,X\rangle-c)^2\right)^{1/2}.
\]

Here `||X||_*` is the nuclear norm. The constants are not optimized. This result concerns actual Gaussian rank-one measurements; it does not use the angular Gaussian replacement.

### Independent derivation

Normalize `||X||_F²+c²=1`, and initially restrict `||X||_*<=sqrt(d)/K`. For `Y=<Q,X>`, exact Gaussian moments give

\[
\mathbb E Y=0,\quad \mathbb E Y^2=\|X\|_F^2,\quad
\mathbb E Y^4=3\|X\|_F^4+12\operatorname{Tr}(X^4)
\le15\|X\|_F^4.
\]

Therefore `E(Y-c)²=1` and `E(Y-c)^4<=120`. Paley–Zygmund supplies a uniform positive lower bound `q_0` on `P(|Y-c|>=1/2)`. Choose a bounded cutoff equal to zero on `|t|<=1/4`, equal to one on `|t|>=1/2`, and with Lipschitz constant four. Its population expectation is at least `q_0`, uniformly on this normalized class.

The relevant linear Rademacher complexity is bounded by

\[
\frac{\sqrt d}{K}
\mathbb E\left\|\frac1m\sum_i\varepsilon_iQ_i\right\|_{\rm op}
+\mathbb E\left|\frac1m\sum_i\varepsilon_i\right|.
\]

The intercept contributes only `O(m^(-1/2))`. Moreover,

\[
\mathbb E\left\|\frac1m\sum_i\varepsilon_iQ_i\right\|_{\rm op}
\le C\left(\sqrt{d/m}+d/m\right)=O_\rho(d^{-1/2}).
\]

For completeness, this operator-norm estimate follows from a `1/4` sphere net: each fixed quadratic probe is an average of independent centered signed chi-square variables, with a dimension-free subexponential moment bound; Bernstein's scalar tail, a net of size at most `9^d`, and integration give the displayed expectation. No independence between different net probes is needed.

Symmetrization and the contraction inequality thus bound the expected cutoff deviation by `C_rho/K+o(1)`. Taking `K=K_rho` large enough makes this less than `q_0/4`. Bounded differences then makes the deviation at most `q_0/2` with failure probability `exp(-c_rho m)`. Consequently the empirical cutoff average is at least `q_0/2`, and the normalized empirical RMS residual is at least a fixed `delta_0>0`, simultaneously over the class. Compactness/separability of the parameter class justifies the measurable supremum.

For arbitrary `(X,c)`, put `q=sqrt(||X||_F²+c²)`. If `q=0` there is nothing to prove. Otherwise either `||X||_*/q>sqrt(d)/K_rho`, which controls `q` by the nuclear term, or the normalized pair lies in the preceding class, which controls `q` by its RMS residual. This proves the robust inequality by homogeneity.

### Exact common-level consequence and limitation

For an exact common-level witness the residual vanishes, so

\[
\|X\|_F\le K_\rho\|X\|_*/\sqrt d.
\]

If additionally `Tr X=d` and `lambda_min(X)>=-M` with `M>=0`, then

\[
\|X\|_*\le d(1+2M),\qquad
\|X\|_F\le K_\rho(1+2M)\sqrt d.
\]

The event is simultaneous in `X,c`, so adaptive feasible witnesses are allowed. This is conditional on the stated lower bound on the minimum eigenvalue: it does not prove that the actual optimum has such a lower bound. Even for fixed `M`, the resulting Frobenius bound allows operator norm of order `sqrt(d)`; it does not establish bounded operator norm, dual flatness, or the critical profile.

## 11. Last focused check: exponential uniform-Gram tail and regularized bad-event removal

The proposed Gaussian-concentration upgrade is valid. It strengthens the earlier qualitative uniform-conditioning result and supersedes the earlier statement that no failure rate was available. It does **not** establish bare inverse-Gram moments or optimizer flatness.

### 11.1 Restricted Lipschitz estimate

Let `N=d(d-1)/2`, let `H` be an independent iid Gaussian `m`-by-`N` matrix, and set

\[
A(g)_{i,(a,b)}=g_{ia}g_{ib},\qquad
s_i(g)=\|g_i\|^2/\sqrt{d(d+2)}.
\]

Define the smallest **row** singular-value functional

\[
f_d(g,H)=\inf_{0\le\theta\le1}
\sigma_{\min}\bigl(\sqrt\theta A(g)
+\sqrt{1-\theta}\operatorname{diag}(s_i(g))H\bigr).
\]

Fix a sufficiently large constant `K` and consider the convex product domain

\[
\mathcal D_d=\{\max_i\|g_i\|\le K\sqrt d,
\quad\max_i\|H_i\|\le Kd\}.
\]

On this domain, the row differential of `A` in direction `h_i` has norm at most `C K sqrt(d)||h_i||`. Also

\[
\|\nabla s_i\|\le 2K/\sqrt d,\qquad s_i\le K^2.
\]

Consequently the derivative of `s_i H_i` with respect to `g_i` has norm at most `2K² sqrt(d)`, while its derivative with respect to `H_i` has norm at most `K²`. Summing the squared row bounds shows that the entire matrix path, uniformly in `theta`, is `C_K sqrt(d)`-Lipschitz from the Euclidean norm of all latent Gaussian coordinates to matrix Frobenius norm. There is no factor `sqrt(m)`: the row derivatives act on disjoint coordinate blocks.

The domain is convex, so integrating these differential bounds along line segments proves a genuine pairwise Lipschitz estimate. The smallest row singular value is one-Lipschitz in operator norm, and taking the infimum over `theta` preserves the same bound. Thus `f_d` restricted to `D_d` is `C_K sqrt(d)`-Lipschitz.

### 11.2 Extend and concentrate

Take a McShane extension `F_d` of this restricted function to the entire latent Gaussian space. It is globally `C_K sqrt(d)`-Lipschitz and agrees with `f_d` on `D_d`. Gaussian row-norm tails and `m=O(d²)` give

\[
\mathbb P(\mathcal D_d^c)\le C_K e^{-c_K d}.
\]

The existing qualitative singular-value coupling proves, for `m/d²->rho in (0,1/2)`, that `P(f_d>=a_rho d)->1` for some `a_rho>0`. Therefore `P(F_d>=a_rho d)->1`, and a median of `F_d` is at least `a_rho d` for all sufficiently large dimensions.

Gaussian concentration around that median, with Lipschitz constant of order `sqrt(d)` and downward deviation of order `d`, gives

\[
\mathbb P\{F_d<a_\rho d/2\}\le C e^{-c_\rho d}.
\]

Adding the domain-complement probability proves the upgrade

\[
\boxed{\mathbb P\left\{\inf_\theta\sigma_{\min}(A_\theta)
<c_\rho d\right\}\le C_\rho e^{-c_\rho' d}.}
\]

The constants need not be computed from the qualitative spectral theorem; their existence and positivity suffice. The same event controls the full traceless map, its restricted codomain `1^perp`, and every row deletion by the deterministic Gram inequalities already proved.

### 11.3 Polynomial moments suffice to remove this exceptional event

For the prescribed regularization `lambda=1`, `beta=d²`, and `mu=d^(-5)` (also for `mu=d^(-4)`), the needed regularized response moments grow only polynomially in `d`. This can be verified directly for the first- and second-order response fields, without leaving an unspecified fixed-d constant.

Uniformly in `theta`, `B_theta` is polynomial in the latent Gaussian data: use `sU=P0 Q` to avoid the artificial angular denominator. Its fixed moments therefore have polynomial dimension growth. Writing `L_B` for the Frobenius norm of the whole row array, the exact global optimizer bound implies

\[
\|r\|\le\sqrt d\,L_B,\qquad
\|x\|_F\le\mu^{-1/2}\sqrt d\,L_B,
\qquad \|J\|\le\mu^{-1}.
\]

The explicit gradient and Hessian formulas then bound their fixed moments by powers of `d` and of `L_B`. The angular Stein defect has deterministic operator norm at most `d/2`; hence its contractions require no inverse-radius moments. The same reasoning applies to any specified fixed-order derivative contraction after using the dimension-independent fixed-order Duhamel bounds and polynomial regularization parameters.

In particular, for either signed angular response field `R_(d,theta)` there is a fixed exponent `M` such that

\[
\int_0^1\mathbb E|R_{d,\theta}|^2\,d\theta\le C d^M.
\]

Let `E_d` be the simultaneous Gram event above. Cauchy–Schwarz gives

\[
\int_0^1\mathbb E[|R_{d,\theta}|\mathbf1_{E_d^c}]\,d\theta
\le \mathbb P(E_d^c)^{1/2}
\left(\int_0^1\mathbb E|R_{d,\theta}|^2d\theta\right)^{1/2}
\longrightarrow0.
\]

Fourier factors have modulus one and do not change this estimate. This closes the specific gap concerning the contribution of the bad uniform-Gram event to already-defined regularized signed response expectations.

The exact integration-by-parts identity should be derived globally first. This argument does not authorize inserting a sharp Gram indicator and then differentiating it without its boundary terms. It also does not control bare `T^dagger` or the hard margin outside the good event, remove unrelated exceptional events, prove response closure, or supply flatness/stability.

**Final dependency check.** Applicability of this tail argument at `mu=d^(-4)` is distinct from proving a value bridge at that regularization. I checked the separate new proof in response Sections 34–35: the small-ball class can include every `theta` simultaneously, because the linear Rademacher supremum is bounded by the sum of the trace, actual quadratic, and weighted-Gaussian component norms. The displayed fourth-moment constant 84 is safe. Combining its uniform robust inequality with the existing margin lower bound gives Frobenius norm `O_P(d)` for every hard optimizer uniformly in `theta`. Consequently the ridge penalty at `mu=d^(-4)` is `O_P(d^(-2))`, and the stated stronger bridge `O_P(log d/d²)` follows. This separate dependency supports the stronger-ridge statement; the concentration upgrade alone would not do so.

