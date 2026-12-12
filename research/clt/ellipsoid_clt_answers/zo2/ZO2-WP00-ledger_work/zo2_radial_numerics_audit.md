# Audit of ZO-WP00, ZO-WP04, and ZO-WP06

Auditor: `/root/zo_radial_numerics_audit`. Date: 2026-12-08.

## Provenance and scope

Input: `/workspace/scratch/dfdf163e8dbf/upload/ellipsoid_zo_round_response.json`, 7,113,146 bytes, SHA-256 `d48fada9dd5fdf45540281faec228dcac1fd892167231471afd72fdf04ccc543`.

The bundle responds to `output/research/ellipsoid_zero_one_round_review.json` (SHA-256 `2930ca4146d1628394beaab2cc248d6781c2b5643f5db3e37917a61385b771e2`). Embedded WP04 raw data, WP06 endpoint/threshold raw data, and selected source files were extracted with base64/gzip using standard-library code and checked against their embedded uncompressed SHA-256 values. Embedded analysis/simulation programs were inspected as text, not executed. The numerical checks below independently aggregate the raw records; they are not fresh simulations or independent verification of the underlying SDP solutions.

Extracted relevant source/data directory:
`/workspace/scratch/dfdf163e8dbf/tmp/ellipsoid_clt/zo2_radial_artifacts/`.

## Executive assessment

There are genuine repairs and useful positive evidence. In particular, WP04-Q04 now actually controls the adaptive exceptional radial event, the full feasible-set finite-shift formula is algebraically correct, and the same-statistic endpoint simulations support bounded energy. The sharp outer 0–1 theorem remains open. Several implications need correction:

1. WP00-Q03(v) factors dependent random variables in its freezing Taylor error bound.
2. WP04-Q01 incorrectly calls an L2 dual-spread condition equivalent to spread in probability.
3. WP04-Q03 asserts an unjustified `iff`: mean divergence is a useful sufficient condition, not a necessary consequence of outer 0–1 plus bounded increments.
4. WP06 `endpoint.py` contains an extra sqrt(2) in its spectral Hessian. The objective and gradient are correct, and the resulting Hessian is a uniformly comparable ascent metric; this is a repairable numerical-method description/implementation issue, not evidence that all reported values are wrong.
5. Finite-d hazard growth at theta=0 neither disproves an almost-everywhere integrable theta envelope nor forces the aggregate budget to diverge. The width of any boundary layer matters. Signed cancellation in theta does not establish the absolute path budget.

## Correction ZO2-AUD-FRZ-01: freezing Taylor expectation

**Source:** ZO-WP00-Q03(v), proof label ZO00-L3(v), and claim updates concerning the conditional freezing error of CC-WP04.

The repaired frozen-section identity itself is sound:

\[
\varepsilon_{\rm frozen}=\mathbb E\delta(\mathrm{PSD}\cap u^\perp)-\delta(\mathrm{PSD})+1-\tfrac12\mathbb P(\mathrm{PSD}\cap u^\perp=\{0\}).
\]

The zero-section correction is necessary. For actual centered rank-one direction `dir(gg^T-I)`, the zero section occurs iff `||g||²<1`, apart from a null equality event. In d=2 this probability is `1-exp(-1/2)`, not the Haar value `1-1/sqrt(2)`.

The new Taylor estimate defines

\[
H_n=\mathbb E\sup_{|t|\le1}\|D^2 f_{n-2}(b+tW_n)\|_{\rm op},\qquad W_n\sim N(0,I_p/(n-1)),
\]

then bounds the error by `sum p H_n/[2(n-1)]`. This factors `E[||W_n||² * path-Hessian]` into a product of expectations despite dependence. The exact symmetric Taylor argument instead gives

\[
|\text{freezing error}|\le\tfrac12\sum_{n\ge2}\mathbb E[\|W_n\|^2 H_n^{\rm path}],
\quad H_n^{\rm path}=\sup_{|t|\le1}\|D^2f_{n-2}(b+tW_n)\|_{\rm op}.
\]

Two valid substitutes are a deterministic path-Hessian upper bound, or

\[
\tfrac12\sum_{n\ge2}\frac{\sqrt{p(p+2)}}{n-1}\bigl(\mathbb E[(H_n^{\rm path})^2]\bigr)^{1/2}.
\]

The exact nonfrozen decomposition and its symmetrization survive. Any conclusion using the supplied factorized error must be downgraded pending an appropriate weighted or higher-moment estimate.

**Question for agent:** Can the actual section functional be controlled in this weighted expectation? State the required regularity domains explicitly, since `dir(x)` is singular at x=0 and conic section functionals can have geometric singularities elsewhere. Do not infer a bound from an unweighted Hessian expectation.

## Correction ZO2-AUD-RAD-01: spread in probability versus conditional moments

**Source:** ZO-WP04-Q01, spread assumption (S), ZO-L06 claim update.

The deterministic Gram identity and inequality are correct. With `E_i=u_i u_i^T-I/d`, Gram `G_0`, and polar dual witness `W=sum_i y_i u_i u_i^T >=0`, `sum y_i=1`,

\[
\|W\|_F^2=1/d+y^TG_0y,\qquad
\|y\|^2\le\frac{\|W\|_F^2-1/d}{\lambda_{\min}(G_0)}\le\frac{1-1/d}{\lambda_{\min}(G_0)}.
\]

The displayed Cauchy–Schwarz reduction

\[
d\mathbb E_r\sum c_i^2y_i^2\le\lambda_G^{-1}(\mathbb E\max_i c_i^4)^{1/2}
\left(\mathbb E_r[(d\|W\|_F^2-1)^2]\right)^{1/2}
\]

is valid. But the conditional moment condition `(S): E_r[(d||W||²-1)²|u]=O_P(1)` is **stronger** than `||W||_F=O_P(d^-1/2)`, not equivalent.

A simple trace-one PSD counterexample to the abstract equivalence is `W=I/d` except on an event of probability 1/d, on which `W=vv^T`. Then `sqrt(d)||W||_F` is tight, but `E[(d||W||²-1)²]` is order d. This is not claimed as the law of the ellipsoid optimizer; it shows that a uniform-integrability/moment argument is missing from the claimed implication.

**Question for agent:** Prove a conditional moment bound, or a tail bound with sufficient integrability, for the optimizing witness. Merely showing high effective rank or a probability bound at a fixed constant does not close (S). Record which witness and gauge are controlled.

### Two minor quantifier repairs

The max-radius argument using p=ceil(log m) and the inverse-gamma moment formula does establish `E max c_i^4=O(1)` when `m<=C d²`. The explicit value 27.5 for all d>=80 is backed by a finite check d=80..5000 plus a limit, not a proof covering the whole tail. The asymptotic theorem needs only O(1); omit the numeric universal bound or supply an analytic tail argument.

The statement `m<=d²/4` misses part of the actual fixed-alpha band `m=mu_d-alpha d`, `mu_d=d(d+1)/4`, including alpha=0. Replace it with `m<=C d²`, e.g. m<=d² for all sufficiently large d; the existing moment strategy extends directly.

## Positive result: adaptive deweighting now closes the old gap

**Source:** ZO-WP04-Q04, ZO-C03 update.

This repair is substantive. Let `epsilon_d=5 sqrt(6 log(d)/d)` and `B={max_i|c_i-1|>epsilon_d}`. The claimed chi-square bound gives `P(B)<=2d^-4` for sufficiently large d and `m<=d²`. The deterministic cap `||y||²<=1/lambda_G` and bounded `E max c_i^4` imply

\[
\mathbb E_r[\sum c_i^2y_i^2\mathbf1_B\mid u]
\le\frac{\sqrt{2\mathbb E\max c_i^4}}{\lambda_Gd^2}.
\]

The unweighted bad-event contribution is at most `P(B)/lambda_G`. This controls the dependence of the optimizer on the radii; simply claiming `max c_i=1+o_P(1)` would not. On good angular Gram events, weighted and unweighted expectations therefore agree up to o(1/d) whenever either is O(1/d). This does not itself establish that scale.

## Correction ZO2-AUD-LOC-01: anchor/slope sufficient theorem, not iff

**Source:** ZO-WP04-Q03, conditions (I), (A), (B).

The claimed abstract necessity of diverging means is false. Define deterministic monotone margins

\[
F_d(m)=\tanh((\mu_d-m)/d).
\]

Their threshold is exactly at `mu_d`, variance is zero, and adjacent increments are at most 1/d. Hence the stated outer 0–1 behavior and (I) hold, while the means remain bounded in [-1,1], violating the asserted diverging-mean condition (B). This refutes the inference from the hypotheses used by the proof; it is not an actual ellipsoid-model counterexample.

The correct sufficient conclusion is Chebyshev separation: means have the correct signs and

\[
\lim_{A\to\infty}\limsup_d
\frac{\operatorname{Var}F_d(m_\pm(A))}{(\mathbb EF_d(m_\pm(A)))^2}=0.
\]

Uniform bounded variance plus diverging signed means is one way to achieve this. Moreover, (I) on every fixed band, with constants allowed to depend on its width A, does not by itself furnish the uniform variance constant used as A tends to infinity. Either state a uniform bound, or carry the A-dependence and show it is dominated by squared mean separation.

**Question for agent:** Rewrite Q03 as a sufficient theorem with explicit `lim_A limsup_d` quantifiers. Can the actual ellipsoid model provide a mean increment lower bound and an anchor, or can direct quantile bracketing avoid the expectation route?

## Positive refinement: deletion has a better deterministic constant

**Source:** ZO-WP04-Q02.

The Efron–Stein/Hoeffding reduction is valid, assuming square integrability. Rotational invariance annihilates the first Hoeffding component of `M(u)=E_r F|u`. If `delta_m=F_{m-1}-F_m>=0`, a monotone deletion argument improves the report's constants:

\[
\operatorname{Var}F_m\le m\mathbb E\delta_m^2,
\qquad
\operatorname{Var}M\le(m/2)\mathbb E\delta_m^2.
\]

Indeed, for the common deletion problem, `a=F_{-i}-F>=0` and `b=F_{-i}-F^{(i)}>=0`, so `(F-F^{(i)})²=(a-b)²<=a²+b²`; the report used the looser factor-two inequality. The standard Efron–Stein factor 1/2 gives the first inequality. The no-first-chaos Hoeffding refinement contributes another factor 1/2 for M, combined with conditional Jensen.

The open target remains `E delta_m²=O(d^-2)`. Unconditional Efron–Stein also requires actual L2 integrability; a high-probability angular Gram lower bound alone does not automatically give inverse-Gram moments. Include any needed rare-angle truncation or moment argument explicitly.

**Concrete next lemma:** For each fixed band `|m-mu_d|<=Ad`, prove a deletion-moment estimate `d² E delta_m²<=C(A)` and control the dependence C(A). Separately prove an anchor and enough signed mean separation, or a quantile location theorem. The numerical first and second deletion moments below make this a plausible, specific target.

## WP00 remaining repairs

### ZO-WP00-Q01 / ZO-C01: radial Stein scaling

The missing factor v² is correctly restored:

`q c²-v² = v²[q(xi²-1)+2 sqrt(q(1-q)) xi]`,

where `q=2/(d-2)`, `v²=q/(1-q)`, `c=1+v xi`. The algebra is correct. The report says quantitative downstream formulas had independently been derived from exact inverse-gamma moments; this dependency claim was not exhaustively re-executed. The withdrawal of inverse-participation conclusions based only on an expectation lower bound is also correct.

### ZO-WP00-Q02 / ZO-C02: finite shift and derivatives

The repaired finite shift maps **all** feasible pairs `(X,kappa)` with `1+kappa s>0` by

\[
X'=(X+\kappa sI)/(1+\kappa s),\qquad \kappa'=\kappa/(1+\kappa s).
\]

Its image consists of the new feasible pairs with `1-kappa' s>0`; the additional branch `kappa' s>=1` must remain in the exact optimization. This is sound. The old-optimizer-only formula is genuinely false: for d=2, u1=e1, u2=(e1+e2)/sqrt2, c=(1,2), one has tau=1-1/sqrt5, kappa=3/5, while shifting by s=1 gives tau'=1-1/sqrt13, strictly larger than the transformed old-optimizer value `1-sqrt5/8`.

The one-sided derivative formula using max/min kappa over the optimizer set is plausible and repairable under the stated attainment/local regularity in the actual positive-radius domain. Make the compactness proof precise: replace a fixed lower bound lambda_min>=-1 by a bound below the actual optimum; establish local value continuity rather than invoke it before proving it; and avoid an unstated `sum c_i !=0` by using any nonzero coordinate, or explicitly assume positive c. These are local proof-detail repairs, unlike the failed global optimizer-only transformation.

### ZO-WP00-Q04 / ZO-C04, C06

The Gaussian characterization is now sound under full support, positive c, local absolute continuity, and weak stationarity. It does not hold without the support assumptions; truncated examples still matter. The two-time susceptibility repair correctly keeps dependence between coefficients evaluated at C0 and Ct. Hölder exponents 4,8,8 and the one-coordinate flow-ratio bound avoid the earlier invalid same-point product norm; the resulting `integral ||R(t)||_8 dt=O(1)` is sound for integer d>16. This remains a conditional CLT ingredient and should not be imposed on the outer 0–1 program.

## Correction ZO2-AUD-NUM-01: extra sqrt(2) in endpoint Hessian

**Source:** embedded ZO-WP06 artifact `endpoint.py`, function `smin_parts`, extracted to
`/workspace/scratch/dfdf163e8dbf/tmp/ellipsoid_clt/zo2_radial_artifacts/endpoint.py`.

The code defines orthonormal svec coordinates with off-diagonal entries sqrt(2) times the matrix entries. It computes spectral divided differences `Dm`, then uses:

```python
Hs = P.T @ ((cd.svec(Dm))[:, None] * P + beta * np.outer(a, a @ P))
```

The Schur multiplier on orthonormal svec coordinates is `Dm[cd.iu]`, not `cd.svec(Dm)`. The latter inserts an extra sqrt(2) on the off-diagonal spectral directions. Correct line:

```python
Hs = P.T @ (Dm[cd.iu][:, None] * P + beta * np.outer(a, a @ P))
```

Analytic check: d=2, beta=1, X=diag(0,1), `E=[[0,1],[1,0]]/sqrt(2)` has unit Frobenius norm. The true directional Hessian of `-log Tr exp(-X)` is `(w0-w1)/(0-1)=-0.4621171572600098`. A standalone central difference of the exact spectral gradient gives `-0.46211715725312036` at step 1e-5. The embedded formula gives `sqrt(2)` times that, `-0.6535323512024063`.

Minimal independent regression code:

```python
import numpy as np
X=np.diag([0.,1.]); E=np.array([[0.,1.],[1.,0.]])/np.sqrt(2.)
def grad(X):
    lam,V=np.linalg.eigh(X)
    w=np.exp(-(lam-lam.min())); w/=w.sum()
    return (V*w)@V.T
h=1e-5
print(np.sum(E*(grad(X+h*E)-grad(X-h*E)))/(2*h))
```

**Scope:** objective and gradient are correct. In the spectral coordinate basis, `-H_soft` consists of a PSD diagonal covariance block plus a PSD block B on off-diagonal directions. The bug replaces B by sqrt(2)B. Including the same ridge and penalty terms therefore gives

`A_true <= A_used <= sqrt(2) A_true`

for the positive negative-Hessian operators, including after restriction to the trace-zero tangent space. Thus in exact arithmetic the used decrement is within a factor sqrt(2) of the true squared Newton decrement. The algorithm with this metric and its Armijo line search is still an ascent quasi-Newton method; it is simply not the advertised exact-Hessian Newton scheme. Tiny reported decrements are therefore meaningful up to this factor, but float64/KKT verification remains necessary.

**Question for agent:** Repair this coefficient; add directional-Hessian tests at diagonal and rotated X; then verify a small representative set of existing seeds using projected KKT residual and an objective error certificate scaled to `d|V_est-V_true|`. Do not rerun the entire grid unless those checks reveal a material discrepancy. Relabel stored runs as using the comparable quasi-Newton metric rather than exact Newton. Also preserve the distinction between floating-point numerical evidence and an exact certified theorem.

## Independently recomputed endpoint diagnostics

One regularization is used throughout: beta=d², lambda=1, ridge=d^-4. At alpha=0 the independent aggregations reproduce the report exactly:

| d | samples (angles x radii) | mean C | Var Z | mean Z | C coefficient of variation |
|---|---:|---:|---:|---:|---:|
| 12 | 384 (24x16) | 1.580939 | 0.185612 | -0.083060 | 0.87155 |
| 16 | 384 (24x16) | 1.505779 | 0.171367 | -0.115372 | 0.58000 |
| 24 | 384 (24x16) | 1.397476 | 0.178567 | -0.145156 | 0.41006 |
| 32 | 384 (24x16) | 1.252624 | 0.198882 | -0.157193 | 0.24932 |
| 48 | 192 (16x12) | 1.161016 | 0.180450 | -0.179522 | 0.14664 |

The nested decomposition is now performed on the same function at the same regularization. Bias-corrected angular variances can be slightly negative because they are estimates, which is not a negative population variance. At d48, Var(C) is .028984, mean within-radius variance .026987, bias-corrected angular component .002118. For Z these are .180450, .172981, .007925.

This dataset supports bounded expected energy on the tested dimensions. It also shows C relative dispersion **decreasing markedly**, so it weakens any earlier small-d argument that persistent energy randomness already rules out concentration. It proves neither asymptotic concentration nor a CLT. Finite samples to d48 do not provide a uniform-in-d expectation bound or rare-event control.

The check `Var Z<=E C` is valid for this statistic by evenness: Z depends on each Gaussian row through gg^T, so its first Gaussian chaos vanishes. With generator `(Delta-g.grad)/2`, generic Poincare gives `Var<=2EC`, while the absence of first chaos improves the constant to `Var<=EC`. Name this even-function improvement explicitly.

## Independently recomputed polar dual and deletion diagnostics

At alpha=0:

| d | median d||W||² | mean d sum c²y² | median lambda_min G0 | empirical mean (d||W||²-1)² | d E delta | d² E delta² |
|---|---:|---:|---:|---:|---:|---:|
| 8 | 3.0723 | 13.4746 | .06960 | 5.7314 | 1.6417 | 31.4126 |
| 12 | 2.9409 | 8.8374 | .08192 | 4.0140 | 1.3870 | 6.9288 |
| 16 | 2.9444 | 7.2037 | .08281 | 3.9300 | 1.3395 | 5.4104 |
| 20 | 2.8848 | 7.3063 | .08822 | 3.6218 | 1.2174 | 4.0343 |
| 24 | 2.8784 | 6.4202 | .08483 | 3.5810 | 1.1386 | 3.6335 |

Radial designs are small (40 angular samples with four radii at d8,12,16; 24x4 at d20; 16x3 at d24), so conditional high-moment claims remain especially untested. These figures support but do not prove the dual-spread and deletion-moment targets.

## Threshold tails and center fits

The new threshold files have 2100 records total. Independently recomputed values:

| ensemble,d | n | E abs((N-mu)/d) | second moment | fourth moment | P(abs>1) | max abs |
|---|---:|---:|---:|---:|---:|---:|
| H,24 | 600 | .303403 | .152266 | .076692 | .0100 | 1.3750 |
| H,32 | 300 | .322917 | .155911 | .063352 | .0033 | 1.0938 |
| R,24 | 600 | .365278 | .211800 | .138159 | .0283 | 1.3750 |
| R,32 | 400 | .390625 | .243745 | .183282 | .0500 | 1.5313 |
| R,48 | 200 | .354167 | .203333 | .134098 | .0300 | 1.5417 |

There are two one-unit unresolved threshold intervals (H32 and R24). The table uses their lower endpoints, as does the report; its separate ambiguity bounds correctly retain that uncertainty. `threshold_bracket_collapsed` now accurately describes the numerical status and no longer implies exact arithmetic.

The updated two-term center fits give chi-square 4.92/5 degrees of freedom for limiting shift 0 and 8.47/5 for shift -1/4. Neither is excluded by these diagnostics. One-term fits are poor (17.85/6 and 25.07/6); the dependence on correction model is material. Finite-d data do not settle the proposed CLT center.

## Hazard and notation cautions

WP06 reports theta=0 `d Delta/p` at alpha=0 growing in magnitude from about -3.14 (d12) to -6.54 (d32). This is finite-d evidence motivating boundary-layer analysis, not an asymptotic disproof. The claim that the aggregate budget can be O(d) "only if this growth stops" is too strong: a growing endpoint value can be confined to a shrinking theta interval. Three-point Simpson integration is heuristic, and signed cancellation in theta does not prove a budget involving the integral of absolute values.

Also fix the cross-package notation collision: WP05's affine anchor Y is not WP02's traceless optimizer displacement Y=X-I. Use separate names, such as `Y_anchor` and `H=X-I`, before combining formulas.

## Recommended next assignments and stopping criteria

1. Correct FRZ-01, RAD-01, LOC-01, and NUM-01 before making additional theorem claims. These are concrete repairs with precise acceptance checks above.
2. For outer 0–1, prioritize either the deletion-moment/anchor route or an aggregate transport budget. Avoid imposing susceptibility or a Gaussian characterization merely to obtain tightness.
3. Ask the radial agent for an explicit moment/tail theorem for the actual polar optimizing witness; require conditional and unconditional quantifiers and rare-angle treatment.
4. Ask the numerical agent only for the Hessian repair plus representative KKT checks, and a targeted theta boundary-layer diagnostic if the comparison route requests it. Do not infer asymptotics from another broad low-dimensional grid.
5. Keep the milestone clear: `N_R-mu_d=O_P(d)` is an outer-window localization result. It tolerates any O(d) shift of the center and does not identify the CLT center or limiting profile.

## Independent adversarial check of two new root reductions

### Moving cutoff (comparison audit Sections 4–5)

Checked without simulations. The signs and constants are correct. With `a(theta)=integral_theta^1 v`, `ell=(rho-delta)A`, `h_theta(w)=psi((w-a(theta))/ell)`, one has `partial_theta h=v h'`, not `-v h'`. Thus the controlled drift is `beta+v`; since `h'<=0`, only `(-beta-v)_+` is adverse. Spatial derivatives are supported inside `(0,rho A)` because psi is flat outside [0,1] and `0<=a<=delta A`. Global `integral E|C|` controls the signed curvature term. The initial and terminal indicator comparisons have the stated directions.

For the asymptotic claim, the strict budget slack `delta0<delta` ensures the finite-d bound for every sufficiently large fixed A and then sufficiently large d. Fixed-A convergence and Portmanteau suffice, even with atoms in Xi, because the event `(-infinity,rho A]` is closed. The outer limit A->infinity uses only tightness of Xi. Reflection sends B to -B and leaves C unchanged. The weak evolution identity must retain its explicit extension/integrability assumption for deterministic absolutely continuous time-dependent tests; this is an input, not a consequence of an arbitrary one-time weak identity without regularity.

### Projection/quadratic identity and finite displacement

Assume K is a **nonzero closed convex cone contained in PSD_d**. Let

`D={W∈K:Tr W=1}`, `tau=min_{W∈D}<Y,W>`,
`tau_t=min_{W∈D}(<Y,W>+(t/2)||W||_F²)`,
`U_s=Proj_K(sI-Y)`, `f(s)=||U_s||_F`.

D is nonempty and compact. The conic projection variational formula gives

`E(s)=.5||U_s||²=max_{U∈K}(<sI-Y,U>-.5||U||²)`.

Every nonzero U∈K has a unique decomposition U=tW with t=Tr U>0 and W∈D. Consequently

`E(s)=sup_{t>=0} t(s-tau_t)`.

For t>0 the minimizer in tau_t is unique by strict convexity. If U_s is nonzero, its normalized density `W_s=U_s/TrU_s` is exactly that minimizer at `t=t_s=TrU_s`.

Now take **a>0 and c>0**, put s=tau+a, and assume `f(s)>=c a sqrt(d)`. Since `tau I-Y∈K^polar`, its projection is zero, so nonexpansiveness gives `f(s)<=a sqrt(d)`. Moreau orthogonality gives

`f(s)²=<sI-Y,U_s>=t_s(s-<Y,W_s>)<=t_s a`.

Since U_s is PSD, `t_s<=sqrt(d) f(s)`. Combining these inequalities yields

`c² d a <= t_s <= d a`,
`||W_s||²=f(s)²/t_s² <= a²/f(s)² <=1/(c²d)`.

All constants and directions check. The assumption itself forces c<=1. The a>0, c>0 and K nonzero conditions prevent undefined normalization/empty density slice. This is a finite-displacement sufficient spread criterion, not a proof that the random cone satisfies the hypothesized projection growth.
