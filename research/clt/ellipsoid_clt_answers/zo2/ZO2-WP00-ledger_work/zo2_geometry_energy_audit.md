# Independent audit of ZO-WP03 and ZO-WP05

## Scope and overall verdict

This note audits the mathematical arguments in `upload/ellipsoid_zo_round_response.json`, especially ZO-WP03 and ZO-WP05. It does not treat the coordinator's labels as proof. No embedded numerical code was executed for this audit. References to a work package below identify the corresponding answer in that JSON.

The round makes useful progress on geometry, moments, and exact reductions. It does **not** prove the sharp outer zero–one law, the proposed critical center, or the CLT. Several geometric claims can be repaired cleanly; some apparent equivalences must be replaced by explicit bridges. The most useful additional observation is that the dual produced by the cone-projection iteration is already a **quadratically regularized dual optimizer at an endogenous regularization parameter**. This is an exact structural identity, not a probabilistic universality statement.

Main audit outcomes:

1. The uniform bounded-witness argument in WP05 contains a false Hilbert-Hoeffding exponent. Its denominator can instead be bounded directly from the already assumed angular upper Gram edge, so this gap is repairable without new probability theory.
2. The resulting localized geometry and unconditional moments for the regularized optimizer appear supportable, conditional on the stated earlier uniform frame and small-ball inputs. Hard-object unlocalized *supremum* moments need a stronger inverse-moment statement than the pointwise one written in the response.
3. WP03's KKT and Rayleigh reductions are sound, apart from a minor all-parameters quantifier overstatement. They expose sufficient remaining bounds; they do not establish that these losses are necessary or that no different contraction can improve them.
4. Hard minimum-norm dual spread, regularized Gibbs Frobenius spread, Gibbs operator spread, and multiplier spread are distinct assertions. Only carefully qualified within-instance equivalences follow from KKT and two Gram edges.
5. The projection derivative characterization of hard minimum-norm spread is correct. It should not be turned into a claim that exact-breakpoint spread is necessary for every outer zero–one proof. Buffered finite-displacement spread is a weaker and potentially adequate target.
6. Quadratic regularization supplies an exact selector bridge for such buffered witnesses. It also has a direct relation to the new cone-projection iteration. It has only C1,1 regularity in general, so second-order interpolation arguments require a weak-derivative justification or additional smoothing.
7. The critical center remains open. Slope, monotonicity, variance control, and tight regularization errors alone do not establish its location.

## 1. WP05-Q01: the false concentration step and its repair

Write the angular measurement operator as E_t, M_t=E_t E_t*, and assume the stated uniform two-edge event

    inf_t lambda_min(M_t) >= c0^2 d^2,
    sup_t ||E_t|| <= C0 d,
    sup_t ||E_t'|| <= C0 d.

The witness representation is

    Phi_t = E_t* M_t^{-1},
    Y_t - I = -[Phi_t xi - c(t) Phi_t w],
    c(t) = N(t)/D(t),
    N(t) = xi^T M_t^{-1} w,
    D(t) = w^T M_t^{-1} w.

Here xi is centered, independent of the angular data, with variance O(d), and w_i=1/s_i. On the radius event max_i |s_i-1|<=1/2 one has w_i>=2/3.

### 1.1 The erroneous step

WP05 asserts, using Hilbert-space Hoeffding, that independent centered vectors U_i of norm sqrt(N) satisfy

    P(||sum_i U_i|| > 2 sqrt(m N)) <= exp(-m/2).

The generic bounded-vector Hoeffding inequality at a constant multiple of sqrt(m N) yields a constant exponent, not an exponent proportional to m. This is not a harmless citation issue: the stated exponential probability of the good event in Q02 uses the claim. There might be a separate special-distribution argument for the U_i in question, but none is supplied and none is necessary here.

### 1.2 Direct denominator repair

The already assumed upper edge gives

    D(t) >= ||w||_2^2 / ||M_t||
         >= 4m / (9 C0^2 d^2).

When m/d^2 stays in a compact subset of (0,1/2), this is bounded below by a positive constant uniformly in t. Thus delete the sum-of-U_i event entirely. There is no need to invoke concentration of sum_i U_i or sum_i H_i for this denominator.

### 1.3 The remaining witness proof

The displayed derivative bounds are correct:

    ||Phi_t|| = O(d^{-1}),
    ||Phi_t'|| = O(d^{-1}),
    ||(M_t^{-1})'|| = O(d^{-2}).

On ||xi||=O(d^{3/2}), a mesh of spacing d^{-1} incurs an off-mesh Frobenius error O(d^{-1/2}). The conditional matrix-sum parameters stated in the response are consistent:

    sigma = O(1),
    v = O(d^{-1/2}),
    R = O(sqrt(log(d)/d)).

Consequently the quoted BvH tail theorem, if used in the form verified in the earlier review, supports a bounded operator norm on an O(d) mesh. The logarithmic tail parameter can be enlarged to take a union over O(d) sample counts as well. This does not worsen the leading constant scale.

For N(t), split

    N(t) = E[w_i] xi^T M_t^{-1} 1 + xi^T M_t^{-1} w_c.

The second term is bounded by

    O(d^{3/2}) O(d^{1/2}) O(d^{-2}) = O(1).

For the first, ||M_t^{-1}1||=O(d^{-1}); conditional scalar concentration and the same mesh argument work. With the direct denominator repair, the claimed uniform-in-t O_P(1) bound for ||Y_t-I||_op is supportable under the input frame event.

This proves only a margin bounded below by a constant. It does not furnish a witness within O(1/d) of the optimal margin.

## 2. WP05-Q02: moments and quantifiers

After removing the false sum event, choose

    G = {uniform two angular edges and derivative upper bound}
        intersect {uniform small-ball event CC-C043}
        intersect {max_i |s_i-1| <= 1/2}.

The response's prior inputs claim P(G^c)<=exp(-c d). On G, integrate the conditional matrix concentration bounds and use high enough polynomial radial truncation tails. For each fixed k, this supports

    E[ sup_t ||Y_t-I||_op^k ; G ] = O_k(1),
    E[ sup_t ||X_t^hard||_F^k ; G ] = O_k(d^{k/2}).

The truncation threshold may depend on k; the good event G need not include the radial truncation event. Bounds off that truncation event are polynomial and can be absorbed by choosing a sufficiently high polynomial failure exponent. Dependence between xi and w is handled by the displayed norm bounds, not by pretending they are independent. Conditioning on the angular data is valid because the radii and directions are independent.

For the regularized optimizer, the ridge supplies an all-data polynomial bound. An exponential exceptional-event probability then makes the off-G contribution negligible. Subject to the already stated uniform small-ball input and the repaired event, the conclusions

    E sup_t ||X_t^reg||_F^k = O_k(d^{k/2}),
    E sup_t (1-lambda_min(X_t^reg))^k = O_k(1)

look supportable. Since Tr X=d, lambda_min X<=1, so the second quantity is nonnegative as written.

For the hard witness, the response uses

    ||Y_t-I||_F^2 = d^2 / ||Pi_{L_t} I||_F^2 - d.

The conditional statement

    E ||Pi_{L_t} I||_F^{-2k} <= exp(o(d)) uniformly in t

is enough to handle each fixed t after increasing the moment order appropriately. It is **not by itself** an inverse-moment bound for sup_t ||Pi_{L_t}I||^{-1}. Passing a pointwise estimate to the supremum over a continuum outside G requires additional control. A sufficient replacement is a subexponential moment bound for the supremum itself, or a justified off-G modulus-of-continuity argument and discretization. Do not advertise unconditional uniform-path hard-object moments from the pointwise premise alone.

## 3. WP03: exact KKT and endpoint energy

Use the stated units

    Q_i=(g_i g_i^T-I)/sqrt(2),  Tr X=d,
    r_i=<Q_i,X>+z,  y_i=r_i/lambda,
    lambda=1, beta=d^2, mu=d^{-4},
    P=exp(-beta X)/Tr exp(-beta X), P0=P-I/d,
    Z=kappa d V,
    C=(kappa d)^2 sum_i y_i^2 ||X g_i||^2.

The following identities are exact:

    sum_i y_i=0,
    sum_i y_i Q_i^0=P0-mu(X-I),
    g_i^T X g_i=d+sqrt(2)(y_i-z),
    z=-<bar Q,X>.

If s_* is the smallest singular value of y -> sum_i y_i Q_i^0 on 1-perp, then

    ||y|| <= (||P0||+mu||X-I||)/s_*.

Thus on s_*>=c0 d,

    d^3 ||y||^2 <= (2/c0^2) [d||P||^2+d mu^2||X-I||^2].

Let a=(-lambda_min X)_+, L=lambda_max X, and X'=X+aI>=0. The response's inequality

    ||Xg||^2
      <=2(L+a)(g^T Xg+a||g||^2)+2a^2||g||^2

is valid. It replaces a quadratic dependence on the upper eigenvalue by a linear one. Under max_i ||g_i||^2<=2d, an exact factor retaining all parameters is

    Lambda(X,y,z)
      =2(L+a)[1+2a+sqrt(2)(||y||_infinity+|z|)/d]+4a^2.

Then

    C <= (2 kappa^2/c0^2)
         [d||P||^2+d mu^2||X-I||^2] Lambda(X,y,z).

### 3.1 Quantifier repair

WP03 calls the version with ||y||_infinity replaced by 1 deterministic for all d,m,mu and all data on its edge/radius event. Its proof only establishes ||y||<=1 for the prescribed asymptotic parameter regime, using additional bounds. Keep ||y||_infinity in the deterministic statement, then specialize to mu=d^{-4}, m~d^2/4, and large d. At those scales, the ridge all-data bound plus the radius event can justify ||y||<=1 without needing the extra, unstated sharper bound ||b||^2<=2md.

### 3.2 Consequences and remaining gaps

With d||P||^2<=d, ||X||_F=O_P(sqrt d), and a=O_P(1), this yields C=O_P(d^{3/2}). Frobenius dual spread d||P||^2=O_P(1) improves it to C=O_P(sqrt d). An upper eigenvalue bound L=O_P(1), or the weaker weighted Rayleigh estimate

    sum_i y_i^2 ||X'g_i||^2
       <= K sum_i y_i^2 g_i^T X'g_i,

would give C=O_P(1). Expectations additionally require moments or a justified truncation scheme.

These are the remaining losses **in this chain of inequalities**. They have not been proved to be unavoidable losses for the problem. Separate Frobenius bounds for X and y do not imply the weighted Rayleigh estimate; the missing statement concerns the joint adaptive orientation of the optimizer and the residual weights.

### 3.3 Normalization of Poincare

With the present feature normalization,

    grad_{g_i} V=-sqrt(2) y_i X g_i,
    ||grad_g Z||^2=2 C.

Generic standard Gaussian Poincare gives Var Z<=2 E C. The stronger Var Z<=E C is nevertheless valid here because Z is even under g -> -g (indeed, under flipping any one row), so its first Gaussian chaos vanishes. The lowest possible nonconstant chaos degree is 2. Equivalently, for the half-speed Ornstein-Uhlenbeck generator, C is the carré du champ and the even subspace has spectral gap 1. Call this the even-function improvement, rather than applying the generic normalization without explanation.

### 3.4 Crude truncation and convex-set caveat

The all-data L2 estimate ||C||_2<=K d^{13} is crude but consistent with the supplied polynomial ridge bounds. Cauchy-Schwarz then asks for o(d^{-26}) exceptional probability to obtain an o(1) contribution. This is a sufficient route, not a demonstrated necessary rate. The improved regularized moments may allow a much less wasteful truncation analysis.

The alternative Lipschitz extension argument needs a **convex** high-probability data set to infer global Lipschitzness from a gradient bound restricted to that set. The optimizer-defined good event is not shown convex. Concentration of an extension is centered at the extension's mean or median; identifying that center with the actual mean requires a separate estimate.

## 4. WP03: one-row drop and location

The exact one-row interpolation is sound. After eliminating the intercept, write

    Psi(s)=max_X [F0(X)-s <D,X>^2/2],
    u(s)=<D,X_s>,
    N_s=<D0,(-Hess F0(X_s))^{-1}D0>.

Then

    u'(s)=-u(s)N_s/(1+sN_s),
    Psi'(s)=-u(s)^2/2.

If N_low<=N_s<=N_high on [0,w], then

    (r0^2/2) w/(1+w N_high)
      <= V_cavity-V_full
      <= (r0^2/2) w/(1+w N_low).

The conditional covariance identity

    E[r0^2 | cavity]
      =||X_cavity||_F^2+<bar Q_cavity,X_cavity>^2 >= d

is correct. Monotonicity V_{m+1}<=V_m holds on a coupled row stream for fixed regularization parameters. Summing drops can prove a slope if the required susceptibility estimates hold. A slope does not determine the absolute location of the transition. An O(1) control of E Z at the proposed center, or a suitable alternative centering theorem, remains open.

## 5. Spread: four different assertions

The following assertions must not be conflated:

1. The minimum-Frobenius hard dual optimizer W_* has d||W_*||_F^2=O_P(1).
2. The Gibbs density at the regularized endpoint has d||P_beta(X)||_F^2=O_P(1).
3. That same Gibbs density has d||P_beta(X)||_op=O_P(1).
4. The multipliers of that same regularized endpoint satisfy d^3||y||_2^2=O_P(1).

Within one regularized instance, two Gram edges and a negligible ridge make (2) and (4) comparable through

    T*y=P0-mu(X-I).

A lower edge alone gives the multiplier upper bound from purity; a reverse bound needs the corresponding upper edge. Centering matters: ||P0||^2=||P||^2-1/d.

There is no proved bridge from the hard minimum-norm selector in (1) to the entropy/ridge-selected density in (2). Nor does (2) imply (3). For example,

    p1=d^{-1/2},
    pj=(1-d^{-1/2})/(d-1), j>=2,

has sum_j pj^2~2/d while max_j pj=d^{-1/2}.

For beta=d^2, a Hessian bound of the form

    ||K_tilde|| <= beta ||P||_op

therefore gives O(d^{3/2}) from Frobenius spread alone. Against a Gram edge of order d^2 this gives a Schur error O(d^{-1/2}), not O(d^{-1}). Operator spread gives O(d^{-1}). A vanishing O(d^{-1/2}) error might already be enough for an outer zero–one argument; assess the route's actual rate requirement before imposing the stronger lemma.

High Shannon entropy also does not imply purity O(1/d): a single weight of order 1/log d with the rest nearly uniform has entropy log d-O(1), but purity of order 1/log^2 d. The comparison H(P_beta)>=H(W_*) is exact for entropy regularization over the **same fixed hard feasible dual set**. Extra equality penalties and ridge terms change that feasible dual optimization and require a separate bridge.

## 6. Uniform spread over all dual densities is false

This counterexample was identified by the parent audit and independently matches the obstruction to a blanket subspace-incoherence proof.

Let A_i=g_i g_i^T, bar A=m^{-1}sum_i A_i, E=bar A-I, epsilon=||E||_op, and

    S=span(I,A_i-A_1 : i>=2),
    K=S intersect PSD.

For every i,

    B_i=A_i-bar A+(1+epsilon)I
       =A_i+epsilon I-E

belongs to K. The second summand is PSD since epsilon I-E>=0. At m~d^2/4, standard sample-covariance scaling gives epsilon=O_P(d^{-1/2}), while ||g_i||^2 is of order d. The trace of epsilon I-E is O_P(sqrt d), so normalizing B_i by its trace produces a density W_i whose largest eigenvalue tends to 1 and hence whose purity tends to 1.

Thus no lemma asserting O(1/d) purity for **every** density in K can hold. Selected or near-optimal spread is essential.

There is an additional illuminating identity. For any trace-d common-level feasible Y, <A_i-bar A,Y>=0, so

    <Y,B_i>=(1+epsilon)d.

The nearly pure witnesses just constructed have objective approximately 1; they do not threaten a near-optimal margin around 0. The question is therefore whether purity is controlled specifically in the O(1/d)-near-optimal dual slice. A frame edge or an operator bound on a single primal witness does not by itself answer that selection question.

## 7. WP05 Schur reduction

The block decomposition must retain the ridge in both blocks. Let K0=ker T, R=range T*, and

    H=K_tilde+mu I+T*T/lambda.

Write

    A=P_K0(K_tilde+mu I)P_K0,
    B=P_K0 K_tilde P_R,
    C=P_R K_tilde P_R,
    D=P_R(T*T/lambda+mu I)P_R.

Then H has blocks [A,B; B*,C+D]. WP05 omitted mu I_R in this display. Absorbing it into D fixes the statement and retains D>=s_T^2/lambda.

Using the PSD factorization of the compression of K_tilde gives

    B(C+D)^{-1}B* <= epsilon A,
    epsilon=||C||/(||C||+s_T^2/lambda).

Hence for the kernel Schur complement S_K,

    (1-epsilon) A <= S_K <= A.

The stated block-inversion contraction bounds are valid after this correction. One noncommuting estimate used there also checks out: if D>=s I and M=C+D, then

    M^{-1} C M^{-1} <= M^{-1}-s M^{-2} <= I/(4s).

### 7.1 Repair of the high-curvature-sector argument

Part (iv)'s Sherman-Morrison error term is not justified as written. A rank-one subtraction can be amplified by a compressed nearly singular subspace. A perturbative bound needs a denominator estimate, not just a small ambient coefficient.

A simpler repair uses the ridge already present. KKT implies

    <P,h>=mu<X-I,h> for h in ker T.

In a spectral coordinate basis for X, write D_kappa for the positive diagonal divided-difference part of -Hess smin. Then on the kernel,

    A=P_K0 D_kappa P_K0+mu I_K0
      -beta mu^2 (P_K0(X-I))(P_K0(X-I))*.

If

    beta mu ||P_K0(X-I)||^2 <= 1,

the ridge absorbs the entire negative rank-one term. For Pi_delta, the coordinate projector onto kappa>=delta,

    A >= delta P_K0 Pi_delta P_K0.

Consequently, for any v that admits a representation v=P_K0 Pi_delta w,

    <v,A^{-1}v>
      <= inf { ||w||^2/delta : P_K0 Pi_delta w=v }.

This follows directly from the variational formula for the inverse quadratic form and Cauchy-Schwarz. There is no perturbative remainder on this event. At beta=d^2, mu=d^{-4}, and ||X-I||^2=O_P(d), the absorption condition holds with probability tending to one because its left-hand side is O_P(d^{-1}). The response directions' high-curvature representability or transversality is still open.

## 8. Exact projection characterization and its buffered version

Let S contain I, let K=S intersect PSD, let

    D={W in K : Tr W=1},
    tau=min_{W in D}<Y,W>,
    U_s=Proj_K(sI-Y), f(s)=||U_s||_F.

Since D is compact and every nonzero PSD matrix has positive trace,

    f(s)=max_{W in D} (s-<Y,W>)_+/||W||_F.

Therefore f is convex, f(tau)=0, and f(s)/(s-tau) is nondecreasing for s>tau. If W_* is the unique minimum-Frobenius hard dual optimizer, then

    lim_{s down to tau} f(s)/(s-tau)=1/||W_*||_F.

For s>tau, define W_s=U_s/Tr U_s. Comparing against any hard optimizer shows ||W_s||<=||W_*||; compactness and optimality of all limiting points show W_s -> W_*. The response's exact-breakpoint equivalence is correct.

Measurements at a positive displacement give upper bounds on the limiting normalized slope; they cannot certify exact-breakpoint spread.

### 8.1 A weaker finite-displacement target

For a>0, suppose

    f(tau+a) >= c a sqrt d.

Projection complementarity gives

    0<=<Y,W_{tau+a}>-tau<=a,
    ||W_{tau+a}||_F^2<=1/(c^2 d).

Conversely, if some W in D satisfies

    <Y,W>-tau<=rho a,  rho<1,
    ||W||_F^2<=C/d,

then

    f(tau+a)>=(1-rho)a sqrt(d/C).

Thus full-rank projection growth at a chosen positive buffer is equivalent, up to constants and a fractional buffer, to the existence of a spread near-optimal dual. At a=A/d this is a genuinely weaker target than taking a down to 0 at every fixed d. It may suffice for a zero–one proof with buffered threshold events, but an explicit event/value transfer is still needed.

## 9. Quadratic regularization: deterministic selector bridge

For fixed S and D above, define for eta>0

    tau_eta(Y)=min_{W in D} [<Y,W>+(eta/2)||W||_F^2].

There is a unique minimizer W_eta, and

    W_eta=Proj_D(-Y/eta).

If W_* is the minimum-norm hard optimizer, comparison gives

    eta/(2d) <= tau_eta-tau <= (eta/2)||W_*||^2,
    ||W_eta||^2 <= ||W_*||^2,
    0<=<Y,W_eta>-tau <= (eta/2)||W_*||^2.

Hence constant eta transfers hard minimum-norm spread and produces an O(1/d) value bridge. Universal purity<=1 gives only an O(eta) bridge; eta=c/d gives an unconditional O(1/d) bridge but does not force spread.

The more useful version needs only a buffered witness. If W_tilde in D has objective gap at most a and purity at most C/d, then

    0<=tau_eta-tau <= a+eta C/(2d),
    ||W_eta||^2 <= C/d+2a/eta.

At a=A/d and constant eta, the actual selected quadratic dual has purity at most (C+2A/eta)/d and value error at most (A+eta C/2)/d. This avoids any unproved hard-minimum-norm-to-Gibbs comparison.

### 9.1 Why regularization alone does not prove spread

Since I/d belongs to D and <Y,I/d>=1 in the trace-d normalization, comparison gives only

    ||W_eta||^2 <= 1/d+2(1-tau)/eta.

From tau>=-O(1), forcing O(1/d) purity by this estimate requires eta of order d, which produces an error of order one rather than order 1/d. There is no free concentration result hidden in the regularizer.

### 9.2 Regularity

For a fixed set D, tau_eta is concave C1,1 in Y, with

    grad_Y tau_eta=W_eta,
    Lip(grad tau_eta)<=1/eta.

Its Hessian exists almost everywhere and has norm at most 1/eta there. It is not generally C2: in a two-eigenvalue example, the projected eigenweights hit zero, and the second derivative changes at that active-face boundary.

When the random rows vary, S itself varies. Fixed-set projection regularity is not automatically a smoothness theorem in the data. A primal regularized formulation below is better suited to a first-derivative envelope identity. A second-order angular identity still requires a weak-derivative argument, approximation theorem, or extra smoothing, with errors at the required critical scale.

## 10. The cone-projection iteration already selects a quadratic dual

This is the exact structural link to the new iteration, and it does not use Gibbs densities.

Define

    E(s)=(1/2)||Proj_K(sI-Y)||_F^2.

The cone projection variational formula, followed by U=tW with t=Tr U, gives

    E(s)
      =sup_{U in K} [<sI-Y,U>-(1/2)||U||^2]
      =sup_{t>=0} t(s-tau_t),

where tau_t is the quadratic dual value with parameter t, and tau_0=tau.

For s>tau put t_s=Tr U_s. Then

    W_s=U_s/t_s=W_{t_s},
    Tr Proj_K(sI-Y)=t_s,
    s=<Y,W_s>+t_s||W_s||^2
     =tau_{t_s}+(t_s/2)||W_s||^2.

Equivalently, for each eta>0 there is a unique s_eta>tau with Tr U_{s_eta}=eta, and W_eta=U_{s_eta}/eta. Projection complementarity supplies the displayed scalar identity. Existence follows from continuity and coercive growth in s; uniqueness follows from firm nonexpansiveness and the positive trace.

The function E is C1 with

    E'(s)=t_s,
    Lip(E')<=d.

For a=s-tau>0, one always has

    a<=t_s<=da,
    a<=f(s)<=a sqrt d.

If the finite-displacement lower bound f(s)>=c a sqrt d holds, then

    c^2 da<=t_s<=da.

Indeed, projection orthogonality gives f(s)^2=t_s(s-<Y,W_s>)<=a t_s, and the upper bound follows from Lipschitzness of projection and Tr U<=sqrt d ||U||.

At a=A/d, full-rank projection growth therefore selects a quadratic parameter in [c^2 A,A], which is constant order. This explains why a constant-eta quadratic selector is naturally connected to the new iteration. The remaining task is the probabilistic lower bound on f at that finite buffer, and the transfer of that information to the target threshold events.

## 11. A quadratic spectral soft-min and the full penalty endpoint

Define on all symmetric X

    m_eta(X)=min_{P>=0,Tr P=1} [<X,P>+(eta/2)||P||^2].

Then

    grad m_eta(X)=Proj_density(-X/eta),
    Lip(grad m_eta)<=1/eta,
    lambda_min(X)+eta/(2d)<=m_eta(X)<=lambda_min(X)+eta/2.

For the exact hard affine slice Pi_S X=Y,

    sup_{Pi_S X=Y} m_eta(X)=tau_eta(Y).

This is finite-dimensional convex duality: the unconstrained affine directions force the density into S. The condition I in S fixes the trace of X and makes the relevant primal upper level sets bounded; I/d is a relative-interior dual feasible point.

Taking eta=c/d yields a universal O(1/d) spectral approximation and curvature O(d). On a Gram event of order d^2, the range Schur parameter is then O(1/d) without any operator-spread premise. This is an optional redesign of the smoothing scheme. It does not establish the endpoint's purity or energy, and its Hessian has zero sectors and face changes that must be handled.

### 11.1 Exact full regularized dual

Let x=X-I be traceless, T:Sym0->1-perp the centered measurement operator, and b=A(I). Consider

    V_eta=max_x [m_eta(I+x)-mu||x||^2/2
                 -||Tx+b||^2/(2lambda)].

For mu,lambda>0, completing the quadratic conjugates gives the exact dual

    V_eta=1+min_{P density, y in 1-perp}
        [ eta||P||^2/2 - b dot y + lambda||y||^2/2
          + ||P0-T*y||^2/(2mu) ].

Write V_0 for the same endpoint with the unsmoothed lambda_min objective. Suppose a hard primal witness X_h has

    lambda_min(X_h)>=tau-e,
    ||X_h-I||^2<=R^2,

and a hard dual witness W_tilde has

    <Y,W_tilde>-tau<=a,
    ||W_tilde||^2<=C/d,
    W_tilde0=T*y_tilde.

Then

    V_0>=tau-e-mu R^2/2,
    V_eta<=tau+a+eta C/(2d)+lambda||y_tilde||^2/2,
    V_eta>=tau-e-mu R^2/2+eta/(2d).

If P_eta is the selected density in the full regularized dual, its unregularized part is at least V_0, giving

    ||P_eta||^2
      <= C/d + [2(a+e)+mu R^2+lambda||y_tilde||^2]/eta.

With a=A/d, e=0, R^2=O(d), mu=d^{-4}, lambda=1, a Gram edge s_T of order d, and constant eta, this proves O(1/d) purity of the actual selected regularized density and O(1/d) value accuracy. The Gram edge gives ||y_tilde||^2<=||W_tilde0||^2/s_T^2=O(d^{-3}). This is a deterministic, explicit bridge from a buffered hard dual witness to the regularized quadratic endpoint.

Alternatively, eta=c/d and an arbitrary hard dual optimizer with purity<=1 yield a universal O(1/d) value bridge on the same primal/Gram event, but only the trivial purity bound. The small-eta curvature improvement and the constant-eta spread-selection bridge solve different parts of the problem.

The row derivative of V_eta still follows from the envelope theorem because the primal ridge gives a unique optimizer and m_eta is C1. Consequently the first-order Gaussian energy calculation is available. Higher derivatives needed for angular interpolation require separate justification because m_eta is only C1,1.

## 12. WP05 capped transfer and outer-limit quantifiers

The event inclusion

    {tau>=0} subset {d(tau-tau_cap)>x}
                         union {tau_cap>=-x/d}

is correct, and tau_cap<=tau transfers the feasible side without saturation. The infeasible side requires both a cap-gap tail bound and a capped comparison at the displaced margin -x/d.

The order of quantifiers matters. A statement that the gap is tight for every fixed band |m-mu_d|<=Ad, with a tail cutoff x_eta(A) that can grow arbitrarily in A, does not justify choosing x first and then sending A to infinity. A sufficient version is an A-uniform tightness bound on the relevant tail family, or a quantitative bound allowing a chosen x(A) that is small enough for the capped comparison to remain useful. The response should state which version it means.

This applies equally to buffered dual-spread constants. Fixed-A near-optimal spread can support a fixed-band theorem. To derive an outer zero–one law by d->infinity and then A->infinity, track whether the purity constant, smoothing error, and cap or comparison buffer remain controlled relative to the separating margin. No uniformity follows merely from repeating O_P(1) at each fixed A.

## 13. What this round closes, and recommended next targets

Closed or repairably closed under the existing stated inputs:

- Uniform bounded primal witness along the angular path, with the denominator proof repaired.
- Localized hard geometry moments and unconditional regularized moments.
- Exact KKT identities, the linear-in-upper-eigenvalue Rayleigh energy bound, and the one-row drop formula.
- The projection derivative characterization of hard minimum-norm spread.
- The deterministic quadratic-selector identities and buffered-witness bridges in this note.

Still open:

- A selected/near-optimal dual spread theorem at the actual critical scale.
- An adaptive weighted Rayleigh or suitable contracted-response bound for endpoint energy.
- The absolute center of the transition.
- The needed angular comparison, radial transfer, or capped transfer with explicit outer-limit quantifiers.
- Any CLT, which asks for substantially more than the above tightness and location results.

Questions that are narrow enough for the next agent round:

1. For fixed A>0 and a=A/d, can one prove a lower-tail bound for ||Proj_K((tau+a)I-Y)||/(a sqrt d)? State whether constants are uniform in A over any range, and whether the result is conditional on an angular event or unconditional.
2. Can one construct directly a trace-one dual W with objective gap at most A/d and purity at most C/d? This is the same finite-buffer geometric target, without taking a derivative at the breakpoint.
3. For the quadratic endpoint with constant eta, can the exact full-dual bridge above be combined with such a witness to prove the actual endpoint purity bound with sufficient moments? Specify every remaining event and rate.
4. For eta=c/d, can a weak-Hessian angular interpolation identity be proved with curvature bound O(d), and does its contracted kernel term improve enough to matter? Do not assume C2 smoothness.
5. Can the dual-weighted Rayleigh estimate be proved without a full operator bound for X? A positive result here would be more targeted than requiring all eigenvalues of the optimizer to be bounded.
6. What theorem fixes the center independently of monotonicity and slope? An answer must identify the absolute reference value or a comparison theorem accurate enough to locate the center within O(d) constraints.

All numerical evidence remains diagnostic. In particular, finite positive-displacement values cannot certify the exact-breakpoint derivative, and a numerically observed constant purity does not prove the required expectation or outer-limit estimates.
