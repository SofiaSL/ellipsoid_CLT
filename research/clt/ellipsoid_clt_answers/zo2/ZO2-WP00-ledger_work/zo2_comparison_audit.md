# Audit of ZO-WP01 and ZO-WP02

Source: `upload/ellipsoid_zo_round_response.json`, responding to
`ellipsoid_zero_one_round_review.json`. This audit checks the mathematical
statements in the response, not merely its status labels. The actual optimal
outer 0–1 law remains open.

## Executive assessment

The exact product-mixture identity, one-row capacity bookkeeping, integrating
factor identity, angular width bound, and resummed row-Hessian formula are useful
and appear correct. Neither package proves the required critical probabilistic
bound. Several claimed implications need repair:

1. An O(d²) Wasserstein bound does not establish a leading threshold.
2. A constant in the one-row sensitivity consequence is off by a factor four.
3. The proposed density/decrement Taylor criterion is one factor d too weak as
   written.
4. Frobenius dual spread and operator-norm spread are not equivalent.
5. Fixed-alpha bounds need explicit growth control in A.
6. Global L1 curvature does not imply a conditional essential-supremum bound.
7. The resampling covariance identity is misindexed and is false under the
   definitions given.

A moving-cutoff argument below repairs and strengthens the Volterra tail lemma.
It needs only one-sided adverse conditional drift, allows a deterministic drift
budget proportional to A, tolerates an integrated exceptional drift error o(A),
and uses the existing global L1 curvature target o(A²). It has no factorial or
auxiliary-limit complication.

### Source question mapping

| Source question | Audit outcome |
| --- | --- |
| ZO-WP01-Q01 | ZO-W1 and the elementary ZO-W2 inequality are valid. ZO-W3's coefficient is 8C, not 2C. Ambient O(d²) transport does not establish a leading threshold. The proposed pointwise PSD-section statistical-dimension lower bound in its dependencies is false. |
| ZO-WP01-Q02 | Local O(1/d) relative hazard control remains open. Small-dimensional diagnostics establish no uniform theta envelope. |
| ZO-WP01-Q03 | The endpoint and sign-change diagnostics are empirical. Neither endpoint growth nor cancellation across theta settles the absolute integral budget. |
| ZO-WP01-Q04 | The exact decrement identity is valid. Conditional density/decrement decoupling is open, and the stated density-Lipschitz scale is one factor d too weak for the proposed Taylor remainder. |
| ZO-WP02-Q01 | The integrating factor and theta=0 cancellation are valid. Cov/Var is the affine-regression slope; E(bZ)/E(Z²) is the minimizer if the intercept is fixed at zero. |
| ZO-WP02-Q02 | The deterministic width and row-Hessian identities are valid. Frobenius and operator dual spread are distinct, hard-to-Gibbs selector transfer remains open, and fixed-alpha constants do not establish the required large-A growth. |
| ZO-WP02-Q03 | The conditional Volterra reduction is valid with its actual stronger hypotheses and correct limit order. Its claimed inference from global L1 curvature is invalid. The moving-cutoff lemma below replaces it with weaker hypotheses. |
| ZO-WP02-Q04 | The independent-test sphere variance is valid. The displayed resampling covariance identity is misindexed and false as written; the corrected identity still requires a new stability bound. |

## 1. Signed-hazard package: correct identities and corrections

Let q_theta(m) be the common-level feasibility probability, and let

    a_theta(m) = E[1_cavity_feasible h_H],
    b_theta(m) = E[1_cavity_feasible h_R],
    Delta_theta(m) = a_theta(m)-b_theta(m),
    p_theta(m) = (1-theta)a_theta(m)+theta b_theta(m).

Then partial_theta q_theta(m)=m Delta_theta(m) and
p_theta(m)=q_theta(m-1)-q_theta(m) are exact.

Let N_theta^H and N_theta^R be the last feasible prefixes when the first row is
forced to be H or R and subsequent rows have the mixture law. Put
s_theta=E N_theta^H-E N_theta^R. Exchangeability and summing survival functions
give

    sum_m a_theta(m) = 1-theta s_theta,
    sum_m b_theta(m) = 1+(1-theta)s_theta,
    sum_m Delta_theta(m) = -s_theta.

These formulas in ZO-W1 are correct. The sums of a and b can include m=D+1,
although Delta(D+1)=0. This causes no difficulty.

### Correction H1: ambient-scale transport is not a leading-threshold theorem

ZO-W2 gives the elementary bound

    B_d := integral sum_m m |Delta_theta(m)|
       <= 2(D+1) integral [2+|s_theta|].

This follows by writing Delta=(p-b)/(1-theta) on theta<=1/2 and
Delta=(a-p)/theta on theta>=1/2. If s_theta is uniformly O(1), it gives
W1(N_R,N_H)=O(d²).

The sentence claiming this is the N_R/mu_d->1 scale is misleading if read as
an implication. O(d²) transport does not imply that convergence. Since both
thresholds already lie in [0,D], a bound of this order is essentially ambient
scale control. One needs o(d²) transport for this elementary route to the leading
threshold, and O(d) transport for the desired optimal outer law.

### Correction H2: the coefficient in ZO-W3

The inequality

    B_d >= m0 * integral (|s_theta|-sum_{m<m0}|Delta_theta(m)|)

is correct. But at m0=mu_d/2=d(d+1)/8, the consequence of B_d<=C d is

    integral |s_theta| <= (8C+o(1))/d,

under the stated o(1/d) low-sample-mass hypothesis, not (2C+o(1))/d.
The O(1/d) order is unchanged. The sensitivity condition remains necessary for
this absolute budget under localization, and is not sufficient because s_theta
permits cancellation across m.

### Correction H3: the proposed generic face lower bound is false

Q01's dependencies invoke a face bound

    delta(PSD_d cap u-perp) >= delta(PSD_{d-1}).

This is false pointwise for general actual-row directions. For d=3, take
u=diag(epsilon,-1,-1), epsilon>0. In the trace-one PSD section, write
X=[[a,v^T],[v,B]]. The section equation gives Tr B=epsilon a, hence
a=1/(1+epsilon), Tr B=epsilon/(1+epsilon), and PSD implies
||v||²<=a Tr B=O(epsilon). As epsilon->0, the normalized section converges to
the ray e1e1^T. Its statistical dimension tends to 1/2, whereas
delta(PSD_2)=3/2. Such u arises from ||g||²=1+epsilon. An averaged or
high-probability bound may still be true, but needs a separate argument and a
radius exceptional-set estimate.

### Correction H4: the decrement/density Taylor target has a scale mismatch

The exact identity

    Delta = E[1_{0<=tau_cav<D_H}-1_{0<=tau_cav<D_R}]

is correct (closed-event conventions can be retained explicitly).

A precise sufficient density hypothesis would be: conditional on a sigma-field
G and on (D_H,D_R), tau_cav has the same density f_G; in particular the insertion
decrements do not carry additional information about tau_cav given G. Suppose
f_G is Lipschitz on an interval containing both decrements, with constant L_G.
Then

    |Delta| <= E[f_G(0)|E(D_H-D_R|G)|]
                + (1/2) E[L_G(D_H²+D_R²)].

If D_H,D_R are G-measurable, this is also valid, but the inner conditional mean
then equals the actual difference; it does not itself add cancellation. The
conditional-independence formulation is the more useful weaker assumption.

At the proposed natural scales f_G(0)=O(d), D=O(d^-2), and
p_theta(m)=Theta(d^-1), the desired relative error p/d is O(d^-2).
The mean-decrement condition O(d^-3) gives the right order. But the response's
stated Lipschitz condition L_G=O(d³) gives a quadratic remainder O(d^-1), one
factor d too large. A sufficient absolute remainder bound needs L_G=O(d²)
with the requisite mixed moments, or a signed second-order cancellation. Bounds
only in probability cannot be silently multiplied inside this expectation.

Even the orders f~d, D~d^-2, p~d^-1 need proof in the relevant conditional and
critical-band senses; they are not established by the exact identity.

### Endpoint diagnostics and absolute versus signed budgets

Growth of d|Delta_theta|/p_theta measured only at theta=0 does not refute an
integrable envelope for almost every theta, nor an integrated O(d) budget. A
boundary layer can shrink with d. The theta-integral or a quantitative lower
bound on the boundary-layer width is needed.

Conversely, cancellation across theta cannot reduce
integral sum_m m |Delta_theta(m)|. It can reduce the endpoint change after
integrating the signed derivative first. These are different sufficient targets.
Explicitly, for these integer thresholds the exact endpoint formula is

    W1(N_R,N_H) = sum_m |q_1(m)-q_0(m)|
                = sum_m m |integral_0^1 Delta_theta(m) dtheta|
                <= B_d.

The signed integral inside the absolute value is therefore a valid weaker
target, but numerical cancellation is not a bound on B_d. A proposed local
envelope |Delta_theta(m)|<=c(theta)p_theta(m)/d with an integrable,
dimension-independent c yields an O(d) critical-band contribution (m=O(d²),
sum_m p_theta(m)<=1), subject to controlling the outside-band remainder.
Endpoint-only growth is compatible with this after excluding a measure-zero
endpoint, or with a more general uniformly bounded integral: a ratio d|Delta|/p
of height H_d over a theta-layer of width w_d costs order H_d w_d in the
normalized critical-band budget. Heights alone do not determine that cost.

## 2. Angular package: checked identities

The calibration identity is correct. If a_d,alpha(theta) is deterministic and
integrable at each finite d, put

    r(theta)=exp(-integral_0^theta a),
    W_theta=r(theta) Z_theta.

Then r(0)=1, r(theta)>0, and

    partial_theta E h(W_theta)
       = E[h'(W_theta) beta_tilde_theta
              +(1/2)h''(W_theta) chi_tilde_theta],
    beta_tilde = r(b-aZ),   chi_tilde=r² c.

Here b,c are the angular signed response fields; c is not the nonnegative
endpoint OU energy. No asymptotic upper or lower bound on r(1) is needed when
the already-proved endpoint sign transfer is used directly. Finite-d
integrability of the calibrated fields must still hold.

At theta=0, the optimizer and row derivatives depend only on radii and Gaussian
angular rows, independent of the actual sphere directions. Therefore
E[b_0|F_0]=E[c_0|F_0]=0 is correct.

The slope Cov(b,Z)/Var(Z) is the slope of the best affine L2 regression of b on
Z. It is not in general the minimizer of E(b-aZ)^2 without an intercept; that
minimizer is E(bZ)/E(Z²). This does not invalidate the integrating factor, but
the regression terminology should be precise.

### Checked width estimate

Write X-I=Y here (this Y differs from the affine anchor called Y elsewhere),
P=exp(-beta X)/Tr exp(-beta X), and P0=P-I/d. If s_* is the singular-value
lower bound of the centered row map, the KKT relation gives

    ||y||_2 <= (||P0||_F+mu||Y||_F)/s_*.

The envelope derivative D_i^0 V=-y_iY and the sphere bracket give the exact
deterministic bound

    |c_theta| <= kappa² d² (max_i s_i²)
      [(||P0||_F+mu||Y||_F)/s_*]²
      [(d+2)||Y||_op²+||Y||_F²].

This is correct. On a good Gram event s_*>=c d, dual Frobenius spread
||P0||_F²=O(1/d), and primal operator control ||Y||_op=O(1), it gives O(1)
provided the products have the required moment control. The ridge contribution
must be included or separately shown negligible using existing moments.

### Correction A1: two different forms of dual spread

    Tr(P²)=O(1/d)

does not imply

    ||P||_op=O(1/d).

For example, take eigenweights p1=d^-1/2 and
pj=(1-d^-1/2)/(d-1) for j>=2. Then sum pj²~2/d but max pj=d^-1/2.
This example is realizable as a Gibbs weight matrix: choose eigenvalue gaps
(1/beta) log(p1/pj), then shift all eigenvalues to make Tr X=d.

Thus Frobenius spread (linear effective rank) does not mean Theta(d) eigenvalues
lie within O(1/beta) of the minimum. In this example their gaps from the single
minimum are about (log d)/(2 beta). Operator spread is a stronger sufficient
condition. Within a fixed regularized problem the Frobenius spread can be
related to multiplier norms by Gram and ridge estimates, but transferring it
from a hard minimum-norm dual witness to the Gibbs selector is an additional
problem.

### Correction A2: alpha and A quantifiers

Q02(b) states its moment constant K is independent of d for each fixed alpha.
That only yields D(alpha)<infinity at each fixed alpha. It does not imply
D(+/-A)=O(1) uniformly in A or D(+/-A)=o(A²). The next theorem must state either
a uniform constant for all large fixed A or an explicit subquadratic A-growth
bound. The same distinction applies to calibrated moments if r depends on A.

### Checked resummed row Hessian

On the trace tangent space, let bhat_i=(P0 B_i,1), J_-i be the inverse negative
Hessian of the leave-row-i objective evaluated at the full optimizer,
q_i=<bhat_i,J_-i bhat_i>, and
w_i=X-y_i(J_-i bhat_i)_X. Direct implicit differentiation gives

    D_i² V[A,A] = -<w_i,A>²/(lambda+q_i)
                    + y_i² J_-i[(P0 A,0),(P0 A,0)].

The identity is correct. Crucially, evaluation at the full optimizer means
J_-i is not independent of the removed row. That independence cannot be used
until an actual leave-one-out/refitting comparison is proved.

### Checked sphere bracket variance

For traceless deterministic M independent of u,

    Gamma_u(M)=(d+2)[u^T M²u-(u^T M u)²]-Tr M²

has mean zero and variance

    2(d+2)² Tr M⁴/((d+4)(d+6))
      -(2d²-24)(Tr M²)²/[d(d+4)(d+6)].

This follows from

    E(u^T M²u)² = [(Tr M²)²+2Tr M⁴]/[d(d+2)],
    E[(u^T M²u)(u^T M u)²]
       = [2(Tr M²)²+8Tr M⁴]/[d(d+2)(d+4)],
    E(u^T M u)^4
       = [12(Tr M²)²+48Tr M⁴]/[d(d+2)(d+4)(d+6)].

The bound Var Gamma<=2Tr M⁴ for d>=4 and the exact flat-spectrum suppression
8(Tr M²)²/[d(d+6)] are valid. They apply to independent tests. Adaptive tests
require the additional decoupling estimate.

### Correction A3: resampling covariance bookkeeping

Let eta_i denote row i with its own test computed after replacing u_i by an
independent copy, while its bracket still uses u_i. Then E eta_i=0. Let
eta_j^[i] denote the already-own-j-decoupled eta_j with u_i additionally
replaced by an independent copy. The valid identity is

    E(sum_i eta_i)²
      = sum_i E eta_i²
         + sum_{i!=j} E[eta_i(eta_j-eta_j^[i])].

The response instead uses xi_j^(i) in the cross term where xi_j^(j) is needed
before the additional i-resampling. Under its definitions this kills the very
dependence the formula must retain. A simple abstract counterexample is
eta_1=eta_2=epsilon_1 epsilon_2 for independent Rademachers: each is centered
in its own variable conditional on the other, yet Var(eta_1+eta_2)=4, while
the diagonal sum is 2. Replacing the j-term's test in i too early makes both
claimed cross expectations zero.

The appropriate repair is explicit independent copies and unambiguous notation.
The identity alone does not prove the required pairwise stability.

## 3. Audit and replacement of the windowed Volterra argument

Under its genuinely stronger conditional essential-supremum hypotheses, the
Volterra inequality in Q03 is valid. Its nesting needs to be stated correctly:
for each fixed n, take d->infinity and then A->infinity; afterwards take
n->infinity. Equivalently, choose n from the desired tolerance, then A, then d.
Sending n to infinity at fixed A is not justified.

The asserted implication from Q02's global integral E|c| bound to Q03's
essential supremum of |E[c|W=w]| is false. An L1 bound does not control rare
conditional states. The following lemma repairs this and is simpler.

## 4. Moving-cutoff lemma: exact finite-d form

Let W_theta be a real random path indexed by theta in [0,1], with jointly
measurable laws. Let B_theta and C_theta be jointly measurable signed response
fields satisfying

    integral_0^1 E[|B_theta|+|C_theta|] dtheta < infinity.

Assume that for every bounded C² test h with bounded first two derivatives,
theta -> E h(W_theta) is absolutely continuous and the weak evolution identity
holds in integrated form:

    d/dtheta E h(W_theta)
      = E[h'(W_theta)B_theta+(1/2)h''(W_theta)C_theta].

These hypotheses imply the same identity with the additional time-derivative
term for the deterministic time-dependent tests used below. To see this,
first use products of a smooth scalar function of theta and a fixed spatial
test, for which the ordinary absolutely-continuous product rule applies. By
finite-sum approximation the integrated identity extends to tests smooth in
theta whose spatial derivatives through order two are bounded and continuous.
For the translate h_theta(w)=psi((w-a(theta))/ell) below, approximate a in
W^{1,1}([0,1]) by smooth a_n. This gives uniform convergence of a_n to a and
L1 convergence of a_n' to a'. Since psi can be chosen C-infinity with compactly
supported spatial derivatives, h^n, its first two spatial derivatives converge
uniformly, and their time derivatives converge in L1 uniformly in w. The
integrability assumption allows passage to the limit in every term. Thus

    d/dtheta E h_theta(W_theta)
      = E[partial_theta h_theta(W_theta)
             +h_theta'(W_theta)B_theta
             +(1/2)h_theta''(W_theta)C_theta]

holds in integrated form. It is enough alternatively to assume this last
identity directly for these translates and localized integrability of the
response fields on their derivative supports. No sample-path differentiability
of W is assumed.

Choose A>0 and constants 0<=delta<rho<1. Let v(theta)>=0 be deterministic,
measurable and integrable, with integral v<=delta A. Let beta_theta(w) be a
jointly measurable version of E[B_theta|W_theta=w]. Define

    R_A = integral_0^1 E[
       (-beta_theta(W_theta)-v(theta))_+
         *1_{0<W_theta<rho A}] dtheta,
    D_A = integral_0^1 E|C_theta| dtheta.

Let psi be smooth and nonincreasing, psi=1 on (-infinity,0], psi=0 on
[1,infinity), with ||psi'||_infinity<=C1 and ||psi''||_infinity<=C2.
Then

    P(W_1<=0)
      <= P(W_0<=rho A)
          + C1 R_A/[(rho-delta)A]
          + C2 D_A/[2(rho-delta)² A²].                 (MC)

In particular, if beta_theta(w)>=-v(theta) for Law(W_theta)-almost every
w in (0,rho A), then R_A=0. Such v may be chosen as a measurable conditional
essential-supremum envelope, but the lemma only needs the integrated excess R_A.

### Proof

Put

    a(theta)=integral_theta^1 v(t)dt,
    ell=(rho-delta)A,
    h_theta(w)=psi((w-a(theta))/ell).

Then 0<=a(theta)<=delta A, so all spatial derivatives of h_theta are supported
inside [0,rho A]. Moreover a(1)=0 and

    1_{w<=0} <= h_1(w),
    h_0(w) <= 1_{w<=rho A},
    partial_theta h_theta(w)=v(theta) h_theta'(w).

The weak evolution identity gives

    d/dtheta E h_theta(W_theta)
      = E[h_theta'(W_theta)(beta_theta(W_theta)+v(theta))
                +(1/2)h_theta''(W_theta)C_theta].

Because h_theta'<=0,

    h_theta'(w)(beta_theta(w)+v(theta))
       <= (C1/ell)(-beta_theta(w)-v(theta))_+
                    *1_{0<w<rho A}.

The second term is at most C2 E|C_theta|/(2ell²). Integrate theta and use the
initial and terminal indicator comparisons. This proves (MC). Neither C_theta
nor its conditional mean needs to be nonnegative.

## 5. Moving-cutoff lemma in the ellipsoid limit

For the positive-side sample count m=mu_d-A d, use the calibrated path

    W_{d,theta,A}=r_{d,theta,A} Z_{d,theta}(A),
    r=exp(-integral a_cal),   r(0)=1,
    B=r(b-a_cal Z),          C=r² c.

At each finite d, a_cal must be deterministic and L1 in theta. Explicitly,

    exp(-||a_cal||_L1) <= r(theta) <= exp(||a_cal||_L1),

so r is strictly positive and bounded above and below by finite d-dependent
constants, and r'= -a_cal r almost everywhere.
No uniform-in-d or uniform-in-A bounds on r are required by (MC), but the stated
weighted response integrals must be finite and satisfy their asymptotic bounds.
One must use endpoint SIGN transfer, not multiply a value-error bridge by an
uncontrolled r(1).

Suppose for each fixed A, Z_{d,0}(A) converges in distribution to A+Xi, where Xi
is one fixed tight random variable. Choose fixed 0<=delta0<delta<rho<1, and
deterministic adverse envelopes v_{d,A}. Sufficient assumptions are

    limsup_{A->infinity} limsup_{d->infinity}
       [integral v_{d,A}/A] <= delta0,
    lim_{A->infinity} limsup_{d->infinity} R_{d,A}/A = 0,
    lim_{A->infinity} limsup_{d->infinity} D_{d,A}/A² = 0.

For all sufficiently large fixed A and then sufficiently large d,
integral v<=delta A. Applying (MC) and Portmanteau gives

    lim_{A->infinity} limsup_d P(W_{d,1,A}<=0)=0,

since P(A+Xi<=rho A)=P(Xi<=-(1-rho)A)->0. The fixed-A sign-transfer lemma
then gives the desired lower-side feasibility tail.

For the upper sample count m=mu_d+A d, reflect the calibrated path:

    W^-=-r Z(-A),    B^-=-r(b-a_cal Z),    C^-=r² c.

Its initial law is A-Xi, and (MC) applies again. In the original coordinates
this controls the positive, rather than negative, conditional drift on
[-rho A,0]. The two tails and monotonicity prove the every-diverging-g outer
0–1 law.

### Why this improves the proposed criterion

- With rho=1/2, the same window as Q03 is used, but any adverse drift budget
  delta A with delta<1/2 is allowed. Q03 required the smaller constant
  delta<1/(2e C1).
- Taking a larger rho<1 permits any fixed adverse fraction delta<rho of the
  initial gap, provided the corresponding wider-window estimate is available.
- Only harmful drift matters. Large favorable conditional drift is harmless.
- Global L1 curvature D_A=o(A²) suffices; no conditional essential supremum
  for C is needed.
- An exceptional conditional-drift excess R_A=o(A) is permitted.
- Setting v=0 recovers a version of the original global-L1 drift criterion,
  because E[(-E[B|W])_+]<=E|B|.
- All absolute values and conditional positive parts are applied after the
  complete signed response contraction. There is no independent-row assumption.

This is a proved reduction. Bounds on the adverse conditional drift or its
integrated excess remain open for the actual angular interpolation.

## 6. Recommended next comparison tasks

1. Replace the Volterra work package by (MC), with exact one-sided drift
   definitions and explicit A-dependence of constants.
2. Keep dual Frobenius spread separate from operator spread and from transfer
   between hard and regularized dual selectors.
3. Correct the resampling covariance indexing before deriving graph-matrix
   stability estimates.
4. For signed hazards, measure or bound actual theta-integrated absolute budgets
   and resolve any boundary layer, rather than extrapolating the theta=0 cost.
5. If using the decrement route, prove the conditional density/decrement
   factorization and the O(d²) density-Lipschitz scale (or signed second-order
   cancellation). These are independent missing estimates.

