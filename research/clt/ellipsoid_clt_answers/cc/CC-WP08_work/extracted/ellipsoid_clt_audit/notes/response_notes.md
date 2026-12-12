# Deep audit: moment matching, contrast cumulants, and the critical center

Started 2026-12-08 15:01 UTC. This is an intermediate research note for the parent agent, not a claim that the Gaussian ellipsoid critical CLT has been proved or disproved.

## 1. Scope of the blog heuristic

The cached blog replaces Q=(g g^T-I)/sqrt(2) by an isotropic Gaussian in Sym_d, preserving the first two moments. The Gaussian common-level contrast span is Haar, so conic integral geometry supplies its critical profile. The missing statement is an observable-specific comparison at the O(d) sample-count scale. It is not a comparison of full data laws or subspace laws in total variation.

Distinguish two invariances. Full O(p) invariance in Sym_d, p=d(d+1)/2, together with a deterministic generic contrast-span dimension m-1 forces that span to be Haar. Matrix conjugation invariance under O(d) is substantially weaker and holds for rank-one quadratic rows without forcing Haar orientation.

## 2. Exact trace/traceless dependence of a Gaussian quadratic row

Let e=I/sqrt(d), R=||g||^2, xi=<Q,e>=(R-d)/sqrt(2d), and V=P_0 Q=(R/sqrt(2))(u u^T-I/d), with u independent of R and uniform on the unit sphere. Then E xi=0, Var xi=1, E V=0, Cov(V)=Id on Sym_0, and Cov(xi,V)=0. They are not independent.

For traceless symmetric A,B,

    E[<V,A><V,B> | R] = R^2/[d(d+2)] Tr(AB).

Equivalently, the conditional covariance factor is

    R^2/[d(d+2)]
      = 1 + [2 sqrt(2d)/(d+2)] xi + [2/(d+2)](xi^2-1).

Thus the conditional variance of every traceless coordinate is coherently modulated by the trace coordinate.

For k>=2, arbitrary symmetric A_1,...,A_k,

    kappa_k(<Q,A_1>,...,<Q,A_k>)
      = 2^(k/2-1)(k-1)! SymTr(A_1...A_k).

With j trace arguments e and the remaining arguments traceless, this becomes

    2^(k/2-1)(k-1)! d^(-j/2) SymTr(A_1...A_(k-j)),

with the empty product interpreted as I. Examples:

    kappa(xi,V_A,V_B)=2 sqrt(2/d) Tr(AB),
    kappa(xi,xi,V_A,V_B)=12/d Tr(AB),
    kappa(xi,V_A,V_B,V_C)=12/sqrt(d) SymTr(ABC),
    kappa_3(xi)=2 sqrt(2/d), kappa_4(xi)=12/d.

The exact algebraic identity

    Q^2 = ((R-2)/sqrt(2))Q + ((R-1)/2)I

and ||V||_F^2=(d-1)R^2/(2d) exhibit information absent from a Gaussian feature row. In particular,

    Cov(xi,||V||_F^2)=2 sqrt(2/d)(p-1).

This is a coherent sum of individually small mixed cumulants. It does not by itself determine the phase-event drift; an actual optimizer-response contraction is still needed.

## 3. Exact cumulant tensor of orthonormal sample contrasts

Let U be an (m-1)-by-m matrix with UU^T=I and U1=0, and put C_a=sum_i U_ai Q_i. The row vectors C_a are uncorrelated and isotropic, but are not jointly independent. If u_i is column i of U, define H_k=sum_i u_i^(tensor k). Independence of the original rows gives exactly

    kappa_k(<C_a1,A_1>,...,<C_ak,A_k>)
      = 2^(k/2-1)(k-1)! (H_k)_(a1...ak) SymTr(A_1...A_k).

Since u_i dot u_j=delta_ij-1/m,

    ||H_k||_F^2
      = m(1-1/m)^k + m(m-1)(-1/m)^k.

In particular,

    ||H_3||_F^2=(m-1)(m-2)/m.

The columns form a regular simplex in the standard S_m representation. H_3 is its invariant symmetric cubic tensor. Changing the orthonormal contrast basis rotates this tensor and preserves its norm; it cannot remove it for m>2.

For m=2^ell, take normalized nonconstant Walsh characters as rows of U. Each row has equally many +/- entries, so sum_i U_ai^3=0: every individual contrast has zero third cumulant. But for distinct nonzero characters a,b,c with a xor b xor c=0, sum_i U_ai U_bi U_ci=m^(-1/2). Mixed cubic cumulants survive.

For the trace direction e=I/sqrt(d), the squared Frobenius norm of the joint third-cumulant tensor is

    (8/d)*(m-1)(m-2)/m ~ 2d

when m~d^2/4. Marginal scalar CLTs do not imply a joint Gaussian approximation in this growing dimension.

### 3.1 An explicit statistic separates the trace-contrast laws

Let xi_i=(||g_i||^2-d)/sqrt(2d), z=U xi, and

    S_m=sum_i ((U^T z)_i)^3=sum_i(xi_i-bar(xi))^3.

Then

    E_Q S_m = 2 sqrt(2/d)*(m-1)(m-2)/m,
    E_G S_m = 0,
    Var_G S_m = 6*(m-1)(m-2)/m.

For the rank-one traces, Var_Q(S_m)=O(m) uniformly in d. One direct proof writes A=sum xi_i, B=sum xi_i^2 and

    S_m=sum_i(xi_i^3-3xi_i) - 3 A(B-m)/m + 2 A^3/m^2.

The first term has variance O(m), and Cauchy-Schwarz plus uniform standardized chi-square moments through order eight bounds the second term in L2 by O(1) and the third by O(m^(-1/2)). The stated mean follows from E xi_i^3=2 sqrt(2/d).

At m~d^2/4 the signal is Theta(d^(3/2)) and both standard deviations are O(d). Thresholding S_m at half the rank-one mean separates the laws with probability tending to one (Chebyshev error O(d/m)=O(1/d)). Therefore their total variation distance tends to one. This does NOT refute universality of the particular feasibility event; it rules out a broad joint-law Gaussianization argument.

## 4. Moment matching is insufficient even without zero observations

The basic counterexample principle is already explicit in Koehler--Sohn, arXiv:2608.27372v1, Remark 1.8, and Appendix A.3. Remark 1.8 uses a covariance-matched rotationally invariant subgaussian vector with an atom at zero. Lemma A.3 gives a regular-feature Gaussian mixture with rare +/-I/d atoms. The following smooth positive-radius variant strengthens the first construction's regularity; it is a logical warning, not evidence against the Gaussian-data conjecture.

Fix a=1/4 and a symmetric C-infinity probability density for Z supported in [-delta,delta], with 0<delta<1/8 and variance v. For d>=4 let L=d-a and

    p=(2d-v)/(2L^2).

Then 0<2p<1. Let J take values -1,0,1 with probabilities p,1-2p,p, independently of Z, and let

    R=d+J L+Z,    x=sqrt(R)u,

where u is independent and uniform on S^(d-1).

Exact moments:

    E R=d,
    Var R=2pL^2+v=2d,
    E R^2=d(d+2).

The support obeys 0<R<2d, and the lower radial component has R<=a+delta<1/2. Rotational symmetry gives E x=0, E xx^T=I, and

    E[(x^T A x)(x^T B x)]
      = [E R^2/(d(d+2))] (Tr A Tr B+2Tr AB).

Consequently Q=(xx^T-I)/sqrt(2) is centered and exactly isotropic in Sym_d, matching GOE first and second moments. Its law is conjugation invariant. The x-law has a smooth density supported on three annuli, with no atom and no zero vector.

The linear forms of x are uniformly subgaussian. For a unit vector w, the sphere-coordinate moment formula implies

    E exp(t sqrt(R)<u,w>) <= exp(t^2 R/(2d)) <= exp(t^2),

using R<=2d. Thus the subgaussian constant is independent of d.

Let m/d^2->alpha>0. A lower-component sample occurs with probability 1-(1-p)^m->1. Also C=m^(-1)sum_i x_i x_i^T satisfies C>=I/2 with probability tending to one. For example, matrix Bernstein applies to X_i=x_i x_i^T-I: ||X_i||op<=2d, and

    E X_i^2 = (d+1)I.

At deviation m/2 its exponent is a positive constant times m/d, which dominates log d. On these two events an ellipsoid fit M>=0 with x_i^T M x_i=1 would have

    1=Tr(CM)>=Tr M/2,

so Tr M<=2, while a lower-radius sample would satisfy

    1=x_i^T M x_i<=||x_i||^2 Tr M<1,

a contradiction. Thus the fitting probability tends to zero for every alpha>0 despite exact feature moment matching, smooth vector density, and uniformly subgaussian linear marginals.

Limitation: the standardized trace feature has rare excursions of order sqrt(d), so its fourth moment is not uniformly bounded. Gaussian radial concentration excludes this mechanism. The example establishes insufficiency of first two moments plus conjugation invariance and ordinary linear-form subgaussianity; it does not settle the Gaussian rank-one center.

## 5. Source provenance checked so far

- Cached user blog: tmp/ellipsoid_clt/blog.html.
- User report: upload/ellipsoid_clt_answer_WP01_centering_calculation.json; simulation archive absent.
- Existing review: output/research/ellipsoid_clt_WP01_centering_review.json.
- Koehler--Sohn, https://arxiv.org/html/2608.27372v1, Remark 1.8 and Appendix A.3. Retrieved primary-source refs: turn572186483view0, turn622105074view1, turn395731661view0.
- Tropp, User-Friendly Tail Bounds for Sums of Random Matrices, https://arxiv.org/abs/1004.4389. Primary search ref turn269649405academia25; publication page turn269649405search0.

## 6. Critical center is not determined even by the first three feature moments

This is the first smooth constructive counterexample found in this audit; Section 13 is the preferred version for the main exposition. The calculation was independently checked by the geometry agent. It uses the separately proved Haar cone-deformation theorem, stated explicitly below; it does not make any assertion about the unknown center for actual Gaussian rank-one measurements.

Write kappa=16/(9*pi^2), sigma^2=4/pi^2-1/4, p=d(d+1)/2, n=p-1, and e=I/sqrt(d). Fix an arbitrary real parameter eta. Let T_d have a symmetric C-infinity density obtained by multiplying the standard normal density by an even smooth cutoff equal to one on [-L_d/2,L_d/2] and zero outside [-L_d,L_d], where L_d=d^(1/8), then renormalizing the density and rescaling to variance one. Then

    E T_d=0, E T_d^2=1,
    E T_d^4=3+O(exp(-c d^(1/4))),
    W_2(Law(T_d),N(0,1))=O(exp(-c' d^(1/4))),

with adjusted positive constants; all fixed moments and the subgaussian norm are bounded uniformly in d. The precise exponential constants are immaterial.

Set

    s_d(T)^2 = 1 + (2 eta/d)(T^2-1),
    B_d = T_d e + s_d(T_d) H_0,

where H_0 is an independent canonical Gaussian on Sym_0. Because |T_d|<=C d^(1/8), s_d^2 is positive and lies, for example, in [1/2,3/2] for every sufficiently large d (depending on eta). Use independent copies of B_d as the feature rows, with the intercept retained at one.

### 6.1 Exact moments and strong regularity

The rows are centered and exactly isotropic:

    E B_d=0,
    E <B_d,A><B_d,B> = <A,B>

for all symmetric matrices A,B. This follows from E T^2=1, E s^2=1, and independence and centering of H_0. The law is invariant under matrix conjugation. It has a smooth full-dimensional density on Sym_d: conditional on the trace coordinate T, the traceless coordinates are Gaussian with smooth positive variance, and the trace density vanishes smoothly at its support boundary.

The law is centrally symmetric, because (T,H_0) and (-T,-H_0) have the same distribution and s(-T)=s(T). Therefore EVERY third feature moment and third cumulant vanishes exactly, matching GOE. This is stronger than cancellation in a selected scalar direction.

For any ||A||_F=1, write A=a e+A_0, with a^2+||A_0||_F^2=1. Then

    <B_d,A> = a T_d + s_d(T_d) Z,

where Z is independent Gaussian of variance ||A_0||_F^2. Since T_d is uniformly subgaussian and s_d is uniformly bounded, conditional Gaussian moment generating functions give

    sup_(||A||F=1) ||<B_d,A>||_(psi_2) <= C_eta.

Couple T_d to a standard normal Z_0 and use the same independent Z. Since

    |s_d(T)-1| <= C_eta d^(-1)|T^2-1|,

the L2 coupling bound is uniform in A:

    sup_(||A||F=1) W_2(Law(<B_d,A>),N(0,1)) = O_eta(d^(-1)).

Thus even all one-dimensional unit probes are uniformly Gaussian-looking at rate 1/d.

There is also a Gaussian-order quadratic-form variance bound (not a Gaussian-scale Hanson--Wright tail bound). Write a self-adjoint operator on R e direct-sum Sym_0 as M=[[a,b^*],[b,C]]. Conditional on T,

    Var(<B_d,M B_d> | T)
      =4 T^2 s^2 ||b||^2 + 2 s^4 ||C||_HS^2,

and the conditional mean is

    a T^2+s^2 Tr C
      =constant+[a+(2 eta/d)Tr C]T^2.

Since (Tr C)^2<=n||C||_HS^2 and n=O(d^2), total variance yields

    Var(<B_d,M B_d>) <= C_eta ||M||_HS^2.

Consequently this example is not driven by rare observations, poor one-dimensional tails, or anomalously large quadratic-form variance.

### 6.2 Exact conditional Gaussian reduction

For a general row B_i=T_i e+s_i H_i^0, with s_i>0 and H_i^0 independent canonical traceless Gaussians, the common-level equations are

    <H_i^0,X_0> + (T_i/s_i) x_0 + zeta/s_i = 0,

where X=x_0 e+X_0. Put c_i=1/s_i and t_i=T_i/s_i. Eliminate the scalar intercept by orthogonally projecting in sample space onto c^perp. Conditional on (T_i,s_i), an orthonormal basis of c^perp converts the Gaussian traceless part into k=m-1 independent standard Gaussian rows. Their distribution remains independent of (T_i,s_i). A further sample-space rotation aligns the trace column with its norm. Therefore the conditional subspace distribution depends on the entire scalar sample only through

    S = ||P_(c^perp) t||^2
      = sum_i T_i^2/s_i^2
        -(sum_i T_i/s_i^2)^2/(sum_i 1/s_i^2).

This is an exact reduction, not moment matching.

To describe the resulting scalar capacity, let L_0 be the kernel of k-1 independent Gaussian traceless rows, and let h be an independent canonical Gaussian in L_0. Define

    M_cap = max { -<h,H> : H in L_0, I+H>=0 },
    Z_cap = M_cap^2/d.

The maximization set is compact: H is traceless and H>=-I. It contains zero and a relative neighborhood of zero. Conditional feasibility is exactly

    S <= Z_cap,

and Z_cap is independent of S. Indeed, after fixing Tr X=d, the remaining Gaussian equation is <h,H>=-sqrt(d S); the attainable interval contains zero and reaches -M_cap.

### 6.3 Expansion of S

Let beta_d=2 eta/d. Uniform positivity of s_i^2 and bounded moments imply

    1/s_i^2 = 1-beta_d(T_i^2-1)
               +O(beta_d^2 (T_i^2-1)^2).

Thus

    sum_i T_i^2/s_i^2
      =sum_i T_i^2-beta_d sum_i(T_i^4-T_i^2)+O_P(m beta_d^2).

At m=p/2-alpha d+o(d), m=Theta(d^2), and the error is O_P(1). By exact odd symmetry, sum_i T_i/s_i^2=O_P(sqrt(m)); the denominator sum_i1/s_i^2 is m(1+o_P(1)), so the weighted-mean correction is O_P(1). Also m bar(T)^2=O_P(1). Since E(T^4-T^2)->2, the law of large numbers gives

    S=sum_i(T_i-bar(T))^2 - 4 eta m/d + o_P(d).

One may couple the cutoff normal variables with iid standard normals so that the difference of the two centered sums of squares is o_P(d). Let S_G be the Gaussian centered sum of squares. Then

    S_G ~ chi-square_(m-1),
    S = S_G - 4 eta m/d + o_P(d),
    sqrt(S/S_G)=1-2 eta/d+o_P(d^(-1)).

The coupling can be chosen independent of the traceless Gaussian capacity Z_cap.

### 6.4 Use of the Haar cone-deformation theorem

The geometry agent's theorem, independently checked here, is:

For a Haar subspace L of codimension m-1 in Sym_d, m=p/2-alpha d+o(d), and C_t=(Id+t P_I)PSD,

    P{L intersects C_(c/d+o(1/d)) nontrivially}
       -> Phi((alpha-kappa c)/sigma).

The proof uses the projection-energy variational formula, the derivative

    D(H)=-2 Tr(H_+)Tr(H_-)/d,

its L2 semicircle limit D(H)/d^2 -> -kappa, a controlled O(t^2||H||F^2) remainder, Master Steiner chi-square deconvolution, and Crofton interlacing. It relies on the established undeformed PSD-energy CLT.

Conditional Gaussian trace scaling by 1+c/d replaces S_G by (1+c/d)^2 S_G, so the preceding exact reduction and monotone sandwich apply. Since S/S_G has multiplier 1-2 eta/d,

    P{common-level PSD fit for B_d}
      -> Phi((alpha+2 kappa eta)/sigma).

In fact, for the trace-d signed spectral margin tau_B,

    kappa d tau_B => Normal(alpha+2 kappa eta, sigma^2).

To see the margin statement, {tau_B>=x/d} is the same event with the PSD cone replaced by (Id+[x/(d-x)]P_I)PSD. This adds x to the trace-deformation coefficient, giving the full limiting tail distribution.

Therefore the critical center is shifted by

    b = 2 kappa eta,

which can be any prescribed real number, even though the first THREE feature moments match GOE exactly and the regularity properties in Section 6.1 hold. This disproves a general implication from those assumptions to a universal critical center. It does not disprove the blog's conjecture for its particular rank-one Gaussian law.

### 6.5 Exact higher invariant causing the counterexample

Let gamma_d=E T_d^4 and take traceless A,B. Then

    kappa(T,T,sH_A,sH_B)
      = (2 eta/d)(gamma_d-1) Tr(AB)
      = (4 eta/d+o(d^(-1))) Tr(AB).

Pure traceless fourth cumulants are only O(d^(-2)); pure trace fourth cumulants are exponentially small; all odd cumulants vanish. The mixed trace-trace-bulk-bulk invariant is individually of order 1/d but is coupled coherently to an O(d^2)-dimensional traceless space. This is an exact example of a higher invariant moving the center at order d without changing the first-order threshold.

## 7. Angular Gaussianization of the actual chi-square radial structure

For actual Gaussian rank-one features, write

    Q=T e+s U,
    T=(R-d)/sqrt(2d), s=R/sqrt[d(d+2)], R~chi-square_d,
    U=sqrt[d(d+2)/2](u u^T-I/d).

Replace only U by independent traceless GOE H_0, keeping the exact same radial variables T,s. Call the result B=T e+sH_0. It is centered, isotropic, and conjugation invariant. It preserves every joint moment with at most two traceless insertions, hence all associated joint cumulants. It does not preserve angular third and fourth tensors.

After dividing each equality row by s_i and eliminating the retained intercept, the exact scalar trace norm is

    S=(d+2)/2 * [m-(sum_i R_i^(-1))^2/(sum_i R_i^(-2))].

The population ratio is m(d+2)/(d-2), already suggesting an O(d) excess. A sample-level expansion justifies the suggestion.

Put epsilon=sqrt(2/d), M_j=m^(-1)sum_i T_i^j, and V=M_2-M_1^2. Expanding z_i=d/R_i=(1+epsilon T_i)^(-1) yields

    1-bar(z)^2/overline(z^2)
      =epsilon^2 V
       +epsilon^3(-2M_3+4M_1M_2-2M_1^3)
       +epsilon^4(3M_4-6M_1M_3-4M_2^2+11M_1^2M_2-4M_1^4)
       +O_P(epsilon^5).

The expansion holds on max_i|epsilon T_i|<=1/2, whose complement is exponentially small for m=O(d^2); all needed empirical absolute moments are bounded in probability. Using M_3=2epsilon+O_P(d^(-1)), M_4=3+O_P(d^(-1)), M_1=O_P(d^(-1)), and M_2=1+O_P(d^(-1)), multiplication by (d+2)m/2 gives

    S=sum_i(T_i-bar(T))^2 +4m/d+O_P(sqrt(d)).

The cubic correction contributes -8m/d and the fourth/normalization correction +12m/d. Neither term may be dropped.

Standardized chi-square variables converge in W_4 to a standard normal. Couple iid pairs (T_i,Z_i), independently of the traceless Gaussian design. Then E(T_i^2-Z_i^2)=0 and Var(T_i^2-Z_i^2)=o(1), so their sum is o_P(d). Sample-mean corrections are O_P(1). Consequently

    S=S_G+4m/d+o_P(d),
    sqrt(S/S_G)=1+2/d+o_P(d^(-1)).

The cone-deformation theorem therefore proves for this specific angular-Gaussianized baseline

    kappa d tau_B => Normal(alpha-2kappa,sigma^2).

The center is b_B=-32/(9pi^2). This value is for the baseline only. Recovering the blog's zero center would require a nonzero compensating angular correction, not an automatic vanishing comparison error.

## 8. Exact angular moments and graph coefficients

Write n=p-1. The angular variable U has ||U||F^2=n exactly and covariance Id on Sym_0. For traceless A,B,C,D,

    kappa_3(U_A,U_B,U_C)
      =2 sqrt(2) sqrt[d(d+2)]/(d+4) SymTr(ABC),

    kappa_4(U_A,U_B,U_C,U_D)
      =12d(d+2)/[(d+4)(d+6)] SymTr(ABCD)
       -8(d+3)/[(d+4)(d+6)] sum_pair Tr(AB)Tr(CD).

The full moment formula is more informative than a truncation. For fixed k and traceless A_1,...,A_k,

    E product_j U_Aj
      = a_(d,k) sum_(pi in S_k, no singleton cycles)
          2^(k/2-number_of_cycles(pi))
          product_(cycles C of pi) Tr(product A_j along C),

where

    a_(d,k)=[d(d+2)]^(k/2)/product_(j=0)^(k-1)(d+2j)
           =1-k(k-2)/d+O_k(d^(-2)).

This follows from g=sqrt(R)u and the exact Gaussian quadratic-form Wick/cumulant expansion. Traceless Gaussian H_0 keeps only pairings (two-cycles). For actual sU, E s^k=1/a_(d,k), so the angular coefficient cancels exactly. The baseline sH_0 keeps only the pairings multiplied by 1/a_(d,k). All higher connected cycles and their products are thereby explicit, but their contraction with adaptive optimizer responses remains to be evaluated.

After averaging the same chi-square radial factors, the pure-traceless fourth tensor difference actual-minus-baseline is

    12 SymTr(ABCD)
      -8(d+3)/[d(d+2)] sum_pair Tr(AB)Tr(CD).

All sectors with at most two traceless insertions agree exactly. The first missing sectors have three angular insertions; for example, the mixed one-trace/three-traceless fourth cumulant difference is 12/sqrt(d) SymTr(ABC).

## 9. Exact angular Stein identity and two susceptibility differences

Let P_perp=I-u u^T. On Sym_0 define the tangent projection

    P_t(A)=u(P_perp A u)^T+(P_perp A u)u^T.

It is an orthogonal projection of rank d-1. The normalized angular coordinates are degree-two spherical harmonics, satisfying -Delta_S U_A=2d U_A. Spherical integration by parts therefore gives the exact Stein kernel

    tau_U(A,B)=(d+2)[u^T(A circle B)u-(u^TAu)(u^TBu)]
              =((d+2)/2)<P_t A,B>,

where A circle B=(AB+BA)/2. Equivalently,

    tau_U-Id=(2/d)Id+sqrt[2(d+2)/d]Jordan(U)-(2/d)U tensor U.

Its trace is exactly n, but its operator-norm discrepancy from Id is d/2. Norm bounds alone lose essential cancellation.

Let P_r(A)=<A,U>U/n and P_b=Id-P_r-P_t. The three mutually orthogonal spaces are the radial line, the tangent space, and traceless symmetric matrices supported on u^perp. Their dimensions are 1,d-1,r=p-d-1. For d>=3 and any row-Hessian operator K, define

    h_r=<U/sqrt(n),K U/sqrt(n)>,
    h_t=Tr(P_t K)/(d-1), h_b=Tr(P_b K)/r.

Then, without any averaging,

    (tau_U-Id):K
      =[d(d-1)/2](h_t-h_b)+(h_b-h_r).

Conditional O(d-1) equivariance of the averaged Hessian, for a conjugation-invariant observable, explains why these are the three natural scalar susceptibilities. It does not prove that their differences vanish.

At fixed radii define the full-strength angular interpolation

    B_i(theta)=T_i e+s_i[sqrt(theta)U_i+sqrt(1-theta)H_i^0].

For any C2 observable F of the row matrices whose derivatives have sufficient integrability (polynomial growth suffices at each fixed d here), spherical and Gaussian integration by parts give exactly

    d/dtheta E F(B(theta))
      =(1/2)sum_i E[s_i^2 (tau_(U_i)-Id):D_(i,0)^2 F(B(theta))].

There is no deleted row and no cumulant-series remainder. The formula is valid on (0,1) and extends to integrable endpoint limits under the same domination. At theta=0 its expectation is zero because U is independent of B(0) and E tau_U=Id. That single endpoint derivative says nothing about the integral over theta.

The phase indicator is not C2. A smooth, critically accurate proxy or a justified smoothing argument is still required. The next section supplies an explicit proxy and states the remaining response theorem without claiming it has been proved.

## 10. Calibrated signed-margin proxy and complete endpoint bridge

For a row array B=(B_i), let A_B(X)_i=<B_i,X>, P=P_(1^perp), and

    tau(B)=max {lambda_min(X): TrX=d, P A_B X=0}.

Define s_beta(X)=-(1/beta)log Tr exp(-beta X), and

    V(B)=max_(TrX=d,zeta in R)
      [s_beta(X)-mu||X-I||F^2/2
       -sum_i(<B_i,X>+zeta)^2/(2lambda)].

This is a signed spectral-margin proxy, NOT a squared fitting loss. Eliminate zeta to obtain the centered residual penalty. Positive mu and lambda give a unique optimizer and a smooth value at every row array.

Let T=P A_B restricted to Sym_0, and assume the exact trace-d affine slice is nonempty. Put chi=||T^dagger||. A deterministic correction of any candidate X by -T^dagger P A_B X gives

    tau-log(d)/beta-(mu/2)d(d-1)(1-tau)^2
       <= V <= tau+(lambda/2)chi^2.

For the upper bound, correct the residual while preserving trace and use the Lipschitz bound for lambda_min. Maximize chi*r-r^2/(2lambda). For the lower bound, evaluate at a margin optimizer X*: its eigenvalues obey X*>=tau I and Tr X*=d, hence ||X*-I||F^2<=d(d-1)(1-tau)^2.

The endpoint conditioning assumption is available from a primary result. Misiakiewicz--Wen, arXiv:2608.10184, Section 2.3, Lemma 2.6 proves a positive lower spectral edge for the square-free quadratic block in the regime m/d^2<1/2 (via Kogan--Nandy--Huang, arXiv:2410.17515, Theorem 1.2). In Q units its off-diagonal block has smallest singular value at least c*d with high probability. It lies in Sym_0, so restricting the sample space to 1^perp preserves the lower bound. Therefore chi=O_P(1/d) at the actual endpoint.

At the angular-Gaussianized endpoint, T=P diag(s_i)H^0. The Gaussian rectangular lower edge and min_i s_i=1-o_P(1) give the same chi bound. Only endpoint conditioning is needed for this bridge; no uniform-in-theta bound is asserted.

The minimum-Frobenius feasible point can be written

    Y=I-T^dagger P A_B I.

Since ||A_B I||=sqrt(d)||T_trace||=O_P(d^(3/2)) at both endpoints,

    ||Y-I||F=O_P(sqrt(d)),
    tau>=lambda_min(Y),
    (1-tau)^2=O_P(d).

Consequently the explicit choice

    beta=d^2, lambda=1, mu=d^(-5)

gives d|V-tau|->0 in probability at both endpoints. This closes the value-calibration issue without assuming the unknown actual critical CLT. The small ridge may make response estimates difficult; the bridge does not solve those estimates.

At every fixed d, the regularized optimizer and its derivatives have integrable polynomial bounds in the input rows. For instance, comparison with X=I bounds mu||X-I||F^2 by 2log(d)/beta+||P A_B I||^2/lambda. The Schur complement of the retained-intercept Hessian bounds its inverse by a polynomial in the row norms and mu^(-1). This justifies the fixed-d Stein identities. Uniform critical-scale estimates remain separate.

## 11. Explicit KKT contractions and a weak characteristic-function criterion

Work in W=Sym_0 direct-sum R, with optimizer (X,zeta). Set

    r_i=<B_i,X>+zeta, a_i=(P_0 B_i,1), x_0=P_0 X,
    H=diag(-D^2 s_beta(X)+mu Id,0)+(1/lambda)sum_i a_i tensor a_i,
    L_i(A)=[r_i(A,0)+<A,X>a_i]/lambda, A in Sym_0.

The Hessian H is positive definite. Exact implicit differentiation gives

    D_i V = -(r_i/lambda)x_0,
    D_i^2 V = -x_0 tensor x_0/lambda + L_i^* H^(-1)L_i.

Define the explicit scalar contractions

    G_i=(r_i/lambda)^2 <x_0,(tau_(U_i)-Id)x_0>,
    R_i=-<x_0,(tau_(U_i)-Id)x_0>/lambda
        +Tr[H^(-1)L_i(tau_(U_i)-Id)L_i^*].

The first uses no inverse-Hessian trace:

    <x_0,(tau_U-Id)x_0>
      =(d+2)[u^T X^2u-(u^TXu)^2]-(Tr X^2-d).

For Z_theta=kappa*d*V(B(theta)), set

    b_field(theta)=(kappa*d/2)sum_i s_i^2 R_i,
    c_field(theta)=(kappa*d)^2 sum_i s_i^2 G_i.

The angular Stein identity and the chain rule imply the exact characteristic-function equation

    partial_theta E exp(it Z_theta)
      =it E[exp(it Z_theta)b_field(theta)]
       -(t^2/2)E[exp(it Z_theta)c_field(theta)].

This is a concrete response formula. The fields are explicit functions of the optimizer, KKT inverse, tangent projections, and row residuals. Their signs and limits are not known.

A sufficient weak closure theorem is the following. Suppose deterministic v_d(theta),w_d(theta) have uniformly bounded integrated absolute values, integrals converging to b_ang,c_ang, and, for every fixed real t,

    integral_0^1 |E[e^(it Z_theta)(b_field-v_d(theta))]| dtheta ->0,
    integral_0^1 |E[e^(it Z_theta)(c_field-w_d(theta))]| dtheta ->0.

Then variation of constants in the scalar characteristic-function ODE gives

    kappa*d*tau_actual
       => Normal(alpha-2kappa+b_ang, sigma^2+c_ang),

provided the final variance is positive. The endpoint bridge in Section 10 transfers from V to tau. No anti-concentration assumption for the unknown actual margin is needed: the characteristic-function conclusion comes first, and the event limit follows from continuity of the limiting Gaussian distribution.

L1 concentration of the two fields would suffice, but is stronger than the displayed signed test-function conditions. A state-dependent limiting conditional expectation need not lead to a Gaussian profile and should not be forced into constant v,w. Also c_field is signed, so this comparison equation need not be a Markov diffusion.

For the blog's exact zero-shift, Haar-variance target, the missing angular theorem would need

    b_ang=2kappa, c_ang=0.

Nothing in moment matching establishes either equality. The task is to calculate the signed contractions, not merely to bound their norms or to assume that they vanish.

## 12. A concrete resummation target for graph-matrix work

For the retained-intercept convex objective, remove row i only to define an exact cavity objective J_0(w), with minimizer w_0. Let a be the inserted affine row direction and r_0 its residual at w_0. Fenchel duality gives an exact one-dimensional optimization for the increase in the minimized objective:

    max_y [y r_0-lambda*y^2/2-R_cav(y)],

where R_cav(0)=R_cav'(0)=0 and

    R_cav''(y)=a^T [D^2 J_0(w_y)]^(-1)a,
    grad J_0(w_y)=-y a.

The optimal multiplier satisfies

    r_0=lambda*y+integral_0^y R_cav''(v)dv.

Thus the relevant denominator is a genuine averaged curvature plus lambda, not a Taylor expansion requiring curvature/lambda to be small. If the cavity objective were exactly quadratic, the increase would be r_0^2/[2(lambda+q)] with q=a^T H_0^(-1)a.

For a deterministic reference qbar, the algebraic identity

    1/(lambda+q)
      =1/D-(q-qbar)/D^2+(q-qbar)^2/D^3
       -(q-qbar)^3/[D^3(lambda+q)],   D=lambda+qbar,

shows what a controlled graph expansion would actually need: relative concentration of q around qbar, inverse-moment control outside that event, and stability of the cavity Hessian along the dual path. This is much weaker than q/lambda=o(1), but it is not proved here. If it fails at criticality, the limiting curvature distribution must be retained instead of expanded.

Conditional angular moments in Section 8 compute the cycle coefficients in correlations such as E[r_0^2(q-qbar)] and E[r_0^2(q-qbar)^2]. They do not determine the cavity resolvent itself. The explicit unresolved theorem is a critical-scale limit for those resolvent-weighted contractions, or equivalently the two signed fields in Section 11.

## 13. Preferred standalone counterexample: exact Gaussian trace, bounded conditional scale

This variant, proposed by the geometry agent and adversarially checked here, is simpler and stronger than the cutoff construction in Section 6. It is the recommended version for the final exposition. Its parameter normalization is different: its shift is kappa*eta, not 2*kappa*eta.

### Theorem

For every fixed real eta, there is a sequence of iid feature-row laws on Sym_d with all the following properties:

1. Smooth strictly positive density, matrix-conjugation invariance, and central symmetry.
2. Exactly the same first, second, and third moment tensors as canonical GOE.
3. The trace coordinate is exactly standard Gaussian.
4. Uniformly subgaussian linear forms, uniformly O(1/d) Wasserstein-2 distance of every unit-Frobenius scalar probe to a standard normal, and a Gaussian-scale Hanson--Wright inequality for all feature-space quadratic forms.
5. At m=p/2-alpha*d+o(d), the common-level PSD event converges to Phi((alpha+kappa*eta)/sigma). Equivalently the trace-d spectral margin satisfies kappa*d*tau => Normal(alpha+kappa*eta,sigma^2).

Here kappa=16/(9pi^2) and sigma^2=4/pi^2-1/4. Thus arbitrary order-d changes in the critical center coexist with the regularity and moment-matching properties above. The theorem is about the sufficiency of those hypotheses, not about the particular Gaussian rank-one row law.

### Construction and exact moments

Let T~N(0,1), H_0 be an independent canonical Gaussian on Sym_0, and

    f(T)=1-sqrt(e)*cos(T),
    delta_d=2eta/d,
    s_d(T)^2=1+delta_d f(T),
    B_d=T I/sqrt(d)+s_d(T)H_0.

The function f is smooth, bounded, and even. Characteristic-function differentiation gives

    E cos(T)=exp(-1/2),
    E[T^2 cos(T)]=(1-1^2)exp(-1/2)=0.

Hence Ef=0 and E[T^2 f]=1. For all large d, |delta_d| ||f||infinity<1/2, so s_d is smooth and uniformly bounded above and below. Since ET^2=Es_d^2=1 and H_0 is independent and centered, Cov(B_d)=Id exactly. Joint sign reversal (T,H_0)->(-T,-H_0) sends B_d to -B_d, so every third moment is exactly zero. Conditional Gaussian densities give a smooth strictly positive density everywhere on Sym_d. Conjugation invariance is immediate.

For A=a e+A_0 with ||A||F=1, the scalar probe is aT+s_d(T)Z, where Z is independent Gaussian with variance ||A_0||F^2. It is uniformly subgaussian by conditioning on T. Couple it to aT+Z, which is exactly standard normal; then

    E |(s_d(T)-1)Z|^2 <= C_eta/d^2.

This proves the uniform W2 rate O_eta(1/d) without a cutoff or a quantile coupling.

### Gaussian-scale quadratic-form concentration

For a self-adjoint operator M on the feature space, decompose it as [[a,b^*],[b,C]] in R e direct-sum Sym_0. The centered quadratic form is exactly

    <B_d,M B_d>-Tr M
      =a(T^2-1)
       +2T s_d(T)<b,H_0>
       +s_d(T)^2[<H_0,C H_0>-Tr C]
       +delta_d(Tr C)f(T).

The first three terms have Gaussian quadratic/product tails, with the appropriate ||M||HS and ||M||op scales, since s_d is uniformly bounded. The final term is deterministically bounded by

    C_eta d^(-1)|Tr C|
       <= C_eta d^(-1)sqrt(p-1)||C||HS
       <= C_eta ||M||HS.

Consequently for t>=1,

    P{|<B_d,M B_d>-Tr M|
          > C_eta[sqrt(t)||M||HS+t||M||op]}
       <= C exp(-c t),

with dimension-free constants (which can be adjusted into standard Hanson--Wright form). This bound is stronger than merely bounded fourth moments.

### Exact scalar reduction and asymptotic shift

The exact conditional Gaussian reduction from Section 6.2 gives an independent capacity Z_cap and

    S=sum_i T_i^2/(1+delta_d f(T_i))
       -[sum_i T_i/(1+delta_d f(T_i))]^2
         /[sum_i 1/(1+delta_d f(T_i))],

with feasibility equivalent to S<=Z_cap.

Use the SAME Gaussian T_i to define

    S_G=sum_i(T_i-bar(T))^2 ~ chi-square_(m-1).

The boundedness of f gives a uniform reciprocal expansion. Since E[T^2 f]=1,

    sum_i T_i^2/(1+delta_d f(T_i))
      =sum_i T_i^2-delta_d*m+O_P(1)

when m=Theta(d^2): the fluctuation of delta_d sum_i T_i^2 f(T_i) is O_P(delta_d sqrt(m))=O_P(1), and the reciprocal remainder is O_P(m delta_d^2)=O_P(1). By odd symmetry the weighted numerator sum_i T_i/(1+delta_d f(T_i)) is O_P(sqrt(m)), while its denominator is Theta_P(m); therefore the weighted-mean correction is O_P(1). The Gaussian sample-mean correction is also O_P(1). Thus

    S=S_G-2eta*m/d+O_P(1),
    sqrt(S/S_G)=1-eta/d+O_P(d^(-2)).

The scalar pair (S,S_G) is independent of Z_cap under the conditional Gaussian construction. On an event whose probability tends to one, its ratio lies between [1+(-eta-epsilon)/d]^2 and [1+(-eta+epsilon)/d]^2, for any fixed epsilon>0. Monotonicity of the capacity event therefore sandwiches the actual probability between the two deterministic trace-deformation probabilities. Apply the Haar cone-deformation theorem and let epsilon decrease to zero:

    P{fit}->Phi((alpha+kappa*eta)/sigma).

For the margin, {tau>=x/d} adds the trace deformation x/(d-x); hence the tail limit is Phi((alpha+kappa*eta-kappa*x)/sigma), which is the stated margin CLT.

### The leading invariant is mixed fourth order

For traceless A,B,

    kappa(<B_d,e>,<B_d,e>,<B_d,A>,<B_d,B>)
       =delta_d E[T^2 f(T)] Tr(AB)
       =(2eta/d)Tr(AB).

Pure trace cumulants of orders >=3 vanish, every odd joint moment vanishes, and the pure-traceless fourth tensor is

    delta_d^2 E[f(T)^2] sum_pair Tr(AB)Tr(CD),

only of order d^(-2). Here E f(T)^2=cosh(1)-1. The mixed fourth tensor has squared Frobenius norm of constant order after summing its O(d^2) bulk coordinates. This is the coherent invariant that the exact capacity calculation turns into an order-d center shift.

### Verification status

All algebraic and probabilistic reductions above were independently checked by the geometry agent. The critical-profile conclusion uses the Haar cone-deformation theorem; its proof and constants were independently checked in Section 6.4. No numerical solver or absent simulation archive is used in this counterexample.

## 14. Exact capacity and inverse-moment reduction: a shorter rigorous proof

This section supersedes the need to Taylor-expand inverse chi-square empirical moments in Section 7. The older expansion remains a useful check of individual terms, but the proof below is simpler.

Consider iid rows B_i=T_i e+s_i H_i^0, where s_i>0 and H_i^0 are independent canonical traceless Gaussians independent of the scalar pairs (T_i,s_i). Let k=m-1. Write a trace-d matrix as X=I+x, x traceless. Divide the common-level equations by s_i and project in sample space onto the orthogonal complement of w=(1/s_i). Conditional on the scalar data, this gives k independent standard Gaussian traceless rows and a trace column of squared norm

    S = sum_i T_i^2/s_i^2
        - [sum_i T_i/s_i^2]^2 / [sum_i 1/s_i^2].

The Gaussian design after the conditional projection has a law independent of all scalar data. A further measurable orthogonal rotation sends the trace column to sqrt(S)e_1 and preserves this independence. On the nullspace of Gaussian rows 2,...,k, define

    r_star = max {-<h_1,x>/sqrt(d) : I+x is PSD}.
    Z_cap = r_star^2.

The feasible body is compact, contains a neighborhood of zero in this nullspace, and h_1 has a nonzero projection onto that nullspace almost surely when k-1<p-1. Thus Z_cap>0 almost surely. It depends only on the independent Gaussian design. The common-level event is exactly S<=Z_cap.

More strongly, the trace-d spectral margin satisfies the exact identity

    tau = 1-sqrt(S/Z_cap).

Indeed, for every a<1, X>=aI and Tr X=d is equivalent to X=aI+(1-a)Y with Y PSD and Tr Y=d. The Gaussian traceless constraints then have trace-column norm sqrt(S)/(1-a), so {tau>=a} is exactly {S/(1-a)^2<=Z_cap}. The identity also holds at S=0, when tau=1.

### Exact weighted-variance remainder

Put w=s^-2 and

    a=Ew, b=E(wT), c=E(wT^2), r=b/a,
    nu=c-b^2/a,
    psi=w(T-r)^2-nu.

There is an exact sample identity

    S=m nu+sum_i psi_i
      - [sum_i w_i(T_i-r)]^2 / [sum_i w_i].

If a is bounded below, the relevant means and 2+delta moments are uniformly bounded, then the last term is O_P(1). It is nonnegative before the minus sign. If nu=1+q/d+o(1/d) and Var(psi)->v, triangular-array Lyapunov gives

    d(S-k)/(2k) => Normal(q/2,v)

whenever m=p/2-alpha*d+o(d). No approximation of the complete high-dimensional row law is involved.

### Capacity law by deconvolution

Let X_G~chi-square_k be independent of Z_cap, and put

    R_d=d[sqrt(Z_cap/X_G)-1],
    W_d=d(Z_cap-k)/(2k),
    Y_d=d(X_G-k)/(2k).

For every fixed c, P(R_d>=c) is the Haar trace-deformation event with multiplier 1+c/d. The cone theorem therefore gives

    R_d => Normal(alpha/kappa,sigma^2/kappa^2).

Also X_G/k->1 and

    W_d-Y_d=(X_G/k)[R_d+R_d^2/(2d)].

Hence W_d-Y_d has the same limit. Since W_d and Y_d are independent and Y_d=>Normal(0,2), dividing characteristic functions by the nonvanishing limiting Gaussian characteristic function proves

    W_d => Normal(alpha/kappa,sigma^2/kappa^2-2).

The residual variance is strictly positive. Combining this independent capacity limit with the scalar weighted-variance CLT proves

    kappa*d*tau
      => Normal(alpha-kappa*q/2, sigma^2+kappa^2(v-2)).

This is an actual theorem for the conditional-Gaussian class, not a proposed formula for arbitrary angular laws.

### Exact chi-square proxy moments

For R~chi-square_d, T=(R-d)/sqrt(2d), s=R/sqrt(d(d+2)), direct inverse-gamma moments give, for d>4,

    a=d(d+2)/[(d-2)(d-4)],
    b=-2sqrt(2d)(d+2)/[(d-2)(d-4)],
    c=(d+2)(d+4)/[(d-2)(d-4)],
    r=-2sqrt(2/d),
    nu=(d+2)/(d-2).

The influence variable has the especially simple exact form

    psi+nu=((d+2)/2)[1-(d-4)/R]^2.

For d>8,

    Var(psi)
      =2(d-4)(d+2)^2(d+4)/[(d-8)(d-6)(d-2)^2]
      =2+44/d+O(d^-2).

Thus q=4 and v=2, yielding the center -2*kappa. Uniform fixed moments follow from Hölder, uniformly bounded moments of standardized chi-square variables, and

    E R^-j = product_{h=1}^j (d-2h)^-1.

For example uniform third moments of (s^-2,T s^-2,T^2 s^-2) follow by bounding E|T|^12 and E s^-12 once d>24. This verifies the triangular-array hypotheses without relying on an informal inverse-moment expansion.

## 15. Complete regularized-margin proof and KKT response audit

Let H0=Sym_0(d), P=P_{1-perp}, A X=(<B_i,X>)_i, and T=P A|H0. Let

    tau=max {lambda_min(X): Tr X=d, P A X=0}.

Assume T is onto. The affine constraint set is nonempty. Since trace is fixed, any sequence with lambda_min bounded below lies in a compact set, so tau is finite and attained; also tau<=1.

Define s_beta(X)=-beta^-1 log Tr exp(-beta X), and

    V=max_{Tr X=d,z in R}
      [s_beta(X)-mu||X-I||F^2/2
       -sum_i(<B_i,X>+z)^2/(2lambda)].

For beta,mu,lambda>0 and m>=1 this value has a unique optimizer and is smooth in every matrix entry of the data. Eliminating z gives z=-<bar B,X> and residual P A X. The negative objective on H0 is strongly convex with constant mu. The joint Hessian before eliminating z is positive definite because its quadratic form dominates

    mu||h||F^2+(m/lambda)(t+<bar b,h>)^2,
    b_i=P0B_i.

This proves uniqueness and the hypotheses of the implicit-function theorem, even if the measurement array is rank deficient at a particular deterministic point.

### Deterministic value bridge

For any trace-d X, let r=P A X and X'=X-T^dagger r. Then X' is exactly affine feasible and

    s_beta(X)<=lambda_min(X)<=tau+||T^dagger||op||r||2.

Completing the square in ||r|| proves

    V<=tau+(lambda/2)||T^dagger||op^2.

For an attained exact margin optimizer X*, s_beta(X*)>=tau-log(d)/beta. Its eigenvalue deviations from 1 sum to zero and are all at least tau-1. The maximal squared norm under these restrictions is d(d-1)(1-tau)^2. Consequently

    tau-log(d)/beta-(mu/2)d(d-1)(1-tau)^2
       <=V<=tau+(lambda/2)||T^dagger||op^2.

This proof requires neither a delicate duality theorem nor strict complementarity.

At either endpoint, the known square-free quadratic-feature edge or a rectangular Gaussian edge gives ||T^dagger||op=O_P(1/d). Also A I=sqrt(d)(T_i)_i and ||(T_i)||2=O_P(d). The minimum-norm affine witness

    Y=I-T^dagger P A I

satisfies ||Y-I||F=O_P(sqrt(d)), hence 1-tau=O_P(sqrt(d)). With beta=d^2, lambda=1, mu=d^-5, the lower-error terms multiplied by d are O(log(d)/d) and O_P(1/d), and the upper-error term multiplied by d is O_P(1/d). This proves d|V-tau|->0 without first assuming a critical CLT for the actual margin.

### Fixed-d integrability, distinct from asymptotic conditioning

For every fixed d and positive parameters, the exact interpolation identity is justified by polynomial moment bounds. Comparing the optimum to X=I gives

    ||X-I||F^2 <= [2log(d)/beta+||P A I||2^2/lambda]/mu.

The Gibbs-density gradient has norm at most one. Derivatives of the matrix log-partition function of any fixed order are bounded by constants depending on d,beta times products of the direction norms. The joint inverse Hessian is bounded by

    ||H^-1||op <= mu^-1(1+||bar b||F^2)+lambda/m

up to an inessential universal factor. Therefore fixed-order data derivatives of V have polynomial growth in the data at fixed d. The actual radii, angular features, and independent Gaussian features have all polynomial moments. Uniform-in-theta fixed-d domination follows because sqrt(theta),sqrt(1-theta)<=1. Gaussian/spherical integration by parts can be justified by truncation and dominated convergence. This does not assert a useful dimension-uniform inverse-Hessian bound.

### Full retained-intercept response

Write x=X-I, rho=exp(-beta X)/Tr exp(-beta X), r_i=<B_i,X>+z, a_i=(b_i,1), and

    H=diag(-D^2 s_beta(X)|H0+mu I,0)
       +lambda^-1 sum_i a_i tensor a_i.

The KKT equations are

    P0 rho=mu x+sum_i(r_i/lambda)b_i,
    sum_i r_i=0.

For a traceless row perturbation A, define

    L_i(A)=lambda^-1[r_i(A,0)+<x,A>a_i].

Then

    D_i V[A]=-(r_i/lambda)<x,A>,
    D_i^2 V[A,C]=-(1/lambda)<x,A><x,C>
                  +<L_i(A),H^-1 L_i(C)>.

The plus sign in the inverse-Hessian term is essential: V is minus a minimized convex objective.

### Exact elimination of the common-level block

Put btilde_i=b_i-bar b and

    J=[-D^2 s_beta(X)|H0+mu I
       +lambda^-1 sum_i btilde_i tensor btilde_i]^-1.

Block inversion gives

    D_i^2 V[A,C]
      =-(1-1/m)<x,A><x,C>/lambda
       +lambda^-2 <r_i A+<x,A>btilde_i,
                     J[r_i C+<x,C>btilde_i]>.

For D_i^Stein=S_{U_i}-I, let Q_i=<x,D_i^Stein x> and

    ell_i=lambda^-1<btilde_i,J btilde_i>.

The sample-space hat matrix lambda^-1 Btilde J Btilde^T is PSD and bounded above by P_{1-perp}. Thus 0<=ell_i<=1-1/m. The signed Hessian contraction is exactly

    D_i^Stein:D_i^2 V
      =-[(1-1/m)-ell_i]Q_i/lambda
       +(2r_i/lambda^2)<J btilde_i,D_i^Stein x>
       +(r_i^2/lambda^2)Tr(J D_i^Stein).

These are three explicit susceptibility terms. Removing the nuisance common level would incorrectly replace the first coefficient 1-1/m by 1 and alter the centered row directions.

### Characteristic-function closure

For the fields in Section 11, the identity is

    partial_theta phi_d(t,theta)
      =it E[e^(itZ_theta)b_field]
       -(t^2/2)E[e^(itZ_theta)c_field].

If deterministic REAL b_d,c_d have bounded L1 norms and the two integrated Fourier-weighted errors in Section 11 vanish, the scalar ODE has an error controlled by variation of constants. Its amplification factor is at most exp[(t^2/2)int|c_d|], so no dimension-uniform derivative estimates are silently required beyond the stated closure hypotheses. Pointwise convergence for every fixed t, the solved baseline, and Levy continuity give the Gaussian endpoint law when its variance is positive. The exact endpoint bridge then yields the probability at zero. No anti-concentration theorem for the unknown actual margin is assumed.

## 16. A proved uniform measurement-conditioning lemma along the entire angular path

The bridge only needed endpoint conditioning, but the following stronger fact can be closed using existing primary spectral results. It does NOT bound the KKT Hessian or establish optimizer stability.

Let N=d(d-1)/2 and A be the m-by-N off-diagonal block A_{i,(a,b)}=g_ia g_ib. Let G be an independent iid standard Gaussian matrix of the same size. Under m/d^2->rho in (0,1/2), the empirical singular-value law of A/d is the same limiting law as an iid Gaussian m-by-N matrix, and both spectral edges converge. Primary source: Kogan--Nandy--Huang, arXiv:2410.17515v1, Theorem 1.2(2a), together with the MP bulk statement in Section 2, Case 2, immediately after Eq. (2.5). The diagonal estimate converting their tensor normalization to this block is given explicitly in Misiakiewicz--Wen Lemma 2.6.

The limiting singular-value distribution has continuous strictly increasing CDF on a compact interval with positive lower endpoint. Weak convergence plus the two edge limits implies uniform convergence of ordered singular values to its quantile function. If D_A and D_H are the rectangular diagonal matrices of ordered singular values of A and an independent iid Gaussian H, then

    ||D_A-D_H||op=o_P(d).

This needs no special coupling: both ordered lists approach the same deterministic quantiles uniformly.

Take a measurable rectangular SVD A=U_A D_A V_A^T and G'=U_A^T G V_A. Conditional Gaussian invariance makes G' independent of A. For the independent Gaussian H, take its own measurable SVD H=U_H D_H V_H^T and set

    H_1=H, H_2=U_H G' V_H^T.

The conditional law of H_2 given H is constant iid Gaussian, so H_1,H_2 are independent iid Gaussian matrices. The entire singular-value process of sqrt(theta)D_H+sqrt(1-theta)G' equals that of sqrt(theta)H_1+sqrt(1-theta)H_2. The original process differs in operator norm by at most ||D_A-D_H|| uniformly in theta.

Parameterize theta=cos^2(t), t in [0,pi/2]. Every marginal cos(t)H_1+sin(t)H_2 is iid Gaussian, while its operator-norm Lipschitz constant in t is at most ||H_1||+||H_2||=O_P(d). A fixed sufficiently fine finite mesh and Gaussian smallest-singular-value concentration therefore give

    inf_{theta in [0,1]} sigma_min[sqrt(theta)A+sqrt(1-theta)G]
        >= c_rho*d

with probability tending to one. For the actual angular interpolation the Gaussian block is diag(s_i)G. Since max_i|s_i-1|->0 in probability by chi-square concentration and m=O(d^2), replacing G by this block is uniformly an o_P(d) perturbation.

The full traceless measurement map contains this off-diagonal block, so its least singular value is bounded below as well. Restricting the adjoint to 1-perp gives the sample-contrast map. Deleting any collection of rows preserves the lower bound by principal-submatrix interlacing, and it then persists under contrasts within that remaining sample. Hence the same high-probability lower bound holds simultaneously for the full path and every leave-one-row-out measurement map.

Consequences:

1. sup_theta ||T_theta^dagger||op=O_P(1/d).
2. The trace column is the same sqrt(d)(T_i) at every theta. Therefore the minimum-norm affine witness bounds and the regularized-margin bridge can in fact be taken uniformly in theta.
3. The weak closure theorem still requires genuinely new response estimates. Measurement conditioning alone does not give dual flatness, bounded primal operator norm, or a lower bound for the nonlinear KKT Hessian.
4. The quantile proof gives convergence in probability, not a quantitative inverse-moment or polynomial-tail bound. Such bounds cannot be silently imported into the L1/L2 response closure.

The parent and geometry agents independently audited the SVD coupling, including independence, rectangular padding, the finite mesh, and the weighted-noise perturbation. The source MP input was independently verified in the cited primary text.

## 17. A narrower sufficient route to width universality

Set y_i=r_i/lambda and, for trace-d X,

    D_i(X)=(d+2)[u_i^T X^2u_i-(u_i^T X u_i)^2]
            -(Tr X^2-d).

The variance-response field is exactly

    c_field=kappa^2*d^2 sum_i s_i^2 y_i^2 D_i(X).

Let A_theta=d^3 sum_i s_i^2 y_i^2 and let w_i=s_i^2y_i^2/sum_j s_j^2y_j^2 (set the weighted sum to zero if its denominator vanishes). Then

    c_field=kappa^2 A_theta sum_i w_i D_i(X)/d.

For deterministic trace-d X with ||X||op<=L, spherical moments give E_u D_u(X)=0 exactly. Its Lipschitz constant on the sphere is at most C d L^2, so spherical concentration gives typical fluctuations O(L^2 sqrt(d)). If X^(i) is independent of u_i conditional on the remaining variables, trace d, and ||X^(i)||op<=L, a union bound over m=O(d^2) gives

    E[max_i |D_i(X^(i))|^2/d^2] <= C L^4 log(d)/d.

No independence among the different cavity matrices is needed.

For two trace-d matrices of operator norm at most L, a deterministic perturbation bound is

    |D_u(X)-D_u(Y)| <= (6d+8)L||X-Y||op.

A materially weaker bound is also exact. With Delta=X-Y,

    |D_u(X)-D_u(Y)|/d
      <=(4+8/d)L||Delta u||2
         +2L||Delta||F/sqrt(d).

Indeed, the difference of u^T X^2u and u^T Y^2u is at most 2L||Delta u||; the difference of the squared quadratic forms has the same bound; and |Tr(X^2-Y^2)|<=2L sqrt(d)||Delta||F. Consequently the operator-norm stability condition below can be replaced by convergence to zero of the weighted average of these two weaker quantities, with the same integrated second-moment control. This allows an O(1) operator-norm perturbation if it is confined to few directions and does not align strongly with u_i. The scalar contractions u_i^T Delta_i^2 u_i and Tr Delta_i^2/d are natural graph-matrix targets; no global operator-norm approximation is intrinsically required.

Therefore a precise sufficient width theorem is: if, integrated over theta, A_theta has bounded second moments; the primal and cavity matrices have bounded operator norms (or a suitable uniformly integrable truncation); and

    E int_0^1 [sum_i w_i ||X_theta-X_theta^(i)||op]^2 dtheta ->0,

then E int_0^1 |c_field| dtheta->0. This implies the width part of the Fourier closure with c_d=0. Adaptive dual weights are allowed because the conditional cavity concentration was simultaneous over i.

This conclusion closes the explicit second-order response term only. It proves actual Gaussian width universality only after the drift also satisfies the deterministic Fourier closure of Section 11. A state-dependent limiting drift can change the variance or shape even when c_field vanishes. At finite d the exact moment identity is

    partial_theta Var(Z_theta)
      =2 Cov(Z_theta,b_field)+E c_field.

Thus the drift-covariance term cannot be discarded merely because the second-order field is small. Likewise, weak convergence alone does not justify convergence of the displayed moments without uniform integrability.

The dual normalization has a useful deterministic sufficient condition. KKT gives

    T_theta^* y=P0 rho-mu x,

so the proved uniform measurement bound and dual flatness ||rho||F=O(d^-1/2) would imply sum_i y_i^2=O(d^-3), provided mu||x||F is negligible. Thus flatness plus suitable integrability controls A_theta. The flatness and leave-one-angle-out stability are not proved by the Gram theorem.

A cavity matrix must genuinely exclude the angular variable u_i, for example by deleting that row or using an independent full angular replacement. Setting the angular component to zero while retaining its trace and common-level intercept is a different operation and can change the common-level geometry at leading order. It is not automatically a stable cavity construction.

For a row-cavity path, the exact insertion formula is

    w(y)-w(0)=-int_0^y [D^2 J_cav(w(v))]^-1 a_i dv.

It shows how to test the missing stability quantitatively. A typical scale y_i~d^-5/2 and cavity response-vector operator norm O(d^2) would give an O(d^-1/2) change, but this is only a scale diagnostic. A valid theorem must control the weighted response, dual delocalization, and the path Hessian. Global bounds using mu^-1 are far too large. Flatness of rho alone does not imply such a Hessian bound.

## 18. Two further exact algebraic diagnostics

### Randomizing contrast coordinates retains a two-triangle invariant

For regular-simplex contrast columns u_i, H_3=sum_i u_i tensor u_i tensor u_i is a harmonic cubic: tracing any two indices gives sum_i ||u_i||^2 u_i=0. Its norm squared is (m-1)(m-2)/m. The irreducible harmonic-cubic representation of O(m-1) has dimension (m-1)(m-2)(m+3)/6. Therefore, for independent Haar O in O(m-1),

    E_O[(O^tensor3 H_3) tensor (O^tensor3 H_3)]
      = [6/(m(m+3))] P_Harm3.

The first tensor averages to zero, but its squared invariant survives exactly. Similarly

    E_O H_4=[(m-1)/(m(m+1))] sum_pair delta delta.

Thus a random contrast basis cannot justify deleting the two-triangle sector from a basis-invariant observable.

### Exact response calibration in the bounded-f counterexample

For B_eta=T e+s_eta(T)H0, with s_eta^2=1+2eta f(T)/d and f as in Section 13, Gaussian integration by parts gives for every sufficiently regular observable F

    partial_eta E F(B_eta)
      =d^-1 sum_i E[f(T_i) Delta_{i,0} F(B_eta)].

This is exact. Applied to F=h(kappa*d*V_eta), integrated from eta_0 to eta_1, and combined with the proved endpoint margin CLTs, it calibrates the aggregate signed contraction:

    lim d^-1 sum_i int_{eta_0}^{eta_1}
        E[f(T_i) Delta_{i,0} h(kappa*d*V_eta)] deta
      =E h(N(alpha+kappa*eta_1,sigma^2))
       -E h(N(alpha+kappa*eta_0,sigma^2)).

This is valid for bounded smooth characteristic-function tests. It does not interchange a pointwise eta derivative with a limit. Despite Ef=0, the limiting integrated response is nonzero. It supplies an exact nonzero benchmark against which a proposed graph/KKT response simplification can be checked.

## 19. Controlled angular rank does not imply a pure 1/k center law

Keep the actual scalar R,T,s, but let G be d-by-k iid Gaussian, D=kd, and

    W_k=sqrt[d(D+2)/2]*(G G^T/||G||F^2-I/d).

This is isotropic on Sym_0. For traceless A,

    kappa_3(W_k;A)
      =2sqrt(2)*sqrt[d(D+2)]/(D+4)*Tr A^3,

    kappa_4(W_k;A)
      =12d(D+2)/[(D+4)(D+6)]*Tr A^4
       -24(D+3)/[(D+4)(D+6)]*(Tr A^2)^2.

The resulting row B_k=T e+s W_k has k=1 equal to the actual rank-one law and k->infinity equal to the angular Gaussian baseline. Now sign the entire augmented row, including its intercept. For an independent Rademacher epsilon and scalar probe epsilon[aT+s<W_k,A>+c0], its fourth-cumulant defect versus the Gaussian-angular endpoint is EXACTLY

    E[s^4] kappa_4(W_k;A)
      +4[a E(T s^3)+c0 E(s^3)] kappa_3(W_k;A).

Here

    E s^4=(d+4)(d+6)/[d(d+2)],
    E s^3=(d+4)/sqrt[d(d+2)],
    E T s^3=3sqrt(2)(d+4)/[d sqrt(d+2)].

These formulas follow by conditioning and expanding the scalar fourth moment; all lower moments match between the two angular laws. With a delocalized A, a=O(1), and c0=O(d^-1/2), the mixed triangle term can be O(1/(d sqrt(k))), the same critical d order as the O(1/(dk)) pure fourth term. Row signing does not kill it, because the intercept/trace factor makes the total degree even.

Research question: compute the response-weighted coefficient of this mixed 1/sqrt(k) sector, as well as the 1/k fourth and two-triangle sectors. Do not fit or assert a universal b(k)-b(infinity)=constant/k relation before proving its mixed coefficient vanishes. Numerical ratios at k=1,2 do not by themselves establish the diagram selection rule.

## 20. Scope of the remaining actual-model theorem

The solved conditional-Gaussian models establish that a coherent O(1/d) invariant can shift the critical center by O(d), even under exact first-three-moment matching and strong concentration. The chi-square angular baseline establishes a specific offset -2*kappa. The angular Stein identity, calibrated smooth observable, complete KKT formulas, and uniform measurement conditioning identify a concrete route to the actual model.

Still unproved: the integrated signed angular drift, the variance-response closure, the needed dual flatness and optimizer/cavity stability, and any exhaustive selection of critical graph sectors. Nothing above determines whether the actual center is zero, -1/4 (corresponding to d^2/4), another constant, or whether its critical profile exactly retains the Haar variance. The quantities to compute are explicit, but treating their desired limits as assumptions would not solve the problem.

## 21. Optional stronger cumulant-power diagnostic

The bounded-cosine counterexample has excellent quadratic-form concentration, but its higher mixed trace cumulants need not have the same powers of d as quadratic Gaussian features. A second variant closes that particular logical loophole, at the cost of the Gaussian-scale Hanson--Wright claim. The two sets of properties should not be conflated.

Keep T exactly standard Gaussian and H0 independent canonical traceless Gaussian. Let L=d^(1/8). Choose a fixed smooth even bounded function h with h(t)=t^2 for |t|<=1 and 0<=h<=C. Put

    h_L(t)=L^2 h(t/L),
    f_d(t)=[h_L(t)-E h_L(T)]/2,
    s_d(t)^2=1+(2eta/d) f_d(t),
    B=T e+s_d(T)H0.

The maximum perturbation is O_eta(d^-3/4), so s_d is uniformly bounded above and below. The trace law is exactly Gaussian, the density is smooth and positive everywhere, central symmetry is exact, and the first three feature moments match GOE exactly. Every unit-Frobenius scalar probe is uniformly subgaussian and within O_eta(1/d) of its Gaussian counterpart in W2. Since E[T^2 f_d(T)]=1+O(exp(-c d^(1/4)) times a polynomial), the exact capacity theorem gives the same arbitrary shift b=kappa*eta.

For any fixed moment order, replacing h_L by T^2 changes the moment by an exponentially small amount. Write a scalar probe as aT+b s_d(T)Z, with independent standard Gaussian Z and a^2+b^2=1. The formal uncut model has s^2=1+epsilon(T^2-1), epsilon=eta/d. Its Gaussian integral has log moment-generating expression

    [b^2 t^2(1-epsilon)]/2
      -(1/2)log(1-epsilon b^2 t^2)
      +[a^2 t^2]/[2(1-epsilon b^2 t^2)].

This identity can be used purely as a finite-order moment polynomial; for negative eta it is not being asserted to define a globally valid uncut probability model. The smooth clipped model is always valid. For every fixed r>=2 its cumulants satisfy

    kappa_(2r)
      =(2r)! [a^2 b^(2r-2) epsilon^(r-1)/2
               +b^(2r) epsilon^r/(2r)]
        +O_r(exp(-c d^(1/4)) times a polynomial),
    kappa_(2r+1)=0.

Thus all fixed scalar cumulants have the natural even-order power bound O(d^(1-r)), uniformly over unit probes, while the center remains arbitrary. Natural cumulant power counting alone does not determine their response coefficients.

The Hanson--Wright assertion from Section 13 must not be imported here. Indeed, with n=p-1, the normalized bulk squared norm

    (s_d(T)^2||H0||^2-n)/sqrt(n)

converges to an independent Gaussian plus (eta/sqrt(2))(T^2-1), which has exponential rather than Gaussian upper tails when eta is nonzero. A uniform Gaussian-scale Hanson--Wright bound for the feature-space operator P0/sqrt(n) would contradict that limit. This example and the bounded-cosine example therefore certify different, complementary logical limitations.

## 22. Explicit invariant coefficients in the solvable conditional-Gaussian class

Suppose, with sufficient uniform inverse moments and a controlled reciprocal remainder,

    B=T e+s_d(T)H0,
    s_d(T)^2=1+a T/sqrt(d)+f_d(T)/d+smaller terms,
    ET=0, ET^2=1, E f_d=0,
    sqrt(d) ET^3->lambda_3, ET^4->gamma.

The expansion is an assumption about this conditional-Gaussian family, not about a general angular measurement model. Let

    g_4=lim d*cum(T,T,<B,A>,<B,C>)/Tr(AC)
       =a lambda_3+lim E[T^2 f_d(T)].

Expanding the exact weighted-variance functional gives

    nu=1+[(gamma-1)a^2-g_4]/d+o(1/d),
    Var(psi)->gamma-1.

Consequently

    b=(kappa/2)[g_4-(gamma-1)a^2],
    variance=sigma^2+kappa^2(gamma-3).

This is a computed response coefficient for a mixed-fourth invariant and the square of a mixed-third invariant in a class that is exactly reducible to one scalar norm. It is not an exhaustive diagram formula for the actual rank-one model.

Checks:

* Chi-square radial proxy: a=2sqrt(2), lambda_3=2sqrt(2), gamma=3, g_4=12; hence b=-2*kappa.
* Bounded-cosine family: a=0, gamma=3, g_4=2eta; hence b=kappa*eta.
* If the conditional-variance perturbation is nonlinear already at order d^-1/2, higher mixed trace cumulants may enter the weighted-variance expansion at the same scale. One cannot replace that assumption by mere covariance matching.

For the actual angular comparison, the remaining coefficient must be evaluated with the KKT/Stein response weights. Inserting the actual raw cumulants into the displayed conditional-Gaussian formula would silently assume away the problem.

### 22.1 Fully explicit sufficient hypotheses, with no unspecified remainder

The following stronger formulation covers both the actual chi-square radial proxy and the bounded-even counterexample. Assume exactly

    s_d(T)^2=1+a_d T/sqrt(d)+f_d(T)/d>0,
    a_d->a,
    ET=0, ET^2=1, E f_d=0,
    sqrt(d) ET^3->lambda_3, ET^4->gamma,
    E[T^2 f_d(T)]->f4,
    sup_d E[|T|^32+|f_d(T)|^16+s_d(T)^(-16)]<infinity.

Let h=s^2-1. The exact reciprocal identity is

    s^-2=1-h+h^2-h^3/s^2.

For j=0,1,2, Hölder with exponents 4,4,2 gives

    E[|T|^j |h|^3/s^2]
       <=(E|T|^(4j))^(1/4)
          (E|h|^12)^(1/4)(E s^-4)^(1/2)
       =O(d^-3/2).

Consequently, with w=s^-2,

    Ew=1+a_d^2/d+O(d^-3/2),
    E(Tw)=-a_d/sqrt(d)-E(T f_d)/d+O(d^-3/2),
    E(T^2w)=1+[a^2 gamma-a lambda_3-f4]/d+o(1/d).

The squared weighted-mean correction is [E(Tw)]^2/Ew=a^2/d+o(1/d). Thus

    nu=1+[(gamma-1)a^2-g4]/d+o(1/d),
    g4=a lambda_3+f4.

Moreover w-1=-h/s^2 and another Hölder bound, using T^16,h^8,s^-8, gives

    E[T^4(w-1)^2]=O(1/d).

The weighted center r=E(Tw)/Ew is O(d^-1/2), so psi-(T^2-1)->0 in L2 and Var(psi)->gamma-1. Uniform third moments of (w,wT,wT^2) follow, for example, from Cauchy--Schwarz using T^12 and s^-12. This verifies the weighted-capacity CLT hypotheses explicitly.

For the chi-square radial proxy the exact choices are

    a_d=2sqrt(2)/(1+2/d),
    f_d(T)=2(T^2-1)/(1+2/d).

Standardized chi-square moments are uniformly bounded at every fixed order, and the inverse-radius formula verifies the displayed inverse moments for all sufficiently large d. Here lambda_3=2sqrt(2), gamma=3, f4=4, and g4=12. For the bounded-cosine family, take a_d=0 and f_d(T)=2eta[1-sqrt(e)cos T].

## 23. Exact independent-sphere variance for the width defect

For a fixed trace-d X, put x=X-I, t2=Tr x^2, and t4=Tr x^4. Then

    D_u(X)=(d+2)[u^T x^2u-(u^T x u)^2]-t2.

The exact second moment is

    Var[D_u(X)]
      =2[d(d+2)^2 t4-(d^2-12)t2^2]/[d(d+4)(d+6)].

It follows by combining

    E(u^T x^2u)^2=(t2^2+2t4)/[d(d+2)],
    E[(u^T x^2u)(u^T x u)^2]
       =(2t2^2+8t4)/[d(d+2)(d+4)],
    E(u^T x u)^4
       =(12t2^2+48t4)/[d(d+2)(d+4)(d+6)].

In particular Var D=2(t4-t2^2/d)+lower-order terms. For bounded operator norm it is O(d), and this explains the square-root-d scale in the weighted leave-one-out criterion.

The additional exact correlation

    E[(u^T x u)^2 D_u(X)]
      =8[d(d+2)t4-2(d+3)t2^2]/[d(d+2)(d+4)(d+6)]

is O(1/d) for bounded operator norm. It can be used to test a simplified cavity approximation in which the dual weight is proportional to the held-out quadratic residual. It does not justify replacing the actual adaptive cavity denominator by a constant.

## 24. Verification log and a geometric coupling diagnostic

The retained-intercept KKT Hessian was checked against an independently reoptimized finite difference at d=3,m=4,lambda=.7,mu=.2,beta=3 with NumPy random seed 12082028. The deterministic row-direction analytic Hessian was 0.05056194265788951. Centered second differences at step sizes 0.001,0.0005,0.0002 gave 0.0505619383445,0.0505619412450,0.0505619421332. The corresponding analytic gradient -0.0013264547727 agreed with -0.0013264550871 at the smallest step. This checks signs and the nuisance-level factor, not the critical asymptotics.

In the bounded-cosine counterexample, use the same T_i,H_i^0 to couple B_i with G_i=T_i e+H_i^0. Because sup|s-1|=O(1/d), the m-by-p feature matrices differ by O_P(1) in operator norm. Their Gaussian contrast matrix has smallest singular value Theta_P(d). The contrast-span projectors therefore differ by O_P(1/d) in operator norm: a unit vector B^Tz in the first row span has ||z||=O(1/d), and its distance from the second row span is at most ||B-G||||z||. Apply the same argument in reverse. Yet their critical probability profiles differ by a nonvanishing amount. Even this small, explicit coupled Grassmannian distance is not enough to transfer the order-d center without a calibrated response estimate.

## 25. Exact scaling and translation identities for auditing response calculations

These are deterministic identities for every data array. They provide non-asymptotic checks of any proposed graph/resolvent expansion.

Write e=I/sqrt(d) and scale only the trace coordinates:

    B_i^(a)=P0 B_i+a<B_i,e>e,  a>0.

Its trace-d affine feasible set is the image of the original feasible set under X->I+a(X-I). Consequently

    tau(B^(a))=1-a+a tau(B).

For the smooth value there is a corresponding exact parameter identity:

    V_(lambda,mu,beta)(B^(a))
       =1-a+a V_(lambda/a,a*mu,a*beta)(B).

To prove it, substitute X=I+a(Y-I), z=a*zeta, and use

    s_beta(I+a(Y-I))=1-a+a s_(a*beta)(Y).

At a=1, differentiation gives

    sum_i <B_i,e> D_i V[e]
      =-1+V-lambda partial_lambda V
          +mu partial_mu V+beta partial_beta V.

The envelope terms are

    partial_lambda V=||y||2^2/2,
    partial_mu V=-||X-I||F^2/2,
    beta partial_beta V=H(rho)/beta,

where H(rho)=-Tr rho log rho. The same formula follows directly from KKT, since the left side is -sum_i y_i <B_i,I>.

Two other exact identities are:

1. Common translation B_i->B_i+A is absorbed by the nuisance common level, so sum_i D_i V[A]=0 for every symmetric A.
2. Global scaling B_i->a B_i changes lambda to lambda/a^2. Thus sum_i D_i V[B_i]=-lambda||y||2^2.

For the exact hard margin, global scaling leaves tau unchanged. Trace-axis scaling by 1+c/d changes kappa*d*tau by -kappa*c+kappa*c*tau, so for any model already known to have tau=o_P(1), its critical drift under this deformation is calibrated without a universality argument.

## 26. Audit of the geometry agent's bounded Gaussian witness theorem

This result is due to the geometry agent's concurrent analysis; it was independently checked here. Let L>3pi/2 and define the closed convex cone

    K_L={X PSD: X <= (L/d)(Tr X) I}.

For canonical GOE H, the PSD projection H+ belongs to K_L with exponentially high probability. Indeed lambda_max(H)/sqrt(d)->sqrt(2), whereas Tr H+/d^(3/2)->2sqrt(2)/(3pi); their ratio gives the limiting normalized upper edge 3pi/2. Gaussian concentration provides the required exponentially small exceptional event.

If t=c/d, the optimizer X_t in the trace-deformed PSD projection problem differs from H+ in Frobenius norm by O(1) on ||H||F=O(d). Thus its operator norm changes by O(1), its trace by O(sqrt(d)), and it too belongs to K_L with exponentially high probability. On this event the projection energies for (Id+tP_I)PSD and (Id+tP_I)K_L agree exactly. Exceptional-event bounds and Gaussian moments make their normalized energy differences negligible in L2. The deformed K_L cones therefore have the same intrinsic-volume variance and critical Haar profile as the full PSD cone.

For the Gaussian traceless capacity construction, let r_L be the capacity restricted to I+x in K_L, and r the unrestricted capacity. Then r_L<=r. Applying the just-proved deformed cone profiles and the same independent chi-square deconvolution gives identical continuous limiting laws for the normalized squared capacities. A general monotone-coupling lemma says that ordered random variables with identical continuous marginal limits differ by o_P(1): discretize a compact interval, bound crossing probabilities by differences of CDFs, and use tightness. Hence the normalized capacity gap vanishes.

To obtain an actual bounded near-optimal witness, choose 3pi/2<L1<L0. A cap-L1 capacity witness Y produces

    X=I+[sqrt(S)/r_L1](Y-I).

This X satisfies the desired affine constraints and has minimum eigenvalue at least 1-sqrt(S)/r_L1. Since sqrt(S)/r_L1->1, its operator norm is at most L0 with probability tending to one. The spectral margin differs from the unrestricted optimum by o_P(1/d).

This proves existence of bounded, critically accurate witnesses at Gaussian-angular proxy endpoints. It does not identify the optimizer selected by the unregularized max-margin problem or by V, does not prove dual flatness, and does not transfer the result to actual rank-one directions. Those distinctions matter in the width criterion.

## 27. Focused continuation: global integrability without a random conditioning hypothesis

This continuation began at 16:11 UTC on 8 December 2026. The following bound strengthens the earlier fixed-d estimate. On Tr X=d, Jensen's inequality for exp gives

    smin_beta(X)<=smin_beta(I)=1-log(d)/beta.

Evaluate V at I and the optimal common level, then compare to its optimizer X*=I+x*. With r*=P A X* and r0=P A I, one obtains the EXACT deterministic inequality

    mu||x*||F^2+lambda^-1||r*||2^2
       <=lambda^-1||r0||2^2.

There is no log(d)/beta term in this strengthened estimate. It holds for every array, whether or not the measurement map has full row rank. The eliminated common level is z*=-<bar B,X*>, so it too has a polynomial bound in the data.

The reduced KKT Hessian is

    J^-1=-D^2 smin_beta(X*)+mu I+lambda^-1 Btilde^T Btilde >=mu I,

and hence J<=mu^-1 I deterministically. Before eliminating the common level, the block inverse has operator norm at most

    mu^-1(1+||bar b||F^2)+lambda/m.

Every fixed-order derivative of the log-partition function is bounded by C_k beta^(k-1) times the product of the direction norms. One proof uses the Duhamel formula for derivatives of Tr exp and Schatten Hölder on each simplex integral; differentiating the logarithm yields a finite sum over partitions. Repeated implicit differentiation of the KKT equations therefore gives polynomial bounds in the data for every fixed-order derivative of V. The coefficients depend on d,m,lambda,mu,beta, and no dimension-uniform conditioning statement is claimed in this argument.

For the actual path, the data are polynomially bounded functions of Gaussian radii, bounded angular matrices, and independent Gaussian matrices. They have every fixed polynomial moment. Also sqrt(theta),sqrt(1-theta)<=1. Thus the needed fixed-d integrability and theta-uniform domination hold automatically for V, exp(it*kappa*d*V), and their fixed-order data derivatives. Gaussian and spherical integration by parts, and the characteristic-function differential identity, are justified by cutoff approximation and dominated convergence.

This settles well-definedness of the exact identities. It does not permit an asymptotic bad-event contribution to be dropped merely because that event has probability o(1). Such a step requires a rate matched to the derivative bound, uniform integrability, or an explicit localization argument.

## 28. What simultaneous conjugation does and does not cancel

Let F be invariant under simultaneous orthogonal conjugation of all feature rows. For a fixed skew-symmetric K, the first Ward identity is

    sum_i D_i F[[K,B_i]]=0.

Differentiating the same common rotation twice gives

    sum_{i,j} D_ij^2 F[[K,B_i],[K,B_j]]
      +sum_i D_i F[[K,[K,B_i]]]=0.

For V the first identity is already contained in KKT. Indeed D_i V=-y_i X, and the full stationarity equation has

    sum_i y_i B_i = rho-mu(X-I)-nu I

for a scalar trace multiplier nu. Its right side commutes with X, so the sum of commutators vanishes exactly. This is a useful algebraic consistency check, but it is not an additional independent equation for the critical center.

Take K_ab=E_ab-E_ba, a<b. On traceless symmetric matrices,

    sum_(a<b) [K_ab,[K_ab,B]]=-2d B.

For an angular quadratic feature U, also

    sum_(a<b) [K_ab,U] tensor [K_ab,U]=2d S_U.

At the actual angular endpoint these identities relate the aggregate tangent Hessian trace to the bulk Euler derivative and cross-row Hessian contractions. However the expectation of each cross-row contraction is already zero: for i!=j, integrate the i-th rotation generator against its independent conjugation-invariant row law. Thus the averaged second Ward identity recovers the existing integration-by-parts relation rather than producing a new signed numerical coefficient.

Choosing K adaptively from the optimizer does not avoid this conclusion for free. The divergence and derivative terms of the adaptive K must then be included; those terms contain precisely additional optimizer response information.

### Exact aggregate Euler reduction

There is nevertheless a useful exact scalar reduction. For ANY array, KKT gives

    E_bulk(V):=sum_i <P0 B_i,D_i V>
       =1-Tr(rho X)+mu||x||F^2.

Using smin_beta(X)=Tr(rho X)-H(rho)/beta and the definition of V,

    E_bulk(V)
      =1-V+(mu/2)||x||F^2-(lambda/2)||y||2^2-H(rho)/beta.

The proved coarse path bounds ||x||F=O_P(d^(3/2)), ||y||2=O_P(d^-1), together with H(rho)<=log d, imply

    d sup_theta |E_bulk(V_theta)-(1-V_theta)| ->0 in probability.

Expectation-level use of this last approximation still requires appropriate integrability/localization.

Define

    L_s(V)=sum_i s_i^2 Delta_(i,0) V,
    G_s(V)=sum_i s_i^2 ||D_(i,0)V||F^2.

For every theta>0, Gaussian and spherical integration by parts give

    partial_theta E V_theta
       =(1/(2theta)) E[E_bulk(V_theta)-L_s(V_theta)].

For Z=kappa*d*V and a Fourier frequency q,

    partial_theta E exp(iqZ)
      =(iq*kappa*d/(2theta))
          E[exp(iqZ)(E_bulk(V)-L_s(V))]
       +(q^2*kappa^2*d^2/(2theta))
          E[exp(iqZ)G_s(V)].

To verify it, write W_i=sqrt(theta)U_i+sqrt(1-theta)H_i. The expected bulk Euler derivative of a general observable F equals

    theta E sum_i s_i^2 S_Ui:D_i^2F
      +(1-theta)E sum_i s_i^2 Delta_i F.

Subtract the last Gaussian Laplacian sum and divide by 2theta. The displayed identities follow by the chain rule.

These formulas replace explicit tangent contractions by two isotropic scalar quantities. Their KKT form is also explicit. Set

    omega=sum_i s_i^2,
    A_r=sum_i s_i^2 r_i^2,
    b_r=sum_i s_i^2 r_i btilde_i,
    C_s=sum_i s_i^2 btilde_i tensor btilde_i.

Then

    L_s(V)=-(1-1/m)omega||x||F^2/lambda
      +lambda^-2[A_r Tr J+2<J b_r,x>+||x||F^2 Tr(J C_s)],
    G_s(V)=lambda^-2 A_r ||x||F^2.

The remaining mean-drift question can therefore be expressed as computing L_s(V) relative to 1-V to accuracy 1/d. The full characteristic-function question also needs G_s and their correlations with V. There is no established cancellation at that accuracy yet.

### Why the OU rewriting does not itself determine the center

With theta=exp(-2t), the last identity is the ordinary Gaussian Ornstein--Uhlenbeck generator identity on the bulk feature coordinates; the apparent 1/theta disappears. This is an algebraic reformulation, not a universality theorem. For example, even in one scalar dimension,

    X_theta=sqrt(theta)U+sqrt(1-theta)G

has characteristic function

    phi_theta(q)=exp(-(1-theta)q^2/2) phi_U(sqrt(theta)q).

For every centered variance-one U it has the same Gaussian limit at theta=0, while its endpoint law can be arbitrary. The universal differential equation

    2theta partial_theta phi=q partial_q phi+q^2 phi

does not recover the missing endpoint law from that singular boundary value alone. A quantitative response or entrance estimate must still be proved. This prevents the aggregate Euler reduction from being mistaken for a completed angular comparison.

## 29. A weaker interpolation target: affine drift and a sign law

The earlier deterministic-drift closure is sufficient but stronger than necessary for the feasibility probability. Retain the exact original fields b_field,c_field and the identity

    partial_theta E h(Z_theta)
      =E[h'(Z_theta)b_field+(1/2)h''(Z_theta)c_field].

Let a_d(theta),ell_d(theta),c_d(theta) be deterministic REAL integrable functions. Think of a_d as an affine drift slope and ell_d as its intercept. A convenient sufficient boundedness assumption is

    sup_d int_0^1 (|a_d|+|ell_d|+|c_d|) dtheta <infinity.

Define

    r_d(theta)=exp[-int_0^theta a_d(u)du],
    B_d(theta)=int_0^theta r_d(u)ell_d(u)du,
    C_d(theta)=int_0^theta r_d(u)^2 c_d(u)du.

In particular r_d is uniformly bounded above and bounded away from zero. Assume B_d(1)->B_star, C_d(1)->C_star, with sigma^2+C_star>0. For every fixed real q, assume the errors along the MOVING Fourier frequency q r_d(theta) satisfy

    int_0^1 |E[exp(iq r_d(theta) Z_theta)
        (b_field-a_d(theta)Z_theta-ell_d(theta))]| dtheta ->0,

    int_0^1 |E[exp(iq r_d(theta) Z_theta)
        (c_field-c_d(theta))]| dtheta ->0.

These assumptions do not require pointwise concentration of either field. They can be weakened further to convergence of the combined Fourier residual, but the separated version is easy to audit.

Set Y_theta=r_d(theta)Z_theta-B_d(theta). Differentiating its characteristic function includes the explicit theta derivative of r_d and B_d. The affine drift cancels exactly. The result is

    partial_theta E exp(iqY_theta)
      =-(q^2/2) r_d(theta)^2 c_d(theta)
          E exp(iqY_theta)+an integrated o(1) error.

Variation of constants and the solved initial proxy give

    Y_1 => Normal(alpha-2kappa, sigma^2+C_star).

Since r_d(1)>0,

    {Z_1>=0}={Y_1+B_d(1)>=0}.

The value bridge and continuity of the limiting distribution therefore prove the sign law

    P{actual fit}
       ->Phi((alpha-2kappa+B_star)/sqrt(sigma^2+C_star)).

This sign conclusion does NOT require r_d(1) to converge. If it does converge to r_star>0, the stronger raw-margin CLT is

    kappa*d*tau_actual
       =>Normal((alpha-2kappa+B_star)/r_star,
                  (sigma^2+C_star)/r_star^2).

Thus a positive final calibration of the margin is irrelevant to feasibility. The probability conjecture can hold without proving that the raw trace-d margin has exactly the Gaussian reference normalization. For the blog's proposed sign profile, sufficient weighted limits are B_star=2kappa,C_star=0, regardless of r_star.

What remains open is to establish this affine closure, calculate its coefficients, and determine their dependence on alpha. An affine drift is an allowed research target, not an established description of the actual optimizer response.

## 30. Exact fixed-endpoint Gaussian OU/Stein fields

This provides a second alternative research target that avoids uniform interpolation response estimates. It uses only the actual Gaussian point data, while still retaining the signed regularized margin and its already-proved endpoint bridge.

For Q_i=(g_i g_i^T-I)/sqrt(2), define the exact full-feature Stein kernel

    T_i(A,C)=g_i^T(A circle C)g_i,
    A circle C=(AC+CA)/2.

Gaussian integration by parts gives E[<Q_i,A> f(Q)]=E[T_i(A,D_i f)]. Equivalently, the standard Gaussian OU generator on all point coordinates, divided by two, acts on a feature observable F as

    L F =sum_i T_i:D_i^2F-sum_i<Q_i,D_iF>.

Its carré du champ is Gamma(F)=sum_i T_i(D_iF,D_iF). Here derivatives are in the FULL symmetric row coordinates, not only traceless coordinates.

For V, global row scaling gives sum_i<Q_i,D_iV>=-lambda||y||2^2, and D_iV=-y_i X. Consequently, for Z=kappa*d*V, define

    A_d=L Z
       =kappa*d[sum_i T_i:D_i^2V+lambda||y||2^2],

    C_d=Gamma(Z)
       =(kappa*d)^2 sum_i y_i^2 g_i^T X^2 g_i >=0.

For every sufficiently regular scalar h with the integrability supplied by Section 27,

    E[h'(Z) A_d+h''(Z) C_d]=0.

This is an exact stationarity identity, not an asymptotic approximation.

### Full KKT formula for the endpoint drift

For a full symmetric perturbation A of row i, put

    M_i(A)=r_i P0 A+<A,X>btilde_i.

Then

    D_i^2V=-(1-1/m)X tensor X/lambda
              +lambda^-2 M_i^* J M_i.

Let

    z_i=g_i^T X^2 g_i,
    v_i=P0[(g_i g_i^T X+X g_i g_i^T)/2],
    ell_i=lambda^-1<btilde_i,J btilde_i>.

Contraction gives

    T_i:D_i^2V
      =-[(1-1/m)-ell_i]z_i/lambda
       +(2r_i/lambda^2)<J btilde_i,v_i>
       +(r_i^2/lambda^2)Tr[J(P0 T_i P0)].

Together with C_d above, these are explicit fixed-endpoint resolvent observables. No differentiation through an iteration of growing depth is required.

## 31. Complete sufficient normal-approximation theorem for the endpoint fields

Let Z_d,A_d,C_d be the actual fixed-endpoint fields of Section 30. Let a_d>0, m_d in R, and v_d>0 be deterministic. Suppose

    m_d->m,
    v_d->v>0,
    E|A_d+a_d(Z_d-m_d)|/a_d ->0,
    E|C_d-a_d v_d|/a_d ->0.

Then Z_d converges to Normal(m,v), in fact in Wasserstein distance of order one. The normalization a_d need not converge; the errors are normalized by it. Since v_d converges to a positive number, the Gaussian Stein-solution constants are uniform.

Proof: for a one-Lipschitz test h, let f solve

    v_d f'(z)-(z-m_d)f(z)
       =h(z)-E h(Normal(m_d,v_d)).

For one-Lipschitz h one may take

    f(z)=-int_0^infinity exp(-t)
          E h'(m_d+exp(-t)(z-m_d)
                 +sqrt[v_d(1-exp(-2t))]N) dt,

where N is standard normal and the derivative of h exists almost everywhere. Smooth approximation justifies this formula for arbitrary Lipschitz h. It gives ||f||infinity<=1. Gaussian integration by parts inside the integral gives ||f'||infinity<=sqrt[2/(pi v_d)], since int_0^infinity exp(-2t)/sqrt(1-exp(-2t))dt=1. Thus the Stein constants are explicit and uniform when v_d is bounded away from zero. Apply the stationarity identity to an antiderivative of f, justified by cutoff approximation. Subtracting the exact identity E[A_d f(Z_d)+C_d f'(Z_d)]=0 yields

    |E h(Z_d)-E h(Normal(m_d,v_d))|
       <=||f||infinity E|A_d+a_d(Z_d-m_d)|/a_d
         +||f'||infinity E|C_d-a_d v_d|/a_d.

The right side tends to zero uniformly over one-Lipschitz h. The endpoint value bridge then gives the same weak law for kappa*d*tau_actual and the fitting probability tends to Phi(m/sqrt(v)).

The theorem explicitly leaves m_d and v_d to be computed. If their limits have the form m=ell(alpha+b), v=ell^2 s^2 with ell>0, then the sign profile is Phi((alpha+b)/s); the positive margin calibration ell cancels.

### A weaker Fourier form, if L1 field approximation is too strong

For every fixed T>0 it is enough that

    int_(-T)^T |E[exp(itZ_d)
       {A_d+a_d(Z_d-m_d)+it(C_d-a_d v_d)}]| dt /a_d ->0,

with m_d->m and v_d->v>0. This combined residual allows cancellations that the two separate L1 conditions prohibit. The characteristic-function identity gives the first-order ODE

    phi_d'(t)=(i m_d-v_d t)phi_d(t)
       +(i/a_d)E[exp(itZ_d)
           {A_d+a_d(Z_d-m_d)+it(C_d-a_d v_d)}].

Variation of constants, phi_d(0)=1, and the integrated error give the Gaussian characteristic function. This proves weak convergence and the sign law, without claiming convergence of means.

Both versions are CONDITIONAL theorems. They replace a pathwise comparison by a fixed-endpoint response calculation; they do not prove that the drift is affine, that the carré du champ concentrates, or that the center has a particular value. The stationarity equation alone holds for every sufficiently smooth function of Gaussian data and therefore cannot establish Gaussianity without one of these new estimates.

## 32. Endpoint second-chaos calibration: why the OU slope is not prescribed

The exact hard trace-gauge margin tau(g_1,...,g_m) is unchanged under common positive scaling of all Gaussian point vectors. It is also invariant under each individual row sign, row permutations, and a simultaneous O(d) rotation. Suppose tau belongs to L2 of the Gaussian point data. Orthogonal projection onto the degree-two Gaussian chaos respects all these symmetries. Individual row signs eliminate all cross-row quadratic monomials; O(d) makes each within-row quadratic form a scalar multiple of ||g_i||2^2-d; and row permutations force the same scalar for every row. Consequently its second-chaos projection must be proportional to

    R_tot-md,   R_tot=sum_i ||g_i||2^2.

But a degree-zero homogeneous function of the full Gaussian array is a function only of its direction, which is independent of R_tot. Therefore

    E[(R_tot-md)tau]=0,
    Proj_(chaos 2) tau=0.

The L2 hypothesis is stated explicitly: this symmetry argument does not prove an inverse-moment bound for the hard margin. Odd total chaos also vanishes by the sign symmetries. Thus the first possible nonconstant chaos of the hard margin has degree at least four. If tau additionally belongs to the Gaussian Sobolev domain of the Dirichlet form, the OU/2 spectral decomposition gives the optional consequence

    E Gamma(tau)>=2 Var(tau).

This is only a calibration constraint; it does not prove concentration, a Gaussian limit, or a specific regression coefficient.

For the regularized V all moments needed below do exist by Section 27, and the corresponding radial identity is exact. Under a common point scaling g_i->c g_i,

    d/dc Q_i(c)|_(c=1)=2Q_i+sqrt(2)I.

Use common-feature-translation invariance, sum_i D_iV[I]=0, and global feature scaling, sum_i<Q_i,D_iV>=-lambda||y||2^2. Gaussian integration by parts then gives

    E[(R_tot-md)V]
       =E sum_i g_i dot grad_(g_i)V
       =-2lambda E||y||2^2.

In particular, symmetry identifies the full degree-two projection of V as

    Proj_(chaos 2)V
       =-[lambda E||y||2^2/(md)](R_tot-md).

Its squared L2 norm is 2lambda^2(E||y||2^2)^2/(md). The second chaos is controlled by a residual moment, not by a universal prescribed OU slope. No asymptotic estimate for that moment is asserted from a high-probability bound alone. In particular, the coefficient a_d in Section 31 must be chosen or estimated from the actual endpoint response; setting it to 1 merely because Q lies in Gaussian chaos two is not justified for the nonlinear margin.

## 33. Exact endpoint Dirichlet lower bound

The smooth actual-endpoint proxy gives a quantitative version of the preceding calibration. Let Z=kappa*d*V and C_d=Gamma(Z) as in Section 30. The polynomial derivative growth established in Section 27 places Z in the Gaussian Dirichlet domain (indeed in the domain of the OU generator) at every fixed d. If Proj_k is orthogonal projection onto total Gaussian chaos k, the OU/2 normalization gives

    E C_d=sum_(k>=1) (k/2)||Proj_k Z||L2^2.

Each individual row sign leaves V invariant, so in particular every odd total chaos vanishes. Therefore the exact identity is

    E C_d
      =2 Var(Z)-||Proj_2 Z||L2^2
       +sum_(even k>=6) (k/2-2)||Proj_k Z||L2^2.

In particular,

    E C_d >= 2 Var(Z)-[2 kappa^2 d lambda^2/m](E||y||2^2)^2.

Here the bracketed subtraction is EXACTLY ||Proj_2 Z||L2^2, by Section 32. No high-dimensional limit, inverse-Gram estimate, or flatness hypothesis is needed for this inequality.

Equivalently, stationarity with h(z)=z and h(z)=z^2/2 gives E A_d=0 and E C_d=-Cov(Z,A_d). Whenever Var(Z)>0, the best L2 affine regression A_d approximately -a_eff(Z-EZ) therefore has the exact slope

    a_eff=E C_d/Var(Z)
       >=2-||Proj_2 Z||L2^2/Var(Z).

This identifies a deterministic finite-d diagnostic without assuming that the regression residual is small.

### Conditional diagnostic for an endpoint OU regression coefficient

Suppose along a sequence that

    Var(Z_d)->v>0,
    ||Proj_2 Z_d||L2^2->0,
    v_d->v,
    E|C_d-a_d v_d|/a_d->0,
    a_d>0.

Then E C_d=a_d(v_d+o(1)), and the exact inequality implies

    liminf_d a_d >= 2.

This conclusion also allows a_d to diverge; no finite limit is asserted. The variance convergence is a separate hypothesis. The W1 Gaussian approximation in Section 31, by itself, does not imply it: one needs, for example, uniform integrability of Z_d^2 in addition to that weak limit. Likewise, the high-probability dual bounds do not by themselves prove that the displayed residual expectation makes the second chaos vanish.

Thus a guessed coefficient a_d=1 is incompatible with the stated nondegenerate variance and response-concentration hypotheses once second chaos is negligible. The inequality does not prove those hypotheses, identify the correct coefficient, or establish the center or CLT. If all those hypotheses hold and a_d->2, the exact identity additionally forces the weighted sum of chaos orders six and higher to vanish; that is a necessary diagnostic, not a premise to impose without proof.

## 34. Uniform robust nuclear/Frobenius inequality along the whole angular path

The proof below specializes the established small-ball/symmetrization method; no novelty claim is made for that general method. A primary reference is Shahar Mendelson, "Learning without concentration," COLT 2014, PMLR 35:25-39, https://proceedings.mlr.press/v35/mendelson14.html (also arXiv:1401.0304). The path-specific scalar moment and Rademacher calculations, and the consequences recorded here, are proved explicitly below.

There are universal constants C_1,C_2,c>0 and a universal integer m_0 such that, for d>=2 and m>=max(d,m_0), the following holds with probability at least 1-exp(-c m). Simultaneously for every theta in [0,1], X in Sym_d, and q in R,

    sqrt(||X||F^2+q^2)
      <= C_1 sqrt(d/m)||X||_*
       + C_2 [m^-1 sum_i (<B_i(theta),X>-q)^2]^(1/2).

The path is the coupled path used throughout these notes:

    B_i(theta)=T_i e+sqrt(theta)Q_i^0
                   +sqrt(1-theta)s_i H_i^0,
    Q_i=(g_i g_i^T-I)/sqrt(2), Q_i^0=P0 Q_i,
    T_i=(||g_i||^2-d)/sqrt(2d),
    s_i=||g_i||^2/sqrt[d(d+2)].

The underlying pairs (g_i,H_i^0) are independent over rows, with independent Gaussian angular proxies H_i^0. In particular the same high-probability event covers both endpoints and all intermediate parameters. The constants are not optimized; no useful small-dimensional numerical values are asserted.

### Step 1: a uniform scalar small-ball bound

Write X=a e+A with A traceless. The row probe

    F_(theta,X,q)=<B_i(theta),X>-q

has mean -q and second moment exactly ||X||F^2+q^2. It is a polynomial of Gaussian degree at most three, so a dimension-free fourth-moment bound follows from hypercontractivity. Here is a direct bound that avoids needing that result as an input.

The quadratic component is <Q_i,Y>, where Y=a e+sqrt(theta)A. Its fourth moment is

    3||Y||F^4+12 Tr(Y^4)<=15||Y||F^4.

The Gaussian component has conditional variance s_i^2||A||F^2 and fourth moment 3 E s_i^4 ||A||F^4. Exactly

    E s_i^2=1,
    E s_i^4=(d+4)(d+6)/[d(d+2)]<=6  (d>=2).

Minkowski followed by Cauchy--Schwarz gives

    ||F_(theta,X,q)||L4
      <=15^(1/4)sqrt(a^2+theta||A||F^2)
         +18^(1/4)sqrt(1-theta)||A||F+|q|
      <=sqrt(sqrt(15)+sqrt(18)+1)
                    sqrt(||X||F^2+q^2).

Consequently E F^4<=84(E F^2)^2 uniformly in theta,d,X,q. On the normalization ||X||F^2+q^2=1, Paley--Zygmund applied to F^2 yields

    P{|F|>=1/sqrt(2)}>=q_0,  q_0=1/336.

Set u=1/(2sqrt(2)). Let psi(t) be zero for |t|<=u, linear from zero to one on u<=|t|<=2u, and one for |t|>=2u. Then psi is 1/u-Lipschitz, psi(0)=0, 0<=psi<=1, E psi(F)>=q_0, and F^2>=u^2 psi(F).

### Step 2: the uniform Rademacher operator bound

For independent Rademacher signs epsilon_i,

    E sup_theta ||m^-1 sum_i epsilon_i B_i(theta)||op
       <=C[sqrt(d/m)+d/m]
       <=C' sqrt(d/m)  (m>=d).

To prove it, split the path into its three displayed components and bound the supremum by the sum of their norms. The trace component has expectation at most 1/sqrt(md). For the centered quadratic component, a fixed unit-vector quadratic form is a signed sum of independent centered chi-square variables. Their moment-generating functions give a sub-exponential Bernstein bound uniformly in the signs. A 1/4-net of the d-dimensional sphere, of size at most 9^d, then gives

    E ||sum_i epsilon_i Q_i||op<=C(sqrt(md)+d).

Removing its trace adds at most sqrt(m/d). Finally, conditional on the radii and signs, sum_i epsilon_i s_i H_i^0 is a traceless Frobenius Gaussian with scalar variance sum_i s_i^2. Its conditional expected operator norm is at most C sqrt(d)*sqrt(sum_i s_i^2). Jensen and E s_i^2=1 give C sqrt(md). These bounds prove the claim. No MP theorem or inverse-Gram estimate is used.

### Step 3: the uniform cutoff estimate

For a deterministic R>0 let the normalized class contain every theta and every pair (X,q) with ||X||F^2+q^2=1 and ||X||_*<=R. Nuclear/operator duality and |q|<=1 show that its expected linear Rademacher complexity is at most

    C' R sqrt(d/m)+m^-1/2.

Symmetrization and the Lipschitz contraction inequality bound the expected supremum of the absolute empirical-minus-population cutoff averages by

    (4/u)[C' R sqrt(d/m)+m^-1/2].

Choose R=gamma sqrt(m/d), where gamma>0 is a sufficiently small universal constant, and then choose m_0 sufficiently large. The last display is at most q_0/4. Changing one independent row (g_i,H_i^0) changes the supremum deviation by at most 1/m. Bounded differences therefore imply that, outside an event of probability at most exp(-m q_0^2/8), every member of the class satisfies

    m^-1 sum_i psi(F_i)>=q_0/2,
    [m^-1 sum_i F_i^2]^(1/2)>=u sqrt(q_0/2)=:a_0>0.

The parameter class is compact and the cutoff is continuous, so its supremum is measurable. Uncountably many theta values cause no additional union bound or loss.

For an arbitrary nonzero pair let L=sqrt(||X||F^2+q^2). If ||X||_*<=R L, apply the normalized class estimate to obtain L<=RMS/a_0. Otherwise L<||X||_*/R. Thus, more strongly, L is bounded by the maximum of these two quantities. Their sum gives the theorem with C_1=1/gamma and C_2=1/a_0. The zero pair is immediate.

### Consequences and scope

If m>=rho d^2 for fixed rho>0, a trace-d matrix with lambda_min(X)>=-M obeys ||X||_*<=d(1+2M). Therefore the same event gives

    ||X||F <= (C_1/sqrt(rho))(1+2M)sqrt(d)
                  +C_2 ||P A_(B(theta))X||2/sqrt(m).

This holds even for an adaptively chosen matrix, and M may be any nonnegative bound valid for that matrix. For an exact common-level feasible matrix the residual term is zero. Thus a bounded lower margin implies Frobenius flatness automatically. This does NOT prove that the lower margin is bounded, that the operator norm is bounded, that the selected dual density is flat, or that the KKT response is stable. It is a uniform robust nullspace-type statement, not unrestricted measurement conditioning: replacing ||X||_* by sqrt(d)||X||F would give a coefficient C_1*d/sqrt(m), which cannot be absorbed in the critical regime from this argument.

For the regularized optimizer, lambda_min(X)>=V, since V is its smooth minimum minus nonnegative penalties. Consequently its nuclear norm is at most d(1+2V_-), and the same robust inequality applies using its actual residual. Any proposed bounded-margin corollary must state or prove the bound on V_-; it does not follow from this lemma alone.

## 35. A proved stronger ridge choice, using the uniform conditioning already available

Now take m/d^2->rho in (0,1/2) and combine Section 34 with the previously proved uniform path conditioning. The affine trace-d slice is nonempty for every theta on that event, and the right-inverse witness

    Y_theta=I-T_theta^dagger P A_(B(theta))I

satisfies sup_theta||Y_theta-I||F=O_P(sqrt(d)). Hence

    inf_theta tau_theta>=-O_P(sqrt(d)).

The hard margin is attained. Indeed, on a nonempty trace-d affine slice it is bounded above by 1, and any upper level set lambda_min(X)>=a has eigenvalues between a and d-(d-1)a. It is therefore compact, so a maximizing sequence above one fixed feasible level has a convergent subsequence. This argument also shows that all hard maximizers have the bounds used below; no particular measurable optimizer selection is required.

Every hard optimizer has nuclear norm at most d(1+2(tau_theta)_-)=O_P(d^(3/2)), uniformly over the path. Apply the exact-feasibility case of Section 34 to conclude

    sup_theta sup_(hard optimizers X_theta) ||X_theta||F=O_P(d).

Evaluating V at any such optimizer gives the improved lower bound

    V_theta>=tau_theta-log(d)/beta
                   -(mu/2)||X_theta-I||F^2.

The previous upper bound V_theta<=tau_theta+(lambda/2)||T_theta^dagger||op^2 is unchanged. Therefore

    beta=d^2, lambda=1, mu=d^-4

is a PROVED alternative ridge choice, with

    sup_theta |V_theta-tau_theta|=O_P(log(d)/d^2).

The older default mu=d^-5 remains valid. The alternative improves the deterministic inverse-KKT bound from J<=d^5 I to J<=d^4 I, but this still does not close the critical response estimates. It preserves the endpoint CLT transfer whenever a CLT is proved, and the actual-endpoint anti-concentration argument already in the main report transfers its sign to exact fitting without first assuming a CLT.

For completeness, the regularized optimizers themselves also satisfy sup_theta||X_theta||F=O_P(d) for either ridge choice. The last value bound gives inf_theta V_theta>=-O_P(sqrt(d)); their nuclear norm is thus O_P(d^(3/2)). The deterministic global comparison in Section 27 gives ||r_theta||<=||P A I||=O_P(d^(3/2)) uniformly, so its RMS is O_P(sqrt(d)). Apply the robust inequality once more. This consequence improves the coarse Frobenius bound but still stops short of the O_P(sqrt(d)) bound that would follow from a proved uniform O_P(1) lower margin.

The previously used sharper residual estimate also survives the stronger ridge: KKT gives T_theta^* y_theta=P0 rho_theta-mu(X_theta-I), and ||rho_theta||F<=1. Therefore sup_theta||y_theta||2<=sup_theta||T_theta^dagger||op[1+mu sup_theta||X_theta-I||F]=O_P(d^-1) for mu=d^-4 or d^-5. With lambda=1 this is the same estimate for ||r_theta||2. These remain high-probability bounds; no inverse-moment or expectation upgrade is implicit.

## 36. Quantifying the specific Gram exception and polynomial response moments

This section closes the earlier exceptional-event caveat for the SPECIFIC uniform measurement-conditioning event. It does not give inverse-Gram moments or permit arbitrary O_P events to be discarded in expectations.

### Polynomial response moments without any conditioning event

Assume m is of order d^2, lambda=1, and mu>=d^-5. Fix any finite moment order k. Write

    R=||P A I||2=sqrt(d)||P T_trace||2,
    M=sup_theta ||B(theta)||_(array Frobenius),
    W=sum_i s_i^2,
    S=sqrt(d)+mu^-1/2 R.

The trace column is fixed over theta. Elementary Gaussian and chi-square moments, Minkowski and Holder give

    ||R||Lk<=C_k d^(3/2),
    ||M||Lk<=C_k d^2,
    ||W||Lk<=C_k d^2,
    ||S||Lk<=C_k d^4.

For M, bound the path by the sum of its trace, quadratic, and weighted-Gaussian array norms. Each quadratic or weighted-Gaussian row has Frobenius Lk norm O_k(d), and there are O(d^2) rows. These arguments apply at every fixed higher moment order needed by Holder; no independence between the optimizer and rows is used.

The deterministic bound in Section 27 gives ||r_theta||<=R and ||X_theta||F<=S. Hence the full row-array gradient satisfies

    ||DV_theta||F<=R S.

For an arbitrary whole-array perturbation Delta=(Delta_i), set u=P(<Delta_i,X>)_i and btilde_i=P0(B_i-bar B). The linearized KKT forcing is

    w=P0 sum_i r_i Delta_i + sum_i u_i btilde_i.

It obeys ||u||<=S||Delta||_(array F) and ||w||<= (R+M S)||Delta||_(array F). The exact optimized-value Hessian is a negative direct residual term plus w^T J w, so

    ||D^2 V_theta||op <= S^2+mu^-1(R+M S)^2.

In particular, uniformly over theta,

    ||sup_theta||DV_theta||F||Lk=O_k(d^(11/2)),
    ||sup_theta||D^2V_theta||op||Lk=O_k(d^17).

These first-two-derivative bounds do not require a beta factor: positivity of the soft-min Hessian is sufficient for J<=mu^-1 I. The bound on V itself follows by comparison with I: |V| is bounded by a fixed constant plus log(d)/beta+R^2/2. For beta=d^2 it has polynomial moments as well.

The angular Stein kernel is PSD with trace n=p-1; consequently its defect from the identity has nuclear norm at most 2n=O(d^2) and operator norm O(d). The exact fields of Section 11 therefore obey

    sup_theta |b_field|
      <=C d^3 W sup_theta||D^2V_theta||op,
    sup_theta |c_field|
      <=C d^3 W [sup_theta||DV_theta||F]^2.

Holder gives fixed-k moment bounds O_k(d^22) and O_k(d^16), respectively. Thus

    E sup_theta (|b_field|+|c_field|)^2 <=C d^44

for all sufficiently large d; a looser d^60 budget is also valid. Fourier-weighted fields have the same bounds because the Fourier factor has modulus one. Derivatives of exp(it*kappa*d*V) of order at most two have polynomial moments uniformly for t in a compact interval by the ordinary chain rule.

For the actual-endpoint OU fields, Tr(T_i)=(d+1)||g_i||2^2/2 and ||T_i||op=||g_i||2^2. Since ||sum_i||g_i||2^2||Lk=O_k(d^3), the same O_k(d^22) and O_k(d^16) budgets apply to A_d and C_d. These are deliberately coarse estimates used only to control rare events, not to determine critical response limits.

### Gaussian concentration upgrades the qualitative uniform Gram bound

Let A_theta be the m-by-d(d-1)/2 off-diagonal measurement matrix from the previously proved uniform conditioning argument, and let

    f(g,H)=inf_(theta in [0,1]) sigma_min(A_theta).

That argument already gives some c_0>0 such that P{f>=c_0 d}->1 when m/d^2->rho<1/2. Fix a sufficiently large constant K and restrict the underlying Gaussian coordinates to the convex product of per-row balls

    D_K={||g_i||2<=K sqrt(d), ||H_i^0||F<=K d for every i}.

Gaussian norm tails and m=O(d^2) give P(D_K^c)<=exp(-c_K d) for large d. On D_K, the map from all Gaussian coordinates to A_theta is C_K sqrt(d)-Lipschitz in Frobenius norm, uniformly in theta. The quadratic block has that Lipschitz bound because ||g_i||<=K sqrt(d). For the weighted Gaussian block, s_i<=K^2 and

    |s(g_i)-s(g_i')|<=C_K d^-1/2||g_i-g_i'||2.

Multiplying by ||H_i^0||F<=K d gives the same C_K sqrt(d) bound; variation in H_i^0 itself has bounded coefficient s_i. Summing squares over rows introduces no extra m factor. Smallest singular value is 1-Lipschitz in the matrix Frobenius norm, and taking an infimum over theta preserves the common Lipschitz constant. Thus f restricted to D_K is C_K sqrt(d)-Lipschitz.

Take a McShane extension of that restriction to the full Gaussian space. It agrees with f on D_K and is globally C_K sqrt(d)-Lipschitz. The qualitative bound and P(D_K^c)->0 imply that its median is at least c_0 d for all sufficiently large d (or use any fixed smaller constant to avoid a median convention). Gaussian concentration below this median gives

    P{f<c_0 d/2}<=exp(-c' d)

after adjusting the positive constants and including D_K^c. Thus the uniform Gram failure has an exponential-in-d bound, even though the original MP/SVD proof supplied only qualitative high probability.

### What this upgrade permits

Let E_Gram be this specified good event. Cauchy--Schwarz and the global polynomial response moments give

    E[1_(E_Gram^c) sup_theta(|b_field|+|c_field|)]
       <=C d^22 exp(-c'd/2)->0.

The same holds for the actual-endpoint OU fields and for fixed polynomial factors or fixed-order Fourier derivatives. This justifies discarding THIS Gram exception in expectation-level response calculations. No inverse moment of sigma_min has been proved, and another event known only to have probability o(1) still requires its own rate or an appropriate integrability argument.

## 37. Uniform optimizer moments and vanishing regularized second chaos

This final corollary combines the SPECIFIED exponential-probability events from Sections 34 and 36 with the global polynomial bounds. Fix m/d^2->rho in (0,1/2), lambda=1, beta=d^2, and choose either mu=d^-4 or mu=d^-5. For every fixed finite k>=1,

    ||sup_theta ||X_theta||F||Lk=O_k(d),
    ||sup_theta ||r_theta||2||Lk=O_k(d^-1).

Proof: let G be the intersection of the uniform Gram and robust-small-ball events. Its complement has probability at most exp(-c d), after changing constants. Keep R=||P A I|| and put U=1+R/d. On G the right-inverse witness gives tau_theta>=1-C R/d. The hard optimizer and exact-feasibility small-ball bound give

    ||X_hard,theta||F<=C sqrt(d) U,
    ||X_hard,theta-I||F<=C sqrt(d) U.

Evaluating the regularized objective at this optimizer yields, uniformly in theta,

    (V_theta)_-<=C[U+mu d U^2].

The harmless log(d)/d^2 term is absorbed into U>=1. Since lambda_min(X_theta)>=V_theta, the nuclear norm of the selected smooth optimizer is at most d(1+2(V_theta)_-). Its robust small-ball bound, together with the global energy inequality ||r_theta||<=R and sqrt(m) of order d, now gives the deterministic estimate ON G

    sup_theta||X_theta||F
      <=C sqrt(d)[U+mu d U^2]+C R/d.

Because ||R||Lk=O_k(d^(3/2)) at every fixed moment order, the right side has Lk norm O_k(d). Outside G use the unconditional global bound ||X_theta||F<=sqrt(d)+mu^-1/2 R and Holder with P(G^c)<=exp(-c d); its contribution is smaller than every inverse power of d. This proves the first assertion.

On G, KKT and the smallest-singular-value bound give

    sup_theta||r_theta||2
      =sup_theta||y_theta||2
      <=(C/d)[1+mu sup_theta||X_theta-I||F].

Its restricted Lk norm is O_k(d^-1) by the first assertion. On G^c use ||r_theta||<=R and the exponential failure probability, again with a fixed higher moment. This proves the second assertion. No bare inverse-Gram moment is used.

In particular, at the actual endpoint,

    E||y||2^2=O(d^-2),
    ||Proj_2(kappa*d*V)||L2^2
       =[2kappa^2 d/m](E||y||2^2)^2=O(d^-5).

Thus the regularized second-chaos mass DOES vanish unconditionally for these two parameter choices. The exact Dirichlet lower bound in Section 33 now implies

    E C_d>=2 Var(Z_d)-O(d^-5).

If, in addition, the still-unproved variance convergence and endpoint carré-du-champ closure in Section 33 hold, then liminf a_d>=2. That conditional diagnostic no longer needs an additional second-chaos hypothesis. Neither the variance convergence, the response closure, nor any hard-margin inverse moment has been proved by this corollary. Frobenius norm O(d) and residual norm O(d^-1) are still weaker than the critical primal/dual flatness and signed-response controls needed for the desired CLT.
