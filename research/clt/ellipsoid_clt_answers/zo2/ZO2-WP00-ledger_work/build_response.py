import json, hashlib, os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
W = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(W), 'ellipsoid_zo2_response_ZO2-WP00-ledger.json')
HANDOFF = str(_CLT / 'ellipsoid_zero_one_round2_handoff.json')
sha = lambda b: hashlib.sha256(b).hexdigest()
hsha = sha(open(HANDOFF, 'rb').read())
code = open(os.path.join(W, 'ledger_checks.py'), 'rb').read()
outp = open(os.path.join(W, 'ledger_checks.out'), 'rb').read()
build = open(os.path.abspath(__file__), 'rb').read()

UNITS = ("Binding ZO2 units (model_and_units). Q_i=(g_ig_i^T-I)/sqrt2; trace-d gauge; mu_d=d(d+1)/4; mu_ridge=d^-4, lambda=1, "
         "beta=d^2. Angular path (WP05 convention): t in [0,pi/2], theta=cos^2 t, t=0 (theta=1) actual angles, t=pi/2 (theta=0) Gaussian angles; "
         "radii always actual. B_i(t)=T_i e+s_i G_i(t), e=I/sqrt d, T_i=(|g_i|^2-d)/sqrt(2d), s_i=|g_i|^2/sqrt(d(d+2)), "
         "G_i(t)=cos t U_i+sin t H_i0, U_i=P0Q_i/s_i=sqrt(N/(1-1/d))(u_iu_i^T-I/d) (||U_i||_F^2=N=D-1=(d-1)(d+2)/2), H_i0 standard Gaussian on Sym0. "
         "E_t:Sym0->R^m, (E_tZ)_i=<G_i(t),Z>; M_t=E_tE_t^*; Phi_t=E_t^*M_t^-1. w_i=1/s_i, nu_i=sqrt(d)T_i/s_i=sqrt(d(d+2)/2)(1-d/|g_i|^2), "
         "xi_i=nu_i-(E nu/E w)w_i (iid, centered, independent of all angular data). Y_anchor(t)=min-Frobenius trace-d common-level matrix for rows B_i(t).")

# ---------------- ledger (Q00.1) ----------------
L = []
def C(cid, verdict, analysis, changes, preserved):
    L.append(dict(correction_id=cid, verdict=verdict, analysis=analysis,
                  downstream_status_changes=changes, preserved_exact_identities=preserved))

C('ZO2-C01', 'confirmed',
  "The five selectors solve different optimization problems: W_min (minimum-Frobenius optimum of min_{W in S cap PSD, TrW=1}<Y_anchor,W>), arbitrary hard optima, W_pol (dual of the polar affine margin, in span{u_iu_i^T}, no I-component), P_beta (Gibbs gradient of smin_beta at the penalized optimizer; P_beta^0-T^*y=mu_ridge H, so P_beta notin S in general), P_eta (quadratic-penalized dual). Exact new observation (checked): every trace-gauge dual-feasible W has W=(<Y_anchor,W>/d)I+sum_i eta_iQ_i with sum eta_i=0, because <Y_anchor,Q_i>=q for all i; hence an optimum has I-coefficient tau/d. Only when tau=0 is the I-coefficient zero and W=sum_i(eta_i|g_i|^2/sqrt2)u_iu_i^T is of polar form; this is the only exact W_min<->W_pol identification (requires uniqueness of both duals). No exact identity links P_beta to W_min. ZO2-L04/L05 supply the only proved transfer (buffered hard witness -> P_eta).",
  [{"claim": "ZO coordinator common_bottleneck 'S/G1 equivalently d^3||y||^2=O(1) or F_P=O(1)'", "old": "equivalence", "new": "withdrawn as equivalence; three distinct targets: S_min (W_min), G1_beta (P_beta Frobenius), Y3 (d^3||y||^2 of the regularized endpoint). Within ONE regularized instance G1_beta<=>Y3 up to Gram edges and the ridge term (two-sided only with BOTH edges)."},
   {"claim": "ZO-WP05-RELAY-G1-G2-S '(S) equivalently G1 for the hard dual'", "old": "blocked (equivalence asserted)", "new": "blocked; equivalence withdrawn; Lemma S-eq retained as a statement about W_min only"},
   {"claim": "ZO-WP03-Q01 Corollary E2 / ZO-WP02-Q02(b) dependence on 'dual flatness'", "old": "conditional on S", "new": "conditional on G1_beta for P_beta at the SAME regularized endpoint (not on S_min)"},
   {"claim": "ZO-WP04-Q01 (S)", "old": "conditional on (S) identified with hard spread", "new": "conditional on S_pol (moment spread of W_pol, conditional on u); not implied by S_min except at tau=0 under dual uniqueness"}],
  ["Lemma S-eq (projection derivative characterization of W_min)", "KKT sum_i y_iQ_i^0=P^0-mu_ridge H", "ZO-WP04 Gram identity ||W_pol||_F^2=1/d+y^TG_0y"])

C('ZO2-C02', 'confirmed',
  "Exact check: p1=d^-1/2, pj=(1-d^-1/2)/(d-1) gives d*sum p^2 -> 2 (1.6,1.78,1.88,1.94 at d=16..1024) while d*max p=sqrt d; rare-spike W gives E[(d||W||^2-1)^2]=(d-1)^2/d. Both refute abstract implications only. Since ||Ktil||<=beta*lambda_max(P_beta) (divided differences (e^{-a}-e^{-b})/(b-a)<=max), Frobenius spread gives lambda_max(P)<=||P||_F=O(d^-1/2), ||Ktil||=O(d^{3/2}), Schur eps=O(d^-1/2) on sigma_min(T)>=c0 d; operator spread d||P||_op=O(1) gives eps=O(d^-1).",
  [{"claim": "ZO-WP02-Q02 unproved dependency 'dual flatness ... i.e. max_k p_k=O(1/d)'", "old": "Frobenius identified with operator", "new": "split: Frobenius moment E(d||P^0||^2)^p=O(1) is what (a)-(b) use; the 'i.e. max p_k' gloss is withdrawn"},
   {"claim": "ZO-WP05-Q03 'eps=O(1/d) under dual flatness'", "old": "conditional", "new": "requires OPERATOR spread lambda_max(P_beta)<=C/d; Frobenius spread gives only eps=O(d^-1/2)"},
   {"claim": "ZO-WP04-Q01 (iii) 'under (S)'", "old": "S stated as probability statement in places", "new": "S_pol must be the conditional moment E_r[(d||W_pol||^2-1)^2|u]=O_P(1); a probability bound does not suffice"}],
  ["||P^0||_F^2=||P||_F^2-1/d", "||Ktil||<=beta lambda_max(P_beta)"])

C('ZO2-C03', 'confirmed',
  "A family C(A)<infinity for each fixed A can grow like exp(A^2); every tail bound divided by A or A^2 then fails. Nested limits lim_A limsup_d with explicit A-dependence are required.",
  [{"claim": "ZO-WP02-Q02(b) 'K independent of d for fixed alpha'", "old": "gives D(+-A)=O(1)=o(A^2)", "new": "gives D(alpha)<inf for each alpha only; o(A^2) needs K(A)=o(A^{2p}) uniformly in large A"},
   {"claim": "ZO-WP02-Q03 Volterra corollary", "old": "conditional_result", "new": "superseded by ZO2-L01; if retained: for fixed n take d then A, then n"},
   {"claim": "ZO-WP04-Q03 iff", "old": "iff", "new": "see C11"},
   {"claim": "ZO-WP05-Q04 R-cap (H1)", "old": "x_eta may depend on A", "new": "needs A-uniform tightness or explicit x(A) compatible with the capped comparison"},
   {"claim": "ZO-WP03-Q03 location", "old": "blocked", "new": "unchanged (blocked); mean anchor is sufficient, not equivalent"}],
  [])

C('ZO2-C04', 'confirmed',
  "W_n and the path Hessian sampled along b+tW_n are dependent; E[||W||^2 H_path] does not factor. Corrected: |freezing error|<=(1/2)sum_n E[||W_n||^2 H_n^path], H_n^path=sup_{|t|<=1}||D^2 f_{n-2}(b+tW_n)||_op; by Cauchy-Schwarz with E||W_n||^4=p(p+2)/(n-1)^2 (sympy): <=(1/2)sum_n sqrt(p(p+2))/(n-1) (E (H_n^path)^2)^{1/2}. The old bound also had p where the CS form gives sqrt(p(p+2)).",
  [{"claim": "ZO-WP00-Q03(v) conditional bound sum p H_n/(2(n-1))", "old": "conditional_result", "new": "withdrawn; replaced by the weighted or Cauchy-Schwarz form above (still conditional on second-order regularity in L2 along segments)"},
   {"claim": "CC-WP04 numerical eps_P, eps_R (d=16-64)", "old": "frozen quantities, freezing error conditional", "new": "unchanged values; freezing error now conditional on E(H^path)^2 bound"}],
  ["eps_frozen=E delta(PSD cap u^perp)-delta(PSD)+1-(1/2)P(PSD cap u^perp={0}), P=P(chi^2_d<1)", "exact nonfrozen representation and W->-W symmetrization"])

C('ZO2-C05', 'confirmed',
  "Generic Hilbert/Banach Hoeffding (Pinelis) at r=2sqrt(mN) gives 2e^{-2}=0.27, not exp(-m/2). Abstract counterexample: colinear U_i=eps_i v, ||v||=sqrt N: P(||sum U_i||>2sqrt(mN))=P(|S_m|>2sqrt m)=0.0352,0.0402,0.0428 at m=100,400,1600 (exact binomial) -> P(|Z|>2)=0.0455. A special-distribution argument for the actual U_i may exist but is unnecessary. Repair (ZO2-Q00.2 Theorem T1): D(t)=w^TM_t^-1w>=||w||^2/lambda_max(M_t)>=4m/(9C0^2d^2) on {sup_t||E_t||<=C0 d} cap {min w_i>=2/3}; 0 violations in 200 random checks.",
  [{"claim": "ZO-WP05-Q01 proof step 'Pinelis ... w.p.>=1-2e^{-m/2}, inf_t D(t)>=c3'", "old": "proved", "new": "step deleted; replaced by deterministic upper-edge bound; theorem restated as T1 (proved_conditional on the declared edge inputs)"},
   {"claim": "ZO-WP05-Q02(a) good event G", "old": "includes {||sum U_i||,||sum H_i0||<=2sqrt(mN)}", "new": "G=G_lo cap G_up cap G_R cap G_SB (see T1/T2); P(G^c)<=(2Ad+1)(p_lo+p_up+e^{-d^2/2})+2m_+e^{-c_1 d}+e^{-c m_-}"},
   {"claim": "ZO2-P01", "old": "-", "new": "confirmed in T1/T2 with explicit events"}],
  ["Y_t-I=-Phi_t P_w^perp xi (exact; numerically 1e-15 at three t)", "||Y-I||_F^2=d^2/||Pi_L I||^2-d"])

C('ZO2-C06', 'confirmed',
  "With f~d, D~d^-2, p~d^-1 the target relative error p/d=O(d^-2); the remainder (1/2)E[L_G(D_H^2+D_R^2)] with L_G=O(d^3) is O(d^-1). Need E[L_G(D_H^2+D_R^2)]=O(d^-2) (e.g. L_G=O(d^2) with mixed moments) or signed second-order cancellation; the mean term needs E(D_H-D_R|G)=O(d^-3).",
  [{"claim": "ZO-WP01-Q04 'second term automatically O(p/d)' and dependency 'Lipschitz constant O(d^3)'", "old": "blocked", "new": "blocked; dependency corrected to O(d^2) (or cancellation); the 'automatically' sentence withdrawn"}],
  ["Delta_theta(m)=E[1{0<=tau_cav<D_H}-1{0<=tau_cav<D_R}] (Lemma ZO-W4)"])

C('ZO2-C07', 'confirmed',
  "Exact enumeration (eta_1=eta_2=eps1 eps2): E(eta_1+eta_2)^2=4, diagonal 2, corrected identity 4, old formula 2. Corrected identity: with eta_i the own-i-decoupled term (test uses an independent copy u_i', bracket uses u_i) and eta_j^[i] the own-j-decoupled eta_j with u_i replaced by a copy u_i'' (u_i'' may equal u_i' since only conditioning on everything except u_i is used), E(sum eta_i)^2=sum E eta_i^2+sum_{i!=j}E[eta_i(eta_j-eta_j^[i])]; proof: E[eta_i eta_j^[i]]=E[eta_j^[i] E(eta_i|all but u_i)]=0.",
  [{"claim": "ZO-WP02-Q04(ii) exact cross-term formula", "old": "conditional_result (identity claimed exact)", "new": "identity replaced; the open 'pairwise resampling stability' target restated as sum_{i!=j}|E[eta_i(eta_j-eta_j^[i])]|=o(d^-2)"}],
  ["sphere bracket: E Gamma_u(M)=0, Var=2(d+2)^2TrM^4/((d+4)(d+6))-(2d^2-24)(TrM^2)^2/(d(d+4)(d+6)) (re-derived in sympy)", "flat-spectrum value 8(TrM^2)^2/(d(d+6))"])

C('ZO2-C08', 'confirmed',
  "Range block must be C+D_R, D_R=P_R(mu_ridge I+T^*T/lambda)P_R>=(mu_ridge+s_T^2/lambda); eps=||C||/(||C||+mu_ridge+s_T^2/lambda) (even slightly better than stated). On ker T, Ktil[h,h]=sum kappa_ij h_ij^2-beta mu_ridge^2<X-I,h>^2 (KKT <P,h>=mu_ridge<X-I,h>). Absorption: A>=P_K0 D_kappa P_K0+mu_ridge(I-beta mu_ridge hh^T), h=P_K0(X-I); if beta mu_ridge||h||^2<=1 then A>=delta P_K0 Pi_delta P_K0 and, since A>=mu_ridge>0 is invertible, <v,A^-1v><=v^T(delta BB^*)^+v<=inf{||w||^2/delta: v=P_K0Pi_delta w} (variational formula). At beta=d^2, mu_ridge=d^-4 the condition is ||h||_F<=d, implied by ||X-I||_F<=d; by T2(b) P(||X^reg-I||_F>d)<=C_k d^{-k/2} for every k.",
  [{"claim": "ZO-WP05-Q03 (iv) Sherman-Morrison remainder O(beta mu^2||X-I||^2||w||^2/delta^2)", "old": "conditional_result", "new": "withdrawn; replaced by the absorption-event bound (proved_deterministic on {||X-I||_F<=d})"},
   {"claim": "ZO-WP05-Q03 (i)-(ii)", "old": "proved with D omitting mu", "new": "valid with D_R including mu_ridge"}],
  ["(1-eps)A<=S_K<=A", "M^-1CM^-1<=M^-1-sM^-2<=I/(4s) for M=C+D, D>=sI"])

C('ZO2-C09', 'confirmed',
  "For any d, ||g||^2=1+epsilon with g || e1 gives u proportional to diag(eps,-1,...,-1); the trace-one section has a=1/(1+eps), Tr B=eps/(1+eps), ||v||^2<=a TrB, so the section tends to a ray (statistical dimension 1/2) while delta(PSD_{d-1})=(d-1)d/4. Pointwise face bound false on a radial set of probability P(chi^2_d near 1) (exponentially small); averaged substitutes must treat it.",
  [{"claim": "ZO-WP01-Q01 dependency '|s_0|<=d/2+O(1) via the face bound'", "old": "cited", "new": "withdrawn; no proved bound on s_0 remains (open)"}],
  [])

C('ZO2-C10', 'confirmed',
  "B_d>=m0*int(|s|-sum_{m<m0}|Delta|); at m0=mu_d/2=d(d+1)/8 and B_d<=Cd: int|s|<=8C/(d+1)+o(1/d) (sympy). O(d^2) transport is ambient scale only.",
  [{"claim": "ZO-WP01-Q01 Lemma ZO-W3 constant (2C+o(1))/d", "old": "proved", "new": "proved with constant (8C+o(1))/d"},
   {"claim": "ZO-WP01-Q01 W2 sentence 'leading-order N_R/mu_d->1 scale'", "old": "stated as consequence", "new": "withdrawn; o(d^2) needed for leading order, O(d) for the outer law"}],
  ["sum_m Delta=-s_theta; sum a=1-theta s; sum b=1+(1-theta)s", "W1(N_R,N_H)=sum_m m|int Delta dtheta|<=B_d"])

C('ZO2-C11', 'confirmed',
  "F_d(m)=tanh((mu_d-m)/d): threshold exactly mu_d, zero variance, max increment*d=0.9998 (d=40), bounded means: refutes 'outer law + (I) => (B)'. Abstract only. The other direction '(A) anchor is necessary' survives only with a variance bound uniform over the band used (then a sign change of M_m with increments E delta<=C^{1/2}/d gives |M_{m0}|<=sqrt(2C)+o(1)).",
  [{"claim": "ZO-WP04-Q03 iff", "old": "conditional_result (iff)", "new": "sufficient theorem only = ZO2-L07; (A)-necessity retained with uniform-variance qualification"}],
  ["Var F_m<=m E delta_m^2, Var M<=(m/2)E delta_m^2 (improved constants)", "Fit(m) iff F_m>=0"])

C('ZO2-C12', 'confirmed',
  "sympy: argmin_a E(b-aZ)^2=E[bZ]/E[Z^2]; affine regression slope=Cov(b,Z)/Var Z. Global L1 bounds do not control conditional essential suprema.",
  [{"claim": "ZO-WP02-Q01 'L2-optimal choice a*=Cov/Var'", "old": "proved", "new": "relabelled affine-regression slope; any deterministic integrable a admissible"},
   {"claim": "ZO-WP02-Q03 'combined with Q02(b), width needs only O(1)'", "old": "conditional_result", "new": "inference withdrawn; ZO2-L01 consumes global L1 curvature D_A=o(A^2) directly"}],
  ["integrating-factor identity with r=exp(-int a), B=r(b-aZ), C=r^2c_ang", "E[b_0|F_0]=E[c_0|F_0]=0 at theta=0 (Gaussian-angle end)"])

C('ZO2-C13', 'confirmed (analytic part); numerical re-solves delegated to ZO2-WP00-num',
  "d=2, X=diag(0,1), beta=1, unit off-diagonal direction: true Hessian -(w0-w1)=-tanh(1/2)=-0.46211715726; old code sqrt2*that=-0.65353235120. In the spectral basis -D^2smin=Diag-block (beta(diag p-pp^T), PSD) (+) Off-block (kappa_ij>=0); svec(Dm) multiplies only the off-diagonal block by sqrt2, so A_true<=A_used<=sqrt2 A_true after adding the unchanged PSD ridge/penalty.",
  [{"claim": "ZO-WP06 endpoint runs 'Newton'", "old": "empirical", "new": "numerical_evidence_only, comparable quasi-Newton metric; certification pending ZO2-WP00-num"}],
  ["objective and gradient of smin_parts unchanged"])

C('ZO2-C14', 'confirmed',
  "A height H_d on a theta-layer of width w_d costs ~H_d w_d; endpoint growth is compatible with a bounded integral. Signed cancellation in theta bounds W1 (endpoint) but not B_d.",
  [{"claim": "ZO-WP06 claim update 'aggregate budget O(d) only if this growth stops'", "old": "diagnostic", "new": "withdrawn"},
   {"claim": "coordinator what_the_numerics_suggest (hazard)", "old": "-", "new": "finite-d diagnostic only"}],
  [])

C('ZO2-C15', 'confirmed, with an analytic replacement supplied',
  "Analytic proof: E max_{i<=m}c_i^4<=B(d,m):=min_{1<=p<d/8} m^{1/p}(prod_{j=1}^{4p}(d-2)/(d-2j))^{1/p}, using E c^k=prod_{j<=k}(d-2)/(d-2j) (sympy-verified) and max<=(sum)^{1/p}. With p=ceil(log m): B<=e*exp(4(4p-1)/(d-8p))->e. Exact values at m=d^2: B=19.08 (d=80), 14.52 (100), 7.24 (200), 4.31 (400), 2.65 (1000). This is a rigorous bound for every individual d (finite formula), so the 27.5 constant is replaced by B(d,m)<=B(d,d^2), not by a finite check. Range m<=d^2 covers the band (m<=D<d^2). Notation: Y_anchor vs H=X-I.",
  [{"claim": "ZO-WP04-Q01 'E max c^4<=27.5 for d>=80, m<=d^2/4'", "old": "proved", "new": "proved_deterministic in the form E max c^4<=B(d,m), m<=d^2; O(1) asymptotically"},
   {"claim": "ZO-WP04-Q04 constant 5.25 sqrt2 d^-2/lambda_G, m<=d^2/4", "old": "conditional", "new": "constant sqrt(2B(d,d^2)) d^-2/lambda_G with P(bad)<=2d^-4, m<=d^2"}],
  [])

C('ZO2-C16', 'confirmed',
  "Pointwise-in-t inverse moments do not bound E sup_t ||Pi_{L_t}I||^{-2k}; off the good event no modulus is available. Replacement hypothesis (SB^sup_k) in T2(c).",
  [{"claim": "ZO-WP05-Q02(c)", "old": "conditional", "new": "conditional on (SB^sup_k): E sup_t||Pi_{L_t}I||_F^{-2k}<=exp(c'd) with c'<c_G (c_G the exponent of P(G^c))"},
   {"claim": "ZO-WP05-Q02(b) regularized unconditional moments", "old": "proved", "new": "survives (T2(b)); ridge bound is t-independent because b=P_1perp(sqrt d T_i) does not depend on t"}],
  [])

C('ZO2-C17', 'confirmed, with a sharper constant',
  "Rayleigh: f(x)=(L+a)(x+a)+a^2-x^2 is concave, f(-a)=0, f(L)=2a(L+a)>=0, so x^2<=(L+a)(x+a)+a^2 on [-a,L]. With g^TXg=d+sqrt2(lambda y_i-z), ||g||^2<=2d: ||Xg_i||^2<=(d/2)Lambda, Lambda=2(L+a)[1+2a+sqrt2(lambda||y||_inf+|z|)/d]+4a^2 (sympy). Then on s_*>=c0 d: C_OU<=(kappa^2/c0^2)[d||P^0||^2+d mu_ridge^2||H||^2]Lambda, i.e. the handoff constant 2kappa^2/c0^2 is valid and loose by 2. ||y||_inf may be replaced by 1 only after proving ||y||_inf<=1 in the stated regime. ||grad Z||^2=2C_OU; generic Poincare Var Z<=2E C_OU; evenness in each g_i kills the first chaos, OU gap on the rest is 2, so Var Z<=E C_OU (sharp: f=x^2 gives Var=2=(1/2)E f'^2).",
  [{"claim": "ZO-WP03-Q01 Theorem E(f) with Lambda(X) using (1+|z|)", "old": "deterministic 'for every d,m,mu'", "new": "deterministic only with ||y||_inf retained; specialization requires the large-d regime bound"},
   {"claim": "ZO-WP06 'Var Z<=E C in every cell'", "old": "empirical", "new": "consistent with the even-function Poincare inequality (a theorem, not a test)"}],
  ["sum y=0; sum y_iQ_i^0=P^0-mu_ridge H; g_i^TXg_i=d+sqrt2(lambda y_i-z); z=-<Qbar,X>"])

# ---------------- Q00.2 theorem ----------------
T1 = {
 "name": "Theorem ZO2-T1 (uniform affine anchor, repaired denominator)",
 "parameters": "0<rho_-<=rho_+<1/2; m in [m_-,m_+]=[rho_- d^2, rho_+ d^2]; window W_A={m:|m-mu_d|<=A d} subset [m_-,m_+] (any A<=e^{d}); K>=4 a fixed polynomial order.",
 "events": {
  "G_lo": "inf_t lambda_min(M_t)>=c0^2 d^2 for every m in W_A. Input CC-C028/CC-C045 (audited): failure p_lo(d)<=exp(-c_lo d) per m, c0=c0(rho_+-).",
  "G_up": "sup_t ||E_t||<=C0 d and sup_t ||E_t'||<=C0 d. Exact reduction: sup_t max(||E_t||,||E_t'||)<=(||E_U||^2+||E_H||^2)^{1/2}. ||E_H||<=sqrt m+sqrt N+d w.p.>=1-e^{-d^2/2} (Davidson-Szarek/Gordon, E_H iid N(0,1) m x N). ||E_U||<=C_U d: DECLARED INPUT (endpoint upper feature edge; MW26-type edge or Adamczak-Litvak-Pajor-Tomczak-Jaegermann psi_1 bound, failure p_U(d)<=exp(-c_U d), citation not re-verified this round). Then C0=(C_U^2+(sqrt(rho_+)+1/sqrt2+1+1/d)^2)^{1/2}.",
  "G_R": "max_{i<=m_+}|s_i-1|<=1/2, implied by (d+1)/2<=|g_i|^2<=3d/2. Laurent-Massart: P(G_R^c)<=m_+[e^{-c_1 d}+e^{-(d-1)^2/(16d)}]<=2m_+e^{-c_1 d} for d>=6, c_1=3/4-sqrt2/2=0.04289. On G_R: 2/3<=w_i<=2, |nu_i|<=sqrt2|chi^2_i-d|.",
  "G_SB": "CC-C043 small-ball (only for Frobenius consequences): failure e^{-c m_-}.",
  "B_rad": "radial bad set: {exists i<=m_+: |xi_i|>x_d} cup {||xi_{1:m_+}||^2>4m_+Var xi} cup {||w_c||^2>4m_+Var w}, x_d=3sqrt(2K d log d)+4. P(B_rad cap G_R)<=2m_+d^{-K}+2exp(-c m_+/log d) (Laurent-Massart for truncation; Bernstein for the bounded sums on G_R).",
  "B_mesh": "for mesh t_k=k/d, k=0..ceil(pi d/2), and m in W_A: BvH failure at tail parameter s=(K+2)log d, and Bernstein failure for xi~^T M_{t_k}^-1 1 at level eta_d=d^{-1/4}. P<=(2Ad+1)(pi d/2+2)[d^{-K-1}+2exp(-c_B d^{1/4}/sqrt(log d))]."
 },
 "exact_moments": "Var xi=d(d+2)/(d-4); Var w=2d(d+2)/((d-4)(d-2)^2); E w=sqrt(d(d+2))/(d-2)->1; E nu->-sqrt2; Cov(xi,w)->-sqrt2 (sympy). Write v_xi=Var xi/d=(d+2)/(d-4), v_w=d Var w.",
 "statement": "On G=G_lo cap G_up cap G_R and off B_rad cup B_mesh, simultaneously for all m in W_A and t in [0,pi/2]: ||Y_anchor(t)-I||_op <= K_Y(d):= 2 sqrt(v_xi)/c0 + (3C0/(2sqrt(rho_-))) * 4 rho_+ sqrt(v_xi v_w)/c0^2 + epsilon_d, with epsilon_d = C_BvH[d^{-1/4}(log d)^{3/4}c0^{-1}+...]+ L1 sqrt(rho_+ v_xi) d^{-1/2} + (3C0/(2sqrt rho_-))(E w d^{-1/4}+2rho_+ sqrt(v_xi) C0^2 c0^{-4} d^{-1/2}) + O(d^{-10}) -> 0, L1=C0/c0^2+2C0^2/c0^3. Asymptotically K_Y -> 2/c0 + 6 sqrt2 C0 rho_+/(c0^2 sqrt(rho_-)). Failure probability <= (2Ad+1)(p_lo+p_U+e^{-d^2/2}) + 2m_+e^{-c_1 d} + 2m_+ d^{-K} + 2e^{-c m_+/log d} + (2Ad+1)(pi d/2+2)[d^{-K-1}+2e^{-c_B d^{1/4}/sqrt(log d)}]. Consequences: inf_t tau_t>=1-K_Y; on G_SB additionally ||X_t^hard||_F<=C_rho(1+2(K_Y-1)_+)sqrt d, and for the regularized optimizer lambda_min(X^reg)>=V>=1-K_Y-log(d)/d^2-K_Y^2/(2d^2), ||r||^2<=2(1-V), ||X^reg||_F<=C_rho(1+2M')sqrt d+C2 sqrt(2(1-V)/m)."
}
T1_proof = [
 "Exact representation (verified to 1e-15): X=I+Z trace d; <B_i(t),X>=sqrt d T_i+s_i<G_i,Z>; common level q gives E_tZ=qw-nu; minimal ||Z||: Z=-Phi_t P_w^perp nu where P_w^perp a=a-(<a,w>_{M^-1}/<w,w>_{M^-1})w; since xi-nu is proportional to w, P_w^perp nu=P_w^perp xi. So Y_t-I=-[Phi_t xi-c(t)Phi_t w], c=N/D, N=xi^TM^-1w, D=w^TM^-1w, and ||c Phi_t w||_F=|N|/sqrt D.",
 "Denominator (replaces Hoeffding step): D(t)>=||w||^2/lambda_max(M_t)>=(4m/9)/(C0^2d^2)>=4rho_-/(9C0^2) on G_up cap G_R, uniformly in t.",
 "Numerator: N=Ew*xi^TM^-1 1+xi^TM^-1 w_c. |xi^TM^-1w_c|<=||xi|| ||w_c||/(c0^2d^2)<=4m_+sqrt(Var xi Var w)/(c0^2d^2)<=4rho_+sqrt(v_xi v_w)/c0^2 off B_rad. First term: a_t=M_t^-1 1, ||a_t||<=sqrt(rho_+)/(c0^2 d); conditional on angles xi~^T a_t has variance<=v_xi rho_+/(c0^4 d) and summands bounded by 2x_d||a_t||=O(sqrt(log d/d)); Bernstein at eta_d=d^{-1/4} gives the B_mesh term; t-Lipschitz constant <=||xi||sqrt m ||M^-1||^2||M'||<=4rho_+ sqrt(v_xi)C0^2 c0^{-4} sqrt d, times mesh half-width 1/(2d). Truncation recentering e_tr=E[xi 1{|xi|<=x_d}] is O(d^{-10}) and multiplies ||Phi 1||<=sqrt m/(c0 d).",
 "Main term Phi_t xi: ||Phi_t||=1/sigma_min(E_t)<=1/(c0 d); Phi_t'=E_t'^*M^-1-E_t^*M^-1M_t'M^-1 gives ||Phi_t'||<=L1/d; off-mesh error <=(L1/d)(1/(2d))||xi||<=L1 sqrt(rho_+ v_xi)d^{-1/2}. At a mesh point X~=sum_i xi~_i W_i, W_i=Phi e_i: sigma^2=||E X~^2||<=Var xi*||sum W_i^2||<=Var xi/(c0^2 d)=v_xi/c0^2 (the map a->(Phi a)x has rank<=d and norm<=1/(c0d)); v^2=Var xi ||Phi||^2<=v_xi/(c0^2 d); sigma_*<=v; R<=2x_d/(c0 d). BvH arXiv:2201.05142v3 Cor. 2.17 with ||X_free||<=2sigma: ||X~||<=2sigma+C_BvH(v^{1/2}sigma^{1/2}(log d)^{3/4}+sigma_* s^{1/2}+R^{1/3}sigma^{2/3}s^{2/3}+R s) w.p.>=1-d e^{-s}; all error terms are O(d^{-1/6}polylog d).",
 "Union bound over (2Ad+1) sample counts and the mesh, and add the radial events (shared by all nested prefixes since xi_{1:m} is a prefix of xi_{1:m_+}).",
 "Consequences: tau_t>=lambda_min(Y_t). V>=smin_beta(X_tau)-(mu/2)||X_tau-I||^2 with zero residual, smin_beta>=lambda_min-log d/beta and ||X_tau-I||_F^2<=d(d-1)(1-tau)^2 (X_tau-tau I PSD with trace d(1-tau)); ||r||^2/(2lambda)<=smin(X^reg)-V<=1-V; lambda_min(X^reg)>=smin(X^reg)>=V. Frobenius from CC-C043."
]
T2 = {
 "name": "Theorem ZO2-T2 (moments)",
 "statement": "(a) Localized: for each fixed k, E[sup_{m in W_A} sup_t ||Y_t-I||_op^k 1_G]<=K_Y^k+o(1) and E[sup sup_t||X_t^hard||_F^k 1_{G cap G_SB}]<=C_k d^{k/2}. (b) Regularized, unconditional: E sup_t ||X_t^reg||_F^k<=C_k d^{k/2} and E sup_t (1-lambda_min X_t^reg)^k<=C_k, C_k depending on k,rho_+-,c0,C0,C_rho. (c) Hard, unconditional: if (SB^sup_k) E sup_t||Pi_{L_t}I||_F^{-2k}<=exp(c'd) with c'<c_G:=liminf -log P(G^c)/d, then E sup_t||Y_t-I||_op^k<=K_Y^k+o(1) and E sup_t||X_t^hard||_F^k<=C_k d^{k/2}.",
 "proof": [
  "(a) On G deterministically sup_t||Y_t-I||_op<=sup_t||Phi_tP_w^perp xi||_F<=||xi||/(c0d) (P_w^perp contracts the M^-1-norm), a t-independent radial quantity with E||xi||^{2k}<=C_k(m d)^k. Hence E[sup^k 1_G]<=K_Y^k+(E||xi||^{2k})^{1/2}(c0d)^{-k}P(B_rad cup B_mesh)^{1/2}<=K_Y^k+C_k d^{k/2}d^{-(K-3)/2}; choose K>k+3. Hard Frobenius via CC-C043.",
  "(b) On G cap G_SB use T1 consequences and (a). Off it, CC-C036 with lambda=1: ||X^reg-I||_F<=d^2||b||, b=P_1perp(sqrt d T_i)_i, which is t-INDEPENDENT; E||b||^{2k}<=E(d sum T_i^2)^k<=C_k d^{3k}. Cauchy-Schwarz: off-G contribution <=C_k d^{7k/2}P(G^c cup G_SB^c)^{1/2}->0 exponentially. |lambda_min|<=1+||X-I||_F off G.",
  "(c) ||Y-I||_op<=||Y-I||_F=(d^2/||Pi_L I||^2-d)^{1/2} and ||X^hard-I||_F^2<=d(d-1)(1-tau)^2<=d^2||Y-I||_op^2; Cauchy-Schwarz on G^c with (SB^sup_k). The pointwise-in-t version of (SB) is insufficient (ZO2-C16)."
 ]
}

SYMS = [
 {"symbol": "Y_anchor", "definition": "d Proj_L(I)/||Proj_L(I)||_F^2, L=span(B_i-B_1)^perp; minimum-Frobenius trace-d common-level matrix; lies in S=span(I,C_rows).", "units": "trace d; <Q_i,Y_anchor>=q common", "proved_size": "||Y_anchor-I||_op<=K_Y=O(1) uniformly on the path (T1); ||Y-I||_F^2=d^2/||Pi_L I||^2-d", "not_to_confuse": "WP02 used Y for X-I; WP05 used Y for the anchor"},
 {"symbol": "H=X-I", "definition": "displacement of an optimizer X (hard X_tau or regularized X^reg; say which); traceless.", "units": "Frobenius", "proved_size": "||H||_F=O(sqrt d) w.h.p. and in moments (T2); ||H||_op only <=||H||_F", "not_to_confuse": "anchor bounds are NOT operator bounds on X (coordination rule)"},
 {"symbol": "W_min", "definition": "minimum-Frobenius optimum of tau=min{<Y_anchor,W>: W in S cap PSD, TrW=1}. Exact form of any feasible W: W=(<Y_anchor,W>/d)I+sum_i eta_iQ_i, sum eta=0; at optimum I-coefficient tau/d; W^0=T^*eta.", "units": "Q-row multipliers eta (sum 0); objective 1-b.eta, b_i=<Q_i,I> centered", "proved_size": "lim_{s->tau+}f(s)/(s-tau)=1/||W_min||_F (Lemma S-eq)", "not_to_confuse": "S_min target d||W_min||^2=O(1) is open"},
 {"symbol": "W_pol", "definition": "polar dual: phi_u(c)=min{sum y_i^pol c_i: W_pol=sum y_i^pol u_iu_i^T>=0, sum y^pol=1}; y_i^pol=partial phi_u/partial c_i.", "units": "polar affine (c_i=(d-2)/|g_i|^2); ||W_pol||^2=1/d+y^TG_0y, G_0 Gram of E_i=u_iu_i^T-I/d", "conversion": "only at tau=phi=0 with unique duals: y_i^pol=|g_i|^2 eta_i/sqrt2 (=-|g_i|^2(beta_i-betabar)/sqrt2 in WP04 notation, eta=-J beta); hence c_i y_i^pol=(d-2)eta_i/sqrt2. Away from the boundary no identity.", "not_to_confuse": "S_pol is a conditional moment target"},
 {"symbol": "P_beta", "definition": "exp(-beta X)/Tr exp(-beta X) at the regularized endpoint optimizer (beta=d^2); gradient of smin_beta.", "units": "density in Sym_d, NOT in S: P_beta^0-T^*y=mu_ridge H", "conversion": "y=r/lambda Q-row residual multipliers, sum y=0; ||y||<=(||P^0||+mu_ridge||H||)/s_*, s_*=sigma_min(T^*|1perp)", "not_to_confuse": "Frobenius (G1_beta: d||P||^2) vs operator (d||P||_op) spread; ||Ktil||<=beta||P||_op"},
 {"symbol": "W_eta (hard quadratic)", "definition": "argmin_{W in S cap PSD,TrW=1}<Y_anchor,W>+(eta/2)||W||^2 = Proj_{D_K}(-Y_anchor/eta); iteration: U_s/TrU_s=W_{t_s}, eta=t_s=TrU_s=E'(s).", "units": "same as W_min", "proved_size": "ZO2-L02..L04", "not_to_confuse": "endogenous eta=t_s in [c^2 d a, d a]"},
 {"symbol": "P_eta (penalized quadratic)", "definition": "density minimizer in V_eta=1+min_{P,y}[eta||P||^2/2-b.y+lambda||y||^2/2+||P^0-T^*y||^2/(2mu_ridge)]; primal gradient Proj_density(-X/eta)=grad m_eta(X).", "units": "Q-row y; m_eta in [lambda_min+eta/(2d), lambda_min+eta/2]", "proved_size": "ZO2-L05 transfer from buffered hard witness", "not_to_confuse": "C^{1,1} only; Gibbs formulas do not transfer"},
 {"symbol": "c_ang", "definition": "signed angular second-order field: c_theta=(kappa d)^2 sum_i s_i^2 y_i^2 Gamma_i(H), Gamma_u(M)=(d+2)[u^TM^2u-(u^TMu)^2]-TrM^2.", "units": "enters d/dtheta E h=E[h'B+h''c_ang/2]; conditional mean 0 against u_i-independent tests", "not_to_confuse": "also c_i radial, c0 Gram constant, c(t)=N/D anchor ratio"},
 {"symbol": "C_OU", "definition": "endpoint energy (kappa d)^2 sum_i y_i^2||Xg_i||^2=||grad_g Z||^2/2>=0, Z=kappa d V, kappa=16/(9pi^2).", "units": "Var Z<=E C_OU (even-function Poincare); generic 2E C_OU", "proved_size": "C_OU<=(kappa^2/c0^2)[d||P^0||^2+d mu^2||H||^2]Lambda"},
 {"symbol": "c_i (radial)", "definition": "(d-2)/|g_i|^2, E c=1, Var=2/(d-4); b_i=d/|g_i|^2=beta_d c_i, beta_d=d/(d-2).", "units": "polar"},
 {"symbol": "multiplier conversions", "definition": "v-units (A_i=g_ig_i^T/d): A_i-Abar=(sqrt2/d)(Q_i-Qbar) => y_Q=(sqrt2/d)y_v. Direction units E_i: Q_i^0=(|g_i|^2/sqrt2)E_i => y_E=|g_i|^2 y_Q/sqrt2; Gram(Q^0)=D M_E D, D=diag(|g|^2/sqrt2). Endpoint: g_i^TXg_i=d+sqrt2(lambda y_i-z). Scales: d^3||y_Q||^2 ~ 2d||y_E||^2 when |g|^2~d.", "units": "all numerically verified to 1e-15"},
 {"symbol": "sample rounding", "definition": "theory: q_R(floor(mu_d-A d)) and q_R(ceil(mu_d+A d)); margin m=mu_d-alpha d, alpha>0 fewer constraints, positive center shift beta = more feasible. Numerics (ellcore.m_rule, endpoint.py): m=floor(mu_d-alpha d+1/2) (nearest, ties up); prefix_threshold.py starts at round(mu_d) and scans to ceil(mu_d+5d). mu_d in Z/2.", "units": "integer sample counts"},
 {"symbol": "theta orientation", "definition": "row mixture nu_theta: theta=1 all Q rows. Angular path: theta=cos^2 t, theta=1 (t=0) actual angles, theta=0 Gaussian angles (reference law W_0 in ZO2-L01).", "units": "-"}
]

answers = [
 {"question_id": "ZO2-Q00.1", "status": "proved_deterministic",
  "result_summary": "All seventeen corrections C01-C17 confirmed; none counter-argued. Added: exact I-coefficient formula W=(tau/d)I+sum eta_iQ_i (C01), analytic replacement for the 27.5 constant (C15), sharper energy constant kappa^2/c0^2 (C17), slightly sharper Schur eps (C08). Replacement ledger with every downstream status change is in claim_updates.",
  "definitions_and_units": UNITS,
  "precise_statement": "See claim_updates (replacement ledger; historical files untouched).",
  "quantifiers": "per correction; abstract counterexamples are labelled as refuting inferences only",
  "assumptions": [], "proof": [x['analysis'] for x in L],
  "unproved_dependencies": [], "error_bounds": [],
  "counterexample_if_any": "C05 colinear Rademacher (abstract); C07 eps1eps2 (abstract); C09 actual-model direction; C11 tanh (abstract); C02 (abstract)",
  "numerical_evidence_refs": ["ledger_checks.out"], "claim_ids_affected": [x['correction_id'] for x in L]},
 {"question_id": "ZO2-Q00.2", "status": "proved_conditional",
  "result_summary": "Hoeffding step deleted; denominator D(t)>=4rho_-/(9C0^2) deterministic on the upper edge. Theorem T1 (uniform anchor, explicit events and tails, A-uniform window) and T2 (localized, regularized-unconditional, and conditional hard moments) written out. Conditional only on the declared inputs: lower edge CC-C028/C045, endpoint U-row upper edge ||E_U||<=C_U d (the path edge reduces exactly to this plus an explicit Gaussian edge), CC-C043, BvH Cor 2.17.",
  "definitions_and_units": UNITS,
  "precise_statement": {"T1": T1, "T2": T2},
  "quantifiers": "d large; rho_-<=m/d^2<=rho_+; all m in W_A with A<=e^d; sup over t in [0,pi/2]; fixed k",
  "assumptions": ["G_lo: CC-C028/CC-C045 (audited proved)", "G_up for E_U: declared input (endpoint upper edge, exp(-c d) failure)", "CC-C043 (audited)", "CC-C036 (audited)", "BvH arXiv:2201.05142v3 Cor. 2.17 (published)"],
  "proof": T1_proof + T2['proof'],
  "unproved_dependencies": ["Upper edge ||E_U||<=C_U d with failure <=exp(-c_U d) for the actual normalized rank-one rows (input not re-proved here)", "(SB^sup_k) only for T2(c)"],
  "error_bounds": [{"quantity": "sup_t||Y_anchor-I||_op", "bound": "K_Y(d)->2/c0+6sqrt2 C0 rho_+/(c0^2 sqrt rho_-)", "conditions": "T1 events", "critical_scale_consequence": "only an O(1) margin: does not give a witness within O(1/d) of tau, nor ||X-I||_op=O(1)"},
   {"quantity": "E sup_t||X^reg||_F^k", "bound": "C_k d^{k/2}", "conditions": "unconditional given inputs", "critical_scale_consequence": "allows moments inside response expectations; ZO2-C08 absorption event has failure C_k d^{-k/2}"}],
  "counterexample_if_any": None, "numerical_evidence_refs": ["ledger_checks.out: Q002_anchor_identity_errors, C05_D_lower_bound_violations"],
  "claim_ids_affected": ["ZO-WP05-Q01", "ZO-WP05-Q02", "ZO2-P01", "ZO2-C05", "ZO2-C16", "ZO2-C08"]},
 {"question_id": "ZO2-Q00.4", "status": "proved_deterministic",
  "result_summary": "Symbol table with exact multiplier conversions (numerically verified) and the sample-rounding conventions found in the code.",
  "definitions_and_units": UNITS, "precise_statement": {"symbol_table": SYMS},
  "quantifiers": "deterministic identities", "assumptions": ["dual uniqueness for the tau=0 W_min<->W_pol identification"],
  "proof": ["<Y_anchor,Q_i>=q and sum eta_i=0 give <Y_anchor,W>=gamma d; Q_i=(|g_i|^2u_iu_i^T-I)/sqrt2 and sum eta=0 give sum eta_iQ_i=sum(eta_i|g_i|^2/sqrt2)u_iu_i^T; A_i=(sqrt2Q_i+I)/d."],
  "unproved_dependencies": [], "error_bounds": [], "counterexample_if_any": None,
  "numerical_evidence_refs": ["ledger_checks.out: Q004_*"], "claim_ids_affected": ["ZO2-C01", "ZO2-C15", "mandatory_notation"]}
]

claim_updates = []
for x in L:
    for ch in x['downstream_status_changes']:
        claim_updates.append(dict(claim_id=ch['claim'], triggered_by=x['correction_id'], old_status=ch['old'], new_status=ch['new']))

resp = {
 "schema_version": "ellipsoid-zero-one-round2-response/1.0",
 "agent_id": "ZO2-WP00-ledger", "work_package_ids": ["ZO2-WP00"],
 "responds_to": {"filename": "ellipsoid_zero_one_round2_handoff.json", "sha256": hsha},
 "executive_summary": "Q00.1: all 17 corrections confirmed, downstream ledger given; Q00.2: uniform-anchor and moment theorems rewritten with explicit events (proved_conditional on declared edge inputs); Q00.4: symbol table. Completion: NO full chain to the nested outer-tail limit. This package proves only an O(1) anchor margin and O(sqrt d) Frobenius moments.",
 "answers": answers,
 "claim_updates": claim_updates,
 "replacement_ledger": L,
 "new_theorems": [T1, T2],
 "counterexamples": [
  {"id": "C05-colinear", "scope": "abstract inference", "content": "U_i=eps_i v: P(||sum U_i||>2sqrt(mN))->P(|Z|>2)=0.0455"},
  {"id": "C07-rademacher", "scope": "abstract inference", "content": "eta1=eta2=eps1eps2: 4 vs 2"},
  {"id": "C09-face", "scope": "actual-model direction (exponentially rare radius)", "content": "|g|^2=1+eps section -> ray"}],
 "numerical_evidence": [{"id": "ledger_checks", "type": "exact sympy + float64 identity checks", "certification": "sympy exact for symbolic items; float64 residuals ~1e-15 for matrix identities; no SDP solves"}],
 "artifacts": [
  {"name": "ledger_checks.py", "encoding": "utf-8", "sha256": sha(code), "bytes": len(code), "content": code.decode()},
  {"name": "ledger_checks.out", "encoding": "utf-8", "sha256": sha(outp), "bytes": len(outp), "content": outp.decode(), "reproduction": "OMP_NUM_THREADS=2 python3 -I ledger_checks.py"},
  {"name": "build_response.py", "encoding": "utf-8", "sha256": sha(build), "bytes": len(build), "content": build.decode()}],
 "remaining_obstructions": [
  "Completion question: no. Exact unproved estimates for tightness are unchanged by this package: (i) a near-optimal (gap<=a0/d) dual certificate with purity <=C/d in moments, or f(tau+a0/d)>=c a0 sqrt(d)/d (ZO2-L03); (ii) adverse-drift R_A=o(A) and curvature D_A=o(A^2) for a specified statistic (ZO2-L01); or d^2 E delta^2<=C2(A)=o(A^2) plus anchor |E F(mu_d)|<=B and slope d E delta>=c (ZO2-L07).",
  "Input not re-proved: endpoint upper edge ||E_U||<=C_U d with exp(-cd) failure.",
  "(SB^sup_k) for unconditional hard moments; no averaged face bound for s_0."],
 "recommended_next_questions": [
  "Prove or cite precisely the U-row upper edge with exponential failure (ALPT psi_1 theorem applied to vec((uu^T)_0)).",
  "Use T2(b) moments to verify the moment hypotheses of ZO2-L05 for P_eta at constant eta, given a buffered witness."]
}
json.dump(resp, open(OUT, 'w'), indent=1, ensure_ascii=False)
# validation
req = ["schema_version", "responds_to", "executive_summary", "answers", "claim_updates", "new_theorems", "counterexamples", "numerical_evidence", "artifacts", "remaining_obstructions", "recommended_next_questions"]
areq = ["question_id", "status", "result_summary", "definitions_and_units", "precise_statement", "quantifiers", "assumptions", "proof", "unproved_dependencies", "error_bounds", "counterexample_if_any", "numerical_evidence_refs", "claim_ids_affected"]
allowed = {"proved_deterministic", "proved_actual_model", "proved_conditional", "disproved", "partially_resolved", "blocked", "numerical_evidence_only"}
r2 = json.load(open(OUT))
assert all(k in r2 for k in req)
for a in r2['answers']:
    assert all(k in a for k in areq) and a['status'] in allowed, a['question_id']
assert len(r2['replacement_ledger']) == 17
print('OK', OUT, os.path.getsize(OUT), len(claim_updates))
