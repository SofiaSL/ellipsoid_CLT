import json,hashlib,gzip,base64,glob,os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
H=str(_CLT / 'ellipsoid_zero_one_round2_handoff.json')
OUT=str(_CLT / 'ellipsoid_clt_answers/zo2/ellipsoid_zo2_response_ZO2-WP02a.json')
sha=hashlib.sha256(open(H,'rb').read()).hexdigest()
summ=json.load(open('summary.json'))
UNITS=("Angular path B_i(theta)=T_i e+s_i[sqrt(theta)U_i+sqrt(1-theta)H_i0], e=I/sqrt d, T_i=(R_i-d)/sqrt(2d), s_i=R_i/sqrt(d(d+2)), R_i=||g_i||^2, "
 "U_i=sqrt(d(d+2)/2)(u_iu_i^T-I/d), H_i0 Gaussian on Sym0 with Cov=Id (CC-C009/C018). theta=1 is the actual model Q_i=(g_ig_i^T-I)/sqrt2. "
 "Quadratic statistic: V_eta=max_{Tr X=d,z}[m_eta(X)-(mu_ridge/2)||X-I||_F^2-(1/(2lambda))sum_i(<B_i,X>+z)^2], m_eta(X)=min_{P PSD,TrP=1}<X,P>+(eta/2)||P||_F^2, "
 "P_eta=Proj_density(-X/eta); default eta=eta0/d (eta0>0 fixed), mu_ridge=d^-4, lambda=1. Gibbs statistic V_beta: smin_beta, beta=d^2. Z=kappa d V, kappa=16/(9pi^2). "
 "y_i=(<B_i,X>+z)/lambda, sum y_i=0; H=X-I (optimizer displacement, mandatory notation); F_P=d||P||_F^2-1=d||P^0||_F^2 (selected density of the statistic in use). "
 "T_theta: Sym0->1-perp, x->P_1perp(<B_i(theta),x>)_i; s_*=sigma_min(T_theta^*) on 1-perp; ||T^dagger||_op=1/s_*. tau_theta=max{lambda_min X: X on the trace-d common-level slice of B(theta)}; "
 "W_min=minimum-Frobenius hard dual density. c_ang (written c) = (kappa d)^2 sum_i s_i^2 y_i^2 Gamma_i(H), Gamma_i(H)=(d+2)[u_i^TH^2u_i-(u_i^THu_i)^2]-||H||_F^2; b = (kappa d/2)sum_i s_i^2(S_Ui-Id):D_i0^2V. "
 "Calibrated/shifted path W=r(Z-s), r=exp(-int a_cal), s deterministic; B=r(b-a_cal(Z-s)), C=r^2 c. Sample count m=round(mu_d-A d), mu_d=d(d+1)/4; positive A = fewer constraints. "
 "Band: B_eps={m:|m-mu_d|<=eps d^2}, i.e. A<=eps d; m/d^2 in a compact subset of (0,1/2) so CC-C028/C045 constants c0=c0(eps) apply.")
ORDER="For each fixed 0<=delta0<delta<rho<1 and fixed eta0: d->infinity first (limsup), then A->infinity. Witness: the unique optimizer (X,z) of the stated regularized statistic at each theta; no hard/Gibbs/quadratic selector identification is used except through the explicit value inequalities of T1/T2."
def A(**k): return k
T1=A(id="ZO2-WP02a-T1",name="Two-sided deterministic value/sign bridge for the quadratic (and Gibbs) statistic",status="proved_deterministic",
 statement=["Fix rows B_1..B_m (any theta), eta>=0, mu_ridge>0, lambda>0, and assume T is onto 1-perp (slice nonempty). Then "
  "tau+eta/(2d)-(mu_ridge/2)d(d-1)(1-tau)^2 <= V_eta <= tau+(eta/2)||W_min||_F^2+(lambda/2)||T^dagger||_op^2(||W_min||_F^2-1/d).",
  "Gibbs analogue: tau-log(d)/beta-(mu_ridge/2)d(d-1)(1-tau)^2 <= V_beta <= tau+(lambda/2)||T^dagger||_op^2(1-1/d).",
  "Corollary (eta=eta0/d, mu_ridge=d^-4, lambda=1, on G={s_*>=c0 d}): {Fit fails}={tau<0} implies Z_eta< s_plus:=kappa eta0/2+kappa/(2c0^2 d); {Fit}={tau>=0} implies Z_eta>= -kappa/(2d) (no Gram event needed). For constant eta the upper shift is kappa eta d||W_min||_F^2/2, bounded only under hard-optimal spread ||W_min||_F^2<=C/d (or, via ZO2-L05, a near-optimal candidate with gap a0/d and purity C/d)."],
 proof=["Dual: by the minimax computation of ZO2-L05 (compact density set, quadratic continuous), V_eta=1+min_{P density,y in 1perp}[eta||P||^2/2-b.y+lambda||y||^2/2+||P^0-T^*y||^2/(2mu_ridge)], with b=P_1perp(<B_i,I>)_i.",
  "Upper bound: W_min lies in S cap PSD, trace 1, so W_min=cI+sum_i y_iB_i with sum y_i=0, hence W_min^0=T^*y~ with y~ in 1perp and ||y~||<=||T^dagger|| ||W_min^0||_F, ||W_min^0||_F^2=||W_min||_F^2-1/d. For any X0=I+x0 on the slice (Tx0+b=0), <Y_anchor,W>=<X0,W>=1+<x0,T^*y~>=1-b.y~, so 1-b.y~=tau. Plugging (P,y)=(W_min,y~) kills the 1/mu_ridge term and gives the bound. For Gibbs use smin_beta<=lambda_min, so V_beta<=V_0 and apply the eta=0 case.",
  "Lower bound: tau<=1 (lambda_min<=mean eigenvalue). Let X_h attain tau (the superlevel sets of lambda_min on the slice are compact). X_h-tau I is PSD with trace d(1-tau), so ||X_h-tau I||_F<=d(1-tau) and ||X_h-I||_F^2=||X_h-tau I||_F^2-d(1-tau)^2<=d(d-1)(1-tau)^2. Evaluate the primal at X_h (zero residual): V_eta>=m_eta(X_h)-(mu/2)||X_h-I||^2>=tau+eta/(2d)-(mu/2)d(d-1)(1-tau)^2, using m_eta(X)>=lambda_min(X)+eta/(2d) (since ||P||_F^2>=1/d). Gibbs: smin_beta>=lambda_min-log(d)/beta.",
  "Corollary: on G, ||T^dagger||<=1/(c0 d); multiply by kappa d; for tau>=0, (1-tau)^2<=1 and mu d^3(d-1)/2<=1/(2d). Fit(m) equals {tau>=0} a.s. (model_and_units.common_level_event)."],
 numerical_check="All 5-point theta in {0,1} instances with certified hard brackets at d=8,12 satisfy both inequalities (see numerical_evidence ZO2-WP02a-N1); diagnostic only.")
T2=A(id="ZO2-WP02a-T2",name="Deterministic quadratic-versus-Gibbs value comparison",status="proved_deterministic",
 statement="For every symmetric X: eta/(2d) <= m_eta(X)-smin_beta(X) <= eta/2+log(d)/beta. Since both statistics use identical penalties, at every theta and for every row array: eta/(2d)<=V_eta-V_beta<=eta/2+log(d)/beta. With eta=eta0/d, beta=d^2: 0<=Z_eta-Z_beta<=kappa eta0/2+kappa log(d)/d.",
 proof="lambda_min(X)+eta/(2d)<=m_eta(X)<=lambda_min(X)+eta/2 (ZO2-L05) and lambda_min-log(d)/beta<=smin_beta<=lambda_min. A pointwise bound between objectives transfers to their maxima.",
 limitation="Value comparison only; the response fields b,c of the two statistics are different and are not compared.")
T3=A(id="ZO2-WP02a-T3",name="Initial reference tails for the quadratic statistic at theta=0",status="proved_actual_model",
 statement="Let eta=eta0/d, mu_ridge=d^-4, lambda=1 and Z_0(A)=kappa d V_eta at theta=0 (rows T_i e+s_iH_i0, m=round(mu_d-Ad)). For each fixed A and fixed real s: limsup_d P(Z_0(A)<=rho A+s)<=Phi((s+2kappa-(1-rho)A)/sigma) and limsup_d P(Z_0(-A)>=-rho A-s)<=Phi((s+kappa eta0/2+2kappa-(1-rho)A)/sigma), sigma^2=4/pi^2-1/4. Both tend to 0 as A->infinity, for every rho<1 and every fixed s.",
 proof=["Declared inputs at audited status: CC-C010 (kappa d tau_B => N(alpha-2kappa,sigma^2) for the theta=0 radial proxy at m=mu_d-alpha d+o(d)) and CC-C028/C045 (P(s_*(theta=0)<c0 d)<=exp(-c d) in the band).",
  "Lower tail: on {tau_0>=0}, T1 gives Z_0>=kappa d tau_0-kappa/(2d). Hence P(Z_0<=rho A+s)<=P(kappa d tau_0<=rho A+s+kappa/(2d))+P(tau_0<0); both terms are controlled by CC-C010 and Portmanteau (the Gaussian limit has a continuous cdf), giving Phi((rho A+s-A+2kappa)/sigma) (the event tau_0<0 is contained in the first event for A,d large).",
  "Upper tail: on G_0, T1 gives Z_0<=kappa d tau_0+kappa eta0/2+kappa/(2c0^2d); so P(Z_0(-A)>=-rho A-s)<=P(kappa d tau_0>=-rho A-s-kappa eta0/2-o(1))+exp(-cd)->1-Phi((-rho A-s-kappa eta0/2+A+2kappa)/sigma)."],
 note="No CLT for the quadratic statistic itself is used or claimed; only one-sided tails at the buffer scale. The same argument with T2 applies to the Gibbs statistic.")
T4=A(id="ZO2-WP02a-T4",name="Absorption of a deterministic shift in the buffered moving cutoff",status="proved_deterministic",
 statement=["Let s=s(d,A) be deterministic and a_cal deterministic L1. Put W=r(Z-s), r=exp(-int_0^theta a_cal). Then W satisfies the weak identity with B=r(b-a_cal(Z-s)), C=r^2c, sign(W_1)=sign(Z_1-s), W_0=Z_0-s, and ZO2-L01 gives P(Z_1<=s)<=P(Z_0<=s+rho A)+C1R_A/((rho-delta)A)+C2D_A/(2(rho-delta)^2A^2), where R_A is computed on the shifted window {0<r(Z-s)<rho A}.",
  "Consequently a shift with limsup_A limsup_d s^+/A<=sigma0, sigma0+rho<1, is absorbed by the A buffer given T3-type tails P(Z_0<=(rho+sigma0)A) -> 0. A bounded shift (sigma0=0), e.g. s_plus=kappa eta0/2+o(1) from T1, is enough. A shift of order d (constant eta without spread) is not.",
  "Outer-law assembly (conditional): with T1,T3,T4 and the reflected path W^-=-r(Z(-A)+kappa/(2d)), the nested outer limit follows from (E1) lim_A limsup_d R_A/A=0 and (E2) lim_A limsup_d D_A/A^2=0 for the quadratic statistic on both sides, plus integrable fields (T5)."],
 proof=["d/dtheta[r(Z-s)] has drift r(b-a_cal(Z-s)) because s is constant in theta (if s depends on theta, add -r s'); second-order coefficient r^2c. Apply ZO2-L01 verbatim to W; P(W_1<=0)=P(Z_1<=s) as r(1)>0. No bound on r(1) is used: the shift is subtracted before calibration, as required by the 'sign transfer, not value-error times r(1)' rule.",
  "Lower side: P(Fit fails at mu_d-Ad)<=P(Z_1(A)<s_plus)+P(G_1^c) (T1), then the display with s=s_plus and T3. Upper side: P(Fit at mu_d+Ad)<=P(Z_1(-A)>=-kappa/(2d))=P(W^-_1<=0) for W^-=-(Z(-A)+kappa/(2d)) (with calibration), initial tail by T3. Monotonicity of Fit in m converts the nested limit into the every-diverging-g law (primary_goal)."])
T5=A(id="ZO2-WP02a-T5",name="Regularity: C^{1,1} quadratic statistic and the angular weak identity",status="proved_deterministic",
 statement="For eta,mu_ridge,lambda>0, V_eta is C^{1,1}_loc in the row array, with gradient D_{B_i}V=-y_iX (Danskin), traceless part -y_iH. Hence D^2V exists a.e. and is locally bounded, and for h in C_b^2 and deterministic W^{1,1} cutoff translates the integrated angular identity d/dtheta E h(W_theta)=E[h'B+(1/2)h''C] holds with b defined from the a.e. Hessian and c=(kappa d)^2 sum s_i^2y_i^2Gamma_i(H) (first-order data only).",
 proof=["Phi(x,B)=m_eta(I+x)-(mu/2)||x||^2-||T_Bx+b_B||^2/(2lambda) is mu-strongly concave in x, with grad_x Phi locally Lipschitz in (x,B) (grad m_eta=Proj_density(-X/eta) is 1/eta-Lipschitz). The argmax x*(B) is therefore locally Lipschitz (strong monotonicity: ||x*(B)-x*(B')||<=L_loc||B-B'||/mu). Danskin gives grad_B V=grad_B Phi(x*(B),B), a composition of locally Lipschitz maps.",
  "Gaussian integration by parts E<H,G(H)>=E div G(H) and the spherical Stein identity E<U,G(U)>=E[S_U:DG] (CC-C017) hold for locally Lipschitz G of polynomial growth (mollify and pass to the limit). Apply them to G=D_iF(B(theta)), F=h(r(Z-s)), exactly as in CC-C018; the first-derivative term needs only C^1, the second-order term uses the a.e. Hessian of the C^{1,1} function.",
  "Time-dependent translates: the W^{1,1} approximation argument in the ZO2 comparison audit Section 4 applies unchanged."],
 limitation="Integrability: polynomial-in-d L^2 bounds for b,c of the quadratic statistic are the analogue of CC-C045/C046 (proved there for Gibbs). The proof transfers (same ridge/Gram/value arguments; m_eta is within eta/2 of lambda_min), but it is not rewritten here: listed as dependency E3.")
T6=A(id="ZO2-WP02a-T6",name="Exact split and deterministic bounds for the angular curvature field",status="proved_deterministic",
 statement=["c=c_S-c_G exactly with c_S=(kappa d)^2 sum_i y_i^2 (R_i/d)[||Hg_i||^2-(g_i^THg_i)^2/R_i]>=0 and c_G=(kappa d)^2||H||_F^2 sum_i y_i^2R_i^2/(d(d+2))>=0, g_i=sqrt(R_i)u_i the actual point (every theta). Hence |c|<=max(c_S,c_G).",
  "(F1) On E_R={max R_i<=2d} cap G_theta: |c_theta|<=4kappa^2||H||_op^2 d^3||y||^2 <= (8kappa^2/c0^2)||H||_op^2 (F_P+d mu_ridge^2||H||_F^2).",
  "(F2) On the same event: |c_theta|<=4 Ctilde_theta+4kappa^2(2+||H||_F^2/d)d^3||y||^2, Ctilde_theta=(kappa d)^2 sum_i y_i(theta)^2||X_theta g_i||^2 (equal to the endpoint energy C_OU at theta=1).",
  "KKT conversion for the quadratic statistic: T^*y=P_eta^0-mu_ridge H, so d^3||y||^2<=(2/c0^2)(F_P+d mu_ridge^2||H||_F^2) on G_theta."],
 proof=["(d+2)s_i^2=R_i^2/d, so (d+2)s_i^2u^TMu=(R_i/d)g^TMg; substitute into Gamma_i(H).",
  "F1: ||Hg_i||^2<=||H||_op^2R_i and ||H||_F^2/d<=||H||_op^2, R_i<=2d. F2: ||Hg||^2<=2||Xg||^2+2R.",
  "KKT: stationarity of the C^{1,1} concave program on the trace slice: P_eta-mu_ridge H-sum_iy_iB_i=nu I; traceless part gives T^*y=P^0-mu H; ||y||<=(||P^0||_F+mu||H||_F)/s_*; (a+b)^2<=2a^2+2b^2."])
T7=A(id="ZO2-WP02a-T7",name="Band-uniform curvature budget: D_A=O(1) uniformly in A<=eps d under spread+operator inputs",status="proved_conditional",
 statement=["Assume, for some eps>0, p,q>1 with 1/p+1/q=1 and constants K_S,K_G independent of d and of m in B_eps: (S_p) sup_theta E[F_P(theta)^p]<=K_S for the selected density P_eta, and (G2_q) sup_theta E||H_theta||_op^{2q}<=K_G. Then for all 1<=A<=eps d and d>=d0(eps): D_A=int_0^1E|C_theta|dtheta<=(8kappa^2/c0(eps)^2)(K_S^{1/p}K_G^{1/q}+O(d^-5))+Poly(d)exp(-c(eps)d), with a_cal=0 (r=1). Hence D_A/A^2<=K/A^2, so lim_A limsup_d D_A/A^2=0 on both sides (C is unchanged under reflection).",
  "Variant without operator flatness: if sup_theta E Ctilde_theta<=K_C and (S_p) hold, then, using E(||H||_F^2/d)^q=O(1) (regularized Frobenius moments, ZO2-P01/CC-C046 analogue, dependency E3 for the quadratic statistic), T6(F2) gives D_A<=4K_C+(8kappa^2/c0^2)K_S^{1/p}(2+O(1))+o(1), again uniformly in 1<=A<=eps d.",
  "Unconditional actual-model content: with only F_P<=d-1 and ||H||_op^2<=||H||_F^2=O(d) in moments, (F1) gives D_A=O(d^2) uniformly in A<=eps d, and with exactly one of S/G2 it gives O(d). Since d->infinity precedes A->infinity, neither closes E2."],
 proof="Hoelder on G cap E_R using T6(F1); the d mu^2||H||_F^2 term is O(d^{-7}*d) by Frobenius moments; the complement has probability <=exp(-cd)+m exp(-cd) (CC-C045, chi-square tails) and the fields have polynomial L^2 bounds (E3). All constants depend on m only through m/d^2 in a compact subset of (0,1/2), whence the uniformity in A<=eps d.",
 unproved=["(S_p) for P_eta at eta=eta0/d: equivalent in difficulty to Frobenius dual spread (ZO2-WP01); NOT implied by L04/L05, which need constant eta for purity transfer, and constant eta breaks the bounded bridge shift unless spread holds (T1).","(G2_q) primal operator flatness of H (open; ZO-WP05 proves operator control only for Y_anchor) or the path energy bound sup_theta E Ctilde_theta=O(1)."])
T8=A(id="ZO2-WP02a-T8",name="Adverse-drift budget: mean envelope plus centered fluctuation",status="proved_deterministic",
 statement=["Let E|B_theta| be integrable and choose the deterministic envelope v(theta)=(E B_theta)_- (B the shifted/calibrated drift). Then R_A<=int_0^1 E[|B_theta-E B_theta| 1_{0<W_theta<rho A}]dtheta<=int_0^1 sd(B_theta)P(0<W_theta<rho A)^{1/2}dtheta.",
  "Hence ZO2-L01's drift hypotheses hold if (M) limsup_A limsup_d A^{-1}int_0^1(E B_theta)_- dtheta<=delta0 and (F) lim_A limsup_d A^{-1}int_0^1 sd(B_theta)dtheta=0 (or its windowed form).",
  "(M) is a weak location statement: since int E B_theta=E W_1-E W_0 when the h(w)=w identity is justified, (M) implies E Z_1(A)>=E Z_0(A)-delta0 A-o(A) (with s fixed and a_cal=0); given T3-type means E Z_0(A)=A-2kappa+o(1) under uniform integrability, this is a positive-slope estimate E Z_1(A)>=(1-delta0)A-O(1). The comparison route therefore does not avoid a (weak, slope-only) location input unless the drift is controlled conditionally.",
  "Exact theta=0 value: beta_0(w)=E[b_0|W_0=w]=0, so the theta=0 integrand of R_A vanishes for any v>=0; no calibration is needed there (a_cal(0) arbitrary)."],
 proof=["(-beta-v)_+<=(E B-beta)_+ + (-E B-v)_+ and the second term is 0. |E B-beta(W)|=|E[B-EB|W]|<=E[|B-EB| |W] (conditional Jensen); the window indicator is W-measurable; Cauchy-Schwarz.",
  "theta=0: W_0 and all rows at theta=0 are F_0=sigma(R_i,H_i0)-measurable while u_i are independent with E S_Ui=Id on Sym0 (ZO-WP02-Q01); E[b_0|F_0]=0, then tower to sigma(W_0)."],
 unproved=["(F): a bound int sd(b_theta)=o(A) (or windowed) for the actual angular drift; its signed contractions are ZO2-WP02b's graph-matrix terms G1,G2 with genuine leave-one-out refitting. Absolute bounds are poly(d) only.","(M): bounded or slope-positive mean drift."])
T9=A(id="ZO2-WP02a-T9",name="Moving cutoff with the cutoff-weighted signed (windowed conditional) curvature",status="proved_deterministic",
 statement=["Under the hypotheses of ZO2-L01, let gamma(theta,w) be a jointly measurable version of E[C_theta|W_theta=w] (it exists: take the conditional expectation of C on ([0,1]xOmega, dtheta x P) given sigma(theta,W_theta)). Then with h_theta(w)=psi((w-a(theta))/ell), ell=(rho-delta)A:",
  "P(W_1<=0)<=P(W_0<=rho A)+C1R_A/ell+(1/(2ell^2))[int_0^1 E psi''((W_theta-a(theta))/ell)gamma_theta(W_theta)dtheta]_+ <= P(W_0<=rho A)+C1R_A/ell+C2 D_A^win/(2ell^2),",
  "D_A^win:=int_0^1E[|gamma_theta(W_theta)|1_{0<W_theta<rho A}]dtheta <= int_0^1[|E C_theta|P(0<W_theta<rho A)+E(|C_theta-E C_theta|1_{0<W_theta<rho A})]dtheta <= D_A.",
  "So E2 may be replaced by lim_A limsup_d D_A^win/A^2=0, implied by int|E c_theta|=o(A^2) and int sd(c_theta)=o(A^2). For the angular path gamma_0=0 exactly. No conditional essential supremum is used, and the global L1 moment is never converted into one.",
  "Strictness (abstract, not actual model): if C_theta=K epsilon with a Rademacher epsilon independent of (W_theta) and B=0, then D_A=K for every A while the signed cutoff term and D_A^win vanish."],
 proof=["In the proof of ZO2-L01 keep E[h_theta''(W_theta)C_theta]=ell^{-2}E[psi''(.)gamma_theta(W_theta)] (tower property; psi'' bounded, C integrable) instead of bounding it by C2E|C|/ell^2. psi'' vanishes outside [0,1], so the integrand is supported on a(theta)<W<a(theta)+ell, inside (0,rho A). Integrate in theta; positive part since only an upper bound is needed.",
  "Split gamma=E C+(gamma-E C); |gamma-E C|<=E[|C-EC| | W] and the window is W-measurable; then Cauchy-Schwarz.","Example: the weak identity holds with W constant because E[h''(W)K epsilon]=0."])
theorems=[T1,T2,T3,T4,T5,T6,T7,T8,T9]

def emb(path):
    b=open(path,'rb').read(); h=hashlib.sha256(b).hexdigest()
    if len(b)<40000: return dict(filename=os.path.basename(path),encoding='utf-8',sha256=h,bytes=len(b),content=b.decode())
    return dict(filename=os.path.basename(path),encoding='gzip+base64',sha256=h,bytes=len(b),content=base64.b64encode(gzip.compress(b)).decode())
arts=[emb(p) for p in ['qpath.py','fdcheck.py','fdcheck.out','analyze.py','run.sh','build.py','summary.json','analysis.txt']+sorted(glob.glob('runs_d*.jsonl'))]
arts.append(dict(filename='ellcore.py',note='Unmodified copy of ZO2-WP00-num_work/ellcore.py (fap_margin certified hard bracket); provenance by sha256',sha256=hashlib.sha256(open('ellcore.py','rb').read()).hexdigest()))
NUM=dict(id="ZO2-WP02a-N1",status="numerical_evidence_only",
 description="Curvature-field and bridge diagnostics for the quadratic statistic (eta=1/d, mu_ridge=d^-4, lambda=1) along the angular path theta in {0,.25,.5,.75,1}, alpha in {-1,0,1}, d in {8,12,16,20}.",
 solver="Semismooth damped Newton with exact generalized Hessian of m_eta (finite-difference checked, fdcheck.out); trace constraint by Lagrange multiplier; stop when projected KKT gradient <1e-11 or 300 iterations. Objective-error certificate ||projected gradient||^2/(2 mu_ridge) reported (max_obj_err_bound). Hard tau: certified float64 a-posteriori bracket from ellcore.fap_margin (width 1e-3/(kappa d)). float64, not exact.",
 seeds="SeedSequence(0x2A02, spawn_key=(d, alpha_index, k)); same radii, angles and Gaussian H_i0 for all theta of one sample (coupled path).",
 grid="m=round(mu_d-alpha d) (ellcore.m_rule). n per cell: 16 (d=8,12), 12 (d=16), 8 (d=20).",
 summary=summ,
 exclusions="Instances with projected KKT gradient >1e-6 are excluded and counted per cell (n_excluded_unconverged): 0 at d=8,12; 12/180 at d=16; 23/120 at d=20 (concentrated at alpha=+1, theta=1; the semismooth Newton stalls). Exclusion is not random and biases those cells. Retained instances have objective-error bound <=1.7e-8.",
 interpretation=["Bridge inequalities of T1 hold in every certified instance at d=8,12 (consistency check of a proved lemma).","E c at theta=0 is consistent with zero (exact identity).","E|c_theta| stays in about 0.02-0.4 (alpha=0,+1) and decreases from d=8 to 20 at alpha=-1 (1.15 to 0.11 at theta=1); no growth is visible. At theta near 1, E c is about -E|c|, so the curvature mean is not cancelled; T9 gains mainly through the window weight, not mean cancellation.","F_P is about 1-3 (flat), d^3||y||^2 about 10-90 and not growing, ||H||_op about 2.5-5 with a slow increase. These are consistent with (S_p) and D_A=O(1) but do not distinguish bounded from slowly growing ||H||_op.","All are float64 diagnostics at d<=20 with small n; they establish none of (S_p), (G2_q), D_A=O(1)."])
ans=[]
base=dict(definitions_and_units=UNITS,quantifiers=ORDER)
ans.append(dict(question_id="ZO2-Q02.1",status="proved_conditional",
 result_summary="Calibration: a_cal=0 (r=1) is adequate; any deterministic shift s is subtracted before calibration (T4). Envelope: v=(E B_theta)_- (T8), or v=0. Curvature: exact split c=c_S-c_G and deterministic bounds (T6) give D_A<=(8kappa^2/c0^2)K_S^{1/p}K_G^{1/q}+o(1) uniformly in 1<=A<=eps d, so D_A/A^2<=K/A^2 (T7), conditional on band-uniform L^p dual spread of P_eta and primal operator flatness (or path energy). Unconditionally only D_A=O(d^2) (O(d) with one of the two inputs), useless in the d-then-A order. Drift: R_A<=int sd(B_theta) (T8); this needs the signed leave-one-out contractions of ZO2-WP02b and a slope-type mean bound. No actual-model bound on R_A or D_A is proved.",
 precise_statement=[T6['statement'],T7['statement'],T8['statement']],
 assumptions=["Declared inputs at audited status: CC-C017/C018 (Stein kernel, angular identity), CC-C028/C045 (Gram edge, exp(-cd) failure), ZO2-P01/CC-C046 (regularized Frobenius moments; the quadratic-statistic transfer is dependency E3).","T7 hypotheses (S_p),(G2_q) are unproved."],
 proof=[T6['proof'],T7['proof'],T8['proof']],
 unproved_dependencies=T7['unproved']+T8['unproved']+["E3: polynomial L^2 bounds of b,c and Frobenius moments for the quadratic statistic (routine transfer of CC-C045/C046, not written)."],
 error_bounds=[dict(quantity="D_A",bound="(8kappa^2/c0(eps)^2)K_S^{1/p}K_G^{1/q}+O(d^-5)+Poly(d)e^{-c d}",conditions="1<=A<=eps d, (S_p),(G2_q)",A_dependence="none (band-uniform); D_A/A^2<=K/A^2"),
   dict(quantity="D_A unconditional",bound="O(d^2) uniformly in A<=eps d",conditions="proved moments only",A_dependence="none; fails the d-then-A order"),
   dict(quantity="R_A",bound="<=int_0^1 sd(B_theta)P(window)^{1/2} with v=(EB)_-",conditions="integrable B",A_dependence="open")],
 counterexample_if_any=None,numerical_evidence_refs=["ZO2-WP02a-N1"],claim_ids_affected=["ZO2-L01","ZO-WP02-Q02","ZO-WP02-Q03"],**base))
ans.append(dict(question_id="ZO2-Q02.2",status="proved_deterministic",
 result_summary="Yes as a reduction: the moving-cutoff bound holds with the cutoff-weighted signed conditional curvature int E[psi''(.)gamma_theta(W_theta)] and hence with the windowed conditional L1 quantity D_A^win<=int(|E c|+sd c)<=D_A (T9). It uses exactly this quantity, needs no conditional essential supremum, and gamma_0=0 on the angular path. Strictly weaker than global L1 (abstract Rademacher example). No actual-model bound on D_A^win is proved; its mean part int|E c| is a leave-one-out adaptivity term (E_u Gamma_i(M)=0 for u_i-independent M) and its fluctuation part is a centered row sum, both ZO2-WP02b-type contractions.",
 precise_statement=T9['statement'],assumptions=["Hypotheses of ZO2-L01 (joint measurability, integrated weak identity, integrable B,C)."],proof=T9['proof'],
 unproved_dependencies=["Actual-model bounds int|E c_theta|=o(A^2) and int sd(c_theta)=o(A^2) (or on D_A^win directly)."],
 error_bounds=[dict(quantity="curvature contribution",bound="C2 D_A^win/(2(rho-delta)^2A^2)",conditions="all d,A",A_dependence="explicit 1/A^2")],
 counterexample_if_any="Abstract (not actual model): C=K*Rademacher independent of W, B=0: D_A=K, signed term 0. Shows global L1 can be arbitrarily larger than the controlled quantity; it is not a statement about ellipsoids.",
 numerical_evidence_refs=["ZO2-WP02a-N1"],claim_ids_affected=["ZO2-L01","ZO2-C12"],**base))
ans.append(dict(question_id="ZO2-Q02.4",status="proved_actual_model",
 result_summary="For the quadratic statistic with eta=eta0/d, mu_ridge=d^-4, lambda=1: a two-sided deterministic bridge (T1): infeasible => Z_eta<kappa eta0/2+kappa/(2c0^2 d) on the Gram event; feasible => Z_eta>=-kappa/(2d) always. Initial reference tails at theta=0 follow from CC-C010 and the bridge, with explicit Gaussian bounds Phi((s+2kappa-(1-rho)A)/sigma) (T3). Yes, a bounded O(1) shift after multiplying by d is enough: it is subtracted before calibration, W=r(Z-s), and absorbed because P(Z_0<=rho A+s)->0 for fixed s; any shift <=sigma0 A with sigma0+rho<1 is absorbed (T4). Constant eta gives a shift of order d and is not absorbed unless hard-optimal (or near-optimal candidate) spread is proved. No anticoncentration and no reference CLT for the new statistic is needed. Also |Z_eta-Z_beta|<=kappa eta0/2+kappa log d/d deterministically (T2).",
 precise_statement=[T1['statement'],T2['statement'],T3['statement'],T4['statement'],T5['statement']],
 assumptions=["Declared audited inputs: CC-C010 (theta=0 radial proxy law), CC-C028/C045 (uniform Gram edge with exp(-cd) failure), common-level equivalence of Fit (model_and_units).","The outer-law assembly in T4 is conditional on E1,E2 (and E3); the bridge, tails and absorption themselves are not."],
 proof=[T1['proof'],T2['proof'],T3['proof'],T4['proof'],T5['proof']],
 unproved_dependencies=["None for the bridge/tail/absorption statements beyond the cited audited inputs. For using them in a full chain: E1 (R_A/A->0), E2 (D_A/A^2->0 or D_A^win), E3 (integrability transfer)."],
 error_bounds=[dict(quantity="upper sign shift",bound="kappa eta0/2+kappa/(2c0^2 d)",conditions="Gram event, eta=eta0/d",A_dependence="none"),
   dict(quantity="lower sign shift",bound="kappa/(2d) (deterministic, tau>=0)",conditions="mu_ridge=d^-4",A_dependence="none"),
   dict(quantity="initial tail",bound="Phi((s+2kappa-(1-rho)A)/sigma)",conditions="limsup_d, fixed A,s",A_dependence="Gaussian decay in A")],
 counterexample_if_any=None,numerical_evidence_refs=["ZO2-WP02a-N1"],claim_ids_affected=["ZO2-L01 limitations (reference law and sign bridge for changed statistic)","ZO2-L05","polar_anticoncentration.endpoint_sign"],**base))
COMP=("No. One full chain does not establish the nested outer-tail limit. With T1-T5 and T9 the quadratic-statistic comparison route is complete except for these estimates, both sides, d->infinity then A->infinity: "
 "(E1) lim_A limsup_d A^{-1} int_0^1 E[(-beta_theta(W_theta)-v(theta))_+1_{0<W_theta<rho A}]dtheta=0 for a deterministic v with limsup int v/A<=delta0; sufficient: (M) mean-drift slope bound plus (F) int sd(b_theta)=o(A) (T8). "
 "(E2) lim_A limsup_d A^{-2}D_A^win=0; sufficient: band-uniform (S_p) for P_eta at eta=eta0/d and (G2_q) operator flatness of H (or sup_theta E Ctilde_theta=O(1)) (T7), or int(|E c|+sd c)=o(A^2) (T9). "
 "(E3) polynomial L^2 bounds of b,c and Frobenius moments for the quadratic statistic (routine transfer of CC-C045/C046).")
resp=dict(schema_version="ellipsoid-zero-one-round2-response/1.0",agent_id="ZO2-WP02a",work_package_ids=["ZO2-WP02"],question_ids=["ZO2-Q02.1","ZO2-Q02.2","ZO2-Q02.4"],
 responds_to=dict(filename="ellipsoid_zero_one_round2_handoff.json",sha256=sha),
 executive_summary=["Q02.4 (proved_actual_model, from audited inputs CC-C010, CC-C028/C045): for the quadratic statistic with eta=eta0/d there is a two-sided deterministic sign bridge with bounded shifts (+kappa eta0/2+O(1/d) on the infeasible side, -kappa/(2d) on the feasible side), explicit Gaussian initial tails at theta=0, and the shift is absorbed in the A buffer by subtracting it before calibration. Constant eta would give an order-d shift and is not absorbed without spread.",
  "Q02.2 (proved_deterministic): the moving-cutoff lemma holds with the cutoff-weighted signed conditional curvature, bounded by the windowed quantity D_A^win<=int(|E c|+sd c)<=D_A. No essential supremum is needed, and gamma_0=0.",
  "Q02.1 (proved_conditional): exact split c=c_S-c_G and deterministic bounds give D_A=O(1) uniformly in 1<=A<=eps d under band-uniform dual spread and operator flatness (so D_A/A^2<=K/A^2). Unconditionally only O(d^2). Drift: v=(E B)_- reduces R_A to centered fluctuations plus a slope-type mean bound. Both remain open.",
  "Completion: "+COMP],
 answers=ans,
 claim_updates=[dict(claim_id="ZO2-L01 limitation 'reference law and sign bridge must be re-established for a changed statistic'",new_status="resolved for the quadratic statistic with eta=eta0/d (T1,T3,T4)",reason="deterministic two-sided bridge plus CC-C010; no anticoncentration needed thanks to the A buffer"),
  dict(claim_id="polar_anticoncentration.endpoint_sign",new_status="superseded for the buffered route",reason="the sign event is needed only up to a bounded shift; T1 gives it deterministically on the Gram event, for Gibbs and quadratic statistics"),
  dict(claim_id="ZO2-L01 curvature hypothesis D_A=o(A^2)",new_status="weakened to D_A^win=o(A^2) (T9)",reason="signed conditional curvature on the window suffices"),
  dict(claim_id="ZO-WP02-Q02 width bound",new_status="refined (T6/T7)",reason="max instead of sum of the two bracket parts, explicit constants 8kappa^2/c0^2, band-uniform A-dependence, endpoint-energy variant F2; still conditional on (S) and G2"),
  dict(claim_id="ZO2-L05 constant-eta option for the outer route",new_status="flagged",reason="constant eta gives an order-d bridge shift unless hard-optimal or near-optimal spread is proved, so it cannot be absorbed by the A buffer alone")],
 new_theorems=theorems,counterexamples=[dict(id="ZO2-WP02a-X1",type="abstract inference only, not the actual model",statement=T9['statement'][-1])],
 numerical_evidence=[NUM],artifacts=arts,
 remaining_obstructions=[COMP,"(S_p) for P_eta at eta=eta0/d is not provided by ZO2-L04/L05 (they transfer purity at constant eta). Choosing constant eta for purity breaks the bounded bridge shift, so the two eta regimes pull in opposite directions unless hard-optimal spread is proved."],
 recommended_next_questions=["Prove (S_p) directly for P_eta with eta=eta0/d (Theta(d) eigenvalues of X within O(1/d) of lambda_min with flat weights), or prove that a mixed choice eta=eta0/d for the bridge and constant eta only inside the field estimates is coherent (it is not; the fields belong to one statistic).","Bound int|E c_theta| through the leave-one-out adaptivity of Gamma_i(H) (ZO2-WP02b contractions) and int sd(c_theta) via the corrected double-resampling identity (ZO2-C07).","Prove the slope-type mean bound (M): E Z_1(A)-E Z_0(A)>=-delta0 A, e.g. via pathwise monotonicity in m and a deletion slope lower bound (ZO2-WP03)."],
 completion_answer=COMP,
 coordination_record=dict(witness="unique optimizer of the quadratic statistic eta=eta0/d at each theta; hard tau and W_min only through T1 inequalities",units=UNITS,conditioning="F_0=sigma(R_i,H_i0) at theta=0; windows conditioned on sigma(W_theta)",order_of_limits=ORDER))
json.dump(resp,open(OUT,'w'),indent=1)
# validate
R=json.load(open(H))['response_contract']
o=json.load(open(OUT))
assert all(k in o for k in R['required_top_level_fields'])
for a in o['answers']:
    assert all(k in a for k in R['answer_required_fields']),a['question_id']
    assert a['status'] in R['allowed_statuses']
for t in o['new_theorems']: assert t['status'] in R['allowed_statuses']
assert o['numerical_evidence'][0]['status'] in R['allowed_statuses']
print('valid',OUT,os.path.getsize(OUT))
