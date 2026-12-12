import json, hashlib, os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
W=os.path.dirname(os.path.abspath(__file__))
OUT=str(_CLT / 'ellipsoid_clt_answers/zo/ellipsoid_zo_response_ZO-WP00.json')
EX=json.load(open(os.path.join(W,'exact_zo_results.json')))
code=open(os.path.join(W,'exact_zo.py')).read(); me=open(os.path.abspath(__file__)).read()
sha=lambda s: hashlib.sha256(s.encode()).hexdigest()
UNITS=('Radial units (model_and_units.radial_units): c_i=(d-2)/||g_i||^2, E c=1, q=2/(d-2), v^2=Var c=q/(1-q)=2/(d-4), xi=(c-1)/v; generator sum_i[(1-c_i)d_i+q c_i^2 d_ii]. '
       'Trace gauge for polar directions: F(c)={X: Tr X=d, U(X)=kappa c for some real kappa}, U(X)_i=u_i^TXu_i, ||u_i||=1 so U(I)=1; kappa(X) is the common multiplier (linear in X on F(c) when c != 0); tau(c)=sup_{X in F(c)} lambda_min(X).')
A=[]
A.append(dict(question_id='ZO-WP00-Q01',status='proved',
 result_summary=('ZO-C01 is accepted. The correct raw radial Stein discrepancy is q c^2 - v^2 = q v^2(xi^2-1) + 2 q v xi = v^2[q(xi^2-1) + 2 sqrt(q(1-q)) xi]. The WP03-L9 display omitted the factor v^2 on the linear term. '
   'The error is confined to that display and to the restatement in the Q03.5 summary. Everything quantitative in WP03-L9 survives unchanged: the exact smart-path identity, the exact second form E[(qc^2-v^2)h(c)] = (q^2/(1-q)) E[(c^2+c^3)h\'(c)] (re-verified exactly), E[(qc^2-v^2)(c-1)] = kappa_3/2 with kappa_3=16/((d-4)(d-6)), the leading correction B_3=(kappa_3/6) sum_i E d_i^3 f, and its value (8c_star/(3d))(1+O(1/d)) sum_i E d_i^2 y_i. All of these were derived from the exact moment identity, not from the mistyped decomposition. '
   'The bracket v^{-2}(qc^2-v^2) = q(xi^2-1)+2sqrt(q(1-q))xi is exactly the standardized RAD-C009 generator discrepancy; the WP03 sentence equating the RAW discrepancy with it is corrected accordingly.'),
 precise_statement='For every d>4 and c=1+v xi: q c^2 - v^2 = v^2[q(xi^2-1)+2 sqrt(q(1-q)) xi]. In WP03-L9 replace "q c^2 - v^2 = q v^2(xi_c^2-1)+2 sqrt(q(1-q)) xi_c" by this identity; all other WP03-L9 conclusions stand as stated.',
 definitions_and_units=UNITS,quantifiers='All d>4 (identity); d>6 for kappa_3; d>8 for the h=c^k checks with k<=3 at the displayed d.',assumptions=[],
 proof=['q c^2 = q + 2qv xi + q v^2 xi^2 and q - v^2 = q - q/(1-q) = -q^2/(1-q) = -q v^2, so q c^2 - v^2 = q v^2(xi^2-1) + 2 q v xi.',
   '2 q v = 2 q sqrt(q/(1-q)) = v^2 * 2 sqrt(q(1-q)) since v^2 * sqrt(q(1-q)) = q sqrt(q)/sqrt(1-q) = q v.',
   'Exact check (embedded exact_zo.py): identity holds identically in xi for q=2/(d-2), every d=6..40; the old display is false (e.g. d=10).',
   'Downstream audit: the only uses of the decomposition in WP03 are the WP03-L9 conclusion display and the Q03.5 result_summary. B_3, kappa_3/6, the smart-path formula, and the numerical true-vs-Gaussianized center shifts were computed from moments or directly, so they are unchanged.'],
 unproved_dependencies=[],error_bounds=[],counterexample=None,
 numerical_evidence=dict(exact=True,method='sympy exact rational arithmetic',results={k:EX[k] for k in EX if k.startswith('C01') or k.startswith('WP03_L9')}),
 source_references=[dict(source='ZO-C01 (review)',use='correction accepted and propagated')]))

A.append(dict(question_id='ZO-WP00-Q02',status='proved',
 result_summary=('ZO-C02 is accepted: the WP03-L5T finite-shift statement is false, confirmed exactly. In d=2 with u1=e1, u2=(e1+e2)/sqrt2, c=(1,2): tau(c)=1-1/sqrt5 with kappa=3/5 and tau(c+1)=1-1/sqrt13, while the old-optimizer transform gives 1-sqrt5/8, strictly smaller. Three orthogonal block copies give a spanning d=6 example with the same values. '
   'Repaired finite transformation (proved). For s real, the map X -> X\'=(X+kappa(X)sI)/(1+kappa(X)s) is a bijection from {X in F(c): 1+kappa(X)s>0} onto {X\' in F(c+s1): 1-kappa(X\')s>0}, with kappa(X\')=kappa/(1+kappa s) and lambda_min(X\')=(lambda_min X + kappa s)/(1+kappa s). Hence tau(c+s1) = max{ sup over old X in F(c) with 1+kappa(X)s>0 of (lambda_min X+kappa(X)s)/(1+kappa(X)s), sup over new X\' in F(c+s1) with kappa(X\')s>=1 of lambda_min X\' }. The sup over all admissible old matrices reproduces 1-1/sqrt13 exactly in the counterexample. '
   'Derivative at zero (proved separately, Danskin). If the optimal set S*(c) is nonempty, then the one-sided derivatives along 1 are D_+ tau = (1-tau) max_{S*} kappa and D_- tau = (1-tau) min_{S*} kappa. At differentiability points sum_i d_i tau = kappa(1-tau) with kappa constant on S*. Exact check in the counterexample: derivative 3sqrt5/25 = kappa(1-tau). '
   'So the trace-chaos identity of WP03-L5T, which uses only the derivative, survives with its original regularity hypothesis.'),
 precise_statement=('Lemma ZO00-L2 (finite shift). Let c in R^m with F(c),F(c+s1) as defined; for X in F(c) put kappa=kappa(X). (a) If 1+kappa s>0, X\'=(X+kappa s I)/(1+kappa s) lies in F(c+s1), kappa(X\')=kappa/(1+kappa s), lambda_min X\'=(lambda_min X+kappa s)/(1+kappa s), and 1-kappa(X\')s = 1/(1+kappa s) > 0. (b) Conversely every X\' in F(c+s1) with 1-kappa\' s>0 is the image of X=(1+kappa_X s)X\'-kappa_X s I in F(c), where kappa_X=kappa\'/(1-kappa\' s) and 1+kappa_X s=1/(1-kappa\' s)>0. (c) Therefore tau(c+s1)=max(T_1(s),T_2(s)), T_1(s)=sup_{X in F(c),1+kappa(X)s>0}(lambda_min X+kappa(X)s)/(1+kappa(X)s), T_2(s)=sup{lambda_min X\': X\' in F(c+s1), kappa(X\')s>=1} (sup of empty set = -inf). '
   'Lemma ZO00-L2D (derivative). Assume tau(c) is attained, S*(c) the optimal set. Then s -> tau(c+s1) has one-sided derivatives at 0: D_+ = (1-tau(c)) max_{X in S*} kappa(X), D_- = (1-tau(c)) min_{X in S*} kappa(X) (as the derivative of s at s=0-). In particular at a point of differentiability of tau, 1.grad tau = kappa(1-tau) for every optimal X.'),
 definitions_and_units=UNITS,quantifiers='Every d>=2, m with F(c) nonempty; Lemma L2D for c with tau(c) attained (e.g. generic u spanning, m<=p, c with no zero sum issues).',
 assumptions=['L2D uses: the superlevel set {X in F(c): lambda_min X >= tau(c)-1} is compact (trace fixed, eigenvalues bounded below hence above), and kappa is continuous (linear) on it.'],
 proof=['(a) U(I)=1, so U(X+kappa s I)=kappa(c+s1) and Tr(X+kappa sI)=d(1+kappa s); divide by 1+kappa s>0. lambda_min is positively homogeneous and translation equivariant.',
   '(b) Solve kappa\'=kappa/(1+kappa s) for kappa: kappa=kappa\'/(1-kappa\' s) and 1+kappa s=1/(1-kappa\' s)>0; invert the affine map. (a),(b) are mutually inverse, so the admissible sets correspond bijectively; (c) follows by splitting F(c+s1) according to the sign of 1-kappa\' s.',
   'Error in the old statement: it maximized only over S*(c). For finite s the maximizer of (lambda_min X+kappa s)/(1+kappa s) over old X generally has a different kappa: in the example it is kappa=5/8 (new multiplier 5/13), not the old optimum 3/5, so the restriction is a strict lower bound. Exact evaluation: embedded exact_zo.py (C02 entries).',
   'd=6 spanning version: block-diagonal copies. Conjugation by diag(+-I_2,...) and block permutations preserve constraints, trace and lambda_min, and lambda_min is concave, so an optimizer may be taken block-diagonal with equal blocks of trace 2. The d=6 values therefore equal the d=2 values.',
   'L2D: on any trace-d X with lambda_min X >= -1, ||X||_* <= 3d, and averaging the constraints gives |kappa(X)| |sum_i c_i| = |Tr(B X)| <= ||B||_op 3d with B=sum_i u_iu_i^T, so |kappa| <= K uniformly for c\' near c (sum c_i != 0). tau is continuous near c, so for |s| small every near-optimal X\' for tau(c+s1) has lambda_min >= -1, hence |kappa\'| <= K, and for |s| < 1/(2K) the region kappa\' s >= 1 of T_2 contains no near-optimal point. Hence tau(c+s1)=sup_{X in compact} phi_s(X) with phi_s(X)=(lambda_min X+kappa s)/(1+kappa s), jointly continuous and C^1 in s with d/ds phi_0 = kappa(1-lambda_min X). Danskin\'s theorem gives D_+ = max_{S*} kappa(1-tau) and D_- = min_{S*} kappa(1-tau).',
   'Exact check: in the d=2 example d/ds tau(c+s1)|_{s=0} = 3sqrt5/25 = kappa(1-tau) (sympy).'],
 unproved_dependencies=['For the WP03-L5T trace-chaos identity: local Lipschitz regularity of tau(.;u) in c with weighted-square-integrable gradient (unchanged original hypothesis).'],
 error_bounds=[],
 counterexample=dict(object='d=2, u1=e1, u2=(e1+e2)/sqrt2, c=(1,2), Tr X=2, s=1; X(kappa)=[[kappa(1+s),kappa(2+s)-1],[kappa(2+s)-1,2-kappa(1+s)]]',
   values=dict(tau_c=EX['C02_tau(c)'],kappa_c=EX['C02_kappa(c)'],tau_c_plus_1=EX['C02_tau(c+1)'],old_optimizer_transform=EX['C02_old_optimizer_transform'],repaired_sup=EX['C02_repaired_sup_over_all_feasible']),
   verification='exact sympy: restricted value strictly smaller; repaired sup equals the true value; derivative matches.'),
 numerical_evidence=dict(exact=True,method='sympy exact',results={k:EX[k] for k in EX if k.startswith('C02')}),
 source_references=[dict(source='Danskin\'s theorem (J. M. Danskin, The Theory of Max-Min, Springer 1967; also Bonnans-Shapiro, Perturbation Analysis of Optimization Problems, Springer 2000, Thm 4.13)',use='one-sided derivative of a max over a compact set')]))

A.append(dict(question_id='ZO-WP00-Q03',status='conditional_result',
 result_summary=('ZO-C05 is accepted and repaired. For a pointed closed convex cone C, sum_{k>=0} Psi_C(k) = delta(C) + (1/2) 1_{C != {0}}. The corrected exact frozen-direction capacity difference is eps_frozen = E delta(PSD cap u^perp) - delta(PSD) + 1 - (1/2) P(PSD cap u^perp = {0}). This agrees with the CC-WP04 expression E delta - (delta(PSD)-1+v_0) iff P(C(u)={0}) = 2v_0(PSD) (true for uniform u). '
   'For the actual row u=dir(gg^T-I), d>=2, the zero-section event is exactly {||g||^2<1}, so P = P(chi^2_d<1). For d=2 this is 1-e^{-1/2} = 0.393 versus 2v_0(PSD_2) = 1-1/sqrt2 = 0.293 (exact), so the correction is O(1) at d=2. It is below 1e-8 for d>=16, so the CC-WP04 numerical eps values at d=16-64 are unaffected beyond their MC errors (baseline rows are sign-definite only with probability exp(-Omega(d^2))). '
   'The non-frozen HC sum is unchanged. For the n-dependent freezing error I prove an exact representation and an explicit second-order bound, but only under a stated directional-regularity hypothesis, which is why the status is conditional.'),
 precise_statement=('(i) For pointed C: sum_k Psi_C(k) = delta(C)+sum_{n odd}v_n(C) = delta(C)+(1/2)1_{C!={0}}. '
   '(ii) eps_frozen(b) := sum_k [E Psi_{C(u)}(k) - Psi_PSD(k+1)] = E delta(C(u)) - delta(PSD) + 1 - (1/2)P(C(u)={0}), u=dir(b), C(u)=PSD cap u^perp. '
   '(iii) For b=Q=(gg^T-I)/sqrt2: C(u)={0} iff ||g||^2<1 (a.s.), so P(C(u)={0})=P(chi^2_d<1). '
   '(iv) Exact freezing representation: E N_b - E N_H - eps_frozen(b) = sum_{n>=2} E[f_{n-2}(b-W_n) - f_{n-2}(b)], f_k(x):=Psi_{C(dir x)}(k), W_n ~ N(0,I_p/(n-1)) canonical Gaussian independent of b; the first-order term vanishes by W -> -W symmetry: E f(b-W)-f(b) = (1/2)E[f(b+W)+f(b-W)-2f(b)]. '
   '(v) Conditional bound: if f_k is C^2 on the segments with H_n := E sup_{|t|<=1} ||D^2 f_{n-2}(b+tW_n)||_op < inf, then |E N_b - E N_H - eps_frozen| <= sum_{n>=2} p H_n/(2(n-1)).'),
 definitions_and_units='Psi_C(k)=2 sum_{j>=1 odd} v_{k+j}(C) with intrinsic volumes in the ambient space of C; delta=statistical dimension; N_b, N_H as in CC-WP04 Lemma HC; p=d(d+1)/2.',
 quantifiers='Every d>=2 for (i)-(iv); (v) under its hypothesis.',
 assumptions=['(v): second-order regularity of the direction-to-kinematic-probability map f_k along the Gaussian perturbation segments (open; not verified).'],
 proof=['(i) sum_k 2 sum_{j odd} v_{k+j} = sum_n v_n * 2*#{j odd, 1<=j<=n} = sum_n v_n(n+1_{n odd}) = delta + sum_{n odd} v_n. For a closed convex cone that is not a subspace, conic Gauss-Bonnet gives sum_n (-1)^n v_n = 0; with sum_n v_n=1 the odd sum is 1/2 (Amelunxen-Lotz-McCoy-Tropp 2014, Fact 2.1/Prop. 5.6). For C={0}: v_0=1, the odd sum and delta vanish, and the total is 0, not 1/2. A pointed cone (e.g. PSD cap u^perp) is a subspace only if it is {0}.',
   '(ii) Freeze u in Lemma HC: sum_k E Psi_{C(u)}(k) = E delta(C(u)) + (1/2)(1-P(C(u)={0})); sum_{k>=0} Psi_PSD(k+1) = [delta(PSD)+1/2] - Psi_PSD(0) and Psi_PSD(0)=2 sum_{j odd}v_j(PSD)=1. Subtract.',
   '(iii) gg^T-I has eigenvalues ||g||^2-1 (once) and -1 (d-1 times, d>=2). PSD cap (gg^T-I)^perp = {0} iff gg^T-I is definite (strict separation of PSD), iff ||g||^2<1 (it cannot be positive definite since d>=2). If ||g||^2>=1, X=vv^T with (g.v)^2=||v||^2 exists.',
   'Uniform u: C(u)={0} iff u or -u in int PSD, probability 2v_0(PSD) (v_0=P(Proj_PSD G=0)=P(G in NSD), and int PSD = -int NSD).',
   'd=2 exact: PSD_2 in Frobenius-orthonormal coordinates is the circular cone of half-angle pi/4, so v_0 = (1-cos(pi/4))/2 and 2v_0 = 1-1/sqrt2; P(chi^2_2<1)=1-e^{-1/2} (embedded check).',
   '(iv) In Lemma HC the n-th term is E[Psi_{C(u_n)}(n-2)], u_n=dir(b-barG_{n-1}), with barG_{n-1} ~ N(0,I/(n-1)) independent of b and of the Haar span of G_j-barG. The frozen term replaces b-barG by b. Symmetrize W.',
   '(v) Taylor with integral remainder along t -> b+tW, together with E||W||_F^2 = p/(n-1).',
   'Scope: f_k is degree-0 homogeneous, so D^2 f ~ ||x||^{-2} x (angular Hessian), and ||b||^2 ~ p; a bound H_n = O(h/p) with angular Hessian h would give total error O(h sum_n 1/n) = O(h log d). Bounding h near the kinematic transition k ~ delta(C) is the open part.'],
 unproved_dependencies=['Directional second-order regularity of k -> Psi_{C(dir x)}(k) (hypothesis of (v)).'],
 error_bounds=[dict(quantity='zero-section correction',bound='(1/2)|P(chi^2_d<1) - 2v_0(PSD)| <= (1/2)P(chi^2_d<1) + v_0 <= (1/2)(e/d)^{d/2}+v_0',conditions='actual row, d>=2 (Chernoff: P(chi^2_d<1) <= (e/d)^{d/2})',critical_scale_consequence='negligible for d>=16 (< 1e-8); O(1) only at tiny d'),
   dict(quantity='freezing error',bound='sum_{n>=2} p H_n/(2(n-1))',conditions='hypothesis (v)',critical_scale_consequence='O(h log d) if H_n=O(h/p); needs h=o(d/log d) for an o(d) center statement')],
 counterexample=dict(object='d=2, actual row: P(C(u)={0})=1-e^{-1/2} != 2v_0(PSD_2)=1-1/sqrt2',verification='exact'),
 numerical_evidence=dict(exact=True,results={k:EX[k] for k in EX if k.startswith('C05')}),
 source_references=[dict(source='Amelunxen, Lotz, McCoy, Tropp, Living on the edge: phase transitions in convex programs with random data, Inf. Inference 3 (2014), https://arxiv.org/abs/1303.6672',use='conic Gauss-Bonnet and kinematic formula')]))

A.append(dict(question_id='ZO-WP00-Q04',status='proved',
 result_summary=('Two repairs, both proved. '
   '(1) Global heteroskedastic Gaussian characterization (repairs CC-WP08-L3, accepting ZO-C06). The weak identity (c p)\'=a p is exact. Gaussian N(m,v) implies a=c\'-c(z-m)/v whenever c is locally absolutely continuous. The converse holds only with global hypotheses: p>0 a.e. on all of R (connected full support), c>0 everywhere and locally absolutely continuous, and cp locally absolutely continuous on R. The truncated Gaussian on (-1,1) with c=1-z^2, a=z^3-3z satisfies the identity, the relation and zero boundary flux, yet is not Gaussian; this was verified exactly, including E[psi\'(Z)c+psi(Z)a]=0 for a test polynomial. '
   '(2) Two-time replacement for the WP03-L8 diagonal estimate (repairs the CC-revised H_SUSC_diag, accepting ZO-C04). The diagonal part of E Gamma(T_F) is bounded by 6q^3 (int_0^inf D_2(t)^{1/2} dt)^2 with the genuinely two-time quantity D_2(t)=E sum_j Hhat_jj(C_0)^2 R_j(t)^2 ghat_j(C_t)^2. Separated Holder (each factor at its own stationary time) gives D_2(t) <= rho(t)^2 sum_j ||Hhat_jj||_{L4}^2 ||ghat_j||_{L8}^2, where rho(t)=||R_1(t)||_{L8} <= min(1, K exp(8qt)/(exp((1+q)t)-1)) and K=2^{1/8}(1+q)(E c^8)^{1/8}, so int rho = O(1) uniformly in d>16. '
   'The same-point product norm ||(c_j^2 d_j y_j)(c_j y_j)||_{L4} criterion and its "coincidence" interpretation are withdrawn.'),
 precise_statement=('Theorem ZO00-L4a. Let Z be real with E[psi\'(Z)C+psi(Z)A]=0 for all psi in C_c^infinity(R), E|A|+E|C|<inf, and let a(z)=E[A|Z=z], c(z)=E[C|Z=z]. Suppose Z has a density p with p>0 a.e. on R, c>0 on R, c and cp locally absolutely continuous on R. Then (cp)\'=ap a.e., and Z~N(m,v) iff a=c\'-c(z-m)/v a.e. Without the full-support and positivity hypotheses the "if" direction is false (truncated-Gaussian counterexample). '
   'Theorem ZO00-L4b. In the setting of WP03-L8 (fixed u, d>16, F in C^2), with Hhat=Dhat+Ohat (diagonal plus off-diagonal) and uhat_j(c)=int_0^inf E[R_j(t) ghat_j(C_t)|C_0=c]dt: E Gamma(T_F) <= q^3[12 E(||ghat||_inf^2||uhat||^2) + 6E||Dhat uhat||^2 + 6E||Ohat uhat||^2 + 3E(||Hhat_U||_op^2||ghat||^2)], and E||Dhat uhat||^2 <= (int_0^inf D_2(t)^{1/2}dt)^2 <= Lambda0^2 sum_j ||Hhat_jj||_{L4}^2||ghat_j||_{L8}^2, Lambda0=int_0^inf rho(t)dt <= max(log2/(1+q), log(2K)/(1-7q)) + 1/(1-7q).'),
 definitions_and_units=UNITS+' ghat_j=c_j d_jF, Hhat_ij=c_ic_j d_ijF, R_j(t)=c_jJ_j(t)/C_{t,j} in (0,1], C_t the synchronous stationary radial flow, L^p norms under the stationary product law.',
 quantifiers='L4a: any fixed law; L4b: every d>16, every generic u, every F in C^2 with the displayed moments finite.',assumptions=[],
 proof=['L4a, identity: put h\'=psi and condition on Z: E[psi\'(Z)c(Z)+psi(Z)a(Z)]=0 for all test psi, i.e. -(cp)\'+ap=0 in D\'(R).',
   'L4a, if: F=cp>0 a.e. and locally absolutely continuous on R; (log F)\' = a/c = c\'/c-(z-m)/v a.e.; since log c is locally absolutely continuous (c>0 continuous), log p = log F - log c = -(z-m)^2/(2v)+const on the connected set R. Normalization gives N(m,v).',
   'L4a, only if: for p Gaussian and c locally absolutely continuous, (cp)\'/p = c\'-c(z-m)/v.',
   'L4a, counterexample: on (-1,1), p proportional to exp(-z^2/2), c=1-z^2, a=z^3-3z; (cp)\'=(z^3-3z)p and a=c\'-cz exactly; cp vanishes at +-1, so the weak identity holds for all smooth psi (checked by exact integration). Realize (Z,A,C)=(Z,a(Z),c(Z)). Full support and c>0 fail.',
   'L4b: ||x+y+z||^2<=3(...) gives the WP03-L8 split; then ||Dhat uhat+Ohat uhat||^2 <= 2||Dhat uhat||^2+2||Ohat uhat||^2.',
   'Minkowski in L^2(P x counting measure over j): ||(Dhat_jj(C_0) uhat_j(C_0))_j|| <= int_0^inf ||(Dhat_jj(C_0) E[R_j(t)ghat_j(C_t)|C_0])_j|| dt <= int_0^inf D_2(t)^{1/2} dt by conditional Jensen (Dhat(C_0) is C_0-measurable). This is the step the earlier same-point version skipped.',
   'Separated Holder with exponents 4,8,8 (1/4+1/8+1/8=1/2): E[Dhat_jj(C_0)^2 R_j^2 ghat_j(C_t)^2] <= ||Dhat_jj(C_0)||_4^2 ||R_j(t)||_8^2 ||ghat_j(C_t)||_8^2, and C_0, C_t are both stationary, so the outer norms are one-time norms. R_j(t) has the same law for all j.',
   'rho(t): R <= min{1, (1+q)c e^{sqrt(2q)M_t}/(e^{(1+q)t}-1)} with M_t=max_{s<=t}B_s =d |B_t|; independence of c and B; E e^{8 sqrt(2q)|B_t|} <= 2e^{64qt}. Integrate as in WP03-L8; no max over m coordinates appears, so there is no log d loss.'],
 unproved_dependencies=[],
 error_bounds=[dict(quantity='diagonal Stein-kernel term',bound='6 q^3 Lambda0^2 sum_j ||c_j^2 d_jj F||_{L4}^2 ||c_j d_jF||_{L8}^2',conditions='d>16, F in C^2',critical_scale_consequence='For F=c_star d beta phi_eps: about 48 c_star^4 d Lambda0^2 sum_j ||c_j^2 d_jy_j||_4^2 ||c_jy_j||_8^2 must vanish (corrected H_SUSC_diag); open.')],
 counterexample=dict(object='truncated Gaussian on (-1,1), c=1-z^2, a=z^3-3z',verification='exact sympy (C06 entries)'),
 numerical_evidence=dict(exact=True,results={k:EX[k] for k in EX if k.startswith('C06')}),
 source_references=[dict(source='Own derivation; Minkowski/Holder/conditional Jensen are standard.',use='L4b')]))

CU=[
 dict(claim_id='WP03-L9',assessment='repaired',reason='ZO-C01: display corrected (factor v^2); smart-path identity, second formula, kappa_3/6 and B_3 unchanged.'),
 dict(claim_id='WP03 Q03.5 summary',assessment='repaired',reason='Same display; the standardized bracket equals the RAD-C009 discrepancy; numerical center shifts unchanged.'),
 dict(claim_id='WP03-L5 (i)-(iv)',assessment='unchanged',reason='Exact trace-chaos identity and weighted variance floor 2c_star^2-o(1) unaffected.'),
 dict(claim_id='WP03-L5 (v) anti-delocalization corollary',assessment='repaired',reason='ZO-C03: keep only the weighted expectation bound d E[sum c_i^2 y_i^2|u] >= (d-2)^3(1-E phi)^2/(4m(d+6)). WITHDRAW "participation number at most d(1+o(1)) in mean" and "answers the lower half of RAD-Q006" (E S >= a does not bound E(1/S) or give typical delocalization).'),
 dict(claim_id='WP03-L5T finite-shift statement',assessment='withdrawn',reason='ZO-C02, exact counterexample; replaced by ZO00-L2 (all admissible matrices, denominator conditions).'),
 dict(claim_id='WP03-L5T derivative identity sum_i d_i tau_tr = kappa(1-tau_tr)',assessment='repaired',reason='Now proved via ZO00-L2D (Danskin) at differentiability points; one-sided derivatives given in general.'),
 dict(claim_id='WP03-L5T trace-chaos identity and limit 2c_star^2(E kappa(1-tau))^2',assessment='conditional',reason='Unchanged conditional status: rests only on L2D plus the original local-Lipschitz regularity hypothesis.'),
 dict(claim_id='WP03-L5T kappa -> 1 bound',assessment='unchanged',reason='Nuclear-norm argument independent of the finite-shift claim.'),
 dict(claim_id='WP03-L6 (Haar scaling identity)',assessment='unchanged',reason='Its transformation X -> (1+delta)X - delta I is applied to ALL trace-d feasible matrices (a global bijection), not only to optimizers.'),
 dict(claim_id='WP03-L1, L2, L3, L4, L7, L10, L11, L12, L13',assessment='unchanged',reason='Not affected by ZO-C01..C06.'),
 dict(claim_id='WP03-L8 main inequality',assessment='unchanged',reason='The unsplit L^8 bound with Lambda_d was proved with separate Holder norms and is valid.'),
 dict(claim_id='WP03 Q03.1 H_SUSC_diag (CC-round revision, same-point product norm)',assessment='withdrawn',reason='ZO-C04; replaced by the two-time D_2 criterion or the separated-norm criterion of ZO00-L4b.'),
 dict(claim_id='WP03 Q03.1 conditional CLT corollary',assessment='conditional',reason='Remains conditional; now with H_SUSC_off plus the corrected H_SUSC_diag of ZO00-L4b.'),
 dict(claim_id='CC-WP08-L3',assessment='repaired',reason='ZO-C06; the identity is a necessary relation, and the iff holds only under the global hypotheses of ZO00-L4a.'),
 dict(claim_id='CC-WP08 Q08.2 statement "Z is N(m,v) iff alpha=c\'-c(z-m)/v"',assessment='repaired',reason='Add full support, c>0 and local absolute continuity; numerical conclusions of Q08.2 unchanged.'),
 dict(claim_id='CC-WP08-L1, L2, L4, L5; Q08.1',assessment='unchanged',reason='Not affected.'),
 dict(claim_id='CC-WP04 Lemma HC (non-frozen sum)',assessment='unchanged',reason='ZO-C05 concerns only the frozen corollary.'),
 dict(claim_id='CC-WP04 frozen-direction corollary',assessment='repaired',reason='Add the zero-section term: eps_frozen = E delta(C(u)) - delta(PSD) + 1 - (1/2)P(C(u)={0}); for actual rows P=P(chi^2_d<1).'),
 dict(claim_id='CC-WP04 numerical eps_P, eps_R values (d=16-64)',assessment='unchanged',reason='The zero-section correction is < 1e-8 at d>=16 for actual rows and exp(-Omega(d^2)) for baseline rows, far below the MC errors. They remain frozen-direction quantities whose freezing error is conditional (ZO00 Q03 (v)).'),
 dict(claim_id='review1 SC-L1 / CC-WP04 statement that frozen eps is the exact capacity cost',assessment='conditional',reason='Exact only up to the freezing error of ZO00 Q03 (iv)-(v).')]

R=dict(schema_version='ellipsoid-zero-one-response/1.0',agent_id='radial_stein',work_package_ids=['ZO-WP00'],answers=A,claim_updates=CU,
 artifacts=[dict(name='exact_zo.py',purpose='exact sympy checks for ZO-C01, C02, C05, C06',encoding='utf-8',sha256=sha(code),content=code,reproduction='python3 exact_zo.py  (sympy)'),
            dict(name='exact_zo_results.json',purpose='output of exact_zo.py',encoding='utf-8',content=json.dumps(EX),sha256=sha(json.dumps(EX))),
            dict(name='build_zo00.py',purpose='builds this JSON',encoding='utf-8',sha256=sha(me),content=me)],
 remaining_obstructions=['Freezing error in the frozen-direction capacity formula: needs a second-order directional regularity bound for the kinematic probability near its transition (ZO00 Q03 (v)).',
   'Corrected H_SUSC_diag and H_SUSC_off for the regularized witness remain unproved; they are needed only for the CLT route, not for the 0-1 law.',
   'WP03-L5T trace-chaos identity still needs local Lipschitz regularity of tau_tr in c.'],
 recommended_next_questions=['Bound the angular Hessian of x -> Psi_{PSD cap dir(x)^perp}(k) near k ~ delta, to turn the frozen one-row costs into exact capacity costs up to o(d).',
   'For the 0-1 program, use only the first-order (Poincare) radial bounds (WP03-L2, L5), which are unaffected by these corrections.'])
req=['schema_version','agent_id','work_package_ids','answers','claim_updates','artifacts','remaining_obstructions','recommended_next_questions']
af=["question_id","status","result_summary","precise_statement","definitions_and_units","quantifiers","assumptions","proof","unproved_dependencies","error_bounds","counterexample","numerical_evidence","source_references"]
assert all(k in R for k in req)
for a in A:
    assert set(a)==set(af), set(af)^set(a)
    assert a['status'] in ["proved","conditional_result","disproved_with_exact_counterexample","empirical","blocked","not_attempted"]
json.dump(R,open(OUT,'w'),indent=1); print('written',OUT)
