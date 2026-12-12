"""Build the ZO2-WP03 response JSON (ellipsoid-zero-one-round2-response/1.0)."""
import json, hashlib, gzip, base64, glob, os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
H = str(_CLT / 'ellipsoid_zero_one_round2_handoff.json')
OUT = str(_CLT / 'ellipsoid_clt_answers/zo2/ellipsoid_zo2_response_ZO2-WP03.json')
W = os.path.dirname(os.path.abspath(__file__))
sha = lambda b: hashlib.sha256(b).hexdigest()
def txt(fn):
    b = open(os.path.join(W, fn), 'rb').read()
    return dict(filename=fn, encoding='utf-8', sha256=sha(b), bytes=len(b), content=b.decode())
def gz(fns, name):
    blob = json.dumps({f: json.load(open(os.path.join(W, f))) for f in fns}, sort_keys=True).encode()
    return dict(filename=name, encoding='base64(gzip(json))', sha256_uncompressed=sha(blob), bytes_uncompressed=len(blob),
                content=base64.b64encode(gzip.compress(blob, 9)).decode())
summary = json.load(open(os.path.join(W, 'summary.json')))
UNITS = ("Exact affine radial margin (ZO2-L07): u_i=g_i/||g_i||, c_i=(d-2)/||g_i||^2 (E c=1, v^2=Var c=2/(d-4), E c^2=(d-2)/(d-4)), "
 "A_i=u_iu_i^T, phi(m)=phi_u(c)=sup{lambda_min(X): <A_i,X>=c_i, i<=m} (no trace constraint), F_d(m)=kappa d beta_d phi(m), kappa=16/(9 pi^2), beta_d=d/(d-2). "
 "Dual: phi(m)=min{c.y: sum_i y_i=1, W=sum_i y_iA_i>=0} (radial polar dual selector; y_i=partial phi/partial c_i; NOT the Q-gauge minimum-Frobenius hard dual and NOT the Gibbs/quadratic densities, cf. ZO2-C01). "
 "delta=delta_{d,m}=phi(m-1)-phi(m)>=0 (phi units); delta_F=kappa d beta_d delta. Cavity = rows 1..m-1; X_cav any cavity primal optimizer (measurable selection; the min-Frobenius one where a norm hypothesis is used); "
 "t*=u_m^T X_cav u_m (cavity prediction); r=r_m=c_m-t* (fresh-row residual) = (c_m-1)+rho, rho=1-t*. F_m=sigma(u_1..u_m, c_1..c_{m-1}); c_m is independent of F_m. "
 "G_ang=Gram (u_i.u_j)^2 of the A_i; lambda_G=lambda_min(G_ang). Band: |m-mu_d|<=A d, mu_d=d(d+1)/4, D=d(d+1)/2; alpha>0 = fewer rows = more feasible. Truncation F^T=max(F,-T).")
COMMON = dict(definitions_and_units=UNITS)
def ans(**k):
    a = dict(COMMON); a.update(k); return a

answers = [
ans(question_id='ZO2-Q03.1', status='proved_conditional',
 result_summary=("Not proved and not refuted for the actual model. PROVED (deterministic): (i) an exact one-row deletion representation "
  "delta=Psi(c_m-t*) with Psi convex, Psi(0)=0, Psi equal to the Legendre transform of the minimal duality gap at prescribed fresh-row dual weight (Theorem D1); "
  "(ii) the subgradient/dilation sandwich delta <= |y_m||r_m| <= Psi(2 r_m); (iii) a truncation lemma that removes the L2-integrability issue WITHOUT any inverse-Gram moment: "
  "F^T=max(F,-T) has the same sign events, F<=kappa d beta_d min_i c_i deterministically, and Var F^T<=m E(delta^T)^2 with 0<=delta^T<=delta; rare angular Gram events cost "
  "at most 2d^2((kappa d beta_d)^2 (d-2)/(d-4)+T^2) P(B) for any u-measurable B. PROVED (conditional): d^2 E(delta_F^T)^2 <= kappa^2 beta_d^2 J0 + o(1) whenever "
  "d^4 E[y_m^2 r_m^2 1_G] <= J0, and in particular C2 <= kappa^2 beta_d^2 sqrt(K_y K_r) under the two split hypotheses E[y_m^4 1_G]<=K_y d^-6 (l4 dual delocalization) and "
  "E[r_m^4 1_G]<=K_r d^-2, the latter implied by an 8th-moment cavity-primal Frobenius bound E[(||X_cav^0||_F^2/d)^4 1_G]<=K_P with explicit K_r. If these constants depend only on m/D "
  "in a neighborhood of 1/2, C2(A) is independent of A (so trivially o(A^2)). Numerics (float64, d=8..32): all deterministic identities hold with zero violations; d^2 E delta_F^2 = 7.0, 5.8, 3.7, 3.3, 5.0 "
  "at alpha=0, d=12,16,20,24,32 (d=32 has n=60); it is strongly alpha-dependent at accessible d (19-27 at alpha=-2, 0.7-1.4 at alpha=+2)."),
 precise_statement=[
  "Theorem D1 (exact deletion profile; proved_deterministic). Let m>=d+1 and suppose A_1..A_m are linearly independent and u_1..u_{m-1} span R^d (a.s. for d+1<=m<=D). For s in R put phi_m(s)=phi_u(c_1,...,c_{m-1},s). Then: (a) phi_m is finite and concave; every full dual optimizer y has y_m in the superdifferential of phi_m at c_m; phi(m-1)=max_s phi_m(s), attained at s=t* for every cavity primal optimizer X_cav. (b) delta=Psi(c_m-t*) where Psi(rho)=phi(m-1)-phi_m(t*+rho) is convex, >=0, Psi(0)=0. (c) Gap identity: for every dual-feasible y of the m-row problem with data c^(t*)=(c_1..c_{m-1},t*), c^(t*).y-phi(m-1)=<W,X_cav-phi(m-1)I> >=0. With gamma(eta)=inf{<W,X_cav-phi(m-1)I>: W=sum_{j<=m}y_jA_j>=0, sum y=1, y_m=eta} (convex, gamma(0)=0, gamma=+inf for |eta|>eta_max where eta_max<=lambda_G^{-1/2}), Psi(rho)=sup_eta(-rho eta-gamma(eta)). (d) 0<=delta<=y_m(t*-c_m)=|y_m||r|<=Psi(2r)=phi(m-1)-phi_m(2c_m-t*). (e) Stiffness sandwich: if gamma(eta)>=N_lo eta^2/2 for |eta|<=eta0 then Psi(rho)<=rho^2/(2N_lo)+(|rho|-N_lo eta0/2)_+ lambda_G^{-1/2}; if gamma(eta)<=N_hi eta^2/2 for |eta|<=eta1 then Psi(rho)>=rho^2/(2N_hi) for |rho|<=N_hi eta1 and >=|rho|eta1/2 otherwise. (f) Psi, t*, gamma, N_lo, N_hi are F_m-measurable and E[delta^k|F_m]=integral Psi(c-t*)^k dLaw(c), Law(c)=Law((d-2)/chi^2_d), for k=1,2.",
  "Lemma T (truncation and rare events; proved_deterministic, plus the elementary actual-model factorization). For T>0 and F^T=max(F,-T): {F^T(m)>=0}={F(m)>=0}=Fit(m); F(m)<=kappa d beta_d min_{i<=m}c_i; delta^T:=F^T(m-1)-F^T(m) obeys 0<=delta^T<=min(delta_F, F^T(m-1)+T); Var F^T(m)<=m E(delta^T)^2 and Var E[F^T(m)|u]<=(m/2)E(delta^T)^2 (ZO2-L07 applies verbatim to the bounded monotone, rotation-invariant statistic F^T). For every u-measurable event B: E[(delta^T)^2 1_B]<=2((kappa d beta_d)^2 (d-2)/(d-4)+T^2) P(B). For an event B depending also on radii: E[(delta^T)^2 1_B]<=(E(kappa d beta_d c_1+T)^4)^{1/2} P(B)^{1/2}.",
  "Proposition C (conditional deletion moment; proved_conditional). Let G be an angular good event on which lambda_G>=lambda0>0. Then for every m in the band and T<=d, d^2 E(delta_F^T)^2 <= kappa^2 beta_d^2 d^4 E[y_m^2 r_m^2 1_G] + 2d^2((kappa d beta_d)^2(d-2)/(d-4)+d^2)P(G^c). Hence (E1) d^4 E[y_m^2 r_m^2 1_G]<=J0 together with P(G^c)=o(d^-4) gives C2=kappa^2 beta_d^2 J0+o(1). Split form: E[y_m^2r_m^2 1_G]<=(E[y_m^4 1_G] E[r_m^4 1_G])^{1/2}, so (Y4) E[y_m^4 1_G]<=K_y d^-6 and (R4) E[r_m^4 1_G]<=K_r d^-2 give C2<=kappa^2 beta_d^2 sqrt(K_y K_r)+o(1). (R4) holds with K_r=27[K_c+o(1)+(K_E K_P)^{1/2}+60 K_P^{1/2}] if (P8) E[(||X_cav^0||_F^2/d)^4 1_G]<=K_P, where K_c=sup_d d^2E(c-1)^4 (->12) and K_E=sup_d E||E_cav||_F^8, E_cav=(d/(m-1))sum_{j<m}A_j-I."],
 quantifiers=("D1, Lemma T: deterministic for every d, m>=d+1 and every data set in general position. Proposition C: for each d and m; constants J0, K_y, K_P are hypotheses that must hold for all d>=d0 and all m in the band; "
  "the nested outer limit needs them uniform in A (e.g. dependent only on m/D in [1/2-eps,1/2+eps], since m/D=1/2+O(A/d) on the band). No order-of-limit issue arises inside Proposition C: d->infinity at fixed A."),
 assumptions=["General position of rows (probability one for d+1<=m<=D).",
  "For the rare-event term: P(G^c)=o(d^-4) for an angular lower Gram edge. CC-C045 (audited input; exp(-c d) via Gaussian concentration) gives the required rate for its edge; its translation to the u-gauge Gram (u_i.u_j)^2 must be checked (not re-proved here). With a radius-dependent event use the Cauchy-Schwarz form, needing o(d^-8).",
  "Hypotheses E1 (or Y4+P8) are NOT proved."],
 proof=[
  "D1(a): primal is max t s.t. X-tI>=0, <A_i,X>=c_i. The affine set is nonempty (independent A_i), so Slater holds in t (take t<lambda_min) and the dual min{c.y: sum y=1, sum y_iA_i>=0} is attained with no gap; dual Slater (y=1/m gives sum y_iA_i=(1/m)sum A_i>0 since the u_i span) gives primal attainment. For fixed u the value c->phi is a minimum of linear functions c->c.y over the c-independent dual feasible set, hence concave, and phi(c')<=c'.y for an optimal y at c with equality at c' = c, which is the superdifferential statement. Finiteness for every s: the dual feasible set is nonempty and the primal affine set is nonempty for every s.",
  "phi(m-1)>=phi_m(s) for all s (dropping a constraint enlarges the feasible set). Conversely X_cav is feasible for data c^(t*) with lambda_min(X_cav)=phi(m-1), so phi_m(t*)>=phi(m-1). Hence the max is phi(m-1) attained at t*, and (b) follows; Psi is convex as a constant minus a concave function.",
  "(c): for dual-feasible y, c^(t*).y=sum_j y_j<A_j,X_cav>=<W,X_cav>, and Tr W=sum y_j=1, so c^(t*).y-phi(m-1)=<W,X_cav-phi(m-1)I>>=0 (both PSD). Then phi_m(t*+rho)=min_y[c^(t*).y+rho y_m]=phi(m-1)+inf_eta[gamma(eta)+rho eta], i.e. Psi(rho)=sup_eta(-rho eta-gamma(eta)). Convexity of gamma: the constraint set is convex and the objective linear. Bound on eta: ||W||_F<=Tr W=1 and ||W||_F^2=y^T G_ang y>=lambda_G||y||^2.",
  "(d): concavity gives phi_m(t*)<=phi_m(c_m)+y_m(t*-c_m). For the dilation bound let p=-y_m be a subgradient of Psi at r (Psi(rho)=phi(m-1)-phi_m(t*+rho)); convexity gives Psi(2r)>=Psi(r)+p r>=p r=|y_m||r| because Psi(r)>=0 and p r>=Psi(r)-Psi(0)>=0.",
  "(e): gamma convex with gamma(0)=0 implies gamma(eta)/|eta| nondecreasing in |eta| on each half-line, so gamma(eta)>=(N_lo eta0/2)|eta| for |eta|>=eta0. Split the sup defining Psi over |eta|<=eta0 (value <=rho^2/(2N_lo) by completing the square) and eta0<|eta|<=eta_max (value <=(|rho|-N_lo eta0/2)_+ eta_max + (|rho| eta0-N_lo eta0^2/2)_+, and |rho|eta0-N_lo eta0^2/2<=rho^2/(2N_lo)). Lower bound: restrict the sup to eta=-rho/N_hi when admissible, else eta=-sign(rho)eta1.",
  "(f): Psi and t* are functions of (u_1..u_m,c_1..c_{m-1}) only; c_m is independent of these (radial-angular independence of Gaussian rows and independence across rows).",
  "Lemma T: x->max(x,-T) is nondecreasing and 1-Lipschitz, which gives the sign identity (T>0), monotonicity and 0<=delta^T<=delta. The cap: y=e_i is dual feasible (A_i>=0, trace 1), so phi<=c_i. The ZO2-L07 proof uses only (F_{-i}-F)>=0, (F_{-i}-F^(i))>=0, Efron-Stein and joint O(d) invariance, all preserved by the monotone truncation; F^T is bounded, so square integrability is automatic. Rare events: delta^T<=F^T(m-1)+T<=kappa d beta_d c_1+T, and c_1 is independent of u.",
  "Proposition C: on G, d^2(delta_F)^2=kappa^2 beta_d^2 d^4 delta^2<=kappa^2 beta_d^2 d^4 y_m^2 r_m^2 by D1(d); off G use Lemma T. (R4): r=(c_m-1)+(1-cbar_cav)+<E_cav,X_cav^0>/d-(t*-Tr X_cav/d), using sum_{j<m}<A_j,X_cav>=sum_{j<m}c_j, i.e. Tr X_cav/d=cbar_cav-<E_cav,X_cav^0>/d. u_m is uniform and independent of X_cav; for traceless B, u^TBu=g^TBg/||g||^2 is independent of ||g||, E(g^TBg)^4=3(2||B||_F^2)^2+48 sum lambda^4<=60||B||_F^4 and E||g||^8>=d^4, so E[(u^TBu)^4]<=60||B||_F^4/d^4. Apply (a+b+c)^4<=27(a^4+b^4+c^4) (cbar-1 is absorbed in the o(1)) and Cauchy-Schwarz for <E_cav,X^0>."],
 unproved_dependencies=["E1: sup_{band} d^4 E[y_m^2 (c_m-t*)^2 1_G] <= J0 (joint fresh-row dual weight / residual moment) -- or its split Y4 (E sum_i y_i^4 <= K_y m d^-6, l4 delocalization of the radial polar dual) plus P8 (8th-moment cavity-primal Frobenius bound).",
  "Rate P(G^c)=o(d^-4) for the u-gauge angular Gram edge (CC-C045 supplies exp(-cd) for its own edge; translation not re-audited)."],
 error_bounds=[{"quantity":"d^2 E(delta_F^T)^2","bound":"<= kappa^2 beta_d^2 J0 + 2d^2((kappa d beta_d)^2(d-2)/(d-4)+d^2)P(G^c)","conditions":"E1; T<=d","type":"expectation, conditional"},
  {"quantity":"C2","bound":"<= kappa^2 beta_d^2 sqrt(K_y K_r)+o(1), K_r=27[K_c+(K_E K_P)^{1/2}+60K_P^{1/2}]+o(1)","conditions":"Y4, P8","type":"expectation, conditional"},
  {"quantity":"Var F^T(m)","bound":"<= m E(delta_F^T)^2 <= (m/d^2) C2 = (1/4+O(A/d)+O(1/d)) C2","conditions":"band","type":"proved given C2"}],
 counterexample_if_any=None,
 numerical_evidence_refs=['NUM-WP03-1'],
 claim_ids_affected=['ZO2-L07','ZO-WP04-Q02','ZO-WP03-Q03']),

ans(question_id='ZO2-Q03.2', status='partially_resolved',
 result_summary=("The ZO-WP03 drop sandwich (Lemma S) is a statement about the regularized endpoint V, not about the exact margin F_d of ZO2-L07; its deletions differ from exact-margin deletions by up to the O(1/d) value error of the regularization (O(1) in F units per row), so it cannot transfer row-deletion moments. "
  "The exact-margin analogue is Theorem D1: delta=Psi(c_m-t*), Psi = Legendre transform of the minimal-gap function gamma(eta) (an exact susceptibility: gamma(eta)~N eta^2/2 gives delta~r^2/(2N)). Joint tails: because the fresh radius c_m is independent of F_m and enters only through its known law, "
  "the joint-tail problem reduces EXACTLY to the F_m-measurable pair (local stiffness N_lo, cavity residual rho=1-t*): E[delta^2|F_m]<=E_c[(c-t*)^4]/(4N_lo^2)+tail, with E_c[(c-t*)^4]=E(c-1)^4+4E(c-1)^3 rho+6v^2rho^2+rho^4. "
  "Sufficient: E[(d/N_lo)^4 1_G]^{1/2} E[(1+d^2 rho^4)^2]^{1/2} bounded, with stiffness window eta0>=K sqrt(log d) d^{-3/2}. A GLOBAL quadratic-growth constant is useless: the certificate y=e_m gives gamma(1)<=t*-phi(m-1)=O(1), so inf 2gamma/eta^2=O(1), not order d. "
  "Numerically the product-of-expectations replacement fails: E[y_m^2 r^2]/(E y_m^2 E r^2)=2.2,2.3,2.6,2.6,4.0 at alpha=0, d=12,16,20,24,32 (corr(y_m^2,r^2) rising to 0.93), as forced by y_m=-r/N_sec. The secant susceptibility N_sec=-r/y_m has median 0.55-0.69 d (10% quantile 0.28-0.37 d) for d=12..32: N is of order d in phi units, not bounded below by a deterministic constant times d. No proof of the stiffness bounds is available."),
 precise_statement=["Corollary D2 (proved_deterministic + independence). If gamma(eta)>=N_lo eta^2/2 for |eta|<=eta0 (all F_m-measurable), then E[delta^2|F_m] <= 2E_c[(c-t*)^4]/(4N_lo^2)+2 lambda_G^{-1} E_c[(|c-t*|-N_lo eta0/2)_+^2]. If gamma(eta)<=N_hi eta^2/2 for |eta|<=eta1 with N_hi eta1>=a, then E[delta|F_m]>=E_c[(c-t*)^2 1{|c-t*|<=a}]/(2N_hi).",
  "Remark (no global stiffness): gamma(1)<=t*-phi(m-1) (certificate y=e_m), so any global quadratic lower bound has N<=2(t*-phi(m-1))=O(1) on typical events; stiffness must be local, on a window |eta|<=eta0 slightly above the typical weight d^{-3/2}.",
  "Remark (regularized sandwich): ZO-WP03 Lemma S controls V_cav-V_full for the regularized endpoint; transferring to delta_F requires per-row value accuracy o(1/d^2) in phi units, which ZO2-L05 (O(1/d) total value error) does not provide."],
 quantifiers="Deterministic statements for each data set; conditional moments given F_m; d fixed.",
 assumptions=["As in Q03.1."],
 proof=["Combine D1(e) with D1(f): the bound on Psi is F_m-measurable except through c, and (x+y)^2<=2x^2+2y^2; the expansion of E_c(c-t*)^4 is binomial with E(c-1)=0. Remark: y=e_m is dual feasible with gap c^(t*).e_m-phi(m-1)=t*-phi(m-1). Product failure: by definition y_m=-r/N_sec, so y_m^2r^2=r^4/N_sec^2, positively associated with r^2."],
 unproved_dependencies=["Local stiffness lower bound (E[(d/N_lo)^4 1_G] bounded, window eta0>=K sqrt(log d) d^{-3/2}) jointly with cavity residual moments E[(d rho^2)^4] bounded; equivalently E1 of Q03.1."],
 error_bounds=[],
 counterexample_if_any=("Abstract/actual-model obstruction: global quadratic growth of gamma fails in the actual model (certificate e_m), so a uniform susceptibility bound of order d cannot hold globally; only local windows can work."),
 numerical_evidence_refs=['NUM-WP03-1'],
 claim_ids_affected=['ZO-WP03-Q03 (Lemma S)','ZO2-L07']),

ans(question_id='ZO2-Q03.3', status='blocked',
 result_summary=("Location is NOT proved. Proved: (i) a slope lemma: if, with probability >=p1, the F_m-measurable upper stiffness gamma(eta)<=n1 d eta^2/2 holds on |eta|<=K d^{-3/2}/n1 together with |1-t*|<=(K/2)d^{-1/2}, then d E delta_F>=kappa p1/(2n1)(1+o(1)) for K>=K0 (absolute); "
  "(ii) mean drift identity: for any interpolation generator L_m acting only on row-m variables, E[L_m F]=-E[L_m delta_m], so per-row signed drifts are generator images of the same deletion profile Psi(c_m-t*(u_m)); "
  "(iii) the hierarchy |integral E b_theta| <= integral |E b_theta| <= integral E|b_theta|: a mean anchor requires only the first (signed) quantity, so no bound on integral E|b| is logically needed. "
  "Blocked: (a) the anchor |E F^T(round mu_d)|<=B; given C2 and the slope it is equivalent to N_R=mu_d+O_P(d) (ZO-WP04-Q03 converse), i.e. to the target itself; (b) evaluating the signed integral needs either a reference anchor and an angular weak identity for the exact (non-C2) margin with signed cancellation at relative precision 1/d per row, or a hazard/transport comparison (ZO2-WP02/WP04 inputs). "
  "Numerics: d E delta_F=1.37,1.40,1.11,1.06,1.16 at alpha=0 (d=12..32) but 0.27/0.63 at alpha=+2 and 3.26/2.49 at alpha=-2 (d=16/24), so at accessible d the slope is far from uniform over the band."),
 precise_statement=["Lemma SL (proved_conditional). Let E_slope be the F_m-measurable event {gamma(eta)<=n1 d eta^2/2 for |eta|<=K/(n1 d^{3/2}), |1-t*|<=K/(2 sqrt d)}. Then E[delta|F_m]>=1_{E_slope} E_c[(c-t*)^2 1{|c-1|<=K/(2sqrt d)}]/(2n1 d) >= 1_{E_slope} (v^2/2)/(2 n1 d) for K>=K0, and d E delta_F >= kappa beta_d d^2 P(E_slope) v^2/(4n1 d) = kappa P(E_slope)/(2n1) (1+o(1)).",
  "Identity DR (proved_deterministic). If L_m is a linear operator acting only on row-m coordinates with L_m h=0 for h not depending on row m (e.g. a row-m Ornstein-Uhlenbeck or angular generator), and F, F_{-m} are in its domain, then L_m F=-L_m delta_m since F=F_{-m}-delta_m.",
  "Hierarchy: |integral_0^1 E b_theta dtheta|<=integral_0^1|E b_theta|dtheta<=integral_0^1 E|b_theta|dtheta; only E F_1-E F_0=integral E b_theta enters a mean anchor."],
 quantifiers="Lemma SL: each d, m in band; sufficient slope c=kappa p1/(2n1) must be independent of A for the ZO2-L07 closure.",
 assumptions=["Lemma SL: as stated; the event is a hypothesis.", "Identity DR: domain/integrability of the generator applied to F (open for the exact margin, which is only Lipschitz on Gram events)."],
 proof=["SL: D1(e) lower bound with a=K/sqrt d; on {|c-1|<=K/(2sqrt d)} and |1-t*|<=K/(2sqrt d) one has |c-t*|<=a. Then E_c[(c-t*)^2 1_{|c-1|<=a/2}]>=E_c[(c-1)^2 1_{|c-1|<=a/2}]-2|1-t*||E_c[(c-1)1_{|c-1|<=a/2}]| + (1-t*)^2 P(|c-1|<=a/2) >= v^2/2 for K>=K0 (sub-Gaussian lower tail and finite 4th moment of (c-1)/v make the truncated mean and missing variance o(1)v^2 up to the K0 choice). Multiply by kappa d beta_d and d.",
  "DR: linearity. Hierarchy: triangle inequality and Jensen."],
 unproved_dependencies=["Anchor |E F^T(round mu_d)|<=B with B independent of A.", "Upper stiffness event E_slope with P>=p1>0 uniformly on the band (a near-optimal dual certificate putting weight eta~d^{-3/2} on the fresh row at gap O(d eta^2)).", "For an angular-comparison anchor: a reference-endpoint anchor and a weak identity for E F_theta of the exact margin with signed per-theta drift integrable to O(1)."],
 error_bounds=[{"quantity":"d E delta_F","bound":">= kappa P(E_slope)/(2 n1) (1+o(1))","conditions":"Lemma SL","type":"conditional"}],
 counterexample_if_any="ZO2-C11 example (abstract): concentration and small increments do not give location; the anchor is indispensable.",
 numerical_evidence_refs=['NUM-WP03-1'],
 claim_ids_affected=['ZO2-L07','ZO-WP04-Q03','ZO-WP03-Q03']),

ans(question_id='ZO2-Q03.4', status='proved_conditional',
 result_summary=("Assembled Theorem Z (proved_conditional) implying both tails from four explicit hypotheses: E0 (P(F<-d)->0 on the band), E1 (joint dual-residual moment, or Y4+P8), E2 (slope d E delta_F^T>=c), E3 (anchor |E F^T(m0)|<=B), plus the Gram-edge rate. "
  "It does NOT close: E1, E2, E3 are unproved for the actual model. Hidden estimates: the route avoids G2/G2' and the Rayleigh alignment lemma R entirely (only cavity-primal FROBENIUS moments enter, through the residual), but it does not avoid S: Y4 implies Frobenius spread of the radial polar dual "
  "(E y_m^2<=K_y^{1/2}d^-3, so E||y||^2<=K_y^{1/2}m d^-3=O(1/d)), and by the dilation sandwich E1 is equivalent to the deletion moment itself up to a radial dilation about the cavity prediction, i.e. it is a combined S-plus-alignment estimate in exactly the joint form L07 allows. "
  "Location is not avoided: E3 is equivalent (given E1, E2) to the target, and must be imported from a comparison route."),
 precise_statement=["Theorem Z (proved_conditional). Fix eps in (0,1/8), T_d=d. Suppose there are d0, J0, c>0, B independent of A such that for every d>=d0 and every m with |m-mu_d|<=eps D: (E0) P(F_d(m)<-T_d)<=eps_d->0 [used only to relate delta^T to delta in E2 when E2 is stated for untruncated increments]; (E1) d^4 E[y_m^2 (c_m-t*_m)^2 1_G]<=J0 with P(G^c)=o(d^-4); (E2) d E[delta^{T_d}_{F,m}]>=c; (E3) |E F^{T_d}(m0)|<=B, m0=round(mu_d). Then for every A>B/c and d>=d1(A): P(N_R<m_-)+P(N_R>=m_+)<=2(1/4+2eps)(kappa^2 beta_d^2 J0+o(1))/(cA-B)^2 with m_-=m0-ceil(Ad), m_+=m0+ceil(Ad); hence lim_{A->inf} limsup_d [1-q_R(floor(mu_d-Ad))+q_R(ceil(mu_d+Ad))]=0, i.e. (N_R-mu_d)/d=O_P(1). With A-dependent constants the conclusion holds iff-sufficiently when C2(A)/(c(A)A-B(A))^2->0.",
  "Relation to S and G2 (proved_deterministic implications): Y4 => E y_m^2 <= K_y^{1/2} d^-3 => E[||y||^2 1_G] <= K_y^{1/2} m d^-3; with the Gram upper edge, d||W||_F^2 = d y^T G_ang y = O(1) in L1 (Frobenius spread S of the radial polar dual). Conversely E[y_m^2 r_m^2] <= E[Psi(2r_m)^2] (dilation sandwich), so E1 is no stronger than the deletion-moment target under the dilated fresh-radius law. No operator bound on X (G2') or Rayleigh lemma R is used."],
 quantifiers="Nested: d->infinity first at fixed A (d>=d1(A) ensures the window lies in the eps-band and o(1) terms are small), then A->infinity; constants J0,c,B independent of A.",
 assumptions=["Hypotheses E0-E3 and the Gram rate, none proved here except the deterministic reductions; Fit(m)={F(m)>=0} (primal attainment, D1(a)); threshold monotonicity along one stream."],
 proof=["Lemma T: sign events of F^{T_d} equal Fit(m) and q_R(m)=P(Fit(m)).",
  "Proposition C with E1: Var F^{T_d}(m)<=m E(delta^{T_d})^2<=(m/d^2)(kappa^2 beta_d^2 J0+o(1)) and m/d^2<=1/4+2eps on the band for large d.",
  "Telescoping with E2: E F^T(m_-)>=E F^T(m0)+(m0-m_-)c/d>=cA-B, and E F^T(m_+)<=B-cA.",
  "Chebyshev: P(F(m_-)<0)=P(F^T(m_-)<0)<=Var/(cA-B)^2, P(F(m_+)>=0)<=Var/(cA-B)^2; monotonicity of q_R in m transfers to floor/ceil endpoints and to every diverging g(d).",
  "S/G2 relations: Jensen (E y^4>=(E y^2)^2), exchangeability (E||y||^2=m E y_m^2), D1(d)."],
 unproved_dependencies=["E1 (or Y4 and P8) on the band, uniform in A.","E2 slope (e.g. via Lemma SL's upper-stiffness event).","E3 anchor (equivalent in strength to the target given E1,E2; needs a comparison input from ZO2-WP02/WP04 or a reference anchor plus signed drift integral).","E0 (in-probability lower bound of phi, expected from bounded anchor-witness inputs of ZO2-P01 after unit translation; not re-proved).","u-gauge Gram failure rate o(d^-4)."],
 error_bounds=[{"quantity":"1-q_R(m_-)+q_R(m_+)","bound":"<= 2(1/4+2eps)(kappa^2 beta_d^2 J0+o(1))/(cA-B)^2","conditions":"Theorem Z hypotheses","type":"conditional, explicit in A"}],
 counterexample_if_any=None,
 numerical_evidence_refs=['NUM-WP03-1'],
 claim_ids_affected=['ZO2-L07','ZO2-C03','ZO2-C11','ZO-WP04-Q03']),
]

num = [dict(id='NUM-WP03-1', type='numerical_evidence_only',
  description=("Exact-margin deletion diagnostics: for each instance, full (m rows), cavity (m-1 rows), extended (c_m:=t*) and dilated (c_m:=2c_m-t*) SDPs solved in float64 by the ZO-WP04 log-barrier Newton solver (ho_core.solve_tau, unchanged; inner stop Newton decrement<1e-13 max(1,mu), barrier mu reduced by 0.15 to 1e-10). "
   "Reported max primal-dual bracket (hi-lo) per cell is <=2e-4 at d=8 and <1e-4 elsewhere (rounded 0.0 in the table at 4 decimals); identity checks use tolerance 2*max bracket. Tests T1 (phi_m(t*)=phi(m-1)), T2 (0<=delta<=y_m(t*-c_m)), T3 (|y_m r|<=Psi(2r)): zero violations in all 2120 instances. "
   "alpha=0 cells: d=8(400),12(400),16(300),20(200),24(160),32(60); alpha=+-2: d=16(200 each), d=24(100 each). Seeds 50000+1000d+100(alpha+3)+i. Diagnostics only; finite-d, not asymptotic, not certificates."),
  summary=summary,
  key_values={"d2E_deltaF2_alpha0":{"12":6.97,"16":5.77,"20":3.71,"24":3.33,"32":5.02},
   "dE_deltaF_alpha0":{"12":1.37,"16":1.40,"20":1.11,"24":1.06,"32":1.16},
   "joint_over_product_alpha0":{"12":2.18,"16":2.33,"20":2.61,"24":2.61,"32":3.95},
   "median_Nsec_over_d_alpha0":{"12":0.69,"16":0.60,"20":0.66,"24":0.58,"32":0.55},
   "mean_cavity_Frobenius_X0F2_over_d_alpha0":{"12":4.68,"16":3.26,"20":3.02,"24":2.71,"32":2.34},
   "median_lambda_max_Xcav_alpha0":{"12":5.98,"16":5.60,"20":5.74,"24":5.47,"32":5.29},
   "median_d_sum_y2_alpha0":{"12":5.42,"16":5.73,"20":5.68,"24":5.61,"32":5.55}},
  artifacts=['deletion_check.py','analyze.py','ho_core.py','deletion_raw_data.json.gz.b64'])]

out = dict(
 schema_version='ellipsoid-zero-one-round2-response/1.0',
 agent_id='ZO2-WP03-agent', work_package_ids=['ZO2-WP03'],
 responds_to=dict(filename='ellipsoid_zero_one_round2_handoff.json', sha256=sha(open(H,'rb').read())),
 executive_summary=("Deletion route for the exact radial margin F_d. New deterministic results: an exact one-row deletion representation delta=Psi(c_m-t*) as the Legendre transform of the minimal duality gap at prescribed fresh-row weight; a subgradient/dilation sandwich delta<=|y_m r_m|<=Psi(2r_m); "
  "a truncation lemma removing all L2-integrability and inverse-Gram-moment issues (F^T=max(F,-T) keeps sign events, F<=kappa d beta_d min c_i); and the reduction of the requested joint tail to F_m-measurable quantities, because the fresh radius enters only through its known law. "
  "Conditional: C2<=kappa^2 beta_d^2 J0 from a joint dual-residual moment, or <=kappa^2 beta_d^2 sqrt(K_y K_r) from l4 dual delocalization plus cavity-primal Frobenius moments; assembled Theorem Z gives both outer tails from E0-E3. "
  "Not closed: the deletion moment (E1), the slope (E2) and the anchor (E3) are open; the anchor is equivalent in strength to the target and must come from a comparison route. The route avoids G2/G2'/R but not S (Y4 implies S for the radial polar dual). "
  "Numerics (d<=32, float64): identities exact to solver precision; d^2E delta_F^2 ~3.3-7 at alpha=0 but alpha-dependent; product-of-expectations underestimates the joint moment by 2.2-4x; susceptibility N~0.6d."),
 answers=answers,
 claim_updates=[
  dict(claim_id='ZO2-L07', assessment='confirmed_and_refined', reason='Integrability hypothesis removed by monotone truncation F^T (Lemma T); rare angular events cost 2d^2((kappa d beta_d)^2(d-2)/(d-4)+T^2)P(B). Constants for the band can be A-independent if they depend only on m/D.'),
  dict(claim_id='ZO-WP03-Q03 (Lemma S)', assessment='scope_restricted', reason='Applies to the regularized endpoint V, not to F_d; it cannot transfer per-row deletion moments (needs o(1/d^2) per-row value accuracy). Exact-margin replacement: Theorem D1.'),
  dict(claim_id='ZO-WP04-Q03', assessment='confirmed_as_sufficient_only', reason='Anchor+slope+deletion moment is sufficient (Theorem Z); the anchor is equivalent to the target given the other two, consistent with ZO2-C11.'),
  dict(claim_id='coordinator: deletion route avoids S and G2', assessment='partially_false', reason='It avoids G2, G2prime and R but its natural sufficient form (Y4) implies Frobenius spread S of the radial polar dual; E1 is a combined S+alignment estimate.')],
 new_theorems=[dict(id='ZO2-WP03-D1', status='proved_deterministic', statement=answers[0]['precise_statement'][0]),
  dict(id='ZO2-WP03-T', status='proved_deterministic', statement=answers[0]['precise_statement'][1]),
  dict(id='ZO2-WP03-C', status='proved_conditional', statement=answers[0]['precise_statement'][2]),
  dict(id='ZO2-WP03-D2', status='proved_deterministic', statement=answers[1]['precise_statement'][0]),
  dict(id='ZO2-WP03-SL', status='proved_conditional', statement=answers[2]['precise_statement'][0]),
  dict(id='ZO2-WP03-Z', status='proved_conditional', statement=answers[3]['precise_statement'][0])],
 counterexamples=[dict(id='ZO2-WP03-CX1', scope='actual model (deterministic, every data set)', statement='No global quadratic stiffness of order d: gamma(1)<=t*-phi(m-1) via the dual certificate y=e_m, so inf_eta 2gamma(eta)/eta^2<=2(t*-phi(m-1))=O(1). Any susceptibility hypothesis must be local in eta.')],
 numerical_evidence=num,
 artifacts=[txt('deletion_check.py'), txt('analyze.py'), txt('build_json.py'),
  dict(txt('ho_core.py'), provenance='copied unchanged from ellipsoid_clt_answers/zo/ZO-WP04_work/ho_core.py (ZO-WP04 bundle)'),
  txt('run.sh'), txt('run.log'),
  gz([os.path.basename(f) for f in sorted(glob.glob(os.path.join(W,'del_d*_a*.json')))], 'deletion_raw_data.json.gz.b64')],
 remaining_obstructions=["E1: sup_band d^4 E[y_m^2(c_m-t*)^2 1_G]<=J0 (or Y4: E sum y_i^4<=K_y m d^-6 and P8: E(||X_cav^0||_F^2/d)^4<=K_P), uniform in A.",
  "E2: slope d E delta_F>=c>0 on the band (local upper stiffness gamma(eta)<=n1 d eta^2/2 on |eta|<~d^{-3/2} with positive probability).",
  "E3: anchor |E F^T(round mu_d)|<=B; equivalent to the target given E1,E2; requires a comparison input.",
  "E0 and the u-gauge Gram failure rate o(d^-4) (expected from existing inputs, not re-proved)."],
 recommended_next_questions=["Prove P8 (cavity-primal Frobenius moments in L^8) for the exact radial margin; CC-WP02 has it in probability.",
  "Prove local stiffness for gamma (both directions) on |eta|<=K sqrt(log d) d^{-3/2}: lower via the gap identity <W,X_cav-phi I> and a near-optimal dual spread statement; upper via explicit certificates W_cav+eta Delta.",
  "Supply the anchor from the moving-cutoff/hazard route for the SAME statistic F^T (or give a value bridge between F_d and the comparison statistic with O(1) error in F units).",
  "Numerics: test uniformity in alpha at larger d (alpha=+-2 at d=40,48) to see whether the alpha-dependence of C2 and the slope is a finite-d effect."],
 completion_question_answer=("No. One fully justified chain is not established. Theorem Z closes the nested outer law conditionally on exactly: E1 (or Y4+P8), E2, E3, E0 and the Gram rate; E1-E3 are open for the actual model."),
)
json.dump(out, open(OUT,'w'), indent=1)
print('wrote', OUT, os.path.getsize(OUT))
