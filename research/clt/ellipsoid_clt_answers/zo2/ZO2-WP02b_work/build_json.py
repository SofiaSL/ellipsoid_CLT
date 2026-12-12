import json, hashlib, gzip, base64, os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
W = os.path.dirname(os.path.abspath(__file__))
HANDOFF_SHA = '4ab27198dff1f50e3a8b0c81d8ab1eae9ecee06f212162afd7436fc2def166d6'
OUT = str(_CLT / 'ellipsoid_clt_answers/zo2/ellipsoid_zo2_response_ZO2-WP02b.json')

def art(name, purpose, cmd=None, large=False):
    raw = open(os.path.join(W, name), 'rb').read()
    d = {'name': name, 'purpose': purpose, 'sha256_uncompressed': hashlib.sha256(raw).hexdigest(),
         'bytes_uncompressed': len(raw), 'reproduction_command': cmd}
    if large or len(raw) > 12000:
        d['encoding'] = 'base64(gzip)'; d['content'] = base64.b64encode(gzip.compress(raw)).decode()
    else:
        d['encoding'] = 'utf-8'; d['content'] = raw.decode()
    return d

S = json.load(open(os.path.join(W, 'drift_summary.json')))
CI = json.load(open(os.path.join(W, 'check_identities_out.json')))
EX = json.load(open(os.path.join(W, 'exact_stein_out.json')))
RS = json.load(open(os.path.join(W, 'resampling_identity_out.json')))

UNITS = ("Regularized endpoint of model_and_units.regularized_endpoint: V=max_{TrX=d,z} smin_beta(X)-(mu_ridge/2)||X-I||_F^2-(1/(2lambda))sum_j(<B_j,X>+z)^2, "
         "beta=d^2, mu_ridge=d^-4, lambda=1. Selected witness: the unique maximizer x*=(X*,z*) of this strictly concave problem (no hard/Gibbs/quadratic selector transfer is used). "
         "H=X*-I. Tangent coordinates v=(x,z), x in Sym0 (orthonormal basis E_a, n=D-1). Row j: l_j(x)=<B_j,X>+z, bhat_j=(P0 B_j,1), y_j=l_j(x*)/lambda (Q-row residual multiplier units; not the radial polar y). "
         "Angular path (ZO-WP02 conventions, audited): B_i(theta)=T_i e+s_i[sqrt(theta)U_i+sqrt(1-theta)H_i0], U_i=c0((u_iu_i^T)_0), c0=sqrt(d(d+2)/2), Cov U_i=Id on Sym0, s_i=||g_i||^2/sqrt(d(d+2)); "
         "Stein kernel S_u(A,C)=(d+2)[u^T sym(AC)u-(u^TAu)(u^TCu)]. Z=kappa d V, kappa=16/(9 pi^2). Drift field b_theta=(kappa d/2)sum_i s_i^2 (S_{u_i}-Id):Phi_i, Phi_i=D^2_{i0}V (Hessian in the traceless part of row i). "
         "c_ang is the signed angular width field (not treated here; C_OU not used). F_{-i}: objective with row i deleted; K_{-i}(x)=-Hess F_{-i}(x)=Kcurv(X)(+)0+mu_ridge(I(+)0)+sum_{j!=i}bhat_j bhat_j^T/lambda, Kcurv=-D^2 smin_beta, S3=D^3 smin_beta. "
         "J_{-i}=K_{-i}(x*)^{-1} (ADAPTIVE: evaluated at the full optimizer, depends on u_i). x^(i)=argmax F_{-i} (genuine leave-one-out refit) and J^(i)=K_{-i}(x^(i))^{-1} (independent of row i). q_i=<bhat_i,J_{-i}bhat_i>, w_i=X*-y_i(J_{-i}bhat_i)_X.")

T1 = {"id": "ZO2-WP02b-T1", "name": "Genuine leave-one-out refit identity for the row Hessian", "status": "proved_deterministic",
 "statement": ["For every d>=2, every row data and every i (m>=2): with Kbar_i=int_0^1 K_{-i}(x^(i)+t(x*-x^(i)))dt (positive definite), qbar_i=<bhat_i,Kbar_i^{-1}bhat_i>:",
  "(a) x*=x^(i)-y_i Kbar_i^{-1}bhat_i and y_i=l_i(x^(i))/(lambda+qbar_i) (exact refit formula; l_i(x^(i)) is linear in U_i with coefficients independent of row i).",
  "(b) Resolvent identity: J_{-i}=J^(i)+J_{-i}[Kcurv(X^(i))-Kcurv(X*)]J^(i); only the spectral curvature varies, since the data and ridge parts of K_{-i} are constant.",
  "(c) Exact row Hessian (ZO-WP02, audited): Phi_i=D^2_{i0}V=y_i^2 J_{-i,00}-w_i w_i^T/(lambda+q_i).",
  "(d) LOO-quadratic split: Phi_i=Phi_i^quad+Phi_i^curv, Phi_i^quad=y_q^2 J^(i)_00-w_q w_q^T/(lambda+q^(i)), q^(i)=<bhat_i,J^(i)bhat_i>, y_q=l_i(x^(i))/(lambda+q^(i)), w_q=X^(i)-2y_q(J^(i)bhat_i)_X. Phi^quad is a rational function of U_i whose coefficients (x^(i),J^(i)) are independent of u_i; Phi^curv vanishes identically when Kcurv is constant on the segment [X^(i),X*] (F_{-i} quadratic there), and is otherwise a function of the curvature variation Kcurv(X_t)-Kcurv(X^(i)), t in [0,1]."],
 "proof": ["F_{-i} is C^infinity and strictly concave on the affine slice (ridge), so x^(i) exists uniquely. Stationarity: grad F_{-i}(x*)=y_i bhat_i (the gradient of -(1/2lambda)l_i^2 is -y_i bhat_i), grad F_{-i}(x^(i))=0. Fundamental theorem of calculus: grad F_{-i}(x*)-grad F_{-i}(x^(i))=-Kbar_i(x*-x^(i)). Kbar_i>=mu_ridge on x and v^T Kbar v>=sum_{j!=i}(b_j.x+z)^2/lambda>0 when x=0,z!=0, so Kbar_i>0. Hence (a), and applying l_i: lambda y_i=l_i(x*)=l_i(x^(i))-y_i qbar_i.",
  "(b): A^{-1}-B^{-1}=A^{-1}(B-A)B^{-1} with A=K_{-i}(x*), B=K_{-i}(x^(i)).",
  "(c): partial minimization -(1/2lambda)l^2=min_u[-ul+lambda u^2/2], V=min_u[lambda u^2/2+Psi(u bhat)], Psi(G)=max_x[F_{-i}(x)-<G,x>], Psi'=-x, Psi''=J; value-function differentiation (see T2 proof).",
  "(d): if K_{-i} is constant (=K) on the segment then Kbar=J^(i)^{-1}=J_{-i}^{-1}, q=qbar=q^(i), and by (a) w=X*-y(Jbhat)_X=X^(i)-2y(Jbhat)_X. Define Phi^curv as the difference."],
 "verification": "check_identities.py (actual refits; 12-node Gauss-Legendre for Kbar): refit residual 2e-15..3e-13 relative, y vs l^(i)/(lambda+qbar) to 1e-15, resolvent identity to 7e-13 (d=3,5,6)."}

T2 = {"id": "ZO2-WP02b-T2", "name": "Exact row third derivative", "status": "proved_deterministic",
 "statement": "For A in Sym0, Abar=(A,0), omega=<w_i,A>/(lambda+q_i), xi_A=y_i Abar+omega bhat_i: D^3_{i0}V[A,A,A]=6 y_i omega J_{-i}[Abar,Abar]+6 omega^2<(J_{-i}bhat_i)_X,A>-S3[(J_{-i}xi_A)_X,(J_{-i}xi_A)_X,(J_{-i}xi_A)_X], S3=D^3 smin_beta(X*). Off-diagonal entries follow by polarization.",
 "proof": ["phi(u,B)=lambda u^2/2+Psi(u bhat(B)); Psi'''[a,b,c]=-S3[(Ja)_X,(Jb)_X,(Jc)_X] because dx=-J dG and dK=-D^3F_{-i}[dx]=S3[(Jc)_X,.,.] (only smin is non-quadratic), dJ=-J dK J.",
  "Derivatives at u=y: phi_u=lambda u-l, phi_uu=lambda+q, phi_B[A]=-u<X,A>, phi_uB[A]=-<w,A>, phi_BB=u^2 J, phi_BBB=u^3 Psi''', phi_BBu[A,A]=2uJ[Abar,Abar]+u^2Psi'''[Abar,Abar,bhat], phi_uuB[A]=2J[bhat,Abar]+uPsi'''[bhat,bhat,Abar], phi_uuu=Psi'''[bhat^3]; u_B[A]=-phi_uB/phi_uu=omega.",
  "Value function of a scalar minimization: V'''=phi_BBB+3phi_BBu u'+3phi_Buu u'^2+phi_uuu u'^3 (differentiate phi_u(u(B),B)=0 twice). The Psi''' terms combine binomially into Psi'''[(y Abar+omega bhat)^3]."],
 "verification": "FD of the exact row Hessian at refitted optima, d=3,5,6: e.g. (-0.16080774,-0.16080255), (11.199057,11.199058), (0.1432933,0.1432933)."}

T3 = {"id": "ZO2-WP02b-T3", "name": "Exact Stein-Taylor form of the conditional row drift; the triangle (third-cumulant) contraction", "status": "proved_deterministic",
 "statement": ["Let F_{-u_i} be generated by all data except u_i. Write Phi_i(U) for Phi_i with U_i replaced by U (all else fixed), and D^3_iV(tU) for the row third derivative at the refitted optimum of the problem whose row i has angular part tU. Then exactly",
  "E[(S_{u_i}-Id):Phi_i(U_i)|F_{-u_i}] = s_i sqrt(theta) int_0^1 E_u[ sum_{a,b,c}(S_u-Id)_{ab}U_c D^3_iV(tU)[E_a,E_b,E_c] ] dt.",
  "The degree-three sphere tensor is exact: E[(S_u-Id)(A,B)<U,C>]=2c0 Tr(ABC)/(d+4) for traceless A,B,C, i.e. one half of the third cumulant E<U,A><U,B><U,C>=4c0Tr(ABC)/(d+4) (~2 sqrt2 Tr(ABC)). The Gaussian reference row has zero third cumulant.",
  "Hence the first-order (triangle) term of the mean row drift is Tri_i=(kappa d/2)s_i^3 sqrt(theta)(2c0/(d+4)) sum_{abc}Tr(E_aE_bE_c)D^3_iV|_{U_i=0}[E_a,E_b,E_c]; by T2 it is the sum of three diagram classes evaluated at the U_i=0 refit: (T-a) 6y_i Tr(calJ w_{i0})/(lambda+q_i), calJ=sum_{ab}(J_{-i,00})_{ab}E_aE_b (the calM-type contraction); (T-b) 6Tr(w_{i0}^2 k_i)/(lambda+q_i)^2, k_i=(J_{-i}bhat_i)_{X,0}; (T-c) -sum_{abc}Tr(E_aE_bE_c)S3[(J xi_a)_X,(J xi_b)_X,(J xi_c)_X], xi_a=y_i Ebar_a+(w_{i,a}/(lambda+q_i))bhat_i (a spectral divided-difference triangle). The remainder involves D^4V and E[(S_u-Id) (x) U (x) U] (fourth-order sphere/Gaussian discrepancy)."],
 "proof": ["V is C^infinity in the row (implicit function theorem; K>0). Phi_i(U)-Phi_i(0)=int_0^1 DPhi_i(tU)[U]dt, DPhi_i(tU)[U]=s_i sqrt(theta)D^3_iV(tU)[.,.,U]. E_u[(S_u-Id):M]=0 for M independent of u (E S_u=Id on Sym0). Phi_i(0) is F_{-u_i}-measurable.",
  "Sphere moments: E[(u^TMu)(u^TCu)]=2Tr(MC)/(d(d+2)) and E[(u^TAu)(u^TBu)(u^TCu)]=8Tr(ABC)/(d(d+2)(d+4)) for traceless C (resp. A,B,C), so E[(S-Id)(A,B)<U,C>]=c0(d+2)Tr(ABC)[2/(d(d+2))-8/(d(d+2)(d+4))]=2c0Tr(ABC)/(d+4). Verified in exact rational arithmetic (exact_stein.py, d=3,4,5).",
  "Contract T2 with the fully symmetric tensor Tr(E_aE_bE_c)."],
 "limitations": "The ray tU passes through non-sphere rows; D^3V(tU) is adaptive (depends on U through the refit). The first-order triangle term is not an estimate of the integral without control of D^4V along the ray. No bound on any triangle class is proved."}

T4 = {"id": "ZO2-WP02b-T4", "name": "Corrected double-resampling identity (ZO2-C07 repair)", "status": "proved_deterministic",
 "statement": ["Independent copies: for each i let u_i', u_i'' be independent copies of u_i, all mutually independent of the data. Own-decoupled term: eta_i=(kappa d/2)s_i^2(S_{u_i}-Id):Phibar_i, Phibar_i=E_{u_i'}[Phi_i(u_i->u_i')] (F_{-u_i}-measurable). Sensitivity: mu_i=zeta_i-eta_i, zeta_i the actual row term. Then b=sum_i eta_i+sum_i mu_i, E[eta_i|F_{-u_i}]=0 and E b=sum_i E mu_i.",
  "Let eta_j^[i] be eta_j with u_i replaced by u_i'' (inside Phibar_j only; the bracket of eta_j uses u_j), Delta_i eta_j=eta_j-eta_j^[i]. If E eta_i^2<infinity: E(sum eta_i)^2=sum_i E eta_i^2+sum_{i!=j}E[eta_i Delta_i eta_j]=sum_i E eta_i^2+sum_{i!=j}E[Delta_j eta_i Delta_i eta_j]."],
 "proof": ["E[eta_i eta_j^[i]]=0: eta_j^[i] does not depend on u_i, eta_i is centered in u_i given everything else. This gives the first form. For the symmetric form, E[eta_i^[j]eta_j]=0 (eta_i^[j] free of u_j, eta_j centered in u_j) and E[eta_i^[j]eta_j^[i]]=0 (eta_i^[j] is free of u_j, and eta_j^[i] is centered in u_j given u_i, u_i'', u_j'' and all other data, because Phibar_j^[i] is free of u_j). Expand E[(eta_i-eta_i^[j])(eta_j-eta_j^[i])].",
  "Regression: eta_1=eta_2=e1e2 (Rademacher) gives diag 2, symmetric cross 2, total 4 = true second moment; random 3-variable rational example: E(sum)^2=842/27=986/27-16/3 exactly (resampling_identity_check.py)."]}

T5 = {"id": "ZO2-WP02b-T5", "name": "Mean/fluctuation split of the moving-cutoff adverse drift", "status": "proved_deterministic",
 "statement": ["In ZO2-L01 with a_cal=0 (r=1, W=Z) choose the deterministic envelope v(theta)=(-E b_theta)_+. If int_0^1 v<=delta A, then R_A<=(1/2)int_0^1 E|b_theta-E b_theta|dtheta<=(1/2)int_0^1 sd(b_theta)dtheta.",
  "With T4: sd(b)<=sqrt2[E(sum_i eta_i)^2]^{1/2}+sqrt2 sd(sum_i mu_i). For m=mu_d+Ad (reflected path) use v=(E b)_+ and the same bound."],
 "proof": "Conditional Jensen: (-beta(W)-v)_+<=E[(-b-v)_+|W]. Since v>=-Eb, (-b-v)_+<=(Eb-b)_+, and E(Eb-b)_+=E|b-Eb|/2. Drop the window indicator. Cauchy-Schwarz."}

answer = {
 "question_id": "ZO2-Q02.3", "status": "partially_resolved",
 "result_summary": ("Genuine leave-one-out refitting and the corrected double resampling are implemented exactly (T1-T5, proved deterministic, refit/FD-verified). "
   "The drift splits as b=sum eta_i+sum mu_i: an own-decoupled centered part whose second moment obeys the corrected identity E(sum eta)^2=sum E eta_i^2+sum_{i!=j}E[Delta_j eta_i Delta_i eta_j], and a one-row angular sensitivity whose mean equals E b and is exactly a Stein-Taylor integral of the row third derivative against the sphere third-cumulant tensor 2c0Tr(ABC)/(d+4) (triangle diagram; three classes T-a,T-b,T-c). "
   "No bound at the needed scale is proved. Diagnostics (d=6..12, actual rows, A=0) show: (i) sd(b)=2.9,2.2,2.0,0.8 at d=6,8,10,12 (n=30,20,12,8), carried mainly by the sensitivity part sum mu_i (sd 2.9,2.1,1.7,0.5) rather than the centered part (E(sum eta)^2=0.38,0.66,1.3,0.37); (ii) cross terms of the corrected formula exceed the diagonal by a factor ~2.5-6, so the misindexed (diagonal-only) formula would be numerically wrong too; (iii) the genuine LOO displacement is NOT perturbative in soft-min units: median beta||X*-X^(i)||_op=29,71,106,128 (||Delta X||_op~0.8-1.1, i.e. O(1) in operator norm), so J^(i) differs from J_{-i} at leading order; the LOO-quadratic mean drift (-3.27+-0.36 at d=12) disagrees with the actual mean (-0.18+-0.18). The inverse at the full optimizer stays adaptive; the perturbative LOO expansion around x^(i) is not a viable proof route at beta=d^2, mu_ridge=d^-4."),
 "definitions_and_units": UNITS,
 "precise_statement": [T1["statement"], T2["statement"], T3["statement"], T4["statement"], T5["statement"],
   "Exact remaining diagram sum (needed, unproved): for m=mu_d-Ad and every theta, E b_theta=sum_i E mu_i=(kappa d/2)sum_i s_i^3 sqrt(theta) int_0^1 E[ sum_{abc}(S_{u_i}-Id)_{ab}U_{i,c}D^3_iV(tU_i)_{abc} ]dt, with D^3_iV given by T2 (classes T-a, T-b, T-c)."],
 "quantifiers": "T1-T5: every d>=2, m>=2, theta in [0,1], every A, deterministic or conditional on F_{-u_i}; no limits. Needed estimates: d->infinity first at fixed A, then A->infinity; delta0<delta<rho<1 fixed.",
 "assumptions": ["Regularized endpoint with beta=d^2, mu_ridge=d^-4, lambda=1; finite-d integrability of zeta_i, eta_i (polynomial moments of rows and ||J||<=1/mu_ridge suffice; not re-derived here).",
  "Weak evolution identity and calibration conventions of ZO2-L01 (prior input); endpoint sign bridge and initial reference tail are prior inputs, not addressed."],
 "proof": T1["proof"] + T2["proof"] + T3["proof"] + T4["proof"] + [T5["proof"]],
 "unproved_dependencies": [
  "(N1) Mean adverse drift: limsup_A limsup_d A^-1 int_0^1 (-sum_i E mu_i(theta,A))_+ dtheta<=delta0 (and the reflected positive part at m=mu_d+Ad). Equivalent to bounding the signed Stein-Taylor triangle integral of T3.",
  "(N2) Centered part: lim_A limsup_d A^-1 int_0^1 [sum_i E eta_i^2+sum_{i!=j}E Delta_j eta_i Delta_i eta_j]^{1/2} dtheta=0 (pairwise u_j-stability of the averaged row Hessian Phibar_i).",
  "(N3) Sensitivity fluctuation: lim_A limsup_d A^-1 int_0^1 sd(sum_i mu_i) dtheta=0. Numerically this is the dominant term.",
  "Any of (N1)-(N3) requires control of the curvature variation Kcurv(X_t)-Kcurv(X^(i)) along the LOO segment; numerically beta||X*-X^(i)||_op>>1, so a perturbative bound via ||S3||~beta^2 times displacement fails. Needed instead: a non-perturbative bound on (S_u-Id):[Phi_i(u)-Phibar_i], e.g. uniform-in-u Lipschitz control of the row Hessian in the angular variable in the weighted norm sum_i s_i^2.",
  "Width field D_A (other agent), initial tails and sign bridge (prior inputs)."],
 "error_bounds": [{"quantity": "R_A", "bound": "R_A<=(1/2)int sd(b_theta) if int(-E b)_+<=delta A", "conditions": "T5, exact", "critical_scale_consequence": "sd(b)=o(A) and mean adverse drift <=delta0 A suffice for the drift part of ZO2-L01."},
  {"quantity": "sd(b)", "bound": "<=sqrt2[sum E eta^2+sum cross]^{1/2}+sqrt2 sd(sum mu)", "conditions": "T4", "critical_scale_consequence": "No d-uniform bound proved; diagnostics O(1) at d<=12."}],
 "counterexample_if_any": "None in the actual model. Numerical obstruction (finite d only): the genuine one-row LOO displacement is large in soft-min units (beta||Delta X||_op median 29-128, d=6..12), refuting at these d the perturbative premise that removing one row changes J_{-i} by o(1).",
 "numerical_evidence_refs": ["NE-WP02b-1", "NE-WP02b-2", "NE-WP02b-3"],
 "claim_ids_affected": ["ZO2-C07", "ZO2-C08", "ZO2-L01", "ZO-WP02-Q02(c)", "ZO-WP02-Q04", "ZO2-P04"]}

resp = {
 "schema_version": "ellipsoid-zero-one-round2-response/1.0",
 "agent_id": "ZO2-WP02b",
 "work_package_ids": ["ZO2-WP02"],
 "responds_to": {"filename": "ellipsoid_zero_one_round2_handoff.json", "sha256": HANDOFF_SHA, "question_ids": ["ZO2-Q02.3"]},
 "executive_summary": ("ZO2-Q02.3 partially resolved. Proved (deterministic, exact): genuine leave-one-out refit identity and resolvent link between J_{-i}(x*) and the independent J^(i); exact row third derivative; exact Stein-Taylor form of the mean drift with the sphere third-cumulant (triangle) tensor 2c0Tr(ABC)/(d+4); the corrected double-resampling identity with explicit copies; and a mean/fluctuation split R_A<=(1/2)int sd(b) under the deterministic envelope v=(-Eb)_+. "
   "Not proved: any bound on the remaining diagram sums (N1)-(N3) at scale o(A). Diagnostics at d=6..12 show the LOO displacement is non-perturbative in soft-min units and the sensitivity part dominates sd(b); the outer law is not established. Completion: no full chain."),
 "answers": [answer],
 "claim_updates": [
  {"claim_id": "ZO2-C07", "update": "Repair implemented with explicit copies u_i', u_i''; symmetric form E(sum eta)^2=sum E eta^2+sum_{i!=j}E[Delta_j eta_i Delta_i eta_j] proved and regression-checked (Rademacher 4=2+2). Pairwise stability not proved.", "status": "proved_deterministic"},
  {"claim_id": "ZO-WP02-Q04(ii)", "update": "Superseded by T4. Additionally, b also contains the non-centered sensitivity sum mu_i, whose fluctuations dominate numerically; controlling sum eta alone is insufficient.", "status": "partially_resolved"},
  {"claim_id": "ZO2-P04 (resummed row Hessian)", "update": "Re-verified by FD; supplemented with the genuine LOO form (T1) and third derivative (T2). Adaptivity of J_{-i} is quantified by the resolvent identity; it is not removable perturbatively at beta=d^2 at the diagnosed d.", "status": "proved_deterministic"},
  {"claim_id": "ZO-WP02-Q04 heuristic 'q_i>=c d^{5/2} suffices'", "update": "Withdrawn as a route: even if q_i is large, the sensitivity part is controlled by the curvature variation, not by 1/(lambda+q).", "status": "partially_resolved"}],
 "new_theorems": [T1, T2, T3, T4, T5],
 "counterexamples": [{"id": "CE-WP02b-1", "type": "numerical obstruction at finite d (not an asymptotic counterexample)", "model": "actual ellipsoid rows, regularized endpoint",
   "statement": "beta||X*-X^(i)||_op medians 29,71,106,128 at d=6,8,10,12 (||Delta X||_op ~0.8-1.1; see NE-WP02b-1): one-row refits move the optimizer far beyond the soft-min resolution 1/beta. The perturbative LOO premise J^(i)~J_{-i} fails at these d."},
  {"id": "CE-WP02b-2", "type": "abstract inference counterexample (handoff regression)", "statement": "eta_1=eta_2=e1e2: diagonal-only formula gives 2, true 4; corrected symmetric cross term gives 2."}],
 "numerical_evidence": [
  {"id": "NE-WP02b-1", "description": "drift_diag.py: actual rows theta=1, A=0, m=round(mu_d), beta=d^2, mu_ridge=d^-4, lambda=1; Newton refits to ||grad||<=1e-8 (max reported); K=4 own copies split in halves for unbiased E(sum eta)^2; LOO-quadratic sphere integral by 200-sample MC per row. Floating point; Monte Carlo standard errors reported; diagnostic only.", "summary": S},
  {"id": "NE-WP02b-2", "description": "check_identities.py: refit/FD verification of T1, T2 and resummed Hessian; floating point.", "results": CI},
  {"id": "NE-WP02b-3", "description": "exact_stein.py (exact rational) and resampling_identity_check.py (exact rational).", "results": {"stein": EX, "resampling": RS}}],
 "artifacts": [art('core.py', 'solver, LOO refits, row Hessian, Stein bracket', None),
               art('check_identities.py', 'identity verification', 'python3 check_identities.py'),
               art('exact_stein.py', 'exact sphere third-cumulant check', 'python3 exact_stein.py'),
               art('resampling_identity_check.py', 'exact corrected resampling identity', 'python3 resampling_identity_check.py'),
               art('drift_diag.py', 'drift decomposition diagnostic', 'python3 drift_diag.py d n_inst K A theta seed'),
               art('analyze.py', 'aggregation', 'python3 analyze.py'),
               art('drift_summary.json', 'aggregated diagnostics'),
               art('check_identities_out.json', 'identity check output')],
 "remaining_obstructions": [
  "Exact unproved estimates for the drift part of ZO2-L01: (N1) mean adverse Stein-Taylor triangle integral <=delta0 A; (N2) corrected-resampling second moment of the centered part o(A^2); (N3) sd of the angular sensitivity sum o(A).",
  "Non-perturbative one-row stability of the regularized optimizer: numerically beta||X*-X^(i)||_op>>1, so expansions in the LOO displacement through S3 (size beta^2) are unusable; flat ridge-dominated directions (C08) are the likely cause.",
  "Completion question: no; the chain also still needs D_A=o(A^2), the initial reference tail and the endpoint sign bridge."],
 "recommended_next_questions": [
  "Bound sum_i E|(S_{u_i}-Id):(Phi_i(u_i)-Phibar_i)| non-perturbatively, e.g. via the dual representation V=min_u[...] and a uniform-in-u bound on the row Hessian in the energy norm of K_{-i}, avoiding Frobenius displacement.",
  "Test whether a larger ridge (mu_ridge=c/d^2 or the quadratic selector of ZO2-L05 with eta fixed) makes beta||X*-X^(i)||_op=O(1); if so, redo T3 with the quadratic spectral function (Lipschitz gradient 1/eta) where the third derivative does not exist and the Stein-Taylor step must be weak.",
  "Compute the triangle classes T-a,T-b,T-c numerically at U_i=0 refits to see which carries the mean drift, before attempting a graph-matrix norm bound."]}

# enforce required fields
req_top = ["schema_version","responds_to","executive_summary","answers","claim_updates","new_theorems","counterexamples","numerical_evidence","artifacts","remaining_obstructions","recommended_next_questions"]
req_ans = ["question_id","status","result_summary","definitions_and_units","precise_statement","quantifiers","assumptions","proof","unproved_dependencies","error_bounds","counterexample_if_any","numerical_evidence_refs","claim_ids_affected"]
allowed = ["proved_deterministic","proved_actual_model","proved_conditional","disproved","partially_resolved","blocked","numerical_evidence_only"]
assert all(k in resp for k in req_top)
for a in resp['answers']:
    assert all(k in a for k in req_ans) and a['status'] in allowed
for t in resp['new_theorems']: assert t['status'] in allowed
for c in resp['claim_updates']: assert c['status'] in allowed
json.dump(resp, open(OUT, 'w'), indent=1)
print('written', OUT, os.path.getsize(OUT))
