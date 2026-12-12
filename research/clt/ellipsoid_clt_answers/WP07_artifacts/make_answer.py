"""Assemble the WP07 answer JSON from the derivations below and the numerical summaries in this directory."""
import json, hashlib, os, glob
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), 'ellipsoid_clt_answer_WP07_iteration_depth.json')

def load(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None

depth = load('depth_summary.json')
struct = load('structure_summary.json')
cond = {}
for f in sorted(glob.glob(os.path.join(HERE, 'cond_log_*.txt'))):
    d = int(f.split('_')[-1].split('.')[0])
    for line in open(f):
        k, js = line.split(' ', 1)
        r = json.loads(js)
        cond.setdefault(d, {})[k] = dict(n_z=r['n_z'], z_mean=round(r['z_mean'], 3), z_mean_se=round(r['z_mean_se'], 3),
                                         z_var=round(r['z_var'], 3), max_invariance_error=r['max_inv_err'],
                                         memory_fraction_by_step=[round(x, 5) for x in r['mem_frac_first'][:5]])
checks = load('check_bounds.json')
if checks is None:
    checks = [json.loads(l) for l in open(os.path.join(HERE, 'check_bounds_log.txt'))]
n_viol = sum(sum(c['violations'].values()) for c in checks)

def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()

A = os.path.join(HERE, '')
MODEL_DET = ("Deterministic. Sym_d with Frobenius inner product, p=d(d+1)/2; S a subspace containing I, Pi its orthogonal projector, "
             "Q=Id-Pi, K=S cap PSD_d; Y in S with Tr Y=d (DEF_Y); tau=max{lambda_min(X): Pi X=Y}; for a query s, B=sI-Y (B in S), "
             "U_s=Proj_K(B), E(s)=||U_s||_F^2/2; nu=1 map T_s(W)=(W+B-Q|W|)/2 (FND-C005).")

# ----------------------------------------------------------------------------------------------
L_A = dict(
    id="WP07-L1_exact_alternating_projection_form",
    status="proved",
    theorem=dict(
        model=MODEL_DET,
        quantifiers="Every S containing I, every Y in S, every real s, every initial W_0, every k>=0.",
        assumptions=[],
        conclusion=("(a) Pi W_{k}=B+2^{-k}(Pi W_0-B) and Q W_{k+1}=-Q (W_k)_-. "
                    "(b) If W_0 lies in B+S^perp (canonical choice W_0=B) put tilde N_0=B-W_0 (tilde N_0=0 for W_0=B) and "
                    "tilde N_{k+1}=Proj_PSD(Q tilde N_k-B)=(Q tilde N_k-B)_+. Then W_k=B-Q tilde N_k and (W_k)_-=tilde N_{k+1} for all k. "
                    "Equivalently tilde N_{k+1}=Proj_PSD(Proj_{A_s}(tilde N_k)) with the affine primal slice A_s={N: Pi N=Y-sI}=(Y-sI)+S^perp: "
                    "the nu=1 iteration is von Neumann alternating projections between A_s and PSD_d, and also projected gradient descent with "
                    "step 1 on phi_s(N)=||Pi N+B||_F^2/2 over N>=0 (grad phi_s(N)=Pi N+B is 1-Lipschitz). "
                    "(c) Shadows: (W_k)_+=B-Q tilde N_k+tilde N_{k+1}; the S-shadow x_f^k=(Pi|W_k|+B)/2 equals X(tilde N_{k+1}) where X(N):=B+Pi N in S; "
                    "and (W_k)_+-X(tilde N_{k+1})=Q(tilde N_{k+1}-tilde N_k). "
                    "(d) The FND-C009 primal certificate is X_lo=Y-Q W_k=Y+Q tilde N_k=sI+Proj_{A_s}(tilde N_k)."),
        normalization="Trace gauge (DEF_MARGIN).",
        uniformity="Purely algebraic; no randomness."),
    proof_steps=[
        "Pi T_s(W)=(Pi W+B-Pi Q|W|)/2=(Pi W+B)/2 because Pi B=B and Pi Q=0; iterate to get (a, first identity).",
        "Q T_s(W)=(QW-Q|W|)/2 since QB=0 (B=sI-Y with I,Y in S). W-|W|=-2W_-, so Q T_s(W)=-Q W_-.",
        "If W_0=B-Q tilde N_0 then Pi W_k=B for all k, and W_{k+1}=Pi W_{k+1}+Q W_{k+1}=B-Q (W_k)_-. Define tilde N_{k+1}=(W_k)_-; then W_{k+1}=B-Q tilde N_{k+1}, "
        "and (W_{k+1})_-=(Q tilde N_{k+1}-B)_+, which is the stated recursion.",
        "Proj_{A_s}(N)=(Y-sI)+QN=QN-B because Y-sI=-B lies in S. Proj_PSD(Z)=Z_+. Hence the recursion is alternating projections. "
        "Also N-grad phi_s(N)=N-Pi N-B=QN-B, so it is projected gradient with step 1/L, L=||Pi||=1.",
        "(W_k)_+=W_k+(W_k)_-=B-Q tilde N_k+tilde N_{k+1}. |W_k|=W_k+2 tilde N_{k+1}, so (Pi|W_k|+B)/2=(B+2 Pi tilde N_{k+1}+B)/2=B+Pi tilde N_{k+1}. "
        "Subtracting gives Q(tilde N_{k+1}-tilde N_k).",
        "Y-QW_k=Y+Q tilde N_k and Proj_{A_s}(tilde N_k)=Y-sI+Q tilde N_k.",
        "Numerically verified to 1e-14 for rank-one and Haar instances, d=10 (artifact test_identities.py)."],
    dependencies=["FND-C005"])

L_B = dict(
    id="WP07-L2_dual_energy_problem",
    status="proved",
    theorem=dict(
        model=MODEL_DET,
        quantifiers="Every s and every N>=0.",
        assumptions=["I belongs to S (so S cap int PSD is nonempty)."],
        conclusion=("E(s)=min_{N>=0} phi_s(N). The minimizer set is M_s={N>=0: Pi N=U_s-B}; it is nonempty, and every minimizer has "
                    "Tr N=Tr U_s+d(1-s). For every N>=0: (i) ||X(N)-U_s||_F^2/2 <= phi_s(N)-E(s); (ii) for every Z in K, <B,Z>-||Z||_F^2/2 <= E(s) "
                    "(a computable lower bound; Z=X(N)+lambda_min(X(N))_- I is in K); (iii) lambda_min(Y+QN) <= tau (primal certificate) and "
                    "lambda_min(Y+QN) >= s-sqrt(2 phi_s(N)); (iv) R_0(s):=min_{N in M_s}||N||_F <= Tr U_s+d(1-s) <= d(1-s)+d(s-tau)_+."),
        normalization="Trace gauge.",
        uniformity="Deterministic."),
    proof_steps=[
        "For N>=0: phi_s(N)-||U||^2/2=||X(N)-U||^2/2+<U,X(N)-U>. Using <B,U>=||U||^2 (projection onto a cone) and U in S, "
        "<U,X(N)-U>=<U,B>-||U||^2+<U,Pi N>=<U,N> >= 0 because U,N are PSD. This proves (i) and phi_s >= E.",
        "FND-C006 gives N_* >= 0 with Pi N_*=U-B; then X(N_*)=U and <U,N_*>=<U,Pi N_*>=<U,U-B>=0, so phi_s(N_*)=E. Conversely phi_s(N)=E forces X(N)=U, i.e. Pi N=U-B.",
        "Tr N=<N,I>=<Pi N,I>=Tr(U-B)=Tr U-sd+d because I is in S and Tr Y=d.",
        "(ii): E=||Proj_K B||^2/2=||B||^2/2-dist(B,K)^2/2 (Moreau, K a closed convex cone) =max_{Z in K}(||B||^2-||B-Z||^2)/2=max_{Z in K}(<B,Z>-||Z||^2/2). "
        "Z=X(N)+c I with c=max(-lambda_min(X(N)),0) is in S (I in S) and PSD.",
        "(iii): Pi(Y+QN)=Y so lambda_min(Y+QN) <= tau by definition. Y+QN-sI=N-(Pi N+B), and lambda_min(N)>=0, ||Pi N+B||_op <= ||Pi N+B||_F=sqrt(2phi_s(N)).",
        "(iv): ||N||_F <= Tr N for PSD N; Tr U <= sqrt(d)||U||_F <= d(s-tau)_+ by FND-C010."],
    dependencies=["FND-C006", "FND-C010"])

L_C = dict(
    id="WP07-L3_DR_nonergodic_rates",
    status="proved",
    theorem=dict(
        model=MODEL_DET + " DR started at W_0=B (equivalently tilde N_0=0).",
        quantifiers="Every s and every k>=1 (shadow bound: k>=3).",
        assumptions=[],
        conclusion=("E(s) <= phi_s(tilde N_k) <= E(s)+R_0^2/(2k); ||x_f^{k}-U_s||_F <= R_0/sqrt(k+1); step lengths g_k=||tilde N_{k+1}-tilde N_k||_F are nonincreasing "
                    "with g_k <= 2R_0/(k-1) (k>=2); and the PSD shadow obeys ||(W_k)_+-U_s||_F <= R_0(1/sqrt(k+1)+2/(k-1)) <= 3R_0/sqrt(k+1) for k>=3. "
                    "Since R_0 <= Tr U_s-Tr B <= sqrt(d)||B||_F-Tr B <= D0, this improves FND-C008 from (k+1)^(-1/4) to (k+1)^(-1/2), non-ergodically."),
        normalization="Frobenius norms.",
        uniformity="Deterministic; R_0=R_0(s) from WP07-L2."),
    proof_steps=[
        "By WP07-L1 the iterates tilde N_k are projected-gradient (ISTA) iterates with step 1/L, L=1, for the convex L-smooth phi_s over the closed convex set PSD_d.",
        "Fundamental prox-grad inequality (Beck-Teboulle 2009, Lemma 2.3 with L=1): for every feasible z and every x, phi(Tx)-phi(z) <= (||x-z||^2-||Tx-z||^2)/2, with T x=(Qx-B)_+.",
        "Sum over k steps with z=N_* a minimizer of norm R_0 and use monotonicity of phi along the iterates (sufficient decrease below): phi(tilde N_k)-E <= R_0^2/(2k) (Beck-Teboulle Theorem 3.1).",
        "WP07-L2(i) with N=tilde N_{k+1} and WP07-L1(c): ||x_f^k-U||^2 <= 2(phi(tilde N_{k+1})-E) <= R_0^2/(k+1).",
        "Sufficient decrease: phi(Tx) <= phi(x)+<grad phi(x),Tx-x>+||Tx-x||^2/2 and the projection inequality <x-grad phi(x)-Tx, x-Tx> <= 0 give phi(Tx) <= phi(x)-||Tx-x||^2/2.",
        "T is nonexpansive (composition of the projection Q, a translation and Proj_PSD), so g_{k+1}=||T tilde N_{k+1}-T tilde N_k|| <= g_k.",
        "For n>=1, (n+1) g_{2n}^2/2 <= sum_{j=n}^{2n} g_j^2/2 <= phi(tilde N_n)-E <= R_0^2/(2n), hence g_{2n} <= R_0/n; for k>=2 take n=floor(k/2) to get g_k <= 2R_0/(k-1).",
        "WP07-L1(c): ||(W_k)_+-U|| <= ||x_f^k-U||+||Q(tilde N_{k+1}-tilde N_k)|| <= R_0/sqrt(k+1)+g_k. For k>=3, k-1>=sqrt(k+1).",
        "Numerical audit: no violation of any of these inequalities in %d trajectory checks (check_bounds.json), using ||N_ref||_F >= R_0." % len(checks)],
    dependencies=["WP07-L1_exact_alternating_projection_form", "WP07-L2_dual_energy_problem", "Beck-Teboulle 2009 Thm 3.1"])

L_D = dict(
    id="WP07-L4_accelerated_alternating_projection_FAP",
    status="proved",
    theorem=dict(
        model=MODEL_DET,
        quantifiers="Every s and every k>=1.",
        assumptions=[],
        conclusion=("Algorithm FAP_s: N_0=0, V_1=0, t_1=1; for k>=1: N_k=(Q V_k-B)_+, t_{k+1}=(1+sqrt(1+4t_k^2))/2, V_{k+1}=N_k+((t_k-1)/t_{k+1})(N_k-N_{k-1}). "
                    "In DR variables this is W~_k=B-QV_k, N_k=(W~_k)_-: the nu=1 map with a deterministic momentum on the negative part. "
                    "Then E(s) <= phi_s(N_k) <= E(s)+2R_0^2/(k+1)^2 and ||X(N_k)-U_s||_F <= 2R_0/(k+1). All certificates of WP07-L2 hold at every N_k: "
                    "lambda_min(Y+QN_k) <= tau, and if Z_k=X(N_k)+lambda_min(X(N_k))_- I has Tr Z_k>0 then tau <= <Y,Z_k>/Tr Z_k. "
                    "It computes the same object as the nu=1 iteration (lim X(N_k)=U_s=lim (W_k)_+), hence the same breakpoint tau."),
        normalization="Frobenius norms.",
        uniformity="Deterministic."),
    proof_steps=[
        "phi_s is convex with 1-Lipschitz gradient and the constraint set PSD_d is closed convex; FAP_s is exactly FISTA with constant step 1/L (Beck-Teboulle 2009, Section 4, with x_0=0, y_1=x_0).",
        "Beck-Teboulle Theorem 4.4: F(x_k)-F_* <= 2L||x_0-x_*||^2/(k+1)^2 for every minimizer x_*; take x_* of minimal norm R_0.",
        "WP07-L2(i) converts the value gap into ||X(N_k)-U|| <= 2R_0/(k+1). Hence X(N_k) -> U_s, the unique object whose zero set is {s <= tau} (FND-C005).",
        "Certificates: N_k >= 0 by construction, so WP07-L2(ii)-(iii) and FND-C003 weak duality apply; Z_k is in S because X(N_k) and I are in S.",
        "Momentum is deterministic (t_k does not depend on data); no Onsager coefficient is introduced or needed, because the certificates and rates are exact for every iterate."],
    dependencies=["WP07-L2_dual_energy_problem", "Beck-Teboulle 2009 Thm 4.4", "FND-C003"])

L_E = dict(
    id="WP07-L5_value_test_bisection_explicit_depth",
    status="proved",
    theorem=dict(
        model=MODEL_DET,
        quantifiers="Every instance, every target width delta in (0, rho_Y], where rho_Y:=1-lambda_min(Y) in [0, infinity).",
        assumptions=["Exact arithmetic for Pi, eigendecompositions, and phi (otherwise add FND-C012-type error budgets)."],
        conclusion=("Start [a,b]=[lambda_min(Y),1] (contains tau by FND-C002), Rbar=d*rho_Y. While b-a>delta: w=b-a, eps=w/8, s=(a+b)/2; run FAP_s for "
                    "K=floor(16Rbar/w)+1 steps (or DR for K=floor(64Rbar^2/w^2)+1 steps); if phi_s(N_K) <= eps^2/2 set a=max(a,s-eps), else set b=s. "
                    "Output [a,b] contains tau and has width <= delta. Widths contract by at least 5/8 per query, the number of queries is <= ceil(log(rho_Y/delta)/log(8/5)), "
                    "and the TOTAL number of spectral projection steps is < (128/3)*d*rho_Y/delta + #queries for FAP, and < (4096/39)*d^2*rho_Y^2/delta^2 + #queries for DR. "
                    "For comparison FND-C011 uses (36 D0/delta)^4 steps per query, with D0 >= sqrt(d)||B||_F-Tr B, about 2.4d in the critical window."),
        normalization="Trace margin; for the critical scale take delta=eta_d/d with eta_d -> 0.",
        uniformity="Deterministic for every instance."),
    proof_steps=[
        "Invariant tau in [a,b]: initially by FND-C002 (Y itself is feasible, so tau >= lambda_min(Y); tau <= 1).",
        "Branch 1 is a posteriori: E(s) <= phi_s(N_K) <= eps^2/2 and E(s) >= (s-tau)_+^2/2 (FND-C010) give tau >= s-eps.",
        "Branch 2: phi_s(N_K) > eps^2/2. By WP07-L2(iv), for s in [a,b] subset [lambda_min(Y),1] with tau in [a,b], R_0(s) <= d(1-min(s,tau)) <= Rbar. "
        "FAP: E(s) >= phi_s(N_K)-2Rbar^2/(K+1)^2 > eps^2/2-2Rbar^2/(K+1)^2 >= 0 because K+1 > 16Rbar/w=2Rbar/eps; DR: E(s) > eps^2/2-Rbar^2/(2K) >= 0 since K > Rbar^2/eps^2. So U_s != 0 and tau < s.",
        "New width: branch 1 gives b-(s-eps)=w/2+w/8=5w/8; branch 2 gives w/2.",
        "Cost: K_j <= 16Rbar/w_j+1 with w_j >= (8/5)^{J-1-j} w_{J-1} and w_{J-1} > delta for the last executed query J-1; summing the geometric series gives < (16Rbar/delta)(8/3)+J. Same for DR with (8/5)^2.",
        "Critical-scale consequence: with delta=eta_d/d and rho_Y=O(1), FAP needs O(d^2/eta_d) projection steps in total and DR O(d^4/eta_d^2). The proved high-probability bound rho_Y <= 1+||Y||_F=O(d^2) (ROOT_C05) gives O(d^4/eta_d) and O(d^8/eta_d^2)."],
    dependencies=["WP07-L2_dual_energy_problem", "WP07-L3_DR_nonergodic_rates", "WP07-L4_accelerated_alternating_projection_FAP", "FND-C002", "FND-C010"])

L_F = dict(
    id="WP07-L6_dual_spread_and_conditional_d_log_d_depth",
    status="conditional_result",
    theorem=dict(
        model=MODEL_DET + " Random instances only enter through hypotheses H_Z and H_N.",
        quantifiers="Every s; then for every delta in (0,rho_Y].",
        assumptions=["H_Z: some dual optimizer Z_opt (Z in K, Tr Z=1, <Y,Z>=tau) has ||Z_opt||_F <= 1/(c sqrt(d)) with a known constant c>0.",
                     "H_N: R_0(s) <= nu sqrt(d) for every query s in [lambda_min(Y),1], with a known constant nu."],
        conclusion=("Unconditionally (proved): ||U_s||_F >= (s-tau)_+/||Z_opt||_F for every dual optimizer, i.e. E(s) >= r_eff (s-tau)_+^2/2 with r_eff=1/min||Z_opt||_F^2 in [1,d]. "
                    "Under H_Z and H_N, the bisection of WP07-L5 with branch-1 test phi_s(N_K) <= c^2 d eps^2/2 and K=floor(16 nu/(c w))+1 is valid, and the total number of FAP "
                    "projection steps is < (128/3)nu/(c delta)+#queries, i.e. O(d/eta_d) for delta=eta_d/d (DR: O(d^2/eta_d^2))."),
        normalization="Trace margin.",
        uniformity="Deterministic given the hypotheses."),
    proof_steps=[
        "Moreau: B-U_s is in the polar cone of K, so <B-U_s,Z> <= 0 for Z in K. For Z=Z_opt, <U_s,Z> >= <B,Z>=s-tau; Cauchy-Schwarz gives ||U_s|| >= (s-tau)/||Z_opt||.",
        "Branch 1: phi <= c^2 d eps^2/2 implies (s-tau)_+^2 c^2 d/2 <= E <= c^2 d eps^2/2, so tau >= s-eps.",
        "Branch 2: E >= phi-2nu^2 d/(K+1)^2 > 0 when K+1 > 2nu/(c eps). The cost sum is as in WP07-L5.",
        "Numerical status of the hypotheses (d<=40, alpha=0, both models): ||U_s||_F/((s-tau)sqrt(d)) = 0.59 median at s=tau+1/d (so c about 0.59 is consistent), and ||N_lim||_F/sqrt(d) = 1.6-1.8 (so nu about 2), stable in d. Not proved."],
    dependencies=["WP07-L5_value_test_bisection_explicit_depth"])

L_G = dict(
    id="WP07-L7_quadratic_growth_linear_rate_and_feasible_side_constant",
    status="proved",
    theorem=dict(
        model=MODEL_DET + " DR/alternating projections from tilde N_0=0.",
        quantifiers="Every s; every k>=1.",
        assumptions=["(a) only: quadratic growth phi_s(N)-E(s) >= (kappa/2) dist(N,M_s)^2 for all N>=0 in the ball ||N-N_bar|| <= ||N_bar|| around some N_bar in M_s."],
        conclusion=("(a) dist(tilde N_k,M_s)^2 <= (1+kappa)^{-k} R_0^2 and phi_s(tilde N_k)-E(s) <= (1+kappa)^{-(k-1)} R_0^2/2. "
                    "(b) On the strictly feasible side s<tau, the hypothesis holds with kappa >= (1+||X_opt-sI||_F/(tau-s))^{-2}, where X_opt is any primal optimizer. "
                    "Consequently a certified 'tau >= s-eps' needs k <= 1+2(1+||X_opt-sI||_F/(tau-s))^2 log(||X_opt-sI||_F/eps). "
                    "At critical scale tau-s ~ 1/d and ||X_opt||_F ~ sqrt(d) this is O(d^3 log d): worse than WP07-L5, so the Slater-localized rate does NOT reduce depth."),
        normalization="Frobenius.",
        uniformity="Deterministic."),
    proof_steps=[
        "Fejer: the prox-grad inequality with z in M_s gives ||T x-z|| <= ||x-z||, so the trajectory stays in the ball around N_bar.",
        "With z_k the projection of tilde N_k onto M_s: phi(tilde N_{k+1})-E <= (dist_k^2-dist_{k+1}^2)/2, and quadratic growth gives (kappa/2)dist_{k+1}^2 <= phi(tilde N_{k+1})-E; combine.",
        "(b): for s<tau, E=0 and M_s=A_s cap PSD; X_bar=X_opt-sI is in M_s with lambda_min(X_bar)=gamma=tau-s>0. For N>=0 let eta=dist(N,A_s)=sqrt(2phi(N)) and N_A=Proj_{A_s}N; lambda_min(N_A) >= -eta.",
        "M_t=(1-t)N_A+tX_bar is in A_s and PSD for t=eta/(eta+gamma). dist(N,M_s) <= ||N-M_t|| <= eta(1+||N_A-X_bar||/gamma) <= eta(1+||N-X_bar||/gamma) <= eta(1+||X_bar||/gamma) on the Fejer ball (tilde N_0=0, so the ball radius is ||X_bar||).",
        "Hence kappa >= (1+||X_bar||/gamma)^{-2}; insert in (a) and use WP07-L2(iii)."],
    dependencies=["WP07-L1_exact_alternating_projection_form", "WP07-L2_dual_energy_problem"])

L_H = dict(
    id="WP07-L8_linearization_equals_KKT_resolvent_Neumann_series",
    status="conditional_result",
    theorem=dict(
        model=MODEL_DET,
        quantifiers="At a query s>tau and a limit point N_inf of the iteration.",
        assumptions=["Strict complementarity at the limit: rank N_inf+rank U_s=d, i.e. M_inf=N_inf-U_s (=Q N_inf-B) is nonsingular.",
                     "Standard local convergence theory for a fixed-point map whose fixed-point set is locally a manifold with tangent equal to the eigenvalue-1 eigenspace (normal hyperbolicity)."],
        conclusion=("The derivative of the DR/alternating-projection map N -> (QN-B)_+ at N_inf is J Q, where J is the Daleckii-Krein derivative of (.)_+ at M_inf "
                    "(in the eigenbasis: 1 on the positive-positive block, 0 on the negative-negative block, lambda_i/(lambda_i-lambda_j) on mixed blocks). "
                    "J Q is similar to the symmetric J^{1/2} Q J^{1/2} with spectrum in [0,1]; the eigenvalue-1 space is {h: Jh=h, Qh=h} = S^perp cap Sym(range N_inf), "
                    "exactly the neutral directions that leave U_s unchanged. The linear response of the fixed point to delta B is delta N=-(I-JQ)^{-1} J delta B on the quotient, "
                    "delta U=delta B+Pi delta N (the KKT/resolvent response), and k linearized iterations give the k-term Neumann partial sum with error <= rho_loc^k/(1-rho_loc) ||J delta B||, "
                    "rho_loc = largest eigenvalue of J^{1/2}QJ^{1/2} below 1. Hence the direct KKT inverse and the polynomialized iterate share one condition number 1/(1-rho_loc); "
                    "a Chebyshev/Krylov polynomial of degree O((1-rho_loc)^{-1/2} log(1/err)) reproduces the resolvent (mirroring the FAP acceleration)."),
        normalization="Frobenius.",
        uniformity="Local only; no basin radius is proved."),
    proof_steps=[
        "At a minimizer N_*, Q N_*-B=N_*-Pi N_*-B=N_*-U and N_* U=0, so (N_*-U)_+=N_*: fixed point.",
        "If N_*-U is nonsingular, Z -> Z_+ is real analytic near it with Frechet derivative given by the divided-difference (Daleckii-Krein) formula; chain rule gives J Q.",
        "J is self-adjoint with 0 <= J <= Id, and Q is an orthogonal projector, so J Q=J^{1/2}(J^{1/2} Q J^{1/2})J^{-1/2} on range(J); nonzero spectra coincide and lie in [0,1].",
        "J^{1/2}QJ^{1/2}h=h with ||h|| fixed forces ||Q J^{1/2}h||=||J^{1/2}h||=||h||, hence J^{1/2}h in S^perp and Jh=h, i.e. h supported on the positive block of N_*: these are exactly the fixed-point (neutral) directions N_*+E, E in S^perp cap Sym(range N_*). Pi E=0, so U is unchanged.",
        "Implicit differentiation of N=(QN-B)_+ gives (I-JQ)delta N=-J delta B; expand (I-JQ)^{-1}=sum_j (JQ)^j on the complement of the eigenvalue-1 space.",
        "Numerics (structure_summary.json): strict complementarity holds in all instances at s=tau+1/d; d(1-rho_loc) = 0.027-0.040 for d=8..40, i.e. 1-rho_loc about 0.033/d: the local linear phase needs about 30 d log(1/err) DR steps."],
    dependencies=["WP07-L1_exact_alternating_projection_form", "RAD-C014"])

L_I = dict(
    id="WP07-L9_exact_Haar_projector_conditioning_multi_run",
    status="proved",
    theorem=dict(
        model=("Haar model: T uniformly distributed on the Grassmannian of (m-1)-dimensional subspaces of Sym_d (p-dimensional Euclidean), 3 <= m <= p-1; "
               "S=T+R I, Q=Proj_{S^perp} (rank p-m a.s.), Y=d Pi_L I/||Pi_L I||^2 (Pi_L I not in {0, multiples of I} a.s.). "
               "This is exactly the retained-intercept Gaussian reference geometry (ROOT_C02, FND-C016)."),
        quantifiers=("Any finite number of runs sharing the same data (different queries s_r, initializations, FAP or DR, bisection), described as one adaptive query sequence "
                     "x_{j+1}=F_j(I,Y,x_1,y_1,...,x_j,y_j,xi) with measurable F_j, auxiliary xi independent of T, y_j=Q x_j; every j >= 0."),
        assumptions=[],
        conclusion=("Let V_j=span{I,Y,x_1,y_1,...,x_j,y_j}, n_j=p-dim V_j, r_j=(p-m)-Tr(P_{V_j} Q). "
                    "(i) Q V_j subset V_j and Q V_j^perp subset V_j^perp; Q restricted to V_j is a function of the history. "
                    "(ii) Conditional on G_j=sigma(xi,Y,y_1..y_j), Q restricted to V_j^perp is a uniformly (Haar) distributed rank-r_j orthogonal projector of V_j^perp. "
                    "(iii) Write x_{j+1}=x_par+x_perp (x_par in V_j), u=x_perp/||x_perp||. Then y_{j+1}=Q|_{V_j} x_par+||x_perp||(a u+sqrt(a(1-a)) w) with "
                    "a ~ Beta(r_j/2,(n_j-r_j)/2) and w uniform on the unit sphere of V_j^perp cap u^perp, a and w independent and independent of G_j given x_{j+1}. "
                    "(iv) Generically dim V_{j+1}=dim V_j+2 and r_{j+1}=r_j-1, so n_j=p-2-2j' and r_j=p-m-j' after j' nondegenerate queries (deterministic). "
                    "The memory term Q|_{V_j} x_par is explicit (no Onsager ansatz) and the only fresh randomness is (a,w), whose size is proportional to ||x_perp||."),
        normalization="Frobenius geometry of Sym_d.",
        uniformity="Exact at every finite d and every depth j (no large-d limit taken)."),
    proof_steps=[
        "(i) Q x_k=y_k, Q y_k=y_k (Q^2=Q), Q I=0, Q Y=0 (I,Y in S); Q is symmetric, so V_j invariant implies V_j^perp invariant; Q|_{V_j} is determined by its values on the spanning vectors.",
        "One-vector lemma: for P Haar of rank r on R^n and a fixed unit u, the stabilizer O(u^perp) acts on rank-r projectors with orbits indexed by a=u^T P u (given a in (0,1), P u=a u+sqrt(a-a^2)w with w a unit vector orthogonal to u, and P restricted to span{u,w}^perp is a rank-(r-1) projector of that complement; O(u^perp) is transitive on such data). "
        "A Stab(u)-invariant law on projectors is therefore determined by the law of a. The constructive law [a ~ Beta(r/2,(n-r)/2); w uniform on S(u^perp); P' Haar rank r-1 on span{u,w}^perp; P=projector onto (a u+sqrt(a-a^2)w) plus P'] is Stab(u)-invariant and has the Haar law of a (u^T P u for Haar P equals the squared norm of the first r coordinates of a uniform unit vector), so it equals Haar. This also gives the conditional structure.",
        "Initial step: conditional on Pi_T I=v, T=span(v)+T' with T' Haar of dimension m-2 in {I,v}^perp (same orbit argument with the stabilizer of {I,v}); hence Q is Haar of rank p-m on V_0^perp={I,Y}^perp and Q|_{V_0}=0.",
        "Induction by lazy sampling: given G_j, x_{j+1} is G_j-measurable (with xi), so x_perp is a fixed vector for the conditional Haar projector on V_j^perp; apply the one-vector lemma inside V_j^perp. "
        "span{u,Q u} is Q-invariant, so V_{j+1}=V_j+span{u,w} is invariant and the remaining projector on V_{j+1}^perp is Haar of rank r_j-1 conditionally on G_{j+1}. The constructed joint law of (Q, history) coincides with the true one because each step reproduces the correct conditional law.",
        "Numerical check (exp_conditioning.py, alpha=0, s=tau+1/d and the two-run case s=tau+-1/d): invariance error <= 1e-14; standardized z=(a-mean)/sd over 200-380 conditional draws per d has mean "
        + ", ".join("d=%d: %.2f+-%.2f" % (d, cond[d]['haar_runs1']['z_mean'], cond[d]['haar_runs1']['z_mean_se']) for d in sorted(cond) if 'haar_runs1' in cond[d])
        + " and variance near 1, as predicted."],
    dependencies=["ROOT_C02", "FND-C016"])

L_J = dict(
    id="WP07-L10_fresh_noise_ansatz_is_false",
    status="proved",
    theorem=dict(
        model="Haar model of WP07-L9 and the DR iteration from tilde N_0=0 at any fixed s.",
        quantifiers="Every d and every step j.",
        assumptions=[],
        conclusion=("Under the 'fresh independent noise' ansatz y_{j+1}=q x_{j+1}+sqrt(q(1-q))||x_{j+1}|| w_{j+1} with w_{j+1} uniform and independent of the past, "
                    "E||y_{j+1}-y_j||_F^2 >= q(1-q) E||x_{j+1}||_F^2 >= q(1-q) E[(Tr tilde N_{j+1})^2]/d, which stays bounded below because Tr tilde N_j -> Tr U+d(1-s) > 0. "
                    "The actual iteration has ||y_{j+1}-y_j|| <= g_j -> 0 (WP07-L3). So the ansatz is not the law of the iteration; by WP07-L9 the fresh part has size ||x_perp|| sqrt(a(1-a)), "
                    "and ||x_perp|| -> 0: the dynamics is memory-dominated."),
        normalization="Frobenius.",
        uniformity="Exact."),
    proof_steps=[
        "Under the ansatz y_{j+1}-y_j=A+sigma w_{j+1} with A=q x_{j+1}-y_j and sigma=sqrt(q(1-q))||x_{j+1}|| measurable with respect to the past, and w_{j+1} independent with mean zero and unit norm; hence E||y_{j+1}-y_j||^2=E||A||^2+E sigma^2 >= q(1-q)E||x_{j+1}||^2.",
        "||x||_F >= Tr x/sqrt(d) for PSD x, and Tr tilde N_j -> Tr N_* = Tr U_s+d(1-s) >= d(1-s) > 0 for s<1 (WP07-L2).",
        "The true increments y_{j+1}-y_j=Q(tilde N_{j+1}-tilde N_j) have norm <= g_j <= 2R_0/(j-1).",
        "Numerics: the memory fraction ||Q P_V x_j||^2/||Q x_j||^2 is about 0.98 at the second query and > 0.999 by the fourth, in both models and d=12..32."],
    dependencies=["WP07-L3_DR_nonergodic_rates", "WP07-L9_exact_Haar_projector_conditioning_multi_run"])

L_K = dict(
    id="WP07-L11_single_query_a_posteriori_margin_bracket",
    status="proved",
    theorem=dict(
        model=MODEL_DET,
        quantifiers="Every s, every N>=0 and every Z in K.",
        assumptions=[],
        conclusion=("With E_hi=phi_s(N) and E_lo=<B,Z>-||Z||_F^2/2: s-sqrt(2E_hi) <= tau, and if E_lo>0 then tau <= s-sqrt(2E_lo/d). "
                    "Both sides are computable from any iterate of any method (DR, FAP or a heuristic), so certification is iteration-agnostic."),
        normalization="Trace margin.",
        uniformity="Deterministic."),
    proof_steps=["E_lo <= E <= E_hi by WP07-L2.", "(s-tau)_+ <= ||U_s||_F=sqrt(2E) <= sqrt(2E_hi).",
                 "If E>0, FND-C010 gives tau <= s-||U||_F^2/Tr U <= s-||U||_F/sqrt(d)=s-sqrt(2E/d) <= s-sqrt(2E_lo/d)."],
    dependencies=["WP07-L2_dual_energy_problem", "FND-C010"])

new_lemmas = [L_A, L_B, L_C, L_D, L_E, L_F, L_G, L_H, L_I, L_J, L_K]

# --------------------------------------------------------------------------------------------------
num_depth = dict(
    ensemble="rank-one v_i=g_i/sqrt(d) and Haar (Gaussian contrast) models, m=round(p/2) (alpha=0), trace gauge.",
    grid="d in {8,12,16,20,24,32}, 4 seeds per (d,model); queries s=tau+x/d, x in {-1,-0.25,0.25,1}; feasible-side tolerance eps=1/(40d).",
    reference_tau="log-barrier Newton method with certified primal lower bound and repaired dual upper bound (tau_ipm.py), widths 1e-5 to 1e-6 (<= 0.003/d).",
    decision="FAP/DR run until a certificate decides: upper certificate < s (x>0) or lower certificate >= s-eps (x<0); checked every 5 steps.",
    precision="float64, no interval arithmetic: numerical evidence, not certified instance labels.",
    median_depth_and_loglog_slope=depth,
    reading=("Per-query depth grows polynomially in d (FAP slope about 1.0-1.1 at x=0.25, DR about 1.2-1.5; at x=1 FAP about 1.2, DR about 1.8-2.1). "
             "No fixed depth suffices. The proved worst-case exponents (FAP d^2, DR d^4 at delta ~ 1/d) are upper bounds; observed exponents match the conditional WP07-L6 "
             "prediction (FAP ~ d, DR ~ d^2)."),
    rhoY="rho_Y=1-lambda_min(Y) ranged over [%.2f, %.2f] in %d instances (both models), consistent with the Haar limit 2." % (depth['rhoY']['min'], depth['rhoY']['max'], depth['rhoY']['n']) if depth else None,
    unresolved_cases="none within kmax=30000.",
    reproduction="cd WP07_artifacts; OMP_NUM_THREADS=1 python3 exp_depth.py <d> 4 30000",
    seeds="numpy default_rng(1000*d+seed (+77 for Haar))")

num_struct = dict(
    ensemble="as above, d in {8,...,40}, 3 seeds per (d,model) (d=40: rank-one only for the local rate).",
    by_d=struct,
    reading=("||N_lim||_F/sqrt(d) about 1.6-1.8 and Tr N/d about 1 (so the a priori radius d*rho_Y overestimates R_0 by a factor of order sqrt(d)); "
             "||U_s||_F/((s-tau) sqrt(d)) about 0.59 at s=tau+1/d; rank U about d/2 with strict complementarity in every instance; "
             "min |eig(N-U)| about 0.05/d (no spectral gap at zero); 1-rho_loc about 0.033/d."),
    reproduction="python3 exp_structure.py <d> 3")

num_cond = dict(
    ensemble="Haar and rank-one, alpha=0, DR from tilde N_0=0 at s=tau+1/d (one run) and s=tau+-1/d (two runs sharing Q), 8 steps, 40 seeds per d (d=12,16,24,32).",
    statistic="z=(a-E[a|history])/sd[a|history] with the Haar prediction of WP07-L9 (Beta(r/2,(n-r)/2)); only queries with ||x_perp||/||x|| > 1e-3 are scored.",
    results=cond,
    reading=("Haar: z has mean within about 2 standard errors of 0 and variance about 1, confirming WP07-L9 numerically. Rank-one: the same statistic has mean (one run / two runs) -1.01/-1.19 (d=12), "
             "-0.92/-1.11 (d=16), -0.66/-0.93 (d=24), -0.47/-0.81 (d=32), standard errors 0.06-0.09, so the mean shift decays roughly like d^(-0.8) in conditional-sd units (about d^(-1.8) in a). "
             "The variance stays about 1.4-1.7 with no visible decay, so the conditional fluctuation of the self-overlap differs from Haar at the critical order 1/d. The exact Haar conditioning law therefore "
             "fails for rank-one data at finite d. Memory fraction >= 0.98 from the second query on."),
    reproduction="python3 exp_conditioning.py <d> 8 40")

answers = []
answers.append(dict(
    question_id="Q07.1",
    status="proved",
    result_summary=(
        "Yes. Key exact identity: started at W_0=B, the nu=1 DR iteration is von Neumann alternating projections between the affine primal slice A_s=(Y-sI)+S^perp and PSD, "
        "equivalently projected gradient with step 1 on the dual energy phi_s(N)=||Pi N+B||^2/2, whose minimum is E(s)=||U_s||^2/2 (WP07-L1, L2). This gives a non-ergodic shadow rate "
        "3R_0/sqrt(k+1) instead of 3D0(k+1)^(-1/4) (FND-C008), and a value rate R_0^2/(2k). The output that matters, the sign of E(s), is read from the computable value phi_s, which converges at "
        "the squared rate. The explicit condition number is rho_Y=1-lambda_min(Y), through R_0 <= d rho_Y. The resulting certified bisection (WP07-L5) needs fewer than 105 d^2 rho_Y^2/delta^2 DR steps "
        "IN TOTAL (FND-C011: (36D0/delta)^4 per query). The accelerated version (Q07.4) needs fewer than 43 d rho_Y/delta. Probability input, proved separately: rho_Y <= 1+||Y||_F=O(d^2) w.h.p. (ROOT_C05). "
        "rho_Y=O(1) is open for rank-one data; numerically it lies in [1.27,2.48], and in the Haar model rho_Y -> 2 (derived). Localized linear rates: proved under quadratic growth (L7). On the feasible side "
        "the Slater constant is explicit, but it does not beat the sublinear bound at critical scale. On the infeasible side the local rate equals the KKT-resolvent condition number (L8), "
        "with 1-rho_loc about 0.033/d numerically."),
    theorem=dict(
        model=MODEL_DET + " Random part: rank-one or retained-intercept hybrid rows in the critical window (for the probability estimate).",
        quantifiers="Deterministic statements for every instance, query s and depth k; probability statement as d -> infinity with m=mu_d-alpha d+o(d).",
        assumptions=["W_0 in B+S^perp (canonical W_0=B) for the improved DR rates.", "Exact arithmetic (or FND-C012 error budgets)."],
        conclusion=("(1) ||(W_k)_+-U_s||_F <= 3R_0(s)/sqrt(k+1) (k>=3) and 0 <= phi_s(tilde N_k)-E(s) <= R_0(s)^2/(2k), with R_0(s) <= d(1-min(s,tau)) <= d rho_Y. "
                    "(2) A posteriori single-query bracket s-sqrt(2phi_s(N)) <= tau <= s-sqrt(2E_lo/d) for any iterate (WP07-L11). "
                    "(3) Certified margin interval of width delta after < (4096/39) d^2 rho_Y^2/delta^2 + O(log(rho_Y/delta)) DR steps in total (WP07-L5). "
                    "(4) Probability: rho_Y=O_P(d^2), so width delta=eta_d/d needs O(d^8/eta_d^2) DR steps (O(d^4/eta_d) FAP steps) in total w.h.p.; with rho_Y=O(1) (Haar: derived; rank-one: numerical) O(d^4/eta_d^2) DR and O(d^2/eta_d) FAP. FND-C011 needs (36 D0 d/eta_d)^4 per query, at least of order d^8/eta_d^4 since D0 >= about 2.4d."),
        normalization="Trace gauge; critical margin precision delta=eta_d/d, eta_d -> 0.",
        uniformity="Deterministic bounds uniform over all instances; constants explicit."),
    proof_steps=["See new lemmas WP07-L1, WP07-L2, WP07-L3, WP07-L5, WP07-L7, WP07-L8 and WP07-L11 (complete arguments).",
                 "Probability estimate: lambda_min(Y) >= -||Y||_op >= -||Y||_F and ROOT_C05 (audited) gives ||Y||_F=O(d^2) w.h.p. uniformly over replacement endpoints; hence rho_Y=O(d^2).",
                 "Haar model (derivation, not load-bearing): conditional on Pi_T I, Y=I-g/(1-q') with q'=(m-1)/p and g a uniformly oriented traceless matrix of Frobenius norm about sqrt(q'(1-q')d); the GOE edge gives lambda_min(Y) -> 1-2sqrt(q'/(1-q')) = -1 at q'=1/2, so rho_Y -> 2."],
    unproved_dependencies=[],
    error_bounds=[
        dict(quantity="||(W_k)_+-U_s||_F (DR, W_0=B)", bound="R_0(1/sqrt(k+1)+2/(k-1)) <= 3R_0/sqrt(k+1), k>=3", conditions="deterministic", critical_scale_consequence="replaces 3D0(k+1)^(-1/4); squared improvement in depth."),
        dict(quantity="phi_s(tilde N_k)-E(s)", bound="<= R_0^2/(2k)", conditions="deterministic", critical_scale_consequence="the sign test on E needs only k > R_0^2/eps^2."),
        dict(quantity="R_0(s)", bound="<= Tr U_s+d(1-s) <= d(1-min(s,tau)) <= d rho_Y", conditions="deterministic", critical_scale_consequence="O(d) if rho_Y=O(1); numerically R_0 is about 1.7 sqrt(d)."),
        dict(quantity="total DR steps for a margin interval of width delta", bound="< (4096/39) d^2 rho_Y^2/delta^2 + ceil(log(rho_Y/delta)/log(8/5))", conditions="deterministic", critical_scale_consequence="delta=eta_d/d: O(d^4 rho_Y^2/eta_d^2)."),
        dict(quantity="rho_Y=1-lambda_min(Y)", bound="<= 1+||Y||_F=O(d^2) w.h.p.", conditions="ROOT_C05 good event (rank-one/hybrid rows, critical window)", critical_scale_consequence="unconditional polynomial depth; O(1) would save d^4 (DR) / d^2 (FAP).")],
    source_references=[
        dict(source_id_or_url="https://doi.org/10.1137/080716542", locator="Beck and Teboulle, A fast iterative shrinkage-thresholding algorithm for linear inverse problems, SIAM J. Imaging Sci. 2(1) 2009: Lemma 2.3, Theorem 3.1 (ISTA O(1/k)), Theorem 4.4 (FISTA O(1/k^2))", use="Rates for projected gradient and its accelerated version applied to phi_s over PSD_d (L=1). Statement recalled from the published paper; the paper was not re-fetched here.", version_checked="published version (recalled)"),
        dict(source_id_or_url="FND-C006, FND-C010, ROOT_C05", locator="agenda appendices", use="existence of multipliers, response bounds, probability bound on ||Y||_F")],
    counterexample=None,
    numerical_evidence=dict(depth=num_depth, structure=num_struct,
                            bound_audit=dict(n_trajectory_checks=len(checks), violations=n_viol, file="check_bounds.json")),
    next_questions=["Prove rho_Y=O_P(1) for rank-one data (needs order-d smallest singular value of the contrast map and an operator-norm bound on Y-I).",
                    "Prove the dual-spread hypothesis H_Z (some dual optimizer with ||Z_opt||_F=O(d^{-1/2})) and H_N (R_0=O(sqrt d)); together they give O(d/eta) FAP depth."]))

answers.append(dict(
    question_id="Q07.2",
    status="blocked",
    result_summary=(
        "Approximation part proved, manageability blocked. tau_proxy := the midpoint of the certified FAP bisection (WP07-L5) with delta=1/(d log d) satisfies |tau_proxy-tau| <= 1/(2d log d) deterministically, "
        "so it is o(1/d) on every instance and no CLT is used. It uses fewer than 43 d^2 rho_Y log d + O(log d) spectral-projection steps (O(d^2 log d) if rho_Y=O(1); O(d^4 log d) w.h.p. unconditionally). "
        "This is not a manageable graph expansion. (i) Depth necessarily grows. Numerically the per-query certified depth at |s-tau|=1/(4d) grows like d^1.0 (FAP) to d^1.5 (DR), and the local contraction "
        "gap is 1-rho_loc about 0.033/d. No fixed-depth or polylog-depth statistic of these iterations attains critical precision. (ii) Every step contains a spectral positive part with no spectral gap at zero "
        "(min|eig| about 0.05/d), and Pi is rational in the data. Polynomializing the steps (ROOT_C06) multiplies degree across steps, so total degree is at least J^K with K=poly(d). The precise obstruction "
        "is isolated below."),
    theorem=dict(
        model=MODEL_DET + " Rank-one or Haar data in the critical window for the probabilistic reading.",
        quantifiers="Every instance; delta=1/(d log d).",
        assumptions=["Exact arithmetic for Pi and spectral projections (no polynomialization)."],
        conclusion=("|tau_proxy-tau| <= delta/2=o(1/d) deterministically, with total depth < (128/3) d rho_Y/delta + O(log(rho_Y/delta)). "
                    "With polynomialized DR steps (ROOT_C06): if each |W| is replaced by a degree-J Chebyshev approximant with sup error eps_abs on the operator-norm radius R_op+1, "
                    "the k-th iterate moves by at most k sqrt(d) eps_abs/2. To keep the value test valid one needs k sqrt(d) eps_abs much smaller than eps^2/(4 max||X||_F), "
                    "giving J of order R_op k sqrt(d)||X||_F/eps^2 per step and total polynomial degree J^k in (Y,Q) with k of order d^4. Q itself is a rational function of the data. "
                    "No manageable-degree statement follows."),
        normalization="Trace margin.",
        uniformity="Deterministic."),
    proof_steps=["Apply WP07-L5 with delta=1/(d log d); the midpoint of an interval of width <= delta containing tau is within delta/2.",
                 "Polynomial error propagation: ROOT_C06 for the nonexpansive DR map. FAP is not nonexpansive, so its polynomialized error analysis needs an inexact-accelerated theorem; this is not done here.",
                 "Phi difference: |phi(N)-phi(N')| <= (||X(N)||+||X(N')||)||N-N'||/2, which converts iterate errors into value-test errors."],
    unproved_dependencies=["A graph-matrix or equivariant moment bound valid at depth K=Theta(d^2 log d) with nonpolynomial spectral steps; no such theorem is available (U-T015, FND-Q006).",
                           "Alternatively a contraction theorem with 1-rho_loc >= 1/polylog(d) on a proved basin; the numerics (1-rho_loc ~ 0.033/d) indicate this is false at the critical scale."],
    error_bounds=[
        dict(quantity="|tau_proxy-tau|", bound="<= 1/(2 d log d)", conditions="deterministic, exact arithmetic", critical_scale_consequence="o(1/d): c_star d |tau_proxy-tau| <= c_star/(2 log d)."),
        dict(quantity="total FAP depth", bound="< (128/3) d^2 rho_Y log d + O(log d)", conditions="deterministic", critical_scale_consequence="O(d^2 log d) if rho_Y=O(1); O(d^4 log d) w.h.p. from ROOT_C05.")],
    source_references=[dict(source_id_or_url="ROOT_C06", locator="agenda root lemma", use="polynomial replacement error for DR")],
    counterexample=None,
    numerical_evidence=dict(depth=num_depth, local_rate=num_struct),
    next_questions=["Is there a stable compressed recurrence (e.g. the WP07-L9 Haar conditioning with explicit memory) whose 1/d corrections can be controlled at depth O(d)?",
                    "Does a second-order (fluctuation-level) free-probability evolution capture the O(1/d) margin at depth k(d)?"]))

answers.append(dict(
    question_id="Q07.3",
    status="conditional_result",
    result_summary=(
        "Exact two-run (and multi-run) evolution for runs sharing the SAME data, in the Haar/retained-intercept Gaussian model, derived from the actual shared projector (WP07-L9). "
        "The state at step j is the history space V_j=span{I,Y, all Q-inputs and Q-outputs of all runs}, which is exactly Q-invariant, together with the explicit restriction Q|_{V_j}. "
        "The new output is memory term + ||x_perp||(a u+sqrt(a(1-a))w), where a ~ Beta(r_j/2,(n_j-r_j)/2), n_j=p-2-2j and r_j=p-m-j are deterministic, and w is a uniform direction orthogonal to the history. "
        "This is exact at every finite d and depth, with no Onsager term and no invented fresh noise. Memory correlations from reusing the data are the term Q|_{V_j}x_par. They dominate: the fresh part is "
        "proportional to ||x_perp|| -> 0, and the naive fresh-noise model is provably inconsistent with convergence (WP07-L10). Isolated open parts: (1) rank-one data, where the conditioning law is "
        "numerically violated: the conditional variance of a is about 1.5 times the Haar value at d<=32, i.e. a discrepancy of order 1/d, and the mean shift decays slowly; (2) runs on correlated but different data (shared rows or Ornstein-Uhlenbeck), where the union history is not invariant "
        "under both projectors; (3) the large-d limit at fixed depth is a free-probability (operator-valued) recursion that sees only the macroscopic threshold, while the critical margin needs O(1/d) "
        "corrections at depth k(d) -> infinity."),
    theorem=L_I['theorem'],
    proof_steps=L_I['proof_steps'] + L_J['proof_steps'],
    unproved_dependencies=[
        "Rank-one transfer: the conditional law of Q on V_j^perp given the history is NOT Haar for rank-one data (numerical z-mean -0.5 to -1.2 decaying slowly in d, z-variance about 1.5 not decaying); a quantitative comparison of the history-conditioned self-overlaps at accuracy o(1/d) per step summed over k(d) steps is open and is at least as strong as the missing universality.",
        "Two projectors (runs on data sharing a fraction of rows, or OU-correlated data as in a Chatterjee variance formula): the exact representation requires closing the history under the algebra generated by Q and Q'; the natural conjecture is a free-probability description by the Jordan angle law of (S^perp, S'^perp), not proved.",
        "Large-d fixed-depth limit (heuristic): sqrt(p) w becomes a canonical Frobenius Gaussian matrix asymptotically free from the history matrices, giving an operator-valued recursion in a W*-probability space; making it rigorous and extending it to 1/d accuracy and depth k(d) is open."],
    error_bounds=[dict(quantity="conditional self-overlap a_j (Haar)", bound="E[a|G_j]=r_j/n_j, Var=2 q(1-q)/(n_j+2) with q=r_j/n_j", conditions="exact, Haar model", critical_scale_consequence="per-step fluctuation O(1/d) in a: exactly the critical scale; summed over many steps it cannot be neglected."),
                  dict(quantity="fresh component norm", bound="||x_perp|| sqrt(a(1-a))", conditions="exact, Haar model", critical_scale_consequence="memory-dominated dynamics; any closure must keep V_j.")],
    source_references=[dict(source_id_or_url="https://arxiv.org/abs/1610.03082", locator="Rangan, Schniter, Fletcher, Vector Approximate Message Passing, Appendix lemma on Haar matrices conditioned on linear constraints", use="Analogous published conditioning lemma for Haar orthogonal matrices; WP07-L9 is proved independently for Haar projectors and does not import it.", version_checked="not re-fetched; cited for context only")],
    counterexample=dict(claim="Fresh independent GOE/Haar noise at successive steps (memoryless state evolution) describes the nu=1 iteration.",
                        refutation="WP07-L10: the ansatz forces increments bounded below, while the actual increments tend to 0; numerically the memory fraction exceeds 0.98 from the second query."),
    numerical_evidence=num_cond,
    next_questions=["Extend WP07-L9 to two projectors with shared rows via Jordan's lemma and compute the limiting two-run overlap at fixed depth.",
                    "Quantify the rank-one deviation of the conditional self-overlap as a function of d and of the spectral content of x_perp (fourth-cumulant term 12 Tr B^4 of ROOT_C02 is the natural source)."]))

answers.append(dict(
    question_id="Q07.4",
    status="proved",
    result_summary=(
        "Yes, the accelerated alternating projection FAP_s (WP07-L4). It is FISTA on the dual energy phi_s, i.e. the nu=1 map with deterministic Nesterov momentum on the negative part. "
        "It provably computes the same U_s, hence the same breakpoint tau, and every iterate gives the same exact primal and dual certificates. "
        "Concrete advantage: value gap 2R_0^2/(k+1)^2 instead of R_0^2/(2k). The certified margin interval of width delta needs fewer than 43 d rho_Y/delta steps in total, versus 105 d^2 rho_Y^2/delta^2 for DR. "
        "At critical precision delta ~ eta/d the depth drops from d^4 to d^2 (conditionally d^2 to d, WP07-L6), and the measured depth exponent halves (about d^1 vs d^1.5-2). "
        "Each FAP step is still 'apply Q, then take a spectral positive part' of a known linear combination of past inputs. The exact Haar conditioning lemma WP07-L9 therefore applies unchanged, and the history "
        "grows by the same two vectors per step. No Onsager or memory coefficient is introduced. The momentum coefficients (t_k-1)/t_{k+1} are deterministic and derived from the optimization rate, not from "
        "a state-evolution ansatz. Certification is iteration-agnostic (WP07-L11): any heuristic iteration, including AMP-type ones, can be wrapped with exact brackets; only its a priori rate would need proof."),
    theorem=L_D['theorem'],
    proof_steps=L_D['proof_steps'] + ["Total-depth comparison: WP07-L5 (both algorithms in the same certified bisection).",
                                       "Applicability of WP07-L9: the FAP query V_{k+1}=N_k+beta_k(N_k-N_{k-1}) is a measurable function of the history (I,Y,past outputs), so the adaptive-query hypothesis holds."],
    unproved_dependencies=[],
    error_bounds=[dict(quantity="phi_s(N_k)-E(s) (FAP)", bound="<= 2R_0^2/(k+1)^2", conditions="deterministic", critical_scale_consequence="sign test needs k+1 > 2R_0/eps."),
                  dict(quantity="total FAP steps for width delta", bound="< (128/3) d rho_Y/delta + ceil(log(rho_Y/delta)/log(8/5))", conditions="deterministic", critical_scale_consequence="delta=eta_d/d: O(d^2 rho_Y/eta_d); O(d/eta_d) under H_Z, H_N.")],
    source_references=[dict(source_id_or_url="https://doi.org/10.1137/080716542", locator="Beck-Teboulle 2009, Theorem 4.4", use="FISTA rate with L=1", version_checked="published version (recalled)")],
    counterexample=None,
    numerical_evidence=dict(summary="FAP versus DR certified per-query depth (median), both models: see depth.median_depth_and_loglog_slope (keys *_fista_* versus *_dr_*).", depth=num_depth),
    next_questions=["Polynomialized FAP needs an inexact-accelerated error theorem (error amplification up to O(k) per unit step error), which has not been proved.",
                    "Restarted FAP exploits the local linear rate (L8) adaptively; its certified worst case is unchanged."]))

claim_updates = [
    dict(claim_id="FND-C008", assessment="corrected", reason="Valid but not sharp. For W_0 in B+S^perp (e.g. W_0=B) the exact alternating-projection/dual-PGD identification gives a non-ergodic O(k^(-1/2)) shadow rate with the smaller constant R_0 <= D0.",
         corrected_statement="For W_0=B and k>=3: ||(W_k)_+-U||_F <= 3R_0/sqrt(k+1), R_0=min{||N||_F: N>=0, Pi N=U-B} <= Tr U-Tr B <= D0 (WP07-L3)."),
    dict(claim_id="FND-C011", assessment="corrected", reason="Correct as a certified oracle, but the depth bound is far from optimal; a value test on the computable dual energy plus adaptive tolerance gives total (not per-query) depth < 105 d^2 rho_Y^2/delta^2 (DR) or < 43 d rho_Y/delta (FAP).",
         corrected_statement="See WP07-L5: with Rbar=d(1-lambda_min(Y)), eps_j=w_j/8, FAP depth floor(16Rbar/w_j)+1 per query; total < (128/3)Rbar/delta+#queries."),
    dict(claim_id="FND-C005", assessment="confirmed", reason="Independently rederived. Additional exact structure: Pi W_k=B+2^{-k}(Pi W_0-B), Q W_{k+1}=-Q(W_k)_- (WP07-L1).", corrected_statement=None),
    dict(claim_id="FND-C009", assessment="confirmed", reason="In the reduced variables X_lo=Y+Q tilde N_k=sI+Proj_{A_s} tilde N_k; we add a second dual certificate Z=X(N)+lambda_min(X(N))_- I valid for any N>=0.", corrected_statement=None),
    dict(claim_id="ROOT_C06", assessment="needs_more_assumptions", reason="Valid for the nonexpansive nu=1 map. It does not transfer to accelerated (FAP) or other non-nonexpansive variants, where step errors can be amplified; a separate inexact-acceleration bound is needed.", corrected_statement=None),
    dict(claim_id="FND-R003", assessment="corrected", reason="The remaining polynomial depth is much smaller than FND-C011 suggests: O(d^2/eta) FAP steps at precision eta/d if rho_Y=O(1); numerically about d^1. It is still not fixed or polylogarithmic (1-rho_loc ~ 0.033/d).", corrected_statement=None),
    dict(claim_id="FND-Q005", assessment="needs_more_assumptions", reason="Partial answer: the generic k^(-1/4) rate improves to k^(-1/2) (DR) and k^(-1) (FAP) unconditionally. A uniform faster (linear) rate holds under quadratic growth; the feasible-side Slater constant is explicit but too small at critical scale, and the infeasible-side local gap is about 0.033/d numerically.", corrected_statement=None)]

artifacts = []
for name, purpose, cmd in [
    ('wp07_core.py', 'instances (rank-one, Haar), nu=1 DR, alternating-projection/PGD and FAP iterations, certificates', None),
    ('tau_ipm.py', 'reference margin by a log-barrier Newton method with certificate repair', None),
    ('tau_solver.py', 'restarted FAP bisection (auxiliary)', None),
    ('test_identities.py', 'numerical verification of WP07-L1 identities', 'python3 test_identities.py'),
    ('check_bounds.py', 'trajectory audit of WP07-L2/L3/L4 inequalities', 'OMP_NUM_THREADS=2 python3 check_bounds.py'),
    ('exp_depth.py', 'certified per-query depth vs d for DR and FAP', 'OMP_NUM_THREADS=1 python3 exp_depth.py 16 4 30000'),
    ('exp_structure.py', 'R_0, dual spread, ranks, gap at zero, local rate rho_loc', 'OMP_NUM_THREADS=1 python3 exp_structure.py 16 3'),
    ('exp_conditioning.py', 'test of the exact Haar conditioning lemma (WP07-L9) and rank-one deviation', 'OMP_NUM_THREADS=2 python3 exp_conditioning.py 16 8 40'),
    ('depth_summary.json', 'medians and log-log slopes of certified depth', None),
    ('structure_summary.json', 'structural quantities by d', None),
    ('check_bounds.json', 'bound audit results', None),
    ('make_answer.py', 'generator of this JSON', 'python3 make_answer.py')]:
    p = os.path.join(HERE, name)
    if os.path.exists(p):
        a = dict(name=name, purpose=purpose, location=p, sha256=sha(p))
        if cmd: a['reproduction_command'] = 'cd ' + HERE + ' && ' + cmd
        artifacts.append(a)

resp = dict(
    agenda_format_version="1.0.0",
    report_id="WP07_iteration_depth_2026-12-08",
    agent_id="iteration_depth",
    work_package_ids=["WP07"],
    assigned_question_ids=["Q07.1", "Q07.2", "Q07.3", "Q07.4"],
    answers=answers,
    claim_updates=claim_updates,
    new_lemmas=new_lemmas,
    artifacts=artifacts,
    remaining_obstruction=(
        "The critical margin is computed exactly by a certified procedure of polynomial depth: O(d^2/eta) accelerated steps if rho_Y=O(1), otherwise O(d^4/eta) w.h.p. "
        "It is not computed by any fixed- or polylog-depth iteration. The local contraction gap is about 0.033/d, and each step contains a spectral positive part with no gap at zero. "
        "For the Haar reference the shared-data evolution is exactly representable with explicit memory (WP07-L9), but three things remain open: (a) the same conditional law for rank-one data, "
        "which is numerically violated (excess conditional variance at order 1/d per step); (b) controlling the accumulated O(1/d) per-step corrections over k(d) steps; and (c) a second-order (fluctuation-level) version of the "
        "free-probability evolution. Without these, the depth reduction does not yet yield a CLT. TARGET_MAIN is not claimed."),
    recommended_next_questions=[
        "Prove rho_Y=1-lambda_min(Y)=O_P(1) for rank-one data (reduces the proved depth by d^2).",
        "Prove dual delocalization ||Z_opt||_F=O(d^{-1/2}) and R_0=O(sqrt d) (gives O(d/eta) depth).",
        "Quantify the rank-one deviation of the history-conditioned self-overlap (WP07-L9 statistic) and test whether its sum over the trajectory shifts the margin at order 1/d.",
        "Two-projector extension of WP07-L9 for the shared-row/OU two-run overlap needed by variance formulas."])

json.dump(resp, open(OUT, 'w'), indent=1)
print('wrote', OUT)
