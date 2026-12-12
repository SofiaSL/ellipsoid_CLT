import json, hashlib, os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[2]
A = str(_CLT / 'ellipsoid_clt_answers')
ART = A + '/WP02_artifacts'
OUT = A + '/ellipsoid_clt_answer_WP02_critical_comparison.json'


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


NOTATION = ("Signed retained-intercept rows a_i=eps_i(B_i^0,1) with B_i^0 in {Q_i,G_i} (ROOT_C02); V=V_{beta,lambda,mu} as in "
            "error_budgets.regularized_variational_proxy; F=c_star*d*V; a=1/(c_star*d); h(x)=psi(x/eta+1) or psi(x/eta-1), psi smooth "
            "nondecreasing, 0 on (-inf,-1], 1 on [1,inf). For row i: cavity = all other rows, C0=||c_-||^2=m-1, barB_-=sum_{j!=i}c_jB_j/C0, "
            "F0 = cavity objective, X0 = cavity maximizer, V0=F0(X0), D=B-c*barB_-, D0=P_{Sym_0}D, r=<D,X0>, H=-D^2F0(X0)|Sym_0, M=H^{-1}, "
            "N=<D0,M D0>, rho=N/lambda. Along the full-row path s -> s*a_i: w(s)=s^2 C0/(lambda(C0+s^2 c^2)), g(s)=V(s a_i), f(s)=h(g(s)/a).")

LEM_SCHUR = {
    "id": "WP02-L1_one_row_resolvent",
    "status": "proved",
    "theorem": {
        "model": "Arbitrary deterministic retained-intercept rows (B_j,c_j), m>=2, c_- nonzero; beta,lambda,mu>0. " + NOTATION,
        "quantifiers": "Every d>=2, every row (B,c), every s in R.",
        "assumptions": ["c_- != 0 (true on the full-row path because the other intercepts are +-1, so C0=m-1).",
                        "beta,lambda,mu>0, so F0 is C^infinity and mu-strongly concave on the trace-d slice."],
        "conclusion": ("(a) V(s a)=Psi(w(s)) where Psi(w)=max_{Tr X=d}[F0(X)-(w/2)<D,X>^2]. (b) Psi is convex, nonincreasing, C^infinity on "
                       "[0,inf), Psi'(w)=-<D,X_w>^2/2, Psi'(0)=-r^2/2, Psi''(0)=r^2 N. (c) Psi(w)-Psi(inf) <= y_inf^2/(2w), where Psi(inf)=max{F0:<D,X>=0} "
                       "and y_inf is its Lagrange multiplier; Psi(0)-Psi(inf) <= |y_inf r|. (d) g is even in s, g(0)=V0, g'(0)=0, g''(0)=-r^2/lambda exactly, "
                       "and g is nonincreasing on [0,inf). (e) N >= ||P_ker D0||^2/(beta+mu), where P_ker projects onto ker(P_{c_-}A_-|Sym_0), "
                       "a subspace of dimension >= p-m+1; for D0 from Q or G, E[||P_ker D0||^2 | cavity] >= p-m+1."),
        "normalization": "Unnormalized V; F=c_star*d*V.",
        "uniformity": "Deterministic identities; (e) expectation is over the inserted row only."
    },
    "proof_steps": [
        "ROOT_C07 Schur step (audited; re-verified numerically, artifact check_row_path.out, error 4e-16): ||P_c A(X)||^2=||P_{c_-}A_-(X)||^2+C0/(C0+c^2)<D,X>^2. Scaling the row by s scales D by s and c by s, giving the added penalty w(s)<D,X>^2/2.",
        "Psi is a pointwise maximum of functions affine in w, hence convex; each is nonincreasing in w, so Psi is nonincreasing. The objective is jointly smooth in (X,w) and mu-strongly concave in X, so the maximizer X_w is unique and C^infinity by the implicit-function theorem; Danskin gives Psi'(w)=-<D,X_w>^2/2.",
        "Differentiate the optimality condition grad F0(X_w)-w<D,X_w>D0=0 at w=0: dX/dw=-r M D0, so d<D,X_w>/dw|_0=-rN and Psi''(0)=r^2 N.",
        "Dual form: Psi(w)=min_y[y^2/(2w)+max_X(F0(X)+y<D,X>)] (exchange by concave-convex minimax in compact superlevel sets). Taking y=y_inf gives Psi(w)<=Psi(inf)+y_inf^2/(2w). Concavity of F0 and KKT grad F0(X_inf)=-y_inf D0 give F0(X0)<=F0(X_inf)-y_inf<D,X0-X_inf>=F0(X_inf)-y_inf r.",
        "w(s) is even, w(0)=0, w'(0)=0, w''(0)=2/lambda and w is increasing on [0,inf); chain rule gives g''(0)=Psi'(0)w''(0)=-r^2/lambda (finite-difference check: -31.17 vs -31.21 at h=0.005, O(h^2) consistent).",
        "H=H_soft+(1/lambda)T_-^*T_-+mu Id with 0<=H_soft<=beta Id (the Hessian of (1/beta)log Tr exp(-beta X) in direction E is at most beta||E||_op^2<=beta||E||_F^2). For u=P_ker D0, Cauchy-Schwarz in the M-inner product gives N>=<u,D0>^2/<u,Hu>>=||u||^4/((beta+mu)||u||^2). dim ker >= (p-1)-(m-2). D0 has identity covariance on Sym_0 for both Q and G, and barB_- is cavity-measurable."
    ],
    "dependencies": ["ROOT_C07 (Schur completion step only)"]
}

LEM_MARKOV = {
    "id": "WP02-L2_markov_remainder_floor",
    "status": "proved",
    "theorem": {
        "model": "Any C^K even function f:[-1,1]->R, K>=4 even.",
        "quantifiers": "Every such f.",
        "assumptions": ["f is even and C^K on [0,1]."],
        "conclusion": "sup_{[0,1]}|f^(K)|/K! >= |f''(0)|/(K-2)^2 - osc_{[0,1]}(f)/2. For K=6: sup|f^(6)|/720 >= |f''(0)|/16 - osc(f)/2.",
        "normalization": "None.",
        "uniformity": "Absolute constant (K-2)^{-2}."
    },
    "proof_steps": [
        "Let L=sup|f^(K)|. The Taylor polynomial of degree K-1 at 0 is even, P(s)=q(s^2), with deg q <= n=(K-2)/2, and |f(s)-q(s^2)|<=L/K! on [0,1].",
        "Hence osc_{[0,1]} q <= osc f + 2L/K!.",
        "Markov's inequality on [0,1] applied to q-c with c the midrange of q: |q'(0)| <= 2n^2 max|q-c| = n^2 osc q.",
        "q'(0)=f''(0)/2, so |f''(0)|/2 <= n^2(osc f+2L/K!), which rearranges to the claim (4n^2=(K-2)^2).",
        "Numerical sanity check on the explicit one-row quadratic resolvent (artifact): the inequality holds in all four tested cases, with large slack."
    ],
    "dependencies": []
}

LEM_NEC = {
    "id": "WP02-L3_penalty_necessity",
    "status": "proved",
    "theorem": {
        "model": "Any retained-intercept array with nonempty trace slice and exact margin tau<=1/2; b=P_cA(I).",
        "quantifiers": "Every d, every beta,lambda,mu>0.",
        "assumptions": ["tau is the exact trace margin (U-C010), X* an exact maximizer."],
        "conclusion": ("V - tau >= min{lambda(1-tau)^2/(2||b||^2), (1-tau)/2} - log(d)/beta - (mu/2)||X*-I||_F^2. Consequently, if at the Gaussian endpoint "
                       "V-tau <= eps_V with probability not tending to 0, and e_beta=log(d)/beta, e_mu=(mu/2)d^2 (an upper bound for (mu/2)||X*-I||^2 when |tau|<=1/2), "
                       "eps_tot=eps_V+e_beta+e_mu<1/4, then the deterministic lambda must satisfy lambda <= 16*m*d*eps_tot for all large d."),
        "normalization": "Unnormalized margin units.",
        "uniformity": "Deterministic inequality; the consequence uses ||b||^2<=||A(I)||^2=sum_i (Tr B_i)^2 <= 2md with probability 1-O(1/m) (Chebyshev; E(Tr Q)^2=E(Tr G)^2=d), and P(tau_H<=1/2)->1 (FND-C014)."
    },
    "proof_steps": [
        "Test X_theta=(1-theta)X*+theta I: trace d; lambda_min(X_theta)>=(1-theta)tau+theta by concavity of lambda_min; P_cA(X_theta)=theta b because P_cA(X*)=0; ||X_theta-I||=(1-theta)||X*-I||.",
        "Use s_beta>=lambda_min-log(d)/beta. Then V>=tau+theta(1-tau)-theta^2||b||^2/(2lambda)-log(d)/beta-(mu/2)||X*-I||^2; take theta=min{1,lambda(1-tau)/||b||^2}.",
        "If eps_tot<1/4 and tau<=1/2 the second branch is impossible, so lambda(1-tau)^2/(2||b||^2)<=eps_tot, i.e. lambda<=8||b||^2 eps_tot<=16 m d eps_tot on an event of positive probability; lambda is deterministic, so this holds outright."
    ],
    "dependencies": ["FND-C014 (only for P(tau_H<=1/2)->1)"]
}

LEM_CONE = {
    "id": "WP02-L4_exact_cavity_cone_event",
    "status": "proved",
    "theorem": {
        "model": "Augmented kernel formulation (U-C003): K_cav={(X,s): X PSD, <B_j,X>+c_j s=0 for all j!=i}, which is closed, convex and pointed. A_1={sum_{j!=i} y_jB_j : sum_j y_jc_j=1}.",
        "quantifiers": "Every deterministic cavity, every inserted row (B,c) with c=eps in {+-1}; every replacement step of a deterministic hybrid schedule.",
        "assumptions": ["The rows other than i span enough that K_cav is pointed: if X=0 then s=0, which holds when some c_j!=0."],
        "conclusion": ("(a) The full kernel meets PSD x R nontrivially iff K_cav!={0} and neither a nor -a lies in int(K_cav^*), where K_cav^*=PSD x {0}+span{(B_j,c_j)}. "
                       "(b) For a=eps(B,1) with eps an independent sign: P_a(kill | cavity)=Gamma(B):=1{B in int(A_1+PSD)}+1{B in int(A_1-PSD)}, averaged over B; on E_cav the two open sets are disjoint. "
                       "(c) Exact telescoping: q(all rank-one)-q(all Gaussian) = sum_i E[1_{E_cav,i}(P(G_i in C_i)-P(Q_i in C_i))], with C_i=int(A_1^{(i)}+PSD) union int(A_1^{(i)}-PSD). "
                       "(d) For the quadratic row, Q in int(A_1-PSD) iff there is y with sum y_jc_j=1 and sum y_jB_j - (gg^T-I)/sqrt2 positive definite; Q in int(A_1+PSD) iff gg^T - (I+sqrt2 sum y_jB_j) is positive definite for some such y, which forces I+sqrt2 sum y_jB_j to have at most one nonnegative eigenvalue."),
        "normalization": "Event level; scale free.",
        "uniformity": "Deterministic, except that (c) uses independence of row i from its cavity."
    },
    "proof_steps": [
        "A closed pointed convex cone K meets the hyperplane a^perp only at 0 iff a or -a is in int K^* (separation, plus compactness of the base of K).",
        "For finitely generated sums, (PSD x R cap ker)^* = cl(PSD x {0} + row span); since I x {0} is interior to PSD x {0}, the sum with a subspace is closed relative to the interior statement used.",
        "(B,1) in int K^* iff there are y and P positive definite with B=P+sum y_jB_j and 1=sum y_jc_j; the case -(B,1) follows by y -> -y. Disjointness: a common point gives a definite element of {sum y B: sum y c=0}, which pairs to zero with any cavity-feasible X, so E_cav fails.",
        "Hybrid steps differ in a single row whose cavity is shared; if the cavity is infeasible, both events fail. Summing over the m steps telescopes."
    ],
    "dependencies": []
}

MAIN_OBS = {
    "id": "WP02-T1_zero_row_Lindeberg_obstruction",
    "status": "proved",
    "theorem": {
        "model": ("Hybrid replacement for the signed full-row comparison of ROOT_C02/U-C022 with F=c_star*d*V_{beta,lambda,mu}. "
                  "Step 1 is the replacement whose cavity consists of m-1 Gaussian rows. Here m=mu_d-alpha*d+o(d)."),
        "quantifiers": ("Fixed alpha in R, fixed eta in (0,1], fixed psi; any deterministic schedules beta_d,lambda_d,mu_d>0 such that "
                        "(i) the Gaussian-endpoint upper accuracy V-tau<=eps_V holds with probability not tending to zero, and "
                        "(ii) the two-sided endpoint accuracy c_star*d|V-tau|->0 in probability holds for the m-1-row Gaussian cavity "
                        "(both are implied by the coordinator's budget with eta_d->0 and are required in Q02.1)."),
        "assumptions": ["FND-C014 (Haar trace-margin CLT), labeled derived_and_audited_not_formally_verified.",
                        "eps_tot=eps_V+log(d)/beta+(mu/2)d^2 with d*eps_tot->0, which is necessary for d|V-tau|=o(1) through the budget."],
        "conclusion": ("Let R_1=(1/720)E sup_{t in[0,1]}|D^6 f_1(tY_1)[Y_1^6]| be the U-C022 sixth-order remainder bound for step 1 (Y_1 the actual row; the same holds for Z_1). Then "
                       "R_1 >= E[(h'(F0) c_star d r^2/(16 lambda) - 1/2)_+] >= P(psi'(F0/eta+-1)>1/4)*(3 c_star/(1024*eta*d*eps_tot) - 1/2) for large d, "
                       "and liminf_d P(psi'(F0/eta+-1)>1/4) >= eta*phi_sigma(|alpha|+2eta)/(2||psi'||_inf)>0. Hence R_1>=c(alpha,psi)/(d eps_tot)-O(eta), which tends to infinity. "
                       "Under the coordinator's coarse schedule (beta=d^{1+2g}, lambda=d^{-1-2g}, mu=d^{-7-2g}), R_1 >= c(alpha,psi) c_star d^{3+2g}/128. "
                       "The same holds with 720, 16 replaced by K!, (K-2)^2 for any even Taylor order K>=4. So the U-C022 sufficient condition 'sum of remainders = o(1)' is false for every admissible schedule along the zero-row path."),
        "normalization": "F=c_star*d*V; a=1/(c_star*d).",
        "uniformity": "Uniform over all (beta,mu); depends on lambda only through the necessity bound WP02-L3."
    },
    "proof_steps": [
        "f_1(t)=h(V(tY_1)/a) is even and C^6 in t (WP02-L1(d)). Its oscillation on [0,1] is <=1 because h takes values in [0,1].",
        "WP02-L1(d): f''(0)=h'(F0)*g''(0)/a=-h'(F0)*c_star*d*r^2/lambda (g'(0)=0 removes the h'' term).",
        "WP02-L2 with K=6 gives sup|f^(6)|/720 >= h'(F0)c_star d r^2/(16 lambda) - 1/2 pointwise in the row. Take conditional expectations and use convexity of (.)_+ together with E[r^2|cavity]=||X0||_F^2+<barB_-,X0>^2>=||X0||_F^2>=(Tr X0)^2/d=d, valid for both Q and G because each has identity covariance on Sym.",
        "WP02-L3 gives lambda<=16 m d eps_tot and m<=d^2/3 for large d, so c_star d^2/(16 lambda) >= 3c_star/(256 d eps_tot). On {psi'(F0/eta+-1)>1/4}, h'(F0)>1/(4 eta).",
        "F0 is the regularized value of m-1 Gaussian rows. By assumption (ii) and FND-C014 (m-1 is in the same window), F0 converges in law to N(alpha,sigma^2). The set U={x: psi'(x)>1/4} is open, and integral_U psi'>=1/2, so |U|>=1/(2||psi'||_inf). Portmanteau on the open set eta(U-+1) gives the stated liminf.",
        "Coarse schedule: substitute lambda=d^{-1-2g} directly into h'(F0)c_star d^2/(16 lambda).",
        "General K: replace the constant by WP02-L2 with n=(K-2)/2."
    ],
    "dependencies": ["WP02-L1_one_row_resolvent", "WP02-L2_markov_remainder_floor", "WP02-L3_penalty_necessity", "FND-C014"]
}


def eb(q, b, c, k):
    return {"quantity": q, "bound": b, "conditions": c, "critical_scale_consequence": k}


answers = []

answers.append({
    "question_id": "Q02.1",
    "status": "disproved",
    "result_summary": (
        "The proposed route fails: along the zero-row path, no schedule for the concrete proxy makes the summed row-replacement remainders o(1) while keeping d|V-tau| at o(1) at the endpoints. "
        "Exact mechanism: the s^2 Taylor coefficient of V along the one-row path is exactly -r^2/lambda with r=<D,X0> (so E r^2>=d). The penalty must be strong, lambda<=16 m d eps_tot=o(d^2), because otherwise the residual-repair direction I gains lambda(1-tau)^2/(2||b||^2). "
        "Meanwhile the smooth test f is bounded. By Markov's polynomial inequality, every finite-order Taylor remainder is then at least |f''(0)|/16-1/2 >= c/(d*eps_tot) for one row. This is a boundary layer of width s_*~(lambda/N)^{1/2}, created by the scale invariance of the equality kernel (the zero-row singularity), and the regularization moves it without removing it. "
        "Exponent accounting: closure needs o(d^-2) per row. The rigorous one-row floor is c/(d eps_tot), so the deficit is at least a factor m*(d eps_tot)^{-1}, i.e. at least d^2. At the coordinator's coarse schedule the floor is c*d^{3+2g}; heuristically, summed over all m rows, the deficit is d^{5+2g}. "
        "Every derivative bound that uses only the ridge is far worse (D^k V ~ lambda^{-k}mu^{-(k-1)} up to polynomial factors, d^{17+10g} at k=3). Increasing beta does not help: the floor does not involve beta or mu. "
        "No closing parameter schedule exists for this route. The surviving alternatives are a base point away from zero (the fixed-intercept or MW-type smart path sqrt(t)W+sqrt(1-t)G) and the exact cone-event cavity comparison (Q02.4)."),
    "theorem": MAIN_OBS["theorem"],
    "proof_steps": MAIN_OBS["proof_steps"],
    "unproved_dependencies": [],
    "error_bounds": [
        eb("Required total of row-replacement remainders", "o(1), i.e. o(d^-2) per row on average over m~d^2/4 rows",
           "U-C022, ROOT_C01", "Target of Q02.1."),
        eb("Step-1 sixth-order remainder bound R_1 (any schedule)", ">= c(alpha,psi)/(d*eps_tot) - O(eta)",
           "lambda constrained by WP02-L3; d*eps_tot->0", "Tends to infinity: the route is dead for every (beta_d,lambda_d,mu_d,eta)."),
        eb("Step-1 remainder at coarse schedule beta=d^{1+2g}, lambda=d^{-1-2g}, mu=d^{-7-2g}", ">= c(alpha,psi)*c_star*d^{3+2g}/128",
           "Direct substitution", "Per-row deficit d^{5+2g} relative to o(d^-2). Heuristically the total over m rows is d^{5+2g} (rigorous only for the steps whose cavity law is known)."),
        eb("Boundary-layer width of s -> V(s a_i)", "s_* ~ (lambda/N)^{1/2}, with rho=N/lambda >= (p-m+1)/(2 lambda (beta+mu)) w.h.p.",
           "WP02-L1(e); Gaussian/quadratic row; ROOT_C04-type concentration for ||P_ker D0||^2", "The Taylor coefficients at s=0 grow like (r^2/lambda) rho^{k-1}. The s-series is useless unless lambda*beta >~ d^2, and then the soft-min derivatives scale like beta^{k-1}."),
        eb("Generic tiny-ridge derivative bound", "|D_i^k V| <~ poly(d)*lambda^{-k} mu^{-(k-1)} (+ beta^{k-1}(lambda mu)^{-k})",
           "Only ||M||<=1/mu used", "Coarse schedule: d^{17+10g} at k=3. Hopeless; recorded only for completeness."),
        eb("Necessary penalty scale", "lambda <= 16 m d eps_tot (approximately 4 d^3 eps_tot)", "WP02-L3 at the Gaussian endpoint",
           "With d*eps_tot->0, lambda=o(d^2). The sufficient budget lambda<=2eta/(3dK^2) is far smaller (and worse for the remainder).")
    ],
    "source_references": [],
    "counterexample": {
        "statement_refuted": "U-C022 'sufficient quantities' (sixth remainder sum o(1)) and the U-C021 template hypothesis 'sixth-order remainder O(d^-c delta^-6)' for the concrete proxy V_{beta,lambda,mu} along the zero-row path, under any schedule with d|V-tau|=o(1).",
        "witness": "Step 1 of the hybrid (Gaussian cavity). By WP02-T1, R_1>=c/(d eps_tot)->infinity. Numerically, check_row_path.out confirms g''(0)=-r^2/lambda and the Markov floor on explicit instances.",
        "corrected_statement": "Any Lindeberg comparison of V_{beta,lambda,mu} must expand around a base point away from the zero row, or must use signed cancellation between R_Y and R_Z that is invisible to absolute remainder bounds (an exact resummation, e.g. WP02-L1(a) or WP02-L4)."
    },
    "numerical_evidence": {
        "ensemble": "d=3, m=3 signed rank-one rows, beta=6, lambda=0.05, mu=0.3, seed 20261208; double precision BFGS on the trace-free parametrization.",
        "results": "Schur identity differences 3.9e-16 at s=0.3 and s=1. Finite-difference g''(0): -30.66, -31.07, -31.17 for h=0.02, 0.01, 0.005 vs exact -r^2/lambda=-31.21. Markov floor verified on four quadratic-resolvent instances.",
        "status_note": "Sanity check of formulas only; not evidence about large d.",
        "reproduction": "OMP_NUM_THREADS=4 python3 -I WP02_artifacts/check_row_path.py"
    },
    "next_questions": [
        "Smart-path fixed-intercept comparison: bound M3 = sum_i sup_t ||D_i^3 h(c_star d V(Z(t),c=1))||_{pi,op} along Z_i(t)=sqrt(t)W_i+sqrt(1-t)G_i (MW Lemma 3.9 form, but only along the path). Closure needs M3=o(d^{1/2}), i.e. o(eta d^{-5/2}) per row for D^3 V.",
        "Prove a saturation lemma: on the endpoint good event, ||D_i^k V|| at natural-size rows is controlled by the exact (lambda=0) one-constraint response, uniformly in lambda->0."
    ]
})

answers.append({
    "question_id": "Q02.2",
    "status": "blocked",
    "result_summary": (
        "Closing the fourth cavity-trace sum cannot complete the zero-row route, even if the sum vanishes exactly: by WP02-T1 the remainder that U-C022 must control is already at least c/(d*eps_tot) for one row. "
        "The quartic formula is the second term of a series in rho=N/lambda>>1. Exactly, Psi''(0)=r^2 N, so the f-coefficient of s^4 contains h'(F0)c_star d r^2 N/(2 lambda^2) >= h'(F0) c_star d r^2 (p-m+1)/(4 lambda^2 (beta+mu)) w.h.p. Each further pair of orders multiplies by about rho. "
        "For the difference sum S_cav, I proved the positivity part: with Hmax=beta+mu+||T_-||^2/lambda, 12 sum_jk M_jk SymTr(X X E_j E_k) >= 4 Tr(X^2 m_hat) >= 4||X0||_F^2((d+1)/2-1/d)/Hmax, where m_hat=sum M_jk E_jE_k is PSD. Here h' is nonnegative, so this part has no sign cancellation across cavities. "
        "The two remaining terms (-4sqrt2 Tr(X^2 M b), -4sqrt2 t sum M_jk Tr(X E_jE_k)) can only be bounded via ||M||<=1/mu, which is uncontrolled. So no closing estimate of A4 is available, and none would suffice. "
        "The correct signed higher-order resummation is the exact one-row resolvent Psi(w) (WP02-L1). Taken to saturation (w->infinity), it becomes the cone-event identity WP02-L4."),
    "theorem": {
        "model": NOTATION,
        "quantifiers": "Every cavity and every inserted row; positive beta,lambda,mu.",
        "assumptions": ["ROOT_C07 formulas for S_cav and R_cav."],
        "conclusion": ("(i) The s^4 coefficient of V(s a) equals r^2c^2/(2 lambda C0)+r^2 N/(2 lambda^2), and N>=||P_ker D0||^2/(beta+mu). "
                       "(ii) 8Tr(X^2U^2)+4Tr(XUXU)>=4||XU||_F^2 for every symmetric X,U, so sum_jk M_jk[8Tr(X^2E_jE_k)+4Tr(XE_jXE_k)] >= 4 lambda_min(m_hat)||X||_F^2 >= 4||X||_F^2((d+1)/2-1/d)/Hmax. "
                       "(iii) For every even K>=4, the order-K absolute Lindeberg remainder along the zero-row path is at least E[(|f''(0)|/(K-2)^2-1/2)_+] (WP02-L2), independently of the value of A4."),
        "normalization": "F=c_star*d*V.",
        "uniformity": "Deterministic, except that (i)'s lower bound holds in conditional expectation over the row."
    },
    "proof_steps": [
        "(i) is WP02-L1(b) composed with w(s)=s^2/lambda - s^4 c^2/(lambda C0)+O(s^6). It reproduces ROOT_C07's displayed coefficient and identifies N=<D0,MD0> as the growth ratio.",
        "(ii): |Tr(XUXU)|=|<UX,XU>|<=||XU||_F^2 and Tr(X^2U^2)=||XU||_F^2. With M=sum_l u_l u_l^T, m_hat=sum_l U_l^2, U_l=sum_j u_lj E_j, which is PSD. M>=Hmax^{-1} Id gives m_hat>=Hmax^{-1} sum_j E_j^2=Hmax^{-1}((d+1)/2-1/d)I for an orthonormal basis of Sym_0.",
        "(iii) is WP02-L2 applied as in WP02-T1."
    ],
    "unproved_dependencies": ["A usable bound on ||M b|| and t*m_hat-type terms better than 1/mu (no available estimate).",
                              "Any version of the expansion around a base point away from zero (see Q02.1 next questions)."],
    "error_bounds": [
        eb("Growth ratio between successive even Taylor orders", "rho=N/lambda>=(p-m+1)/(2 lambda(beta+mu)) w.h.p.", "WP02-L1(e)",
           "Coarse schedule: rho>=c d^{2}. Convergence would need lambda beta >~ d^2/8."),
        eb("Positive part of h'-weighted S_cav per row", ">= h'(F0)c_star d*4||X0||^2(d/2)/(2 lambda^2 Hmax) ~ h' c_star d^3/(lambda^2 Hmax)",
           "Lower bound on one part only; the other parts are not controlled", "At the coarse schedule the part alone is about d^{3+2g}/eta per row, before the uncontrolled terms.")
    ],
    "source_references": [],
    "counterexample": None,
    "numerical_evidence": None,
    "next_questions": ["Use the saturated resolvent Psi(inf)-Psi(w)<=y_inf^2/(2w) to replace the zero-row expansion by a comparison of saturated one-constraint responses (fixed intercept, base point away from zero)."]
})

answers.append({
    "question_id": "Q02.3",
    "status": "conditional_result",
    "result_summary": (
        "Localization to the event is exact at the level of single rows: q_R-q_H=sum_i E[1_{E_cav,i}(P(G_i in C_i)-P(Q_i in C_i))] (WP02-L4), where C_i is the open 'kill set' int(A_1+PSD) union int(A_1-PSD) of the cavity. "
        "Only feasible cavities contribute, and only through one-vector convex-set probabilities. At criticality these are Theta(1/d) on average (heuristic local Haar profile). Closure therefore needs relative per-row precision o(1/d) on average. "
        "Sprinkling accounting (heuristic, explicit arithmetic): suppose the two kill probabilities differ by a multiplicative factor 1+delta. This shifts the event probability by Theta(delta*m/d)=Theta(delta d). Sprinkling r rows absorbs only Theta(r/d). So r=o(d) tolerates only delta=o(1/d), the same exponent as direct event comparison. "
        "o(d)-sprinkling gains only for transport-type errors: the rank-one kill rate at m matches the Gaussian kill rate at m+O(r). "
        "No o(d) sprinkling theorem is obtained. A deterministic one-row localization (a row can only kill if c_star d tau_cav <= c_star d|r| ||P D||_op/||P D||_F^2) is valid, but with the available crude norms it gives an O(1) or worse normalized window, which is useless."),
    "theorem": {
        "model": "Hybrid schedule of signed retained-intercept rows; exact feasibility events.",
        "quantifiers": "Every d, m; every deterministic replacement order.",
        "assumptions": ["WP02-L4 (proved)."],
        "conclusion": ("(a) Exact identity (c) of WP02-L4. (b) Deterministic localization: for P the projector onto L_cav cap Sym_0 and X_cav an exact cavity optimizer, "
                       "tau_full >= tau_cav - |<D,X_cav>|*||PD||_op/||PD||_F^2. Hence the row can change the sign only if tau_cav <= |<D,X_cav>| ||PD||_op/||PD||_F^2. "
                       "(c) Conditional sprinkling: if there are r_d=o(d) and eps_d->0 with sum_i E[1_{E_cav,i}(P(G in C_i)-P(Q in C_i))] in [-eps_d, eps_d] after the Gaussian rows of the hybrid are augmented by r_d (resp. reduced by r_d) independent Gaussian rows, then TARGET_SPRINKLING holds."),
        "normalization": "Event level.",
        "uniformity": "Uniform over |m-mu_d|<=Ad when the hypothesis in (c) is."
    },
    "proof_steps": [
        "(a) is WP02-L4(c).",
        "(b): Delta=-<D,X_cav>PD/||PD||_F^2 lies in L_cav cap Sym_0 and satisfies <D,X_cav+Delta>=0. Then X_cav+Delta is feasible for the full problem (trace d), and lambda_min drops by at most ||Delta||_op.",
        "(c): monotonicity of q in the number of rows (adding a measurement shrinks L) together with the telescoping identity applied to the augmented hybrids, as in U-C020."
    ],
    "unproved_dependencies": ["The hypothesis of (c), equivalently a per-row kill-set comparison with relative precision o(1/d) on average.",
                              "Diffuseness bounds ||PD||_op=O(sqrt d) and |<D,X_cav>|=O(sqrt d) would only give a normalized localization window of O(1)."],
    "error_bounds": [
        eb("Average one-row kill probability on E_cav", "Theta(1/d) (heuristic, from the Haar profile slope)", "Gaussian endpoint",
           "Sum over m rows is Theta(d). Closure requires average relative mismatch o(1/d)."),
        eb("Sample-count tolerance for multiplicative mismatch delta", "r ~ delta*m", "Heuristic accounting", "r=o(d) iff delta=o(1/d). No exponent gain from o(d) sprinkling for multiplicative errors.")
    ],
    "source_references": [],
    "counterexample": None,
    "numerical_evidence": None,
    "next_questions": ["Is there a monotone coupling under which a rank-one row kills only if one of O(1) Gaussian rows would kill (a transport-type error)? This is the only error structure for which o(d) sprinkling gains."]
})

answers.append({
    "question_id": "Q02.4",
    "status": "proved",
    "result_summary": (
        "Deterministic reduction proved. Value level: V(s a)=Psi(w(s)) with Psi convex, nonincreasing, Psi'(w)=-<D,X_w>^2/2, and a saturation bound Psi(w)-Psi(inf)<=y_inf^2/(2w) (WP02-L1). "
        "Event level: the row kills feasibility iff its matrix part lies in the open set int(A_1+PSD) union int(A_1-PSD), and q_R-q_H is exactly the telescoped sum of one-vector differences P(G in C)-P(Q in C) over feasible cavities (WP02-L4). "
        "For a quadratic row the first alternative forces I+sqrt2 sum y_jB_j to have at most one nonnegative eigenvalue (rank-one structure). "
        "Stability needed (open): the average over hybrid steps of |P(G in C_i)-P(Q in C_i)| on E_cav must be o(d^-2), whereas each probability is Theta(1/d). "
        "The row itself provides no CLT smallness (it is a single vector, not a sum). Any gain must come from diffuseness of the boundary of C_i at typical rows. This is a cleaner object than the tiny-ridge derivative bound, which WP02-T1 shows is useless on the zero-row path."),
    "theorem": {
        "model": LEM_SCHUR["theorem"]["model"] + " Plus the augmented kernel formulation of WP02-L4.",
        "quantifiers": "Deterministic; every d>=2, m>=2.",
        "assumptions": LEM_SCHUR["theorem"]["assumptions"] + LEM_CONE["theorem"]["assumptions"],
        "conclusion": LEM_SCHUR["theorem"]["conclusion"] + " " + LEM_CONE["theorem"]["conclusion"],
        "normalization": "Unnormalized V; event level for the cone statement.",
        "uniformity": "Deterministic."
    },
    "proof_steps": LEM_SCHUR["proof_steps"] + LEM_CONE["proof_steps"],
    "unproved_dependencies": [],
    "error_bounds": [
        eb("Needed one-row stability", "avg_i E[1_{E_cav,i}|P(G_i in C_i)-P(Q_i in C_i)|] = o(d^-2)", "Telescoping identity WP02-L4(c)",
           "Equivalent (for absolute bounds) to TARGET_MAIN transfer. Each term is Theta(1/d), so relative precision o(1/d) is required. Signed cancellation over i may be used.")
    ],
    "source_references": [],
    "counterexample": None,
    "numerical_evidence": None,
    "next_questions": ["Compute E over a Gaussian cavity of P(G in C)-P(Q in C) to leading order in 1/d via a local Gaussian expansion of the boundary of A_1+PSD near typical rows (Edgeworth correction of the one-row quadratic chaos restricted to the relevant two or three dimensional normal directions)."]
})

answers.append({
    "question_id": "Q02.5",
    "status": "proved",
    "result_summary": (
        "Neither source yields a usable critical-window bound. "
        "KS26 Theorem 2.9 (eq. 25) bounds |E Phi_W - E Phi_G| by C Lambda_ref^2[(n gamma)^{-1/2} + sqrt(dim V_D)(tau/lambda_Sigma+1)/n]. For Gaussian x, W=(xx^T-I)/sqrt d, lambda_Sigma=2/d, tau>=4d^{-1/2} (test T=Id; matching Prop. 2.6's tau<=C d^{-1/2}), and dim V_D=p-1. "
        "So the gamma-independent second term alone is about sqrt(p)*(2 d^{1/2})/(d^2/4) ~ 4sqrt2 d^{-1/2}. The full unregularized comparison of Corollary 2.13(ii), after ridge removal (Lemma 2.12, C beta log d), is O_P(q_d^{1/3}(log d)^{2/3}) with q_d=(log d/d)^{1/3}, i.e. about (log d)^{7/9} d^{-1/9}. "
        "In the window the squared loss is formally e_*~(alpha-alpha_*)^2 = O(d^-2) (Remark 1.6, eq. 9, with alpha-alpha_*=O(1/d)) and has an atom at zero, so the deficit is at least d^{3/2} (term 2) or d^{17/9} up to logs (full rate). The bound also concerns E Phi rather than smooth functions of Phi, so the first unmet need is anti-concentration of a nonnegative loss with an atom (KS Remark 1.8 itself flags this). "
        "MW26 Theorem 1.2 is a fixed-ratio statement (limsup n/d^2<1/4 or liminf>1/4) and does not cover n/d^2->1/4 at rate 1/d. Its Proposition 3.3 loses o(d) Gaussian width when the head constraints (|J|<=C d log d) are enforced, and Proposition 3.4 needs a tail margin c_* d. "
        "In the window, w(PSD cap S_F)-sqrt(n) = alpha+O(1/d)=O(1), since w^2 ~ delta(PSD)=d(d+1)/4 and sqrt n ~ (d+1/2)/2 - alpha. So the first insufficient term is the o(d) width loss: it would need to be o(1), a full factor of d. "
        "MW Lemma 3.9 (|EF(W)-EF(G)|<=4R/(3d^{3/2}) M3(F), R<=d+2sqrt(d log N)+2log N) applies to fixed-intercept functionals of pure second-chaos rows. It does not apply to signed augmented rows (the first unmet hypothesis: rows must be exactly (xx^T-I)/sqrt d vs (55)). It requires M3(F)=sup over ALL arrays of sum_i ||D_i^3F||_{pi,op} = o(sqrt d). For F=h(c_star d V) the sup over all arrays is not controlled by any available estimate. A natural-scale heuristic (D_iF ~ h'/d, ||X*||_op=O(1), rank-one spike ||W||_op ~ sqrt d) gives M3 ~ d^{1/2}/eta: borderline O(1/eta), not o(1) (HEURISTIC)."),
    "theorem": {
        "model": "KS26 Theorem 2.9 / Corollary 2.13 and MW26 Theorem 1.2, Propositions 3.3-3.4, Lemma 3.9, specialized to Gaussian x_i, n=m=d(d+1)/4-alpha d+o(d).",
        "quantifiers": "Fixed alpha; d->infinity.",
        "assumptions": ["Statements as printed in arXiv:2608.27372v1 and arXiv:2608.10184v1 (read 2026-12-08)."],
        "conclusion": ("(i) For Gaussian x, the second term of KS eq. (25) is >= c d^{-1/2} for every gamma, beta, because tau>=4d^{-1/2} is forced by (F2) at T=Id and Lambda_ref>=1. Hence eq. (25) cannot certify comparison errors below c d^{-1/2}, whereas the window scale of Phi is O(d^-2). "
                       "(ii) MW Theorem 1.2 has fixed-ratio hypotheses that exclude n/d^2-1/4=O(1/d) at the needed quantitative rate, and Proposition 3.3's error is o(d) in Gaussian width, whereas the critical window has width margin O(1)."),
        "normalization": "KS: Phi=Gamma/2 with W=(xx^T-I)/sqrt d. MW: x_i standard Gaussian, RHS d.",
        "uniformity": "Not applicable."
    },
    "proof_steps": [
        "KS (F2): Var(W^T T W)<=tau^2||T||_F^2. At T=Id_{Sym}: W^TW=||W||_F^2=(||x||^4-2||x||^2+d)/d, whose variance is (Var||x||^4)(1+o(1))/d^2=8d(1+o(1)). Since ||Id||_F^2=p~d^2/2, tau^2>=16/d(1+o(1)).",
        "lambda_Sigma=||Cov W||_op=2/d for Gaussian x (Cov<W,A>=2Tr(A^2)/d). So sqrt(dim V_D)(tau/lambda_Sigma+1)/n >= sqrt(p-1)*2d^{1/2}/n ~ 4sqrt2 d^{-1/2} for n~d^2/4.",
        "Corollary 2.13(ii) proof: beta=(q_d/log d)^{1/3} balances (1+beta^{-1})^2 q_d against C beta log d, giving q_d^{1/3}(log d)^{2/3}.",
        "Remark 1.6 eq. (9): e_* ~ (alpha-alpha_*)^2/(2alpha_* m(omega)); in the window alpha-alpha_*=O(1/d) in n/d^2 units (the formula is fixed-ratio, so this is formal).",
        "MW: Gaussian width w(PSD cap S_F)^2=delta(PSD)+O(1)=d(d+1)/4+O(1) and sqrt(n)=sqrt(d(d+1)/4-alpha d)=(d+1/2)/2-alpha+O(1/d). Their positivity argument needs w-sqrt(n) to exceed all comparison losses, which are o(d) in Prop. 3.3.",
        "MW Lemma 3.9 hypothesis list read from the printed statement: C^3 with bounded first three Frechet derivatives, rows exactly (xx^T-I)/sqrt d vs (55), M3 a global sup."
    ],
    "unproved_dependencies": [],
    "error_bounds": [
        eb("KS eq.(25) second term", "~4sqrt2 d^{-1/2} (gamma-independent)", "Gaussian x, n~d^2/4", "Missing d^{3/2} relative to the O(d^-2) window loss scale."),
        eb("KS Cor. 2.13(ii) full rate", "O_P((log d)^{7/9} d^{-1/9})", "As proved there", "Missing about d^{17/9} up to logs; also no transfer of the zero atom."),
        eb("MW Prop. 3.3 width loss", "o(d) (unquantified in statement)", "|J|<=C0 d log d", "Needs o(1); missing at least a factor d."),
        eb("MW Lemma 3.9 for F=h(c_star d V)", "C M3/sqrt d with M3 heuristically ~ d^{1/2}/eta", "HEURISTIC natural-scale derivative sizes; sup over all arrays not controlled",
           "Borderline O(1/eta); an extra d^{-epsilon} in M3 would be needed even heuristically.")
    ],
    "source_references": [
        {"source_id_or_url": "SRC_KS26 (https://arxiv.org/pdf/2608.27372v1)", "locator": "Theorem 2.9 eqs. (24)-(27); Definition 2.5 (F1)-(F2); Proposition 2.6; Lemma 2.12; Corollary 2.13 and its proof; Remark 1.6 eq. (9); Remark 1.8",
         "use": "Exact error terms substituted at the critical window.", "version_checked": "v1, PDF text read 2026-12-08"},
        {"source_id_or_url": "SRC_MW26 (https://arxiv.org/pdf/2608.10184v1)", "locator": "Theorem 1.2; Section 1.5 overview; Proposition 3.3 eq. (41); Proposition 3.4 eq. (44); Lemma 3.5; Lemma 3.9 eqs. (58)-(60); Lemma 3.10",
         "use": "Hypotheses and error terms substituted at the critical window.", "version_checked": "v1, PDF text read 2026-12-08"}
    ],
    "counterexample": None,
    "numerical_evidence": None,
    "next_questions": ["Quantify MW Lemma 3.9 with the sup restricted to the interpolation path and the good event (a path-local version). This is the most promising reusable tool, together with a saturation lemma for the fixed-intercept V."]
})

report = {
    "agenda_format_version": "1.0.0",
    "report_id": "WP02_critical_comparison_2026-12-08",
    "agent_id": "critical_comparison",
    "work_package_ids": ["WP02"],
    "assigned_question_ids": ["Q02.1", "Q02.2", "Q02.3", "Q02.4", "Q02.5"],
    "answers": answers,
    "claim_updates": [
        {"claim_id": "ROOT_C07", "assessment": "confirmed",
         "reason": "Schur identity and the s^2 coefficient -r^2/lambda were re-derived and checked numerically (d=3). Its caution 'Taylor remainder at s=1 is not shown small' should be strengthened: the remainder is provably large (WP02-T1).",
         "corrected_statement": None},
        {"claim_id": "U-C022", "assessment": "corrected",
         "reason": "The identity is fine, but its 'sufficient quantities' can never hold for V_{beta,lambda,mu} under endpoint accuracy d|V-tau|=o(1): already the step-1 remainder bound tends to infinity (WP02-T1), for every order K.",
         "corrected_statement": "For the concrete proxy, the absolute Taylor remainder at the zero row is >= c/(d eps_tot) per step. A zero-row Lindeberg route must use a signed resummation (WP02-L1/L4) or a nonzero base point."},
        {"claim_id": "U-C021", "assessment": "needs_more_assumptions",
         "reason": "The rate template's hypothesis 'sixth-order remainder O(d^-c delta^-6)' is false for the concrete proxy on the zero-row path; the template is only usable with a different path.",
         "corrected_statement": None},
        {"claim_id": "U-C011", "assessment": "confirmed",
         "reason": "Deterministic bridge correct. Its caveat is now quantified: the bridge forces lambda<=16 m d eps_tot (WP02-L3), which forces |f''(0)|>=c/(d eps_tot) along the zero-row path.",
         "corrected_statement": None},
        {"claim_id": "U-C023", "assessment": "corrected",
         "reason": "Scope confirmed. Explicit substitution: the gamma-independent term of KS eq.(25) is about 4sqrt2 d^{-1/2} for Gaussian x, and the Corollary 2.13(ii) rate is about (log d)^{7/9} d^{-1/9}.",
         "corrected_statement": "KS Theorem 2.9 cannot certify comparison below c d^{-1/2}; the window loss scale is O(d^-2) with an atom at 0."},
        {"claim_id": "ROOT_C04", "assessment": "not_checked", "reason": "Used only as stated (endpoint conditioning); not re-audited.", "corrected_statement": None},
        {"claim_id": "ROOT_C01", "assessment": "confirmed", "reason": "Used as a bookkeeping reduction; consistent.", "corrected_statement": None}
    ],
    "new_lemmas": [LEM_SCHUR, LEM_MARKOV, LEM_NEC, LEM_CONE, MAIN_OBS],
    "artifacts": [
        {"name": "check_row_path.py", "purpose": "Numerical sanity checks of the Schur identity, g''(0)=-r^2/lambda, and the Markov remainder floor.",
         "location": ART + "/check_row_path.py", "sha256": sha(ART + "/check_row_path.py"),
         "reproduction_command": "OMP_NUM_THREADS=4 python3 -I check_row_path.py"},
        {"name": "check_row_path.out", "purpose": "Output of the checks.", "location": ART + "/check_row_path.out", "sha256": sha(ART + "/check_row_path.out")},
        {"name": "build_answer.py", "purpose": "Generates and validates this JSON.", "location": ART + "/build_answer.py"}
    ],
    "remaining_obstruction": (
        "Exact accounting of why the smooth Lindeberg comparison misses scale 1/d. The equality-kernel event is invariant under scaling each row, so tau along the one-row path s -> s*a_i is a step function (jump at s=0). "
        "Any proxy with endpoint accuracy o(1/d) must have penalty lambda=o(d^2) (WP02-L3), hence an s^2 coefficient -r^2/lambda with E r^2>=d. Since h is bounded, Markov's inequality forces every finite-order Taylor remainder to be at least c/(d eps_tot) per row, against the o(d^-2) needed. "
        "So the zero-row Lindeberg route is dead irrespective of beta, mu, eta (exponent deficit at least d^2 per row; d^{5+2g} at the coarse schedule). "
        "Surviving routes: (1) fixed intercept with a base point away from zero (MW-type smart path), needing M3=o(sqrt d) along the path. Heuristically this is borderline, and the fixed-intercept Taylor series at the zero matrix part has expansion variable s*||B||/||barB_-|| ~ s*sqrt(m-1), so it must not be expanded at 0 either. "
        "(2) The exact one-row kill-set comparison (WP02-L4), needing average relative precision o(1/d). (3) o(d)-sprinkling, which gains only against transport-type, not multiplicative, errors."),
    "recommended_next_questions": [
        "Path-local MW Lemma 3.9 for F=h(c_star d V(.,c=1)) with a saturation lemma (lambda->0 limit of D_i^3 V at natural-size rows).",
        "Leading 1/d Edgeworth computation of E[P(G in C)-P(Q in C)] on a Gaussian cavity (WP02-L4), checking whether the signed sum over m rows is o(1).",
        "Search for a monotone (transport-type) coupling of one-row kills that would make o(d) sprinkling effective."
    ]
}

# schema validation
import jsonschema
schema = json.load(open(_CLT / 'ellipsoid_clt_research_agenda.json'))['response_contract']['json_schema']
jsonschema.validate(report, schema)
json.dump(report, open(OUT, 'w'), indent=1, ensure_ascii=False)
print('valid; written', OUT, os.path.getsize(OUT))
