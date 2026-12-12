"""Builds ellipsoid_clt_review1_answer_WP02_scope_audit.json and the bundle archive.
Run: python3 -I build_review1_answer.py  (from this directory)."""
import json, hashlib, os, tarfile, glob
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]

R1 = str(_CLT / 'ellipsoid_clt_answers/review1')
ART = R1 + '/WP02_scope_and_schedule_audit_artifacts'
OUT = R1 + '/ellipsoid_clt_review1_answer_WP02_scope_audit.json'
BUNDLE = R1 + '/WP02_scope_and_schedule_audit_bundle.tar.gz'
FIRST_ROUND = str(_CLT / 'ellipsoid_clt_answers/ellipsoid_clt_answer_WP02_critical_comparison.json')


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def eb(q, b, c, k):
    return {"quantity": q, "bound": b, "conditions": c, "critical_scale_consequence": k}


UNITS = [
    {"symbol": "B_i^0, rows", "this_report": "Signed augmented rows a_i=eps_i(B_i^0,1), B_i^0 in {Q_i,G_i}, Q_i=(g_i g_i^T-I)/sqrt2, G_i canonical.", "review_units": "Same Q_i. With D_eps=diag(eps): A_eps=D_eps A, c=D_eps 1, P_c=D_eps P_1perp D_eps, so ||P_c A_eps X||=||P_1perp A X||. lambda is literally the review's lambda (Q-feature units)."},
    {"symbol": "tau, V, eps_V, e*_beta, e*_mu, eps_tot", "this_report": "Raw (unnormalized) trace-d margin units. eps_V: allowed upper deviation V-tau<=eps_V at the Gaussian endpoint. e*_beta=tau-s_beta(X*) in [0,log(d)/beta] and e*_mu=(mu/2)||X*-I||_F^2 are the ACTUAL defects at an exact margin maximizer X*. eps_tot=eps_V+e*_beta+e*_mu.", "review_units": "Raw error eta_d/d in the review corresponds to d*eps=eta_d. Round 1 wrote eps_tot with the budget quantities log(d)/beta and (mu/2)d^2 in place of e*_beta and e*_mu; that is corrected here (see R02-02)."},
    {"symbol": "F, eta", "this_report": "F=c_star*d*V (normalized). h(x)=psi(x/eta+1) or psi(x/eta-1) acts on F; eta is the normalized cutoff width; a=1/(c_star*d).", "review_units": "Review delta (U-C021) = this eta. Review eta_d (accuracy) is distinct: normalized accuracy c_star*eta_d."},
    {"symbol": "r, X0, D", "this_report": "r=<D,X0>, D=B-c*barB_-, X0 = cavity maximizer (trace d). E[r^2|cavity]=||X0||_F^2+<barB_-,X0>^2>=d.", "review_units": "Q-feature units."},
    {"symbol": "kappa", "this_report": "Round 1 cited only ROOT_C04: kappa<=sqrt(2m/(p-m+1))=O(1).", "review_units": "REV-L03: kappa<=C/d at both endpoints, so the sufficient penalty is lambda=o(d) (or o(d*eta_d)). Round 1's coarse schedule lambda=d^(-1-2g) is superseded."},
    {"symbol": "lambda (MW/KS scale)", "this_report": "W=(xx^T-I)/sqrt(d)=sqrt(2/d) Q.", "review_units": "A penalty ||P A_W X||^2/(2 lambda_W) equals ||P A_Q X||^2/(2 lambda_Q) with lambda_Q=(d/2) lambda_W. Each Frechet derivative in a W-row equals sqrt(d/2) times the Q-row derivative."},
    {"symbol": "M_i (majorant)", "this_report": "M_i(Y)=(1/720) E[ sup_{0<=t<=1} |D^6 f_i(tY)[Y^6]| ], the U-C022 absolute Taylor majorant for replacement step i, with f_i(t)=h(F(rows with row i set to tY)).", "review_units": "An upper majorant of |R6|; it is not E f(Y)-E f(Z)."}
]

T_NOGO = {
    "id": "WP02R-T1_scoped_absolute_majorant_floor",
    "status": "proved",
    "theorem_statement": (
        "Scope: full augmented signed-row replacement with the zero-row Taylor path t -> t*a_i, applied to the concrete proxy V_{beta,lambda,mu} (error_budgets.json) and the test f_i=h(c_star d V). "
        "(A, deterministic, every d, cavity, row, and positive beta,lambda,mu,eta) sup_{0<=t<=1}|d^6/dt^6 f_i(tY)|/720 >= h'(F0) c_star d r^2/(16 lambda) - 1/2. More generally, for even K>=4: sup|d^K f_i|/K! >= h'(F0)c_star d r^2/((K-2)^2 lambda) - 1/2. "
        "(B, conditional expectation over the inserted row, Y or Z, any step i) M_i >= E[(h'(F0) c_star d^2/(16 lambda) - 1/2)_+]. "
        "(C, step 1 with Gaussian cavity) Assume (H) F0, the normalized regularized value of the m-1 Gaussian cavity rows, converges in law to N(alpha,sigma^2); this holds under two-sided endpoint accuracy c_star d|V-tau|->0 in probability, by FND-C014. Then for large d, "
        "M_1 >= p_eta * (c_star d^2/(64 eta lambda) - 1/2), with liminf p_eta >= eta*phi_sigma(|alpha|+2eta)/(2||psi'||_inf)>0. "
        "(D, corollaries) (i) If lambda_d=o(d^2) the majorant M_1 tends to infinity. In particular, under the REV-L03 sufficient schedule lambda=o(d*eta_d), M_1 >= c(alpha,psi) d/(o(eta_d)), which is >> d. "
        "(ii) For any schedule with d*eps_tot->0 (eps_tot defined with the ACTUAL defects e*_beta,e*_mu), WP02R-L3 gives lambda<=32||b||^2 eps_tot<=64 m d eps_tot (assuming log(d)/beta<=1/4), so M_1>=c(alpha,psi)/(d eps_tot)->infinity. "
        "(E, consistency) The bound concerns only the majorant M_i. The true replacement difference |E f_i(Y)-E f_i(Z)|<=1 always, because h takes values in [0,1]. The same floor holds when Y and Z have the SAME law (e.g. a Gaussian row against an independent Gaussian copy), where the true difference is exactly 0. "
        "So the theorem is a no-go for proving comparison via the summed absolute majorant along the zero-row path. It says nothing about the actual signed replacement error, other paths, other proxies, or the CLT."),
    "assumptions": [
        "m>=2 and all other intercepts are +-1 (C0=m-1>0); beta,lambda,mu>0 deterministic; h=psi(./eta+-1) with psi C^6, nondecreasing, [0,1]-valued.",
        "For (C): m=mu_d-alpha*d+o(d), alpha fixed; hypothesis (H); FND-C014 (derived_and_audited_not_formally_verified).",
        "For (D)(ii): tau_H<=1/2 and ||A(I)||^2<=2md with probability tending to one (proved in REV-L03 proof step 5 and FND-C014)."
    ],
    "proof_steps": [
        "Schur reduction (ROOT_C07, re-verified numerically to 4e-16 at d=3): V(t a_i)=Psi(w(t)), Psi(w)=max_X[F0(X)-(w/2)<D,X>^2], w(t)=t^2 C0/(lambda(C0+t^2 c^2)). This is a finite-dimensional identity.",
        "Psi is C^infinity on [0,inf) (strong concavity plus the implicit-function theorem), and Psi'(0)=-r^2/2 by Danskin. w is even with w''(0)=2/lambda, so g(t)=V(t a_i) is even with g'(0)=0 and g''(0)=-r^2/lambda exactly. Then f_i''(0)=h'(F0)*c_star*d*g''(0) (no h'' term because g'(0)=0).",
        "Markov floor (WP02R-L2): for even C^K f, the even Taylor polynomial is q(t^2) with deg q<=n=(K-2)/2. Then |f''(0)|/2=|q'(0)|<=n^2 osc_{[0,1]}q<=n^2(osc f+2L/K!), where L=sup|f^(K)|. Since osc f<=1, (A) follows.",
        "(B): convexity of (.)_+ and E[r^2|cavity]=||X0||^2+<barB_-,X0>^2>=(Tr X0)^2/d=d. The identity-covariance fact holds for Q and G alike.",
        "(C): on U={psi'>1/4} (open, |U|>=1/(2||psi'||_inf) because the integral of psi' outside U is at most 1/2), h'(F0)>1/(4 eta). Apply the portmanteau inequality on the open set eta(U-+1) to the limit law N(alpha,sigma^2).",
        "(D)(i): substitute lambda. (D)(ii): WP02R-L3.",
        "(E): bounded test; same-ensemble version because (A)-(C) never use the law of the inserted row beyond E r^2>=d. The scalar analogue is REV-L04, checked numerically in check_revL04.out (float64 quadrature)."
    ],
    "dependencies": ["ROOT_C07 (Schur step)", "FND-C014 (only for (C))", "REV-L03 (only for (D)(i) schedule)", "WP02R-L3 (only for (D)(ii))"]
}

L3 = {
    "id": "WP02R-L3_penalty_necessity_rechecked",
    "status": "proved",
    "theorem_statement": (
        "For any array with nonempty trace slice, exact margin tau<=1/2, b=P_cA(I) and exact maximizer X*: V-tau >= min{lambda B^2/(2||b||^2), B/2} - e*_beta - e*_mu, where B=1-log(d)/beta-tau+e*_beta, e*_beta=tau-s_beta(X*) and e*_mu=(mu/2)||X*-I||_F^2. If log(d)/beta<=1/4 then B>=1/4. "
        "Hence V-tau<=eps_V together with eps_tot=eps_V+e*_beta+e*_mu<1/8 forces lambda<=32||b||^2 eps_tot<=64 m d eps_tot. (Round 1 stated 8||b||^2 and 16md using (1-tau)^2; the B form is the correct general one; when log(d)/beta=o(1), B=1-tau+o(1) and the old constants are recovered asymptotically.) "
        "Status of each ingredient: this is a genuine necessary condition, obtained from a test-point LOWER bound on V, not from the sufficient upper bound lambda*kappa^2/2. "
        "It is weaker than the REV-L03 sufficient condition lambda=o(d eta_d): the necessary region (about 16 d^2*eta_d) contains the sufficient one. "
        "The smallness of e*_beta and e*_mu is NOT shown necessary. A schedule whose soft-min/ridge defect at X* is of order 1/d or more and is compensated by penalty slack is not covered by (D)(ii); it is still covered by (D)(i) whenever lambda=o(d^2)."),
    "assumptions": ["tau<=1/2; log(d)/beta<=1/4; eps_tot<1/8."],
    "proof_steps": [
        "X_theta=(1-theta)X*+theta I has trace d, lambda_min(X_theta)>=(1-theta)tau+theta, P_cA(X_theta)=theta b, and ridge term (1-theta)^2 e*_mu<=e*_mu.",
        "s_beta(X_theta)>=lambda_min(X_theta)-log(d)/beta would reintroduce the budget term. Instead use concavity: s_beta(X_theta)>=(1-theta)s_beta(X*)+theta s_beta(I)=(1-theta)(tau-e*_beta)+theta(1-log(d)/beta).",
        "Thus V>=tau-e*_beta-e*_mu+theta(1-log(d)/beta-tau+e*_beta)-theta^2||b||^2/(2lambda). The bracket is B=1-log(d)/beta-tau+e*_beta>=1/4 when log(d)/beta<=1/4 and tau<=1/2.",
        "Optimizing theta in [0,1] gives the claim; lambda is deterministic, so a positive-probability event suffices."
    ],
    "dependencies": ["FND-C014 (P(tau_H<=1/2)->1)", "REV-L03 step 5 (||A(I)||^2<=2md w.h.p.)"]
}

answers = [
 {
  "question_id": "R02-01",
  "status": "proved",
  "result_summary": (
      "Definition of eps: eps_tot=eps_V+e*_beta+e*_mu in RAW margin units. eps_V is the allowed upper endpoint error V-tau; e*_beta=tau-s_beta(X*) and e*_mu=(mu/2)||X*-I||^2 are the actual soft-min and ridge defects at an exact maximizer. "
      "Round 1 used the budget bounds log(d)/beta and (mu/2)d^2 there; this is corrected. "
      "The quantity bounded below is ONLY the U-C022 absolute sixth-order Taylor majorant for one replacement step, M_1=(1/720)E sup_{t in[0,1]}|D^6 f_1(tY)[Y^6]|. It is not the signed replacement expectation, not its absolute value, not a normalized loss, and not a sample-count displacement. "
      "The pointwise floor comes from a derivative envelope: the exact identity f''(0)=-h'(F0)c_star d r^2/lambda, plus Markov's polynomial inequality. "
      "Consistency with boundedness: |E f(Y)-E f(Z)|<=1 always. The majorant floor also holds for two rows with the same law (true difference 0) and has the same structure as REV-L04, where the true difference ~ sqrt(pi*lambda/2)->0 while the majorant >=16/lambda^3. "
      "So the result is a method no-go, now stated directly in lambda: M_1>=p_eta(c_star d^2/(64 eta lambda)-1/2). The round-1 label 'disproved' for Q02.1 is withdrawn. The critical comparison itself remains open."),
  "theorem_statement": T_NOGO["theorem_statement"],
  "assumptions": T_NOGO["assumptions"],
  "proof_steps": T_NOGO["proof_steps"],
  "unproved_dependencies": [],
  "error_bounds": [
      eb("M_1 (absolute majorant, step 1), general lambda", ">= p_eta*(c_star d^2/(64 eta lambda)-1/2), liminf p_eta>=eta*phi_sigma(|alpha|+2eta)/(2||psi'||_inf)", "Hypothesis (H)", "Diverges iff lambda=o(d^2) (for fixed eta)."),
      eb("M_1 at REV-L03 sufficient schedule lambda=o(d eta_d)", ">= c(alpha,psi)*d^2/lambda = omega(d/eta_d)", "REV-L03 endpoint conditioning", "Majorant per step >> d, against the o(d^-2) per step that summing ~d^2/4 majorants would need. This is a METHOD deficit of at least d^3/eta_d, rigorous for step 1 only."),
      eb("M_1 under any schedule with d*eps_tot->0", ">= c(alpha,psi)/(d eps_tot)", "WP02R-L3", "Diverges; this is the weakest regime covered."),
      eb("Actual signed replacement difference", "|E f(Y)-E f(Z)|<=1 trivially; no lower bound is claimed", "Bounded test", "Untouched by this theorem.")
  ],
  "source_references": [],
  "counterexample": None,
  "numerical_evidence": {
      "kind": "float64 numerical consistency checks, not certificates",
      "files": ["check_row_path.py/.out (d=3, m=3, seed 20261208: Schur identity to 3.9e-16; FD g''(0) -31.17 at h=0.005 vs -r^2/lambda=-31.21; Markov floor on 4 explicit resolvent instances)",
                "check_revL04.py/.out (REV-L04: true difference vs sqrt(pi*lambda/2), quartic 2/lambda^2, majorant >=16/lambda^3; same-ensemble majorant >=2/lambda^3 with true difference 0)"],
      "seeds": "check_row_path: numpy default_rng(20261208), BFGS restarts drawn from the same generator; check_revL04: deterministic quadrature.",
      "limitations": "Small-d formula checks only; no asymptotic claim is drawn from them."
  },
  "next_questions": ["Signed comparison along a path avoiding zero augmented rows (REV-L07), i.e. the critical_signed_cavity_comparison task."]
 },
 {
  "question_id": "R02-02",
  "status": "proved",
  "result_summary": (
      "Audit against REV-L03. Necessary-versus-sufficient bookkeeping:\n"
      "(1) The round-1 necessity lambda<=16 m d eps_tot (corrected constant: 64 m d eps_tot, see WP02R-L3) is a genuine necessary condition. It comes from a test-point lower bound on V, not from lambda*kappa^2/2. It is weaker than, and consistent with, REV-L03's sufficient lambda=o(d eta_d): necessary region about 16 d^2 eta_d, sufficient region o(d eta_d).\n"
      "(2) Two items in round 1 WERE taken from sufficient bounds while being presented as necessary: (a) e_beta=log(d)/beta and e_mu=(mu/2)d^2 inside eps_tot, now replaced by the actual defects e*_beta and e*_mu, whose smallness is not shown necessary; (b) the 'coarse schedule' lambda=d^(-1-2g), mu=d^(-7-2g), beta=d^(1+2g), which came from the old kappa=O(1) budget and is superseded. "
      "The no-go now covers: every schedule with lambda=o(d^2), uniformly in beta, mu (D(i)), in particular the full REV-L03 sufficient family; and every schedule with d*eps_tot->0 (D(ii)). It does not cover schedules with lambda of order d^2 or larger, which are not shown to be endpoint-inaccurate when e*_beta, e*_mu are of order 1/d.\n"
      "(3) Separation of endpoint approximation from derivatives: lambda enters the floor only through the exact intermediate-path derivative f''(0) at the zero row. No exact-margin approximation at intermediate ensembles is assumed. Endpoint accuracy is used only to identify the law of F0 at step 1 (hypothesis H) and, in (D)(ii), to constrain lambda.\n"
      "(4) The round-1 statement 'generic tiny-ridge bound D^kV~lambda^-k mu^-(k-1)' was the size of an UPPER bound and is withdrawn as evidence of anything."),
  "theorem_statement": L3["theorem_statement"],
  "assumptions": L3["assumptions"],
  "proof_steps": L3["proof_steps"],
  "unproved_dependencies": ["Whether e*_beta and e*_mu must be o(1/d) for endpoint accuracy (not needed for D(i), which covers REV-L03 schedules)."],
  "error_bounds": [
      eb("Necessary penalty", "lambda<=32||b||^2(eps_V+e*_beta+e*_mu)<=64 m d eps_tot (about 16 d^3 eps_tot)", "Gaussian endpoint; tau<=1/2; log(d)/beta<=1/4; ||b||^2<=2md", "With eps_tot=eta_d/d: lambda <~ 16 d^2 eta_d."),
      eb("Sufficient penalty (REV-L03)", "lambda*kappa^2/2=O(lambda/d^2); lambda=o(d) or o(d eta_d)", "kappa<=C/d at both endpoints", "Lies inside the necessary region; the floor diverges like d^2/lambda there.")
  ],
  "source_references": [{"source_id_or_url": "REV-L03 (review JSON) and MW26 Lemma 2.6", "locator": "verified_and_conditional_lemmas/REV-L03", "use": "Sharp kappa and the sufficient lambda family"}],
  "counterexample": None,
  "numerical_evidence": None,
  "next_questions": ["If a sharper necessary bound is wanted, use the dual-multiplier direction: V-tau is approximately lambda*||y||^2/2 with y the KKT multiplier, which heuristically gives lambda <~ eta_d d^2/(d^3||y||^2)."]
 },
 {
  "question_id": "R02-03",
  "status": "proved",
  "result_summary": (
      "Neither U-C021 nor U-C022 fails as stated; the round-1 labels are retracted.\n"
      "U-C021: the cutoff sandwich h_minus<=1{t>=0}<=h_plus and the conclusion |P-P|<=epsilon+b are valid (re-checked). Its illustrative rate template is an explicitly conditional bookkeeping implication. What fails is one PROPOSED application: feeding it a sixth-order absolute-majorant rate O(d^-c delta^-6) for V_{beta,lambda,mu} on the zero-row path. By WP02R-T1 that hypothesis is unattainable whenever lambda=o(d^2) (and under d*eps_tot->0).\n"
      "U-C022: the C^6 identity E f(Y)-E f(Z)=Delta kappa4:D^4f(0)/24+R6 and the majorant |R6|<=(1/720)E[sup|D^6f(tY)[Y^6]|+sup|D^6f(tZ)[Z^6]|] hold. Signed rows give matching first and second moments and vanishing odd moments through order five, and f is C^6 because of the ridge and c_-!=0. What fails is the proposed sufficient estimate 'sum of majorants = o(1)' for this proxy and path.\n"
      "Same-ensemble sanity check: if Z has the law of Y, then E f(Y)-E f(Z)=0 and Delta kappa4=0, yet WP02R-T1(B) still gives M>=E[(h' c_star d^2/(16lambda)-1/2)_+]. Hence R6 itself is 0 while its majorant is large. This is exactly the REV-L04 phenomenon (reproduced in float64: lambda=1e-4 gives true difference 1.233e-2 vs sqrt(pi*lambda/2)=1.253e-2, quartic term 2e8, majorant >=1.6e13)."),
  "theorem_statement": "U-C021 implication: confirmed. U-C022 identity and majorant: confirmed. Failed object: the sufficient-estimate targets for the zero-row absolute majorant of V_{beta,lambda,mu}, under lambda=o(d^2) (WP02R-T1).",
  "assumptions": ["Hypotheses of U-C021/U-C022 as preserved in the review's conditional_statements_preserved."],
  "proof_steps": ["U-C021: pointwise sandwich, take expectations, compare both cutoffs and add the Gaussian boundary band b.",
                  "U-C022: integral Taylor formula through order five; odd moments vanish and second moments match; the integral of (1-t)^5/5! equals 1/720.",
                  "Failure of the targets: WP02R-T1 (B)-(D); same-ensemble version by (E)."],
  "unproved_dependencies": [],
  "error_bounds": [],
  "source_references": [{"source_id_or_url": "REV-L04", "locator": "review JSON verified_and_conditional_lemmas", "use": "Scalar boundary-layer example; reproduced numerically."}],
  "counterexample": None,
  "numerical_evidence": {"kind": "float64 quadrature", "file": "check_revL04.out", "note": "Consistency check of REV-L04 formulas; not a certificate."},
  "next_questions": []
 },
 {
  "question_id": "R02-04",
  "status": "proved",
  "result_summary": (
      "Attribution corrected. Both 1/9-type exponents are in KS26, not MW26. Round 1's JSON attributed them to KS; the pasted summary was ambiguous.\n"
      "KS26 v1:\n"
      "(i) Proof of Proposition 2.1 (printed p. 50, eq. (72)): beta_d=(log d/d)^(1/9), giving O_P(beta_d^-2 d^-1/2 + beta_d^-2 (log d/d)^(1/3))=O_P(beta_d) for the ridge-regularized SAT-side value.\n"
      "(ii) Corollary 2.13(ii): with q_d=tau_d+(log d/d)^(1/3) and beta_d=(q_d/log d)^(1/3), |Phi_W-Phi_G|=O_P(q_d^(1/3)(log d)^(2/3)), i.e. (log d)^(7/9) d^(-1/9) since tau_d=O(d^-1/2).\n"
      "(iii) Theorem 2.9 eq. (25): the right side is C Lambda_ref^2[(n gamma)^-1/2 + sqrt(dim V_D)(tau/lambda_Sigma+1)/n]. For W=(xx^T-I)/sqrt d (Gaussian x): lambda_Sigma=2/d, tau>=4d^(-1/2)(1+o(1)) (F2 at T=Id), dim V_D=p-1, n~d^2/4, Lambda_ref>=1. So the gamma-independent part of this UPPER BOUND is >= 4 sqrt2 C d^(-1/2). This is a floor of the upper-bound formula, not a lower bound on the true universality error. Lambda_ref<=C(1+beta^-1) adds smoothing dependence.\n"
      "MW26 v1, Lemma 3.9 (eqs. (58)-(60)): |EF(W)-EF(G)|<=4R_{N,d}M3(F)/(3d^(3/2))<=C M3(F)/sqrt d for N<=C_row d^2. It requires C^3 with bounded first three Frechet derivatives, and M3(F)=sup over ALL arrays of sum_i||D_i^3F||_{pi,op}. No rate follows without an M3 estimate; derivatives can depend strongly on smoothing. Round 1's heuristic 'M3~d^(1/2)/eta' is withdrawn (unsupported). The usable form is the signed identity REV-L07.\n"
      "Relevance of the d^-2 scale: only the KS squared-loss observable Gamma=2Phi has it, and only formally. Remark 1.6 eq. (9) gives e_*~(n/d^2-alpha_*)^2/(2alpha_* m(omega)) as a fixed-ratio limit. KS do not claim uniformity for n/d^2-1/4=O(1/d). In the window n/d^2=1/4+(1/4-alpha)/d+o(1/d), so the fixed-ratio threshold does not even see the d(d+1)/4 centering. Moreover Gamma has an atom at 0 of probability about Phi(alpha/sigma). So 'd^-2' is a heuristic scale for the expected loss, not a target accuracy derived from a theorem, and loss-level comparison does not transfer the zero event without anti-concentration (KS Remark 1.8).\n"
      "MW Theorem 1.2 (limsup n/d^2<1/4 or liminf>1/4) does not cover n/d^2->1/4. Its Proposition 3.3 guarantee loses o(d) in Gaussian width, while the window margin w(PSD cap S_F)-sqrt n=alpha+O(1/d) is O(1). This guarantee floor is insufficient; it is not a proven lower bound on any loss."),
  "theorem_statement": "Substitution statements (i)-(iii) above and the MW Lemma 3.9 hypothesis list, exactly as printed in arXiv:2608.27372v1 and arXiv:2608.10184v1.",
  "assumptions": ["Gaussian x_i; n=d(d+1)/4-alpha d+o(d); KS/MW normalizations W=(xx^T-I)/sqrt d (lambda_Q=(d/2)lambda_W)."],
  "proof_steps": [
      "tau lower bound: Var(||W||_F^2)=Var(||x||^4-2||x||^2)/d^2=8d(1+o(1)); ||Id_N||_F^2=p~d^2/2; (F2) at T=Id gives tau^2>=16/d(1+o(1)).",
      "lambda_Sigma: Cov(<W,A>,<W,A>)=2Tr(A^2)/d, so Sigma=(2/d)Id.",
      "sqrt(p-1)*(2 d^(1/2)+1)/n with n~d^2/4 gives 4sqrt2 d^(-1/2)(1+o(1)).",
      "Corollary 2.13(ii): balance (1+beta^-1)^2 q_d against C beta log d, as printed.",
      "Window: n/d^2=(d^2+d-4alpha d)/(4d^2)+o(1/d)."
  ],
  "unproved_dependencies": [],
  "error_bounds": [
      eb("KS eq.(25) gamma-independent part", ">=4sqrt2*C*d^(-1/2)", "Floor of an UPPER bound", "Cannot certify accuracy below c d^(-1/2) via (25)."),
      eb("KS Cor. 2.13(ii) / Prop. 2.1 rates", "(log d)^(7/9) d^(-1/9); (log d/d)^(1/9)", "As printed", "Fixed-ratio rates; not designed for the O(1/d) window."),
      eb("MW Lemma 3.9", "C d^(-1/2) M3(F)", "Global sup norm M3", "Needs M3=o(sqrt d); no estimate available.")
  ],
  "source_references": [
      {"source_id_or_url": "https://arxiv.org/pdf/2608.27372v1", "locator": "Theorem 2.9 eqs.(24)-(27); Definition 2.5; Proposition 2.6; Corollary 2.13 and proof (printed pp. 20-22); proof of Proposition 2.1, printed p. 50, eq.(72); Remark 1.6 eq.(9); Remark 1.8", "use": "Rates and hypotheses", "version_checked": "v1 PDF text, 2026-12-08"},
      {"source_id_or_url": "https://arxiv.org/pdf/2608.10184v1", "locator": "Theorem 1.2; Proposition 3.3 eq.(41); Proposition 3.4 eq.(44); Lemma 3.9 eqs.(58)-(60); Lemma 3.10", "use": "Hypotheses and bounds", "version_checked": "v1 PDF text, 2026-12-08"}
  ],
  "counterexample": None,
  "numerical_evidence": None,
  "next_questions": []
 }
]

claim_updates = [
    {"claim_id": "WP02 round-1 Q02.1 ('disproved')", "assessment": "corrected", "reason": "Only the absolute-majorant route is excluded (WP02R-T1); the target comparison is open.", "corrected_statement": "Proved no-go for the U-C022 absolute majorant on the zero-row path for V_{beta,lambda,mu} with lambda=o(d^2) or d*eps_tot->0."},
    {"claim_id": "WP02-T1 (round 1)", "assessment": "strengthened", "reason": "Restated directly in lambda; now covers the REV-L03 sufficient schedules and is uniform in beta, mu. The eps_tot definition is corrected to the actual defects.", "corrected_statement": "WP02R-T1."},
    {"claim_id": "WP02-L3 (round 1)", "assessment": "corrected", "reason": "The budget terms log(d)/beta and (mu/2)d^2 were sufficient-side quantities; they are replaced by e*_beta and e*_mu. The inequality itself is necessary and valid.", "corrected_statement": "WP02R-L3."},
    {"claim_id": "U-C021", "assessment": "confirmed", "reason": "The implication is valid; one proposed application is blocked (round-1 'needs_more_assumptions' withdrawn).", "corrected_statement": None},
    {"claim_id": "U-C022", "assessment": "confirmed", "reason": "Identity and majorant are valid; the proposed 'sum of majorants o(1)' target is unattainable for this proxy/path (round-1 'corrected' withdrawn).", "corrected_statement": None},
    {"claim_id": "ROOT_C07", "assessment": "confirmed", "reason": "Finite-dimensional identity; the d=3 check is a consistency check only. Its Taylor series is nonuniform as the review says.", "corrected_statement": None},
    {"claim_id": "U-C023", "assessment": "corrected", "reason": "Attribution: the 1/9 exponents are in KS (Prop. 2.1 proof p.50; Cor. 2.13(ii)). The d^(-1/2) is a floor of the KS eq.(25) upper bound. MW gives only C d^(-1/2) M3(F).", "corrected_statement": None},
    {"claim_id": "WP02 round-1 Q02.3 sprinkling accounting", "assessment": "corrected", "reason": "It was heuristic and used a pointwise kill-rate ~1/d. REV-L06 gives the correct averaged relative-hazard criterion (gamma_d=o(1/d), L_d=o(d)) without any pointwise local limit.", "corrected_statement": "Use REV-L06."}
]

base_files = sorted(f for f in glob.glob(ART + '/*') if os.path.isfile(f))
with tarfile.open(BUNDLE, 'w:gz') as tar:
    for f in base_files:
        tar.add(f, arcname='WP02_scope_and_schedule_audit_artifacts/' + os.path.basename(f))
artifacts = [{"name": os.path.basename(f), "location": f, "sha256": sha(f)} for f in base_files]
artifacts.append({"name": "bundle", "location": BUNDLE, "sha256": sha(BUNDLE),
                  "contents": [os.path.basename(f) for f in base_files],
                  "rerun": "tar xzf WP02_scope_and_schedule_audit_bundle.tar.gz && cd WP02_scope_and_schedule_audit_artifacts && OMP_NUM_THREADS=4 python3 -I check_row_path.py && python3 -I check_revL04.py"})
artifacts.append({"name": "first-round answer (unchanged)", "location": FIRST_ROUND, "sha256": sha(FIRST_ROUND)})

report = {
    "review_format_version": "1.0.0",
    "agent_id": "critical_comparison",
    "task": "WP02_scope_and_schedule_audit",
    "assigned_question_ids": ["R02-01", "R02-02", "R02-03", "R02-04"],
    "units_table": UNITS,
    "answers": answers,
    "claim_updates": claim_updates,
    "new_lemmas": [T_NOGO, L3],
    "artifacts": artifacts,
    "remaining_obstructions": [
        "The critical comparison itself is open. WP02R-T1 excludes only absolute-majorant proofs along zero augmented rows for V_{beta,lambda,mu} with lambda=o(d^2).",
        "Not covered: lambda of order d^2 or larger with order-1/d soft-min/ridge defects; other proxies; paths avoiding zero rows (REV-L07); signed resummations; the hazard route REV-L05/L06.",
        "Open estimates: the REV-L06 averaged relative signed hazard gamma_d=o(1/d), or the REV-L07 signed third-derivative contraction at critical accuracy."
    ]
}

req = ["review_format_version", "agent_id", "assigned_question_ids", "answers", "claim_updates", "new_lemmas", "artifacts", "remaining_obstructions"]
af = ["question_id", "status", "result_summary", "theorem_statement", "assumptions", "proof_steps", "unproved_dependencies", "error_bounds", "source_references", "counterexample", "numerical_evidence", "next_questions"]
allowed = ["proved", "disproved_with_counterexample", "conditional_result", "blocked_with_explicit_gap", "numerical_evidence_only", "requires_missing_report"]
assert all(k in report for k in req)
for a in answers:
    assert all(k in a for k in af), a['question_id']
    assert a['status'] in allowed
json.dump(report, open(OUT, 'w'), indent=1, ensure_ascii=False)
print('ok', OUT, os.path.getsize(OUT), BUNDLE)
