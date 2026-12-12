import json, hashlib, os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
W = str(_CLT / 'ellipsoid_clt_answers/zo/ZO-WP03_work')
OUT = str(_CLT / 'ellipsoid_clt_answers/zo/ellipsoid_zo_response_ZO-WP03.json')
code = open(W + '/check_energy_lemmas.py').read()
outp = open(W + '/check_energy_lemmas.out').read()
me = open(__file__).read()
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()

UNITS = ("Binding units of model_and_units: Q_i=(g_ig_i^T-I)/sqrt2 (no row signs), lambda=1, beta=d^2, mu=d^-4 (ridge; not mu_d). "
         "V=max_{TrX=d,z}Phi, Phi=smin_beta(X)-(mu/2)||X-I||^2-(1/2lambda)sum_i r_i^2, r_i=<Q_i,X>+z, y_i=r_i/lambda. "
         "X denotes the (unique) regularized maximizer. kappa=16/(9pi^2), Z=kappa d V, C=Gamma(Z)=(kappa d)^2 sum_i y_i^2||Xg_i||^2=|grad_g Z|^2/2. "
         "P=exp(-beta X)/Tr exp(-beta X) (Gibbs density, PSD, trace 1). P^0=P-I/d. sigma_* = smallest singular value of y -> sum_i y_iQ_i^0 on 1-perp "
         "(Q_i^0 traceless part). F_P=d||P||_F^2 (dimensionless, in [1,d]). l=min(0,lambda_min(X)). barQ=m^-1 sum Q_i. "
         "Sign convention: m=mu_d-alpha d, alpha>0 means fewer constraints (more feasible), so Z(A) should be positive.")

answers = []
answers.append({
 "question_id": "ZO-WP03-Q01",
 "status": "conditional_result",
 "result_summary": (
  "PROVED (deterministic, on the edge event Omega0={sigma_*>=c0 d, max_i||g_i||^2<=2d}): "
  "C <= (2kappa^2/c0^2) (F_P + d mu^2||X-I||_F^2) Lambda(X), with Lambda(X)=2(lambda_max(X)+|l|)(1+2|l|+sqrt2(1+|z|)/d)+4l^2. "
  "Two exact ingredients: (i) the dual identity sum_i y_iQ_i^0=P^0-mu(X-I), which gives ||y||<=(||P^0||_F+mu||X-I||_F)/sigma_*; "
  "(ii) the fitting identity g_i^TXg_i=d+sqrt2(y_i-z), which lets lambda_max(X) enter only to the FIRST power. "
  "Unconditional consequences in probability: from F_P<=d and lambda_max<=||X||_F=O_P(sqrt d), C=O_P(d^{3/2}). From the sharp edge alone, d^2||y||^2=O_P(1). "
  "Conditional: if F_P=O(1) (dual flatness G1), then C=O_P(lambda_max(X)+1)=O_P(sqrt d). If moreover lambda_max(X)<=L (G2'), or only the weaker Rayleigh lemma R of Q02 holds, then C<=K(c0,L) on the good event. "
  "In expectation, E C=O(1) follows when the bad event has probability o(d^-26) (Q04). "
  "Exact remaining deficit: one factor d from G1 (||y||^2 is d^-2 proved vs d^-3 needed) and one factor d^{1/2} from lambda_max. Both are proved to be the ONLY losses in the chain. "
  "Small-d float64 checks of all identities and of the inequality are embedded."),
 "precise_statement": (
  "Theorem E. For every d>=2, m>=2, beta,lambda=1,mu>0 and every data set, with X,z,y the regularized maximizer and multipliers: "
  "(a) sum_i y_i=0 and sum_i y_iQ_i^0=P^0-mu(X-I) exactly. "
  "(b) If sigma_*>0, ||y||_2<=(||P^0||_F+mu||X-I||_F)/sigma_*, and ||P^0||_F^2=||P||_F^2-1/d<=lambda_max(P)<=1. "
  "(c) g_i^TXg_i=d+sqrt2(y_i-z) and z=-<barQ,X>, so |z|<=||barQ||_F||X||_F. "
  "(d) lambda_min(X)>=V, so |l|<=max(0,-V). "
  "(e) (Lemma J') sum_i y_i^2||Xg_i||^2 <= 2(lambda_max(X)+|l|) sum_i y_i^2(g_i^TXg_i+|l|||g_i||^2)+2l^2 sum_i y_i^2||g_i||^2. "
  "(f) Consequently, on Omega0, C<=(2kappa^2/c0^2)(F_P+d mu^2||X-I||_F^2) Lambda(X). "
  "Corollary E1 (in probability): under the dependencies listed, C=O_P(d^{3/2}) at every fixed alpha. "
  "Corollary E2 (conditional): if F_P<=F0 and lambda_max(X)<=L on an event Omega1, then C<=(2kappa^2/c0^2)(F0+o(1))(2(L+l0)(1+2l0+o(1))+4l0^2) on Omega0 cap Omega1 cap {|l|<=l0}."),
 "definitions_and_units": UNITS,
 "quantifiers": "Theorem E: deterministic, all d, m, data. Corollaries: fixed alpha (any fixed value, both signs), m=mu_d-alpha d+o(d), d->infinity; O_P means bounded in probability, not in expectation.",
 "assumptions": [
  "Regularized endpoint exactly as in model_and_units.regularized_endpoint, with beta=d^2, lambda=1, mu=d^-4.",
  "For E1: (D1) sigma_*>=c0 d with probability ->1 (REV-L03 / MW26 Lemma 2.6 edge for the traceless Gram on 1-perp); (D2) ||X||_F=O_P(sqrt d) (CC-WP02-L2); (D3) |l|=O_P(1), from lambda_min(X)>=V>=tau-log(d)/beta-(mu/2)||X_tau-I||^2 and tau>=lambda_min(Y)=1-rho_Y with rho_Y=O_P(1) (CC-WP02-L1); max_i||g_i||^2<=2d with probability >=1-m e^{-cd} (chi-square)."
 ],
 "proof": [
  "(a) z-stationarity gives sum r_i=0. X-stationarity on the trace-d slice gives P-mu(X-I)-sum_i y_iQ_i=nu I for a scalar nu, because grad smin_beta(X)=P. Project onto Sym_0; X-I is traceless.",
  "(b) For y in 1-perp, ||sum y_iQ_i^0||_F>=sigma_*||y||. Moreover ||P||_F^2=sum p_k^2<=max p_k<=1.",
  "(c) r_i=<Q_i,X>+z=(g_i^TXg_i-TrX)/sqrt2+z with TrX=d and lambda=1. Summing and using sum r_i=0 gives z=-<barQ,X>.",
  "(d) V=smin_beta(X)-(penalties)<=smin_beta(X)<=lambda_min(X).",
  "(e) Put X'=X-lI, which is PSD. Then ||Xg||^2<=2||X'g||^2+2l^2||g||^2 and ||X'g||^2<=lambda_max(X')g^TX'g, with lambda_max(X')=lambda_max(X)+|l| and g^TX'g=g^TXg+|l|||g||^2.",
  "(f) In (e) substitute g_i^TXg_i=d+sqrt2(y_i-z)<=d+sqrt2(1+|z|) (|y_i|<=||y||<=1 on Omega0 cap {||b||^2<=2md} for large d, because ||P^0||<=1 and mu||X-I||_F<=d^-2(||b||^2+1)^{1/2}<=2d^{-1/2} by the crude bound of Q04). Bound ||g_i||^2<=2d and multiply by (kappa d)^2||y||^2. Then (b) gives ||y||^2<=2(||P^0||^2+mu^2||X-I||^2)/(c0 d)^2<=2(F_P/d+mu^2||X-I||^2)/(c0^2d^2).",
  "E1: F_P<=d, lambda_max(X)<=||X||_F=O_P(sqrt d), |z|<=||barQ||_F||X||_F with ||barQ||_F^2=O_P(1) (mean of m iid identity-covariance features, E||barQ||^2=D/m), and d mu^2||X-I||^2=O_P(d^-6). Hence C<=O(1)(d+o(1))(O(sqrt d)+O(1))=O_P(d^{3/2}).",
  "E2: substitution."
 ],
 "unproved_dependencies": [
  "G1 (dual flatness): F_P=d||P_beta(X)||_F^2=O(1) at the critical endpoint, equivalently Gibbs participation >=d/F0. Empirical diagnostic only: CC-WP02 reports d||Z_dual||_F^2 in [2.5,3.15] for d<=32; the embedded checks give d||P||^2 in [2.5,4.0] at d<=7 (non-critical m).",
  "G2' (one-sided operator bound lambda_max(X)=O(1)), or the narrower Rayleigh lemma R of ZO-WP03-Q02. Not proved: CC-WP02-Q2.5 is blocked.",
  "Rates for D1-D3 and G1/G2' fast enough for expectation (see Q04)."
 ],
 "error_bounds": [
  {"quantity": "d^3||y||^2", "bound": "<=2(F_P+d mu^2||X-I||_F^2)/c0^2", "conditions": "Omega0", "type": "deterministic on the event; since F_P<=d it gives d^2||y||^2<=2(1+o(1))/c0^2 on Omega0 cap {||b||^2<=2md}"},
  {"quantity": "C", "bound": "O_P(d^{3/2}) unconditional; O_P(sqrt d) under G1; O(1) under G1+G2' (or G1+R)", "conditions": "fixed alpha", "type": "in probability"},
  {"quantity": "Var Z", "bound": "<=E C (ZO-L05)", "conditions": "requires E C, see Q04", "type": "expectation"}
 ],
 "counterexample": None,
 "numerical_evidence": {
  "type": "float64 identity/inequality checks at d=4..7, m=5..14 (not critical, not asymptotic)",
  "seed": "numpy default_rng(20261208); L-BFGS-B with analytic gradient, 3 starts",
  "results": "sum y ~1e-8, dual-identity residual ~1e-8 to 1e-7, fitting-identity residual ~1e-15; ||y||<=bound(b) and Lemma J' hold in all 5 instances (J' ratio lhs/rhs 0.16-0.36).",
  "code_embedded": code, "output_embedded": outp,
  "code_sha256": sha(code), "output_sha256": sha(outp)
 },
 "source_references": [
  {"id": "MW26 Lemma 2.6 via REV-L03", "use": "sigma_*>=c0 d edge, Q-feature units"},
  {"id": "CC-WP02-L1, CC-WP02-L2", "use": "rho_Y=O_P(1), ||X||_F=O_P(sqrt d) (agent results; not re-audited here)"},
  {"id": "CC-WP08 CC-Q08.1", "use": "grad_{g_i}V=-sqrt2 y_iXg_i and Gamma formula"}
 ]
})

answers.append({
 "question_id": "ZO-WP03-Q02",
 "status": "conditional_result",
 "result_summary": (
  "PROVED an adaptive joint contraction that uses the common-level fitting identity, not a weighted covariance operator norm: "
  "Tr[X^2 sum_i y_i^2 g_ig_i^T] <= Lambda(X) d||y||^2 (1+o(1)) <= Lambda(X)||X||_F^2||y||^2, because ||X||_F^2>=(TrX)^2/d=d. "
  "So the requested contraction holds with constant Lambda(X)=O(lambda_max(X)+1), and lambda_max enters linearly. "
  "With Frobenius control alone (lambda_max<=||X||_F=O_P(sqrt d)) the constant is O_P(sqrt d), not O(1). "
  "The exact narrower lemma that would give C=O(1) together with G1 is the Rayleigh lemma R: "
  "sum_i y_i^2||X'g_i||^2 <= K sum_i y_i^2 g_i^TX'g_i for X'=X-lI. It says the dual-weighted rows do not align with the top of the spectrum of X. "
  "R is implied by lambda_max(X)=O(1) but is weaker. Separate norm bounds on X and y do not imply R; it is genuinely adaptive information."),
 "precise_statement": "Lemma J' (Theorem E(e)) combined with E(c): sum_i y_i^2||Xg_i||^2<=||y||^2[2(lambda_max(X)+|l|)(max_i g_i^TXg_i+|l|max||g_i||^2)+2l^2max||g_i||^2], with max_i g_i^TXg_i<=d+sqrt2(||y||_inf+|z|). Conditional: if R holds with constant K, then sum y_i^2||Xg_i||^2<=2K||y||^2(d+sqrt2(1+|z|)+2d|l|)+4dl^2||y||^2 on Omega0.",
 "definitions_and_units": UNITS,
 "quantifiers": "Deterministic for every data set; probabilistic consequences as in Q01.",
 "assumptions": ["Same as Q01."],
 "proof": ["See Q01 proof steps (c), (e), (f). For R: replace lambda_max(X') by K in step (e).",
           "The inequality ||X||_F^2>=d is Cauchy-Schwarz on the eigenvalues with TrX=d."],
 "unproved_dependencies": ["Lemma R with K=O(1), or lambda_max(X)=O(1)."],
 "error_bounds": [{"quantity": "contraction constant", "bound": "Lambda(X)<=2(||X||_F+|l|)(1+2|l|+o(1))+4l^2=O_P(sqrt d)", "conditions": "Frobenius control only", "type": "in probability"}],
 "counterexample": None,
 "numerical_evidence": {"type": "see Q01 embedded checks (J' ratio 0.16-0.36 at small d)"},
 "source_references": []
})

answers.append({
 "question_id": "ZO-WP03-Q03",
 "status": "blocked",
 "result_summary": (
  "Location separation is not proved. Proved ingredients:\n"
  "(i) Pathwise monotonicity on a coupled stream: V(m+1)<=V(m), so E Z(alpha) is nondecreasing in alpha.\n"
  "(ii) An exact one-row drop sandwich, (r0^2/2)w/(1+w Nbar) <= V_cav-V_full <= (r0^2/2)w/(1+w Nlow). Here w=C0/(lambda(C0+1)), r0=<D,X_cav>, D=Q_new-barQ_cav, and Nbar/Nlow are the sup/inf over the Schur path of the fresh-row susceptibility N_s=<D0,(-hess F0(X_s))^{-1}D0>. Also E[r0^2|cavity]=||X_cav||_F^2+<barQ_cav,X_cav>^2>=d.\n"
  "(iii) The slope reduction: E Z(A)-E Z(-A)=kappa d sum_k E[drop_k] over the 2Ad rows of the window. Hence the susceptibility UPPER bound E[r0^2/(2(Nbar+1/w))]>=a/(kappa d^2) on the window gives E Z(A)-E Z(-A)>=2aA. A susceptibility LOWER bound gives the reverse inequality.\n"
  "Blocked part: the absolute location |E Z(0)|<=b (or the two one-sided statements). It cannot follow from slope information alone. Telescoping from m=0 would need cumulative accuracy 1/d over Theta(d^2) drops, which is a center statement of the same strength as threshold location within O(d). "
  "The direct sign-tail equivalents are the outer 0-1 law itself. Diagnostic consistency (not evidence of asymptotics): CC-WP02 reports leverage ell_i~d^{2.9}, i.e. N~d^{2.9}, and E r0^2~d gives drop~d^{-1.9}, close to the needed d^-2."),
 "precise_statement": (
  "Lemma S (drop sandwich). Let F0 be the cavity objective (all rows but the new one, z eliminated), u(s)=<D,X_s> with X_s=argmax[F0-(s/2)<D,X>^2]. Then u'(s)=-u(s)N_s/(1+sN_s), Psi'(s)=-u(s)^2/2 and drop=Psi(0)-Psi(w)=integral_0^w u^2/2. "
  "If Nlow<=N_s<=Nbar on [0,w], then (r0^2/2)w/(1+wNbar)<=drop<=(r0^2/2)w/(1+wNlow). "
  "Lemma M: V_{m+1}<=V_m pathwise. Reduction: with exchangeable rows, E V(k-1)-E V(k)=E drop_k."),
 "definitions_and_units": UNITS + " Schur weight w=C0/(lambda(C0+1)), C0=k-1 (ROOT_C07, intercept eliminated).",
 "quantifiers": "Lemmas S, M: deterministic. Reduction: expectation, at each k.",
 "assumptions": ["Regularized endpoint; F0 smooth and strongly concave (ridge), so X_s is C^1 by the implicit-function theorem."],
 "proof": [
  "M: Phi_{m+1}(X,z)=Phi_m(X,z)-r_{m+1}^2/(2lambda)<=Phi_m(X,z); maximize both sides.",
  "S: ROOT_C07 Schur completion gives V_full=Psi(w), Psi(s)=max[F0-(s/2)<D,X>^2]. Stationarity on Sym_0: grad F0(X_s)=s u D0. Differentiating, hess F0 X'=(u+su')D0, so X'=-(u+su')M_sD0 and u'=<D0,X'>=-(u+su')N_s.",
  "Since x/(1+tx) is increasing in x>=0, integral_0^s N_t/(1+tN_t)dt is between log(1+sNlow) and log(1+sNbar). Then u^2 lies between r0^2(1+sNbar)^-2 and r0^2(1+sNlow)^-2; integrate.",
  "E[r0^2|cav]: D=Q-barQ_cav with Q independent of the cavity and identity covariance on Sym; TrX_cav=d gives ||X_cav||_F^2>=d.",
  "Slope: sum the reduction over k in [mu_d-Ad, mu_d+Ad]; there are 2Ad terms, each multiplied by kappa d."
 ],
 "unproved_dependencies": [
  "Susceptibility window bound: E[r0^2/(2(Nbar_k+1/w))]>=a/(kappa d^2) for k in the critical window (needs Nbar <~ d^3 on fresh-row directions together with no adverse r0-N correlation).",
  "Center lemma |E Z(0)|=O(1): open, and of the same strength as the target."
 ],
 "error_bounds": [],
 "counterexample": None,
 "numerical_evidence": None,
 "source_references": [{"id": "ROOT_C07", "use": "Schur completion"}, {"id": "CC-WP02 CC-Q02.3", "use": "Empirical leverage scale (diagnostic)"}]
})

answers.append({
 "question_id": "ZO-WP03-Q04",
 "status": "conditional_result",
 "result_summary": (
  "Two truncated forms, both proved as implications.\n"
  "(A) Moment truncation. Deterministically, on all data, C<=(kappa d)^2||X||_op^2 max_i||g_i||^2||y||^2. Here ||y||^2<=||b||^2+2log(d)/beta and ||X-I||_F^2<=(||b||^2+2log(d)/beta)/mu, with b=P_1perp A(I) and ||b||^2<=sum_i(TrQ_i)^2. This gives ||C||_{L^2}<=K d^{13}. Hence E C<=sup_{good}C + K d^{13}P(bad)^{1/2}. With the Q01 good-event bound, E C=O(1), and so Var Z=O(1) by ZO-L05, PROVIDED that G1, G2' (or R) and the edge/norm events fail with probability o(d^-26).\n"
  "(B) Lipschitz truncation (no moments). If K_d is a CONVEX set of data with P(K_d)->1 and |grad Z|^2=2C<=2M on K_d, then McShane extension and Gaussian concentration give P(|Z-m_d|>t)<=2exp(-t^2/(4M))+P(K_d^c). This is an in-probability tail conclusion. The obstacle is that G1/G2' are statements about the optimizer, not convex constraints on g; a convex sufficient set (as in CC-C045 for sigma_min) is not available.\n"
  "In both forms the location statement of Q03 is still needed for the outer 0-1 law."),
 "precise_statement": "Lemma T_A: E C<=E[C 1_good]+||C||_2 P(bad)^{1/2}, ||C||_2<=K d^{13} for beta=d^2, lambda=1, mu=d^-4. Lemma T_B: as stated, for convex K_d.",
 "definitions_and_units": UNITS,
 "quantifiers": "All d>=2; constants K absolute (from Gaussian/chi-square moments).",
 "assumptions": ["Q01 assumptions."],
 "proof": [
  "Lower test point (I,z*): V>=1-log(d)/beta-||b||^2/(2lambda). Upper: V<=lambda_min(X)-||r||^2/(2lambda)-(mu/2)||X-I||^2<=1-... Hence ||r||^2<=||b||^2+2log(d)/beta and (mu/2)||X-I||^2<=||b||^2/2+log(d)/beta.",
  "C<=(kappa d)^2||X||_op^2 max||g_i||^2||y||^2 with ||X||_op<=1+||X-I||_F. Use E(sum_i(TrQ_i)^2)^8<=C(md)^8 and E max||g_i||^8<=Cd^4. Cauchy-Schwarz gives ||C||_2<=K d^{6+6+1}.",
  "T_B: a function with gradient norm <=sqrt(2M) on a convex set is sqrt(2M)-Lipschitz there (segments stay in the set). McShane extension, then Gaussian concentration (Tsirelson-Ibragimov-Sudakov) with Lipschitz constant sqrt(2M)."
 ],
 "unproved_dependencies": ["Probability o(d^-26) for failure of G1, G2'/R and the edge event (only 'tends to one' is available for the latter two, and nothing for G1); or a convex good set for T_B."],
 "error_bounds": [{"quantity": "E[C 1_bad]", "bound": "<=K d^{13}P(bad)^{1/2}", "conditions": "beta=d^2, lambda=1, mu=d^-4", "type": "expectation"}],
 "counterexample": None,
 "numerical_evidence": None,
 "source_references": [{"id": "Gaussian concentration for Lipschitz functions (Tsirelson-Ibragimov-Sudakov 1976)", "use": "T_B"}]
})

report = {
 "schema_version": "ellipsoid-zero-one-response/1.0",
 "agent_id": "critical_comparison",
 "work_package_ids": ["ZO-WP03"],
 "answers": answers,
 "claim_updates": [
  {"claim_id": "ZO-L05", "assessment": "confirmed", "reason": "Criterion used as stated. The energy target is reduced exactly to G1 (dual flatness) and R (Rayleigh) / lambda_max=O(1); location is reduced to a susceptibility window bound plus a center lemma."},
  {"claim_id": "CC-C046 (||y||^2=O(d^-2))", "assessment": "strengthened", "reason": "New deterministic proof via the dual identity: d^2||y||^2<=2(1+o(1))/c0^2 on the edge event, with no logarithm; and d^3||y||^2<=2F_P/c0^2, so the empirical d^-3 scale is equivalent to dual flatness G1."},
  {"claim_id": "CC-WP08 Gamma formula", "assessment": "consistent", "reason": "Used C=|grad_g Z|^2/2 with grad_{g_i}V=-sqrt2 y_iXg_i."}
 ],
 "artifacts": [
  {"name": "check_energy_lemmas.py", "location": W + "/check_energy_lemmas.py", "sha256": sha(code), "embedded_in": "answers[0].numerical_evidence.code_embedded"},
  {"name": "check_energy_lemmas.out", "location": W + "/check_energy_lemmas.out", "sha256": sha(outp), "embedded_in": "answers[0].numerical_evidence.output_embedded"},
  {"name": "build_zo_wp03.py", "location": W + "/build_zo_wp03.py", "sha256": sha(me), "embedded": me}
 ],
 "remaining_obstructions": [
  "G1: dual flatness F_P=d||P_beta(X)||_F^2=O(1) at the critical endpoint (Gibbs participation of order d). Equivalent, via the dual identity and the sharp edge, to ||y||^2=O(d^-3).",
  "R (or lambda_max(X)=O(1)): dual-weighted rows must not align with the top of the spectrum of X. Only lambda_max<=||X||_F=O_P(sqrt d) is available.",
  "Fast exceptional-set rates (o(d^-26)) or a convex good set, for expectation-level energy.",
  "Location: a susceptibility window bound N <~ d^3 on fresh-row directions (slope) and a center lemma |E Z(0)|=O(1). The latter is of the same strength as the outer law."
 ],
 "recommended_next_questions": [
  "Prove G1 from KKT: P=nu I+mu(X-I)+sum y_iQ_i together with lambda_max(P)<=C/d, perhaps via a multiplicity/participation count of near-minimal eigenvalues of X at beta=d^2.",
  "Prove the Rayleigh lemma R via leave-one-out: the weight y_i is controlled by the cavity residual (|y_i|<=w|<D,X_cav>|, exact by convexity of Psi), and X'g_i is compared with X'_cav g_i.",
  "Bound the fresh-row susceptibility N_s in the critical window from both sides, with the correlation of r0^2 and N handled."
 ]
}
for a in answers:
    for k in ["question_id", "status", "result_summary", "precise_statement", "definitions_and_units", "quantifiers", "assumptions", "proof",
              "unproved_dependencies", "error_bounds", "counterexample", "numerical_evidence", "source_references"]:
        assert k in a, (a['question_id'], k)
    assert a['status'] in ["proved", "conditional_result", "disproved_with_exact_counterexample", "empirical", "blocked", "not_attempted"]
for k in ["schema_version", "agent_id", "work_package_ids", "answers", "claim_updates", "artifacts", "remaining_obstructions", "recommended_next_questions"]:
    assert k in report
json.dump(report, open(OUT, 'w'), indent=1, ensure_ascii=False)
print('ok', OUT, os.path.getsize(OUT))
