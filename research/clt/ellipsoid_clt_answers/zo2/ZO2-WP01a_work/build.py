import json, hashlib, gzip, base64, glob
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
H = str(_CLT / 'ellipsoid_zero_one_round2_handoff.json')
sha = hashlib.sha256(open(H, 'rb').read()).hexdigest()
def txt(fn, desc):
    b = open(fn, 'rb').read()
    return dict(name=fn, description=desc, encoding='utf-8', sha256=hashlib.sha256(b).hexdigest(), bytes=len(b), content=b.decode())
def gz(fn, desc):
    b = open(fn, 'rb').read()
    return dict(name=fn, description=desc, encoding='base64(gzip)', sha256_uncompressed=hashlib.sha256(b).hexdigest(), bytes=len(b), content=base64.b64encode(gzip.compress(b)).decode())
raw = {}
for f in sorted(glob.glob('pd_d*_a*.json')): raw[f] = json.load(open(f))
open('raw_all.json', 'w').write(json.dumps(raw))
summ = json.load(open('summary.json'))

DEFS = ("Sym_d, Frobenius. Rows A_i=g_i g_i^T, g_i iid N(0,I_d), m=round(mu_d-alpha d), mu_d=d(d+1)/4. S=span(I,A_i-A_1), Pi=Proj_S, Q=Id-Pi, "
        "Y=Y_anchor (min-Frobenius trace-d affine witness, Y in S, Tr Y=d). F_Y={X: Pi X=Y} (trace-d common-level slice). K=S cap PSD, D_K={W in K: Tr W=1}. "
        "tau=max_{X in F_Y} lambda_min(X)=min_{W in D_K}<Y,W>. U_s=Proj_K(sI-Y), f(s)=||U_s||_F, t_s=Tr U_s, E(s)=f(s)^2/2, Z_s=U_s/t_s (selected density = quadratic dual optimizer W_{t_s}, ZO2-L02). "
        "a=s-tau>0; gap(W)=<Y,W>-tau; Pur(W)=||W||_F^2; c(a)=f(tau+a)/(a sqrt d). W_min = minimum-Frobenius hard optimal density. phi_s(N)=||Pi N+sI-Y||_F^2/2 on N>=0; iteration N_{k+1}=(Q N_k+Y-sI)_+, N_0=0; r_k=Pi N_k+sI-Y. "
        "(x)_+ = PSD positive part. No ridge, no Gibbs selector, no radial-unit multipliers are used anywhere in this response.")

T1 = dict(id='WP01a-T1', name='Primal hinge representation of the projection energy', status='proved_deterministic',
  statement=["For every linear S containing I, every Y in S with Tr Y=d, and every real s: f(s)=min_{X in F_Y} ||(sI-X)_+||_F.",
   "X is a minimizer iff (sI-X)_+=U_s. A minimizer is X_s=sI+N_s-U_s, where N_s>=0 is any minimizer of phi_s; N_s U_s=0.",
   "Every minimizer satisfies lambda_min(X)=s-||U_s||_op. Hence ||U_s||_op>=s-tau and ||Z_s||_op>=(s-tau)/t_s.",
   "Rigidity equivalence: f(tau+a)>=c a sqrt d iff every X in F_Y satisfies sum_j (tau+a-lambda_j(X))_+^2>=c^2 a^2 d.",
   "Necessary counting: if f(tau+a)>=c a sqrt d, then every X in F_Y with lambda_min(X)>=tau-e has #{j: lambda_j(X)<tau+a}>=c^2 a^2 d/(a+e)^2. In particular every hard optimizer X* has at least c^2 d eigenvalues in [tau,tau+a)."],
  proof=["(<=) Let X be in F_Y. Put U'=(sI-X)_+ and N'=(X-sI)_+, so sI-X=U'-N'. Then Pi N'+sI-Y=Pi(N'+sI-X)=Pi U', because sI and Y lie in S and Pi X=Y. By Moreau, U_s is the unique minimum-norm point of the convex set C_s=sI-Y+Pi(PSD), and f(s)=min_{N>=0}||Pi N+sI-Y||. So f(s)<=||Pi U'||<=||U'||.",
   "(attained) The Moreau decomposition of sI-Y over K, with polar K°=closure(S^perp-PSD)=S^perp-PSD, gives sI-Y=U_s+(R-N_s) with R in S^perp, N_s>=0 and <U_s,R-N_s>=0. Since U_s is in S, <U_s,R>=0, so <U_s,N_s>=0 and hence N_sU_s=0. Apply Pi to get U_s=sI-Y+Pi N_s, so N_s minimizes phi_s. X_s:=sI+N_s-U_s satisfies Pi X_s=sI+Pi N_s-U_s=Y. Since N_s and U_s are orthogonal PSD matrices, (sI-X_s)_+=(U_s-N_s)_+=U_s. So the hinge of X_s equals f(s).",
   "(characterization) If X is a minimizer, the first step forces ||Pi U'||=||U'||=f, so U' is in S. Pi U' is also an element of C_s of norm f, so uniqueness of the min-norm point gives Pi U'=U_s, and therefore U'=U_s.",
   "(lambda_min) For a minimizer, sI-X=U_s-N' with U_s N'=0, so the eigenvalues of X below s are exactly s minus the positive eigenvalues of U_s. Hence lambda_min(X)=s-||U_s||op. Since X is in F_Y, lambda_min(X)<=tau, which gives ||U_s||op>=s-tau.",
   "(rigidity, counting) The equivalence restates the min formula. If lambda_min(X)>=tau-e, every positive hinge term is at most (a+e)^2, so the hinge is at most (a+e)^2 times the count of eigenvalues below tau+a."],
  remarks="The selected primal X_s is the quadratic-hinge (L2 soft-margin) optimizer. Proving f(tau+a0/d)>=c a0/sqrt d is exactly a primal spectral-rigidity statement: no witness in the random slice can lift all but o(d) (in the quadratic sense) eigenvalues above tau+a0/d. Float64 check on actual rank-one geometry (d=10, 3 seeds, 4 displacements): hinge(X_s)-f=0, lambda_min(X_s)=s-||U_s||op to 1e-12, and 200 random feasible perturbations per case never had hinge below f (minimum excess >=0 within 1e-7).")
T2 = dict(id='WP01a-T2', name='Purity identity and the right-direction monotonicity', status='proved_deterministic',
  statement=["For s=tau+a>tau: Pur(Z_s)=(a-gap(Z_s))/t_s exactly; hence d Pur(Z_s)=(1-gap/a)/(t_s/(da)) and Pur(Z_s)<=a^2/f(tau+a)^2=1/(c(a)^2 d).",
   "a -> a^2/f(tau+a)^2 is nonincreasing on (0,infinity) and bounded above by ||W_min||_F^2. Hence Pur(Z_{tau+a})<=||W_min||_F^2 for every a>0.",
   "Tail domination: for every x and every 0<a'<=a, P(d Pur(Z_{tau+a})>x)<=P(c(a)^-2>x)<=P(c(a')^-2>x)<=P(d||W_min||_F^2>x). Exact-breakpoint spread implies finite-displacement spread. The converse direction is false in general, and nothing here asserts it."],
  proof=["Moreau gives f^2=<sI-Y,U_s>=t_s(s-<Y,Z_s>)=t_s(a-gap). Divide by t_s^2. Since f^2<=a t_s (gap>=0), Pur=f^2/t_s^2<=a^2/f^2.",
   "f is convex in s: it is the distance from the affine path sI-Y to the convex set K°. Also f(tau)=0. So the secant f(tau+a)/a is nondecreasing, and its limit at 0+ is 1/||W_min||_F (ZO2-L03).",
   "Monotone transformations of these deterministic inequalities give the tail inequalities."],
  remarks="This settles the direction issue in ZO2-L06/ZO2-WP01 'avoid': no finite-displacement derivative assertion is used.")
T3 = dict(id='WP01a-T3', name='Iteration: deterministic convergence and computable two-sided certificates', status='proved_deterministic',
  statement=["phi_s is convex with 1-Lipschitz gradient Pi N+sI-Y. The ZO2 map N->(QN+Y-sI)_+ is projected gradient with step 1. For any minimizer N*: phi_s(N_k)-E(s)<=||N*||_F^2/(2k). With FISTA momentum the bound is 2||N*||_F^2/(k+1)^2.",
   "||r_k-U_s||_F^2<=2(phi_s(N_k)-E(s)). So eps_F:=||r_k-U_s||_F<=||N_s||_F/sqrt k (plain) or <=2||N_s||_F/(k+1) (FISTA). Also ||N_s||_F<=||X_s-sI||_F<=d(1+2(f(s)-s)_+)+|s| sqrt d.",
   "Certificates at every k. X_k:=sI+N_k-r_k lies in F_Y exactly, so tau>=lambda_min(X_k) and f(s)<=min(||r_k||_F,||(sI-X_k)_+||_F)<=f(s)+eps_F. With e_k=(-lambda_min(r_k))_+ and W_k=(r_k+e_k I)/Tr(r_k+e_k I) in D_K (when the trace is >0), tau<=<Y,W_k> and f(s)>=f_low,k:=(s-<Y,W_k>)_+/||W_k||_F.",
   "Accuracy of the lower certificate: if t_s>sqrt d eps_F, then f_low,k>=[f^2-(||sI-Y||_F+d(1-s)_+)eps_F]/[f+(1+sqrt d)eps_F]. So a certificate of relative accuracy delta at s=tau+a0/d needs eps_F<=delta f^2/(||sI-Y||_F+d), which is of order delta c^2 a0^2/d^2."],
  proof=["Standard projected-gradient and FISTA bounds hold for an L-smooth convex function with L=||Pi||=1. The gradient formula uses Pi(sI-Y)=sI-Y.",
   "C_s=sI-Y+Pi(PSD) is convex with min-norm point U_s. For r in C_s, <U_s,r-U_s> >=0, so ||r||^2>=||U_s||^2+||r-U_s||^2. Apply this to r=r_k and note that phi_s(N_k)=||r_k||^2/2.",
   "||N_s||_F: N_s=(X_s-sI)_+ for the minimizer X_s of T1, and X_s>=(s-f)I with Tr X_s=d. So sum|lambda_j(X_s)|<=d+2d(f-s)_+.",
   "Pi X_k=sI+Pi N_k-r_k=Y. W_k is PSD, lies in S (I in S), and has trace one. The lower bound is the support formula of ZO2-L03. For accuracy, write Delta=r_k-U_s and e_k<=||Delta||op<=eps_F. Moreau gives s(Tr W)-<Y,W> computed unnormalized =f^2+<sI-Y,Delta>+e_k d(s-1). The unnormalized norm is <=f+eps_F+e_k sqrt d. The normalization cancels."],
  remarks="Float64 runs (FISTA with restart, stopping when ||N_{k+1}-N_k||<1e-13 max(1,||N_k||)) gave f_low,k/f-1 below 1e-8 in every record. This is a floating-point certificate, not exact arithmetic.")
T4 = dict(id='WP01a-T4', name='Moment reduction for selected purity and contracted row energy', status='proved_deterministic',
  statement=["Cap: 1<=d Pur(Z_s)<=d. For every p>=1 and M>=1: E[(d Pur)^p 1{dPur>M}]<=d^p P(dPur>M). So {d Pur(Z_{tau+a0/d})}_d is uniformly integrable of order p as soon as P(c(a0/d)<M^{-1/2})=o(d^{-p}) for some fixed M (by T2, c(a0/d)^-2 dominates dPur).",
   "Row coefficients: write Z_s=theta I+sum_i y_i A_i with sum y_i=0. This is unique when dim S=m. Then Z_s^0=sum_i y_i A_i^0 with A_i^0 the traceless part. On the lower Gram event G(c0): sigma_min(y->sum y_i A_i^0 on 1-perp)>=c0 d, we get ||y||^2<=(Pur-1/d)/(c0^2 d^2). Define R_s:=d sum_i y_i^2||g_i||^4 (fully contracted row energy). Then R_s<=(max_i||g_i||^2/d)^2 (d Pur(Z_s)-1)/c0^2.",
   "Laurent-Massart plus a union over m<=d^2 rows gives max_i||g_i||^2/d<=1+2 sqrt((x+2log d)/d)+2(x+2log d)/d with probability >=1-e^{-x}. Hence E[R_s^p 1_G]<=c0^{-2p}(E(max||g||^2/d)^{4p})^{1/2}(E(dPur)^{2p})^{1/2}, with the first factor 1+o(1) uniformly in d."],
  proof=["Elementary: the cap holds because PSD trace-one implies Pur<=1. The rest is Cauchy-Schwarz, and ||W^0||_F^2=||W||_F^2-1/d."],
  remarks="E[R_s^p 1_{G^c}] is NOT controlled here: off G the coefficients y need not be bounded. It requires a separate inverse-Gram moment, or truncation on G^c with its exp(-cd) probability and a deterministic cap on y, which is unavailable. The lower Gram edge with probability >=1-exp(-cd) is a declared prior input (CC-C028/CC-C045 via ZO-WP05, ZO2-P01), used at its audited status.")

NARROW = ("(E*) There are constants c>0 and p>=1 (or a nested-A version) such that, for m=round(mu_d-alpha d) with |alpha|<=A: P( every X in F_Y has sum_j (tau+a0/d-lambda_j(X))_+^2 >= c^2 a0^2/d ) >= 1-o(d^-p). Equivalent forms: Tr Proj_{S cap PSD}((tau+a0/d)I-Y_anchor) >= c^2 a0, or some W in D_K with gap<=rho a0/d and Pur<=C/d. c and the failure probability must be explicit in A.")

common = dict(definitions_and_units=DEFS, numerical_evidence_refs=['WP01a-NUM1'])
answers = [
 dict(question_id='ZO2-Q01.1', status='partially_resolved',
  result_summary="No actual-model lower bound f(tau+a0/d)>=c a0/sqrt d is proved. Proved deterministically: (T1) f is exactly the min quadratic hinge over the random slice, so the target is equivalent to primal bottom rigidity (E*); (T2) Pur(Z_s)=(a-gap)/t_s and finite-displacement purity is dominated by the exact min-norm purity, the right direction only. The only unconditional actual-model bounds remain trivial: f(tau+a)>=a (purity<=1) and f(tau+a)>=(a-1+tau)_+ sqrt d (W=I/d). Diagnostics (d=8..24, alpha in {-1,0,1}) give c(a0/d) about 0.55-0.63 and d Pur(Z_s) about 2.5-3.3, stable in d.",
  precise_statement="Proved: T1, T2 (deterministic, all S containing I, all m). Open: (E*). Trivially for all a>0, a<=f(tau+a)<=a sqrt d and f(tau+a)>=(a-(1-tau))_+ sqrt d, using I/d in D_K with gap 1-tau.",
  quantifiers="Deterministic statements hold for every realization and every m, alpha. Probabilistic target (E*) is required for fixed a0>0, uniformly in |alpha|<=A, d->infinity first, then A->infinity.",
  assumptions=["none for T1/T2"], proof="See new_theorems WP01a-T1, WP01a-T2.",
  unproved_dependencies=[NARROW],
  error_bounds=[dict(quantity='f(tau+a0/d)', bound='>= a0/d (proved, all realizations); target >= c a0/sqrt d (open)', conditions='deterministic', critical_scale_consequence='trivial bound gives d Pur<=d only')],
  counterexample_if_any="None in the actual model. Abstract remark: an explicit linear-response dual sum_i(g_i^T M g_i - Tr M)A_i has signal 2m||M||op and fluctuation of the same order d (op norm) at m~d^2/4. So explicit constructions give gap of order 1, not a0/d. This is a heuristic order count, not a theorem.",
  claim_ids_affected=['ZO2-L02', 'ZO2-L03', 'ZO2-L06']),
 dict(question_id='ZO2-Q01.2', status='partially_resolved',
  result_summary="Deterministic part solved (T3): explicit O(1/k) (PG) and O(1/k^2) (FISTA) convergence, an exactly feasible primal X_k and an exact dual density W_k at every step, and a two-sided computable sandwich for f(s) and tau. Stochastic part: the iteration energies phi_s(N_k) decrease to E(s) from above. So any estimate built from trajectory energies proves only upper bounds on f. A lower bound needs the dual iterate W_k to be near-optimal and spread, which is (E*) for the iterate. No non-circular response estimate was found.",
  precise_statement="T3 as stated. Obstruction (proved_deterministic, elementary): phi_s(N)>=E(s) for all N>=0, so energy decrease along the iteration cannot certify f(tau+a)>=c a sqrt d. The certificate requires eps_F<=delta c^2 a0^2/((||sI-Y||_F+d)d), with k of order ||N_s||_F d^2/(delta c^2 a0^2) FISTA steps.",
  quantifiers="Deterministic for every realization. The stochastic input needed: (E*) at s=tau+a0/d.",
  assumptions=["none for T3"], proof="See WP01a-T3.",
  unproved_dependencies=["(E*) or equivalently: exists k with lambda_min(r_k)>=-eps a, <Y,r_k>/Tr r_k<=tau+rho a, ||r_k||_F/Tr r_k<=C/sqrt d, with probability 1-o(1) and explicit A-dependence."],
  error_bounds=[dict(quantity='||r_k-U_s||_F', bound='<=2||N_s||_F/(k+1) (FISTA), ||N_s||_F<=d(1+2(f-s)_+)+|s|sqrt d', conditions='deterministic', critical_scale_consequence='finite but O(d^3/a0^2) steps for a 1/d-accurate certificate')],
  counterexample_if_any=None, claim_ids_affected=['ZO2-L02']),
 dict(question_id='ZO2-Q01.3', status='partially_resolved',
  result_summary="Reduction proved (T2, T4): d Pur(Z_s)<=c(a)^-2<=d||W_min||_F^2. The cap d Pur<=d gives uniform integrability of order p from the tail P(c(a0/d)<delta)=o(d^-p). The contracted row energy R_s=d sum y_i^2||g_i||^4 is bounded by (max||g||^2/d)^2 (dPur-1)/c0^2 on the lower-Gram event, with explicit chi-square tails. The purity tail itself and the off-Gram-event row-energy moment are not proved.",
  precise_statement="T4 as stated.",
  quantifiers="Fixed a0>0; per (d,m); moments of order p; union over O(d) sample counts in the band needs failure o(d^{-p-1}) per m.",
  assumptions=["Lower Gram edge event G(c0) with P(G^c)<=exp(-cd) (prior input, audited status; only for the row-energy part)"],
  proof="See WP01a-T4.",
  unproved_dependencies=["Tail bound P(c(a0/d)<delta)=o(d^{-p}) (= high-probability (E*))", "E[R_s^p 1_{G^c}]=o(1): needs inverse-Gram moments or an explicit cap on y off G"],
  error_bounds=[dict(quantity='E[(dPur)^p]', bound='<=M^p+d^p P(dPur>M)', conditions='deterministic cap', critical_scale_consequence='UI iff tail is o(d^-p) at fixed M')],
  counterexample_if_any="Abstract only: ZO2-C02 two-point law shows a tight dPur with divergent second moment. So the o(d^-p) tail requirement cannot be weakened to O_P(1).",
  claim_ids_affected=['ZO2-C02', 'ZO2-P01']),
]
for a in answers: a.update({k: v for k, v in common.items() if k not in a})

num = [dict(id='WP01a-NUM1', status='numerical_evidence_only',
  description="Actual rank-one rows; d in {8,12,16,20,24}, alpha in {-1,0,1}, 12/12/10/8/6 seeds; a0 in {1/8,...,4}. tau from a log-barrier Newton solver (bracket recorded per instance); U_s by FISTA with adaptive restart on phi_s; stop ||N_{k+1}-N_k||<1e-13 max(1,||N_k||). Float64 only, not exact.",
  findings="c(a0/d) mean 0.50-0.63 (min over seeds >=0.41, at d=12 alpha=1). d Pur(Z_s) mean 2.4-4.1 (max 6.0 at d=12); no growth in d. t_s/(da) about 0.25-0.48. gap(Z_s)/a<=0.08. The fraction of X* eigenvalues below tau+a0/d is 0.35-0.75. Certificate f_low/f-1<1e-8 throughout. Diagnostics only: they suggest (E*) with c about 0.5, but finite d settles nothing asymptotic.",
  summary_table=summ)]

resp = dict(schema_version='ellipsoid-zero-one-round2-response/1.0', agent_id='ZO2-WP01a', work_package_ids=['ZO2-WP01'],
  responds_to=dict(filename='ellipsoid_zero_one_round2_handoff.json', sha256=sha),
  executive_summary=("Questions Q01.1-Q01.3 (finite-displacement selected dual). New deterministic results: (T1) the projection energy is exactly the minimum quadratic hinge over the random affine slice, f(s)=min_{Pi X=Y}||(sI-X)_+||_F, with selected primal X_s=sI+N_s-U_s and lambda_min(X_s)=s-||U_s||op. So the target f(tau+a0/d)>=c a0/sqrt d is equivalent to primal bottom rigidity. (T2) Pur(Z_s)=(a-gap)/t_s<=a^2/f^2<=||W_min||^2, with tail domination in the correct monotone direction. (T3) explicit iteration convergence and exact two-sided certificates; iteration energies only upper-bound f. (T4) uniform-integrability and row-energy reductions with explicit chi-square and Gram terms. No actual-model spread estimate is proved; the single remaining estimate is (E*). "
    "Completion: NO full chain. Unproved: (E*) with failure o(d^-p) and explicit A-dependence; off-Gram-event row-energy moments; plus all non-WP01 obligations (ZO2 executive_assessment)."),
  answers=answers,
  claim_updates=[dict(claim_id='ZO2-L03', update='Supplemented: primal hinge equivalent (T1) and exact purity identity Pur(Z_s)=(a-gap)/t_s (T2). Status unchanged (proved deterministic).'),
                 dict(claim_id='ZO2-L06', update='Consistent: T2 transfers spread only from W_min downward in a; no uniform-cone claim is made.'),
                 dict(claim_id='ZO2-WP01 near-optimal spread', update='Remains OPEN for the actual model; reduced to (E*).')],
  new_theorems=[T1, T2, T3, T4], counterexamples=[], numerical_evidence=num,
  artifacts=[txt('proj_diag.py', 'diagnostic driver'), txt('ho_core.py', 'barrier SDP solver and geometry (copied from ZO-WP04 work, unmodified)'),
             txt('check_T1.py', 'float64 check of T1/T2'), txt('check_T1.json', 'output of check_T1.py'), txt('aggregate.py', 'aggregation'),
             gz('raw_all.json', 'all per-instance records')],
  remaining_obstructions=[NARROW, "Off-Gram-event moments of the row coefficients y of Z_s.",
     "Even with (E*): the transfer to a penalized endpoint (ZO2-L05, WP01b), the weak response, the location anchor and the outer-A quantifiers remain."],
  recommended_next_questions=["Prove (E*) in the Haar reference model via CGMT (linear Gaussian structure), as a calibration, then attempt a comparison to rank-one rows at the level of the hinge energy E(tau+a0/d).",
     "Seek a perturbative rigidity proof: show that a slice witness with o(d) (quadratic-weighted) low eigenvalues can be lifted above tau inside ker Pi, using the optimality of tau. This needs a lifting bound relative to X*, not uniform over the dual cone (ZO2-L06).",
     "Gaussian-Poincare/concentration for E(tau+a0/d) as a function of the rows, which is C1 in Y, plus a mean lower bound."])
out = str(_CLT / 'ellipsoid_clt_answers/zo2/ellipsoid_zo2_response_ZO2-WP01a.json')
json.dump(resp, open(out, 'w'), indent=1, default=float)
r = json.load(open(out))
req = ['schema_version','responds_to','executive_summary','answers','claim_updates','new_theorems','counterexamples','numerical_evidence','artifacts','remaining_obstructions','recommended_next_questions']
af = ["question_id","status","result_summary","definitions_and_units","precise_statement","quantifiers","assumptions","proof","unproved_dependencies","error_bounds","counterexample_if_any","numerical_evidence_refs","claim_ids_affected"]
allowed = {"proved_deterministic","proved_actual_model","proved_conditional","disproved","partially_resolved","blocked","numerical_evidence_only"}
assert all(k in r for k in req)
for a in r['answers']: assert all(k in a for k in af) and a['status'] in allowed, a['question_id']
for t in r['new_theorems']: assert t['status'] in allowed
print('valid', r['responds_to']['sha256'])
