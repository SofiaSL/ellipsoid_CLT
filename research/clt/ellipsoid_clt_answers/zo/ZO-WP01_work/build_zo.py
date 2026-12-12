import json, glob, os, gzip, base64, hashlib
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
R1 = str(_CLT / 'ellipsoid_clt_answers/review1/signed_cavity_artifacts')
CC = str(_CLT / 'ellipsoid_clt_answers/cc/CC-WP04_work')
W = os.path.dirname(os.path.abspath(__file__))
code = {}
for f in [R1 + '/hazard_sdp.py', R1 + '/analyze_hazard.py', R1 + '/section_statdim.py', CC + '/section_statdim_cc.py', R1 + '/run_hazard.sh', __file__]:
    code[os.path.basename(f)] = open(f).read()
def pack(files):
    raw = b''.join(open(f, 'rb').read() for f in sorted(files))
    return dict(files=[os.path.basename(f) for f in sorted(files)], gzip_base64=base64.b64encode(gzip.compress(raw, 9)).decode(),
                sha256_uncompressed=hashlib.sha256(raw).hexdigest(), n_bytes=len(raw))
haz_files = [f for f in glob.glob(R1 + '/data/hazard/h_d*.jsonl') if os.path.basename(f).startswith(('h_d6_', 'h_d8_'))]
sd_files = glob.glob(R1 + '/data/statdim/sd_*.jsonl') + glob.glob(CC + '/data/sd_*.jsonl')
hz = {k: v for k, v in json.load(open(R1 + '/data/hazard_summary.json')).items() if v['d'] in (6, 8)}
stq = json.load(open(R1 + '/data/statdim_summary.json')); prox = json.load(open(CC + '/data/proxy_summary.json'))
K = {}
for d in (6, 8):
    th = [0.0, 0.25, 0.5, 0.75, 1.0]; g = [abs(hz[f'{d}_{t}']['gamma']) for t in th]
    K[d] = round(d * sum((g[i] + g[i + 1]) / 2 * 0.25 for i in range(4)), 3)
cth = {f'd={v["d"]},theta={v["theta"]}': round(v['d'] * abs(v['gamma']), 3) for v in hz.values()}
EXC = {6: 0.00719, 8: 0.000876, 12: 7.1e-6, 16: 3.1e-8}

L1 = ("Lemma ZO-W1 (exact one-row capacity identities; proved). Fix d, theta in [0,1]. Let a_theta(m)=E[1_cav h_H], b_theta(m)=E[1_cav h_R], "
 "so Delta_theta(m)=a-b and p_theta(m)=(1-theta)a+theta b (REV-L05 deletion identity). Let N_theta be the threshold of an iid nu_theta stream. "
 "Let N^H_theta and N^R_theta be the thresholds of streams whose FIRST row is forced to be H or R and whose other rows are iid nu_theta. Put s_theta=E N^H_theta-E N^R_theta. "
 "Then (i) sum_{m>=1} a_theta(m)=1-theta s_theta, (ii) sum_m b_theta(m)=1+(1-theta)s_theta, and (iii) sum_m Delta_theta(m)=-s_theta=E N^R_theta-E N^H_theta exactly. All terms vanish for m>D+1. "
 "Proof. By exchangeability of the common-level event in row order, a(m)=P(N_theta>=m-1)-P(N^H_theta>=m) and b(m)=P(N_theta>=m-1)-P(N^R_theta>=m). "
 "Summing over m>=1 gives a=1+E N_theta-E N^H_theta, and similarly for b. Since E N_theta=(1-theta)E N^H_theta+theta E N^R_theta (condition on the first label), (i)-(iii) follow. "
 "Note: (iii) is the unweighted signed sum. At theta=0 it is the non-frozen Lemma HC.")
L2 = ("Lemma ZO-W2 (elementary budget bound; proved). For theta<=1/2, Delta=(p-b)/(1-theta); for theta>=1/2, Delta=(a-p)/theta. Hence "
 "B_d=int_0^1 sum_m m|Delta_theta(m)| dtheta <= 2(D+1) int_0^1 [2+|s_theta|] dtheta. "
 "If sup_theta|s_theta|=O(1), then B_d=O(d^2) and ZO-L02 gives W_1(N_R,N_H)=O(d^2). That is only the leading-order (N_R/mu_d->1) scale. "
 "Proof: |Delta|<=2(p+b) on [0,1/2] and 2(a+p) on [1/2,1]. Use m<=D+1 on the support, sum_m p_theta(m)=1, and W1(i),(ii).")
L3 = ("Lemma ZO-W3 (necessity of an O(1/d) one-row sensitivity for the O(d) budget; proved). For any m0, "
 "int_0^1 sum_m m|Delta_theta(m)| dtheta >= m0 * int_0^1 (|s_theta| - sum_{m<m0}|Delta_theta(m)|) dtheta. "
 "Hence, if the sub-band mass satisfies int_0^1 sum_{m<mu_d/2}|Delta_theta(m)| dtheta=o(1/d) (expected, but unproved here, from exponential feasibility below (1-eta)mu_d), "
 "then B_d<=C d forces int_0^1|s_theta| dtheta<=(2C+o(1))/d. "
 "Thus the narrowest single-row consequence of ZO-L02's budget is ONE-ROW CAPACITY SENSITIVITY s_theta=O(1/d) in L1(dtheta). It is necessary, but not sufficient, because cancellation in m is allowed in s_theta and not in B_d. "
 "Proof: |sum_m Delta| <= sum_{m<m0}|Delta| + (1/m0) sum_{m>=m0} m|Delta|.")
L4 = ("Lemma ZO-W4 (exact decrement form of the signed hazard; proved). Let tau_cav be the trace margin of the cavity and D_B=tau_cav-tau_full(B)>=0 the margin decrement caused by inserting row B "
 "(tau is nonincreasing under insertion). Then Delta_theta(m)=E[1{0<=tau_cav<D_H}-1{0<=tau_cav<D_R}], with H and R fresh and independent. "
 "Kill iff tau_full<0 (exact for the closed feasibility problem, up to the null event tau_full=0). "
 "A local estimate (ZO-L03) is therefore equivalent to controlling a signed small-ball difference of tau_cav against two random, cavity-dependent thresholds of order the decrement scale. "
 "Narrowest sufficient lemma (OPEN): there is a cavity sigma-field G and a direction along which tau_cav has a conditional density f_G on [0,t0], with Lipschitz constant L_G, such that D_H,D_R are G-measurable up to errors. Then "
 "|Delta|<=E[f_G|E(D_H-D_R|G)|]+E[L_G(D_H^2+D_R^2)]. At critical scale f~d and D~d^-2, so the first term needs a signed mean-decrement match to relative O(1/d) and the second is automatically O(p/d). "
 "No such G is available: the decrements depend on the same rows as tau_cav. This is exactly where a kinematic formula for non-Haar subspaces would be needed.")

answers = [
 {"question_id": "ZO-WP01-Q01", "status": "blocked",
  "result_summary": "The O(d) budget is not proved. Proved (ZO-W1..W3): (a) the unweighted signed sum is exactly sum_m Delta_theta(m)=-s_theta=E N^R_theta-E N^H_theta, the one-row capacity sensitivity; (b) elementary bound B_d<=2(D+1)int(2+|s_theta|), which is O(d^2) if s_theta=O(1); (c) under a sub-band localization hypothesis, B_d<=Cd forces int|s_theta|<=(2C+o(1))/d. The required gain over the trivial O(d^2) is exactly a factor 1/d in the m-localized signed hazard, after the signed expectation.",
  "precise_statement": L1 + " " + L2 + " " + L3,
  "definitions_and_units": "As in model_and_units (Delta=E[1_cav(h_H-h_R)], p=P(N_theta=m-1), D=d(d+1)/2). Capacities in rows.",
  "quantifiers": "Every d>=2 and theta in [0,1]; W1, W2 exact. W3 holds for every m0.",
  "assumptions": ["W3 consequence: sub-band localization int sum_{m<mu_d/2}|Delta|=o(1/d) (unproved)."],
  "proof": L1 + " " + L2 + " " + L3,
  "unproved_dependencies": ["sup_theta |s_theta|=O(1) for W2's O(d^2) conclusion. It is not proved for theta>0; the frozen Haar-cavity value at theta=0 gives |s_0|<=d/2+O(1) via the face bound delta(PSD cap u^perp)>=delta(PSD_{d-1}).", "The O(1/d) m-localized signed estimate itself."],
  "error_bounds": [{"quantity": "B_d", "bound": "<=2(D+1)(2+sup|s_theta|)", "conditions": "exact", "critical_scale_consequence": "O(d^2) at best. Need O(d)."}],
  "counterexample": None, "numerical_evidence": "See Q03.", "source_references": ["REV-L05 deletion/replacement identities", "ZO-L02", "own derivation"]},
 {"question_id": "ZO-WP01-Q02", "status": "empirical",
  "result_summary": "Not proved. Finite-d diagnostics at one band point (m=round(mu_d), d=6,8) are consistent with a bounded c(theta). d|gamma_theta|=d|Delta|/p ranges from 0.05 to 2.2, and the integral K=int c is about " + str(K) + ", giving a sprinkling L>K/4 of about 0.2. The Haar-cavity frozen capacity cost |s_0| is about 3.8/d at d=16-64 (an m-sum, not a band bound). These are diagnostics only (ZO-C08). They suggest relative errors O(1/d) with an O(1) constant, which is exactly ZO-L03's hypothesis and not o(1/d).",
  "precise_statement": "No theorem.", "definitions_and_units": "gamma_theta=Delta_theta/p_theta at m=floor(d(d+1)/4+1/2).",
  "quantifiers": "d in {6,8}; theta in {0,.25,.5,.75,1}.", "assumptions": [], "proof": "None.",
  "unproved_dependencies": ["The full local bound on every band |n-mu_d|<=Rd with c independent of R."], "error_bounds": [],
  "counterexample": None,
  "numerical_evidence": {"c_theta_point_estimates": cth, "K_trapezoid": K, "hazard_summary": hz,
     "design": "Exact clarabel SDP (float64, tol 1e-9) for tau. 8 seeds; 4000 (d=6) and 3200 (d=8) cavities per theta; K=20 H and 20 R insertions per feasible cavity; cavity-clustered delta-method and seed-jackknife SEs; deterministic WP02 screen. Filtration: nonadaptive.",
     "hazard_records": pack(haz_files)},
  "source_references": ["ZO-L03"]},
 {"question_id": "ZO-WP01-Q03", "status": "empirical",
  "result_summary": "Diagnostics of where the signed hazard is large. (1) Cavity composition: the signed relative hazard changes sign in theta (actual rows kill more in Haar-rich cavities and less in rank-one-rich ones). It is Theta(1) in relative units at d<=8, with partial cancellation in int dtheta (finite-d diagnostic; it does not disprove eventual concentration or affine closure, ZO-C08). "
     "(2) Row features: at the Haar cavity the per-row capacity cost splits into a radial part (baseline row T e+sH0, d*eps about -5.8) and an angular part of opposite sign (d*(eps_R-eps_P) about +2, +-0.6 at d=32, +-1.4 at d=64). The costs are non-additive across cavity states. "
     "(3) theta near 1: ZO-C12's disappearing denominator at small m is outside the critical band and is irrelevant to ZO-L03. No analytic obstruction to either bound was found.",
  "precise_statement": "Empirical.", "definitions_and_units": "eps = frozen-section capacity cost (Lemma HC), in rows. Frozen-section formula corrected per ZO-C05: eps_frozen=E delta(PSD cap u^perp)-delta(PSD)+1-(1/2)P(PSD cap u^perp={0}). For u=dir(gg^T-I), P(...={0})=P(chi2_d<1); the half-probability is " + json.dumps(EXC) + " for d=6,8,12,16. This is negligible against the MC errors (about 0.013), but must be retained in exact formulas. The tables use u=dir(Q+W') (non-frozen-law direction at n=round(mu_d)); the direction-freezing error is not bounded analytically.",
  "quantifiers": "d<=64 (statdim), d<=8 (SDP).", "assumptions": [], "proof": "None.", "unproved_dependencies": [], "error_bounds": [], "counterexample": None,
  "numerical_evidence": {"eps_actual": stq, "eps_proxy": prox, "statdim_records": pack(sd_files)}, "source_references": ["CC-WP04 Lemma HC", "ZO-C05"]},
 {"question_id": "ZO-WP01-Q04", "status": "blocked",
  "result_summary": "First and second signed moments do not suffice by themselves. Lemma ZO-W4 rewrites Delta exactly as a signed small-ball difference of the cavity margin against the two insertion decrements. A local estimate follows from a conditional-density/Lipschitz lemma for tau_cav that is decoupled from the decrements, plus a mean-decrement match to relative O(1/d). The decoupling is the narrowest missing lemma. Without it, moment bounds on D_H-D_R cannot be converted into hazard bounds, because the decrements and tau_cav share all rows.",
  "precise_statement": L4, "definitions_and_units": "tau = trace margin (Tr X=d gauge). D_B>=0.",
  "quantifiers": "Every d, theta, m (identity).", "assumptions": ["For the sufficient lemma: existence of G with the stated conditional density (OPEN)."],
  "proof": L4, "unproved_dependencies": ["Decoupled conditional density of tau_cav near 0 at scale d^-2 with Lipschitz constant O(d^3)", "Signed mean-decrement match E(D_H-D_R|G)=O(d^-3)"],
  "error_bounds": [{"quantity": "|Delta|", "bound": "E[f|E(D_H-D_R|G)|]+E[L(D_H^2+D_R^2)]", "conditions": "hypothetical G", "critical_scale_consequence": "O(p/d) iff the signed mean-decrement match holds to O(d^-3)"}],
  "counterexample": None, "numerical_evidence": None, "source_references": ["own derivation", "WP02 Q02.3(b) localization"]}]
J = {"schema_version": "ellipsoid-zero-one-response/1.0", "agent_id": "critical_signed_cavity", "work_package_ids": ["ZO-WP01"],
     "answers": answers,
     "claim_updates": [{"claim": "CC-WP04 HC frozen corollary", "update": "Accept ZO-C05: add -(1/2)P(PSD cap u^perp={0}). The exact non-frozen form is subsumed by ZO-W1(iii) at theta=0."},
                       {"claim": "review1 R02-05 'disproved'", "update": "Downgrade to a finite-d empirical diagnostic per ZO-C08."},
                       {"claim": "CC-WP04 CG whitening mechanism", "update": "Accept ZO-C11: the invariance is proved; the mechanism is unproved."}],
     "artifacts": {"code_embedded": code, "note": "Data are embedded as gzip+base64 in Q02 (hazard) and Q03 (statdim). Interpreter: python3 with numpy/scipy; hazard_sdp.py additionally needs clarabel."},
     "remaining_obstructions": ["m-localized signed hazard to relative O(1/d) (ZO-L03) or one-row capacity sensitivity O(1/d) without cancellation in m (ZO-L02).", "No kinematic formula for non-Haar cavities; decoupling of the cavity margin from the insertion decrements."],
     "recommended_next_questions": ["Measure s_theta=E N^H_theta-E N^R_theta by nested-prefix SDP streams at d=12-32 (a cheap direct test of ZO-W3's necessary condition).", "Prove sub-band exponential feasibility below (1-eta)mu_d for nu_theta mixtures, uniformly in theta (closes the W3 localization hypothesis).", "Seek G in ZO-W4: radial/trace rescaling gives a one-parameter family acting on tau_cav. Test whether it provides the decoupled density."]}
for f in ["schema_version", "agent_id", "work_package_ids", "answers", "claim_updates", "artifacts", "remaining_obstructions", "recommended_next_questions"]:
    assert f in J
fields = ["question_id", "status", "result_summary", "precise_statement", "definitions_and_units", "quantifiers", "assumptions", "proof", "unproved_dependencies", "error_bounds", "counterexample", "numerical_evidence", "source_references"]
for a in answers:
    assert all(f in a for f in fields) and a["status"] in ["proved", "conditional_result", "disproved_with_exact_counterexample", "empirical", "blocked", "not_attempted"]
out = str(_CLT / 'ellipsoid_clt_answers/zo/ellipsoid_zo_response_ZO-WP01.json')
json.dump(J, open(out, 'w'), indent=1); print(out, os.path.getsize(out), K)
