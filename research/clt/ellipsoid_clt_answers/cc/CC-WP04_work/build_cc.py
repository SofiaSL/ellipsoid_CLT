import json, hashlib, glob, os, gzip, base64
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
W = os.path.dirname(os.path.abspath(__file__))
code_files = ['section_statdim.py', 'section_statdim_cc.py', 'hazard_sdp.py', 'analyze_hazard.py', 'run_proxy.sh', 'build_cc.py']
code = {f: open(os.path.join(W, f)).read() for f in code_files}
prox = json.load(open(W + '/data/proxy_summary.json'))
stq = json.load(open(W + '/data/statdim_summary.json'))
hz = {k: v for k, v in json.load(open(W + '/data/hazard_summary.json')).items() if v['d'] in (6, 8)}
raw = b''.join(open(f, 'rb').read() for f in sorted(glob.glob(W + '/data/sd_*.jsonl')))
epsQ = {k.split('_')[0]: v for k, v in stq.items() if k.endswith('_Q')}
table = []
for d in ['8', '16', '32', '64']:
    q = epsQ[d]; p = prox[d]; dd = int(d)
    table.append(dict(d=dd, eps_actual=q['eps'], se_actual=q['se'], eps_proxy=p['eps_P'], se_proxy=p['se'],
                      d_eps_actual=round(dd * q['eps'], 2), d_eps_proxy=round(dd * p['eps_P'], 2),
                      d_angular=round(dd * (q['eps'] - p['eps_P']), 2), d_angular_se=round(dd * (q['se'] ** 2 + p['se'] ** 2) ** .5, 2)))
LEMMA_HC = ("Lemma HC (Haar-cavity single-row capacity; proved). Let G_1,G_2,... be iid canonical Gaussians on Sym(d) and b an independent random row. "
 "Let N_b be the largest n with {b,G_1,...,G_{n-1}} common-level feasible, and N_H the same for an all-Gaussian stream. Then "
 "E N_b - E N_H = sum_{k>=0} [E Psi_{C(u_{k+2})}(k) - Psi_PSD(k+1)], where u_n=dir(b-barG_{n-1}), C(u)=PSD cap u^perp, and Psi_C(k)=2 sum_{j odd} v_{k+j}(C) in the ambient space u^perp. "
 "Proof: feasibility of the n rows is X perp span{G_j-barG}+R(b-barG). The first span is a Haar (n-2)-subspace independent of barG and b. Intersecting its complement with u^perp gives a Haar codimension-(n-2) subspace of u^perp. Apply the kinematic formula (Amelunxen-Lotz-McCoy-Tropp 2014, Thm 7.1/Fact 2.1) to C(u), and sum over n using E N=sum_n P(N>=n). "
 "Frozen-direction corollary: if u_n is replaced by one fixed-law direction u (W'=barG dropped, or frozen at n=round(mu_d)), then sum_k Psi_C(k)=delta(C)+1/2 (Gauss-Bonnet sum_j (-1)^j v_j=0), and Crofton E delta(C(U))=delta(PSD)-1+v_0(PSD) give the exact value E N_b - E N_H = eps(b) := E delta(C(u)) - (p/2-1+v_0). "
 "Here v_0(PSD)=P(H<=0) is super-exponentially small. delta(C(u))=E_Z min_s ||(Z-s u)_+||_F^2 (Moreau with polar NSD+Ru), which can be computed by a one-dimensional convex minimization. "
 "Correction to review1 SC-L1: there the identity was stated as exact with u_Q=dir(Q+W'); strictly it is the frozen-direction version. The n-dependence of W'~N(0,I/(n-1)) is a relative O(d^-2) perturbation of the direction, and modes Q and Q0 agree within MC error for d>=12.")
LEMMA_CG = ("Lemma CG (congruence invariance of capacities and hazards; proved). For A in GL_d, the event {exists X>=0, g_i^T X g_i=1 for all i} is invariant under g_i -> A g_i (X -> A^{-T} X A^{-1}). Hence N_R, q_R(n), and every actual-row kill indicator of REV-L05 (cavity feasibility and the next row's kill) are exactly invariant under any data-dependent or fixed congruence, including whitening S^{-1/2}. "
 "The trace gauge tau and the Haar reference are not invariant: tau_tr changes to the transformed gauge Tr(A^T A X)/... and Gaussian rows G_i do not transform as rank-one rows. Covariance-only proxy shifts computed in different gauges (+2kappa for the frame proxy U-C017, -2kappa for the radial baseline CC-C010) are statements about different surrogate models and are not contradictory. Only gauge-free observables (q, E N, hazards) should be compared across whitening. "
 "Discarded dependence is restored by including the data-dependent congruence in the row law: e.g. whitened rows u_i=S^{-1/2}g_i are exchangeable but not independent, and their 1/m correlations carry exactly the O(d) center term that the independent-row proxy drops.")
J = {
 "schema_version": "ellipsoid-critical-center-response/1.0",
 "agent_id": "critical_signed_cavity (reassigned to CC-WP04)",
 "work_package_ids": ["CC-WP04"],
 "answers": [
  {"question_id": "CC-Q04.1", "status": "blocked",
   "result_summary": "I did not compute the limiting signed contraction (kappa d/2) sum_i s_i^2 (S_Ui-Id):D_i^2 V analytically. What I obtained is an exact gauge-free substitute at one cavity state, plus measured values. Lemma HC turns the capacity cost of one inserted row into the statistical dimension of the section PSD cap u^perp, which is cheap to compute. In a Haar cavity, at d=16-64: one baseline (radial-proxy) row costs eps_P ~ -5.8/d Gaussian rows, one actual row costs eps_R ~ -3.8/d, and the angular part is eps_R-eps_P ~ +2.0/d (+-0.6 at d=32, +-1.4 at d=64). The angular sign is POSITIVE, the same direction as the handoff's +0.2 angular correction. Summing these one-row costs additively over m ~ d^2/4 rows would give a radial shift of -1.45 in alpha units, but the proved baseline value is -2*kappa=-0.36. The one-row cost therefore depends strongly on the cavity state and is not additive. The integrated drift cannot be read off from a single cavity state.",
   "theorem": {"model": "Haar (canonical Gaussian) stream with one inserted row of law: actual Q=(gg^T-I)/sqrt2, or baseline B=T e+s H0 with the actual chi-square T,s (CC-C010 baseline).",
               "quantifiers": "Every d>=2 (Lemma HC exact; frozen-direction corollary exact for the frozen stream).",
               "assumptions": [], "conclusion": LEMMA_HC, "normalization": "Capacity N in rows. An order-d center displacement b corresponds to E N_R-E N_H=b d+o(d) only under uniform integrability of the profile tails (not proved here)."},
   "proof_steps": LEMMA_HC,
   "unproved_dependencies": ["An analytic large-d limit of d*eps for either row law (numerical only).", "The cavity-state dependence of the one-row cost along the interpolation; this is what makes the integrated drift differ from the Haar-cavity value."],
   "error_bounds": [{"quantity": "d*eps (Haar cavity)", "bound": "see numerical_evidence.table", "conditions": "float64 MC, 16000-32000 samples per d", "critical_scale_consequence": "eps=O(1/d) is exactly the critical scale; additive summation over d^2/4 rows overshoots the proved baseline shift by a factor of about 4."}],
   "source_references": ["Amelunxen, Lotz, McCoy, Tropp, Living on the edge, Inf. Inference 2014, arXiv:1303.6672: kinematic formula, Crofton, Gauss-Bonnet.", "Own derivation: Lemma HC."],
   "counterexample": None,
   "numerical_evidence": {"table": table,
     "method": "section_statdim(_cc).py: Z canonical Gaussian; solve min_s ||(Z-s u)_+||^2 by safeguarded Newton; control variate ||Z_+||^2 (E=p/2 exactly); paired uniform-direction control whose mean reproduces the Crofton value -1 to 1-2%. Seeds: SeedSequence([20261208,d,seed]), 8 seeds per d. float64, no certificates.",
     "raw_records_gzip_base64": base64.b64encode(gzip.compress(raw)).decode(), "raw_records_sha256_uncompressed": hashlib.sha256(raw).hexdigest(),
     "extractor": "python3 -c \"import json,gzip,base64;j=json.load(open('THIS.json'));a=j['answers'][0]['numerical_evidence'];open('sd.jsonl','wb').write(gzip.decompress(base64.b64decode(a['raw_records_gzip_base64'])))\""}},
  {"question_id": "CC-Q04.2", "status": "blocked",
   "result_summary": "Neither deterministic closure nor affine-state closure is proved. Evidence from the discrete product-mixture path (REV-L05: each row independently baseline-Gaussian or actual with probability theta; exact SDP, d=6,8) shows the relative signed hazard gamma_theta changes sign: -0.24/-0.28 at theta=0, ~0 at 0.5, +0.23/+0.16 at theta=1. Theta-dependence of a deterministic coefficient is allowed by affine_response_closure, so this is not a counterexample to closure. It does show that any closure coefficient ell_d(theta) must vary at order one in relative units over theta, and that only the integral of r_d ell_d matters (consistent with review1 SC-L2). First unproved implication: drift_error->0, i.e. concentration of b_field around a_d Z+ell_d inside characteristic functions. No estimate for the actual angular Hessian contraction is available.",
   "theorem": {"model": "REV-L05 Haar-vs-actual product mixture (not the angular path).", "quantifiers": "d=6,8 only", "assumptions": [], "conclusion": "Empirical only.", "normalization": "gamma=E[1(h_G-h_Q)]/p_theta."},
   "proof_steps": "None (empirical).", "unproved_dependencies": ["affine_response_closure drift_error and second_order_error"], "error_bounds": [], "source_references": ["review1 PARTIAL answer (signed_cavity) for full data"], "counterexample": None,
   "numerical_evidence": {"hazard_d6_d8": hz, "solver": "clarabel IPM, tol 1e-9; float64; WP02 deterministic screen"}},
  {"question_id": "CC-Q04.3", "status": "empirical",
   "result_summary": "No analytic B_star or C_star. The empirical sign of the angular correction relative to the baseline is positive, both at the Haar cavity (d(eps_R-eps_P) ~ +2) and in the integrated center (handoff: about +0.2 at d=32). It is below the +2*kappa=0.36 that the blog's profile would need at constant width, but finite-d data cannot exclude convergence to +2*kappa. Raw one-row cumulant or capacity costs without the state-dependent response weight do not give B_star; the non-additivity factor above demonstrates this.",
   "theorem": {"model": "-", "quantifiers": "-", "assumptions": [], "conclusion": "No theorem.", "normalization": "b>0 means more feasible."},
   "proof_steps": "None.", "unproved_dependencies": ["Complete response calculation"], "error_bounds": [], "source_references": [], "counterexample": None, "numerical_evidence": {"see": "CC-Q04.1 table"}},
  {"question_id": "CC-Q04.4", "status": "not_attempted",
   "result_summary": "No decisive weaker theorem was obtained in the available time. A candidate route is to bound E N_R-E N_H via Lemma HC-type section geometry for non-Haar cavities. It needs a kinematic formula for non-Haar (rank-one-generated) subspaces, which is not available.",
   "theorem": {"model": "-", "quantifiers": "-", "assumptions": [], "conclusion": "-", "normalization": "-"}, "proof_steps": "-", "unproved_dependencies": [], "error_bounds": [], "source_references": [], "counterexample": None, "numerical_evidence": None},
  {"question_id": "CC-Q04.5", "status": "proved",
   "result_summary": "Gauge-free observables (q_R(n), E N_R, actual-row hazards) are exactly congruence invariant. Trace-gauge margins and Gaussian surrogates are not. The capacity/hazard bookkeeping of CC-Q04.1 therefore needs no whitening correction for the actual model. Different covariance-only proxy shifts are statements about different surrogate laws.",
   "theorem": {"model": "Actual rank-one ellipsoid fitting.", "quantifiers": "Every d, m, A in GL_d (possibly data-dependent).", "assumptions": [], "conclusion": LEMMA_CG, "normalization": "Event level."},
   "proof_steps": LEMMA_CG, "unproved_dependencies": [], "error_bounds": [], "source_references": ["Own derivation"], "counterexample": None, "numerical_evidence": None}],
 "claim_updates": [{"claim_id": "review1 SC-L1", "update": "Exact only in the frozen-direction form. The general exact form is Lemma HC."},
                   {"claim_id": "REV-L06", "update": "The pointwise-theta hypothesis fails empirically (gamma_theta=Theta(1) with a sign change at d<=8). The theta-integrated version (SC-L2) suffices and is necessary."},
                   {"claim_id": "CC-C010 baseline", "update": "Consistent: the baseline row is more costly than the actual row at a Haar cavity. The per-row cost is non-additive, so the -2kappa center cannot be recovered from a one-row Haar-cavity cost."}],
 "new_lemmas": [{"id": "HC", "status": "proved", "statement": LEMMA_HC}, {"id": "CG", "status": "proved", "statement": LEMMA_CG}],
 "artifacts": {"work_dir": W, "code_embedded": code,
               "sha256": {f: hashlib.sha256(open(os.path.join(W, f), 'rb').read()).hexdigest() for f in code_files},
               "related": str(_CLT / 'ellipsoid_clt_answers/review1/ellipsoid_clt_review1_answer_signed_cavity_PARTIAL.json') + ' and signed_cavity_bundle.tar.gz'},
 "remaining_obstruction": "The cost of one row depends on the cavity state at the critical scale. Evaluating the integrated angular drift needs either the response-weighted contraction along the path or a kinematic formula for non-Haar cavities.",
 "recommended_next_questions": ["Compute the one-row section cost in mixed cavities by SDP at d=12-24 (cheaper estimators: margin decrement instead of kill indicators).", "Derive lim d*eps_P analytically from the weighted-capacity identity (single non-Haar row) as a calibration of Lemma HC against CC-C010.", "Measure whether d(eps_R-eps_P) converges (about +2 at d=16-64)."]}
for f in ['schema_version', 'agent_id', 'work_package_ids', 'answers', 'claim_updates', 'new_lemmas', 'artifacts', 'remaining_obstruction', 'recommended_next_questions']:
    assert f in J
out = str(_CLT / 'ellipsoid_clt_answers/cc/ellipsoid_clt_agent_response_CC-WP04.json')
json.dump(J, open(out, 'w'), indent=1); print(out, [ (t['d'],t['d_eps_actual'],t['d_eps_proxy'],t['d_angular'],t['d_angular_se']) for t in table])
