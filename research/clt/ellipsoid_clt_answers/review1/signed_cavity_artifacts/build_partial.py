import json, hashlib, glob, os
base = os.path.dirname(os.path.abspath(__file__))
files = sorted(glob.glob(base + '/*.py') + glob.glob(base + '/*.sh'))
code = {os.path.basename(f): open(f).read() for f in files}
sd = json.load(open(base + '/data/statdim_summary.json'))
hz = {k: v for k, v in json.load(open(base + '/data/hazard_summary.json')).items() if v['d'] in (6, 8)}
J = {
 "review_format_version": "review1", "agent_id": "critical_signed_cavity", "status": "partial",
 "assigned_question_ids": ["R02-05", "R02-06"],
 "note": "PARTIAL: interrupted and reassigned to CC-WP04. R02-06 not started. All numerics are float64 Monte Carlo; no exact-arithmetic certificates.",
 "answers": [{
  "question_id": "R02-05", "status": "disproved_with_counterexample",
  "result_summary": "The pointwise-in-theta hypothesis of REV-L06 (for EVERY theta, |E_theta[1(h_G-h_Q)]|<=gamma_d p_theta(n), gamma_d=o(1/d)) fails at accessible d. The relative signed hazard gamma_theta changes sign in theta: d=6: -0.242+-0.014 (theta=0), +0.035 (0.5), +0.226 (1); d=8: -0.279, -0.008, +0.162. Q rows kill MORE in Gaussian-rich cavities and LESS in rank-one-rich ones. At theta=0 the exact identity SC-L1 gives the p-weighted mean of gamma_0 as eps_d, which is measured as about -4/d at large d, i.e. O(1/d) with constant about -4, not o(1/d). Only the theta-integral matters: REV-L06 stays valid under a theta-integrated hypothesis (SC-L2), which is also necessary. A nonzero integrated c is supported only numerically (WP01/WP06: b about -0.17..-0.20, gamma_eff about 4b/d about -0.8/d). It is not derived here.",
  "theorem_statement": "SC-L1 (proved, exact): at theta=0, with T a Haar (n-2)-subspace and v=b-barG, the n-row problem is feasible iff (T+Rv)^perp meets PSD nontrivially. Hence P(feasible|u)=Psi_{C_u}(n-2), with C_u=PSD cap u^perp and Psi_C(k)=2 sum_{j odd} v_{k+j}(C) (kinematic formula in u^perp). Since sum_{k>=0} Psi_C(k)=delta(C)+1/2 (Gauss-Bonnet) and Crofton gives E delta(C_U)=delta(PSD)-1+v_0(PSD), we get sum_{n>=2} E_{0,n}[1(h_G-h_Q)] = eps_d := E delta(C_{u_Q})-(p/2-1+v_0). Here u_Q=dir(Q+W'), W'~N(0,I/(n-1)). Since sum_n p_0(n)=1 and McCoy-Tropp concentration localizes the hazards, max over |n-p/2|<=Ad of |gamma_0(n)| >= |eps_d|-O(exp(-cA^2)). SC-L2 (proved): the finite bound of REV-L06 holds when its hypothesis is replaced by |int_0^1 E_theta[1(h_G-h_Q)](n)dtheta| <= gamma_d int_0^1 p_theta(n)dtheta for n in [m-L,m+L]. The proof is the same and uses sum_n p_theta(n)<=1 for each theta. Necessity: q_Q(n)-q_G(n)=n int_0^1 E_theta[...]dtheta exactly.",
  "numerical_evidence": {
   "eps_d_theta0": sd,
   "eps_note": "mode Q is the exact theta=0 law; Q0 drops W'. eps_d is -0.30 (d=6), -0.34 (8), -0.32 (12), -0.235 (16), -0.18 (24), -0.12 (32), -0.07 (48), -0.06 (64), consistent with about -4/d. The Crofton control E D_U=-1 is reproduced to 1-2%. The second-order proxy -a^2/b gives eps -0.71 (8), -0.67 (16), -0.34 (32), -0.13 (64), -0.02 (128) (data/statdim/quad_predict.out), so a naive closed-form limit 2c_star is not supported.",
   "hazard_sdp_d6_d8": hz,
   "hazard_design": "alpha=0, inserted row n=floor(d(d+1)/4+1/2). Cavity-clustered: K=20 G and 20 Q insertions per feasible cavity, 8 seeds. Exact clarabel SDP with the deterministic WP02 Q02.3(b) screen. Cross-check: n * trapezoid int num dtheta = -0.048 at d=8, against the WP06 value q_R-q_H=-0.056+-0.022 at alpha=0.",
   "d10_d12": "Partial runs were stopped and are not used."},
  "next_questions": ["Compute gamma_theta at larger d and decide whether d*int gamma_theta dtheta -> c != 0 (WP01 suggests about -0.8).", "Find the analytic large-d limit of d*eps_d from a spike/spectral-shift expansion of min_s ||(Z-s u_Q)_+||^2."]},
  {"question_id": "R02-06", "status": "requires_missing_report", "result_summary": "Not started before reassignment."}],
 "claim_updates": [{"claim_id": "REV-L06", "update": "The implication is valid. Its pointwise-in-theta hypothesis fails numerically (gamma_theta=Theta(1) at d<=8, with a sign change). Use the theta-integrated hypothesis SC-L2 instead."}],
 "new_lemmas": ["SC-L1", "SC-L2"],
 "artifacts": {"dir": base, "bundle": os.path.dirname(base) + "/signed_cavity_bundle.tar.gz",
   "sha256": {os.path.relpath(f, base): hashlib.sha256(open(f, 'rb').read()).hexdigest() for f in files + sorted(glob.glob(base + '/data/*.json') + glob.glob(base + '/data/*/*'))},
   "code_embedded": code},
 "remaining_obstructions": ["The sign and size of the theta-integrated defect c are numerical only.", "R02-06 is untouched."]}
out = os.path.dirname(base) + '/ellipsoid_clt_review1_answer_signed_cavity_PARTIAL.json'
json.dump(J, open(out, 'w'), indent=1); print(out)
