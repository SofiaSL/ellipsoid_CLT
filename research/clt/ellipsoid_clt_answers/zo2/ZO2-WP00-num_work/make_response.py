import json, hashlib, gzip, base64, os, glob
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
W = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(W), 'ellipsoid_zo2_response_ZO2-WP00-num.json')
HANDOFF = str(_CLT / 'ellipsoid_zero_one_round2_handoff.json')
hsha = hashlib.sha256(open(HANDOFF, 'rb').read()).hexdigest()
assert hsha == '4ab27198dff1f50e3a8b0c81d8ab1eae9ecee06f212162afd7436fc2def166d6'
J = lambda f: json.load(open(os.path.join(W, f)))
summ = J('rerun_summary.json'); comp = J('rerun_comparison.json'); sup = J('rerun_sign_supplement_comparison.json')
cells = J('cell_checks.json'); env = J('envelope_check.json'); reg = J('zo2_regression_results.json')
mps = [json.loads(open(f).read()) for f in sorted(glob.glob(os.path.join(W, 'mp_*.json')))]


def art(name, text_ok=True):
    raw = open(os.path.join(W, name), 'rb').read()
    a = dict(name=name, uncompressed_sha256=hashlib.sha256(raw).hexdigest(), uncompressed_bytes=len(raw))
    if text_ok and len(raw) < 6000:
        a.update(encoding='utf-8', content=raw.decode())
    else:
        a.update(encoding='gzip+base64', data=base64.b64encode(gzip.compress(raw, 9)).decode())
    return a


def cert_by_d(rows, key):
    out = {}
    for r in rows:
        out[r['d']] = max(out.get(r['d'], 0.0), abs(r[key]))
    return {str(k): v for k, v in sorted(out.items())}


patch = open(os.path.join(W, 'hessian_patch.diff')).read()
stop_rule = ("Implemented stopping rule (both old and corrected code): with dx the Newton/KKT step, dec = grad.dx; "
             "stop when dec < 1e-15*max(1,|F(x)|) or after max_newton=400 iterations; backtracking Armijo (1e-4) halving to t>=1e-12. "
             "The docstring's 'decrement^2 < 1e-20' is wrong. The saved field converged=(dec<1e-12) is a third, looser criterion and is NOT the stop rule.")

defs = ("F(x) = smin_beta(X) - (mu_ridge/2)||X-I||_F^2 - (1/(2 lambda)) sum_i r_i^2, r = Fc x (rows Q_i centred, which eliminates the optimal z), "
        "x = svec(X) in Frobenius-orthonormal svec coordinates, beta=d^2, lambda=1, mu_ridge=d^-4 (not mu_d=d(d+1)/4). Slice Tr X = d; e = svec(I)/sqrt(d); "
        "P_e = projection onto e-perp. Projected KKT residual = ||P_e grad F(x)||_F (the trace multiplier is eliminated by the projection). "
        "Value V = F at the optimizer; Z = kappa d V (kappa=16/(9 pi^2)); C = C_OU = (kappa d)^2 sum_i y_i^2 ||X g_i||^2 with y_i=r_i/lambda (nonnegative endpoint energy, not the signed angular c_ang). "
        "d-scaled value accuracy = d*(F* - F(x)), the scale of the reported field d*(V - tau_mid). tau = hard margin; tau_bracket from ellcore.fap_margin with h=1e-3/(kappa d). "
        "Sample size m = floor(mu_d - alpha d + 1/2) (ellcore.m_rule). Seeds: SeedSequence(0x20AE0602, spawn_key=(d, alpha_index, angle)) for directions and (d, alpha_index, angle, radial) for radii, alpha_index 0,1,2 <-> alpha=-1,0,+1.")

proof = (
 "Certificate lemma (deterministic, exact arithmetic). F is mu_ridge-strongly concave on the affine slice A={Tr X=d}: smin_beta is concave, -(1/2lambda)||Fc x||^2 is concave, "
 "and -(mu_ridge/2)||x-xI||^2 is mu_ridge-strongly concave in the orthonormal svec metric. For a mu-strongly concave F on A with maximizer x*, and g_A(x)=P_e grad F(x): "
 "F(x*) <= F(x) + <g_A(x), x*-x> - (mu/2)||x*-x||^2 <= F(x) + ||g_A||^2/(2mu) (maximize the right side over x*-x in e-perp). Also strong monotonicity, mu||x-x*||^2 <= <g_A(x)-g_A(x*), x*-x> = <g_A(x), x*-x> with g_A(x*)=0, "
 "gives mu||x-x*|| <= ||g_A(x)||. Hence 0 <= F*-F(x) <= ||g_A(x)||^2/(2 mu_ridge) and ||X-X*||_F <= ||g_A(x)||/mu_ridge. "
 "Energy perturbation: on ||X'-X||_F<=rho, |y'_i| <= |y_i| + ||Fc_i|| rho and ||X'g_i|| <= ||X g_i|| + ||g_i|| rho, which gives the reported C_err_bound. "
 "For an old iterate x_old: ||x_old - x*|| <= ||x_old - x_ref|| + ||g_A(x_ref)||/mu_ridge with x_ref the polished corrected solve (C_err_bound_via_reference). "
 "Floating point: g_A was evaluated in float64; at 5 seeds (d=12,12,24,32,48) it was re-evaluated in 40-digit mpmath at the float iterate after exact projection to Tr X = d, "
 "treating the float64 rows as exact data; the mp projected-gradient norm was <= the float64 one in all 5 (ratios 0.65-0.88), so the float64 certificates are not "
 "artefacts of rounding there. mpmath is not interval arithmetic, so this is a high-precision floating-point certificate, not an exact one. "
 "Regression checks: zo2_regression_checks.py (embedded, unmodified) re-run on byte-identical copies of the ZO-WP06 ellcore.py/endpoint.py: corrected Hessian matches central "
 "finite differences of the gradient to <=2.6e-11 in the d=2 diagonal, d=4 rotated and d=4 repeated-spectrum cases; the sandwich A_true <= A_old <= sqrt(2) A_true holds (min eigenvalues >= -1.4e-16). "
 "The d=2 numbers reproduce the handoff exactly (-0.46211715726000996 vs old -0.6535323512024064). In the repeated-spectrum case the OLD directional value here is -0.33689 "
 "while the handoff lists -0.32171 (true value -0.25 in both): the old metric weights off-diagonal eigenbasis entries by sqrt(2), so on a degenerate eigenspace it depends on "
 "the arbitrary LAPACK eigenbasis; the corrected Hessian is basis-invariant. This is consistent with C13 (the sandwich still holds) and explains the platform difference. "
 "Re-solve protocol: same instance, same warm start (certified FAP primal X_best), (a) original solver, (b) corrected solver, (c) corrected solve followed by up to 30 corrected "
 "Newton steps accepted only if ||g_A|| decreases (polish; it can only sharpen the certificate, the optimizer is unique).")

ans_main = dict(
 question_id='ZO2-Q00.3', status='numerical_evidence_only',
 result_summary=(
  "Patch applied (one line, exactly as C13 specifies) to a copy of ZO-WP06 endpoint.py; regression checks pass. 53 predeclared seeds (all 13 (d,alpha) cells x angles{0,1} x radials{0,1}, "
  "plus the one saved record that hit max_newton) and 26 sign-sensitive seeds (two smallest |V| per cell; data-selected) were re-solved. The original solver reproduces the saved "
  f"V to {summ['orig_rerun_reproduces_saved_max_absdiff_V']:.1e} and C to {summ['orig_rerun_reproduces_saved_max_absdiff_C']:.1e}, and the tau brackets exactly. "
  f"Certified (strong concavity, float64) d-scaled value error of the ORIGINAL iterates: <= {summ['max_orig_d_obj_err_bound']:.1e} (worst at d=48), versus |d(V-tau_mid)| medians 0.04-0.12 and "
  f"min |V| over all 4800 saved records 1.1e-5; corrected+polished iterates: projected KKT residual <= {summ['max_pol_proj_grad']:.1e}, d-scaled value error <= {summ['max_pol_d_obj_err_bound']:.1e}. "
  f"Saved vs corrected: max |d dV| = {summ['max_abs_d_dV_saved_vs_polished']:.1e}, max |dZ| = {summ['max_abs_dZ']:.1e}, max relative |dC| = {summ['max_rel_dC']:.1e}. "
  "No sign of V, of d(V-tau_mid), or of any reported cell aggregate changes; no energy changes materially. Caveat: the generic certificate ||g_A||/mu_ridge on X (hence on C) is "
  "informative only for d<=24 (C error <= 1e-2) and weak at d=32 (<= 0.12 absolute) and vacuous at d=48 (gradient noise floor ~1e-11 times 1/mu_ridge=d^4); the energy agreement at d>=32 "
  "is empirical (old and corrected-polished iterates agree to <= 4.9e-7 in Frobenius norm), not certified. The decrement stop rule alone is not a certificate: unpolished corrected solves stop with ||g_A|| up to 4.7e-8."),
 definitions_and_units=defs + ' ' + stop_rule,
 precise_statement=(
  "For each re-solved seed s in the declared set S (|S|=79), with float64 evaluation: (i) d*(F* - F(x_old,s)) <= ||g_A(x_old,s)||^2 d/(2 mu_ridge) <= 6.4e-6; "
  "(ii) d*(F* - F(x_pol,s)) <= 1.3e-14 and ||g_A(x_pol,s)|| <= 1.0e-11; (iii) sign(V_saved,s) = sign(V_pol,s) and |V_saved,s| exceeds the certified error of x_old,s for all 79; "
  "(iv) |C_saved,s - C_pol,s| / C_saved,s <= 1.5e-8. Unrerun saved records are not individually certified."),
 quantifiers="Finite d in {12,16,24,32,48}, alpha in {-1,0,+1} (d=48 only alpha=0), one regularization beta=d^2, lambda=1, mu_ridge=d^-4; finite declared seed set. No statement as d->infinity.",
 assumptions=["float64 gradient evaluation (spot-checked in 40-digit mpmath at 5 seeds)", "instance data = float64 rows Q_i as generated by the saved seeds", "no claim about the 4721 unrerun saved records beyond extrapolation"],
 proof=proof,
 unproved_dependencies=["None for the finite certificates. Any asymptotic use of these numbers (energy boundedness, Var Z, location separation) remains unproved; numerics only."],
 error_bounds=[
  dict(quantity='d*(F*-F) for original iterates, max over seeds per d', bound=cert_by_d(comp, 'orig_d_obj_err_bound'), conditions='float64 strong-concavity bound'),
  dict(quantity='projected KKT residual ||P_e grad F||, polished corrected iterates, max per d', bound=cert_by_d(comp, 'pol_proj_grad'), conditions='float64'),
  dict(quantity='d*(F*-F) polished corrected iterates, max per d', bound=cert_by_d(comp, 'pol_d_obj_err_bound'), conditions='float64'),
  dict(quantity='certified |C - C*| polished corrected iterates, max per d', bound=cert_by_d(comp, 'pol_C_err_bound'), conditions='generic bound via ||X-X*||<=||g_A||/mu_ridge; vacuous at d=48'),
  dict(quantity='certified |C_old - C*| via reference, max per d', bound=cert_by_d(comp, 'orig_C_err_bound_via_ref'), conditions='same'),
  dict(quantity='observed |C_saved - C_polished|/C_saved, max', bound=summ['max_rel_dC'], conditions='empirical, 53 predeclared seeds'),
  dict(quantity='observed |V_saved - V_polished|, max over 26 sign-sensitive seeds', bound=max(x['abs_dV'] for x in sup), conditions='empirical'),
  dict(quantity='mpmath/float64 projected-gradient check', bound=[{k: m[k] for k in ('d', 'alpha', 'angle', 'radial', 'float64_proj_grad', 'mp_proj_grad', 'mp_d_obj_err_bound', 'mp_minus_float_V')} for m in mps], conditions='40 digits, not interval')],
 counterexample_if_any=None,
 numerical_evidence_refs=['NE-ZO2num-1', 'NE-ZO2num-2', 'NE-ZO2num-3', 'NE-ZO2num-4', 'NE-ZO2num-5'],
 claim_ids_affected=['ZO2-C13', 'ZO-WP06-Q02', 'ZO2-P05'])

ans_c = dict(
 question_id='ZO2-Q00.1 (numeric subset only: C13, C14, C17 as they concern ZO-WP06 records; full C01-C17 review is done by another agent)',
 status='numerical_evidence_only',
 result_summary=(
  "C13 confirmed (patch, finite differences, sandwich; stopping-rule wording corrected; additionally the old metric is eigenbasis-dependent on repeated spectra). "
  "C17 normalization confirmed numerically: the envelope gradient grad_{g_i} Z = -sqrt(2) kappa d y_i X g_i has ||grad Z||^2 = 2 C_OU to 1e-14 relative at 3 seeds, and central finite "
  "differences of the re-solved Z along the gradient and a random direction agree to 1e-10 / 1e-8; Z is even in each g_i (Q_i depends on g_i g_i^T). Hence the ZO-WP06 statement "
  "'Var Z <= E C' is valid only through the even-function refinement; generic Gaussian Poincare gives Var Z <= 2 E C_OU. Both hold in all 13 saved cells (Var Z/E C in [0.090, 0.166]). "
  "The handoff's empirical_reanalysis endpoint table is reproduced to all printed digits from the saved records. C14 is an interpretive correction (boundary-layer width, W1 vs B_d); "
  "it changes no recorded number and is accepted; our finite-d hazard data settle neither asymptotic target. No other correction among C01-C17 concerns ZO-WP06 numerical records."),
 definitions_and_units=defs,
 precise_statement="As in result_summary; finite-d floating-point checks only.",
 quantifiers='Finite d in {12,16,24,32,48}; saved seeds.',
 assumptions=['float64'],
 proof=("Envelope: V(g)=max_X F(X;g); only the residual term depends on g_i, with d<Q_i,X>/dg_i = sqrt(2) X g_i, so grad_{g_i} V = -(r_i/lambda) sqrt(2) X g_i and "
        "||grad Z||^2 = (kappa d)^2 * 2 sum_i y_i^2 ||X g_i||^2 = 2 C_OU. Numerical check embedded (envelope_check.py/json)."),
 unproved_dependencies=[], error_bounds=[dict(quantity='|FD - analytic| directional derivative of Z', bound=max(max(abs(e['fd_gradient'] - e['analytic_gradient']), abs(e['fd_random'] - e['analytic_random'])) for e in env), conditions='h=1e-5 central differences, polished corrected solves')],
 counterexample_if_any=None, numerical_evidence_refs=['NE-ZO2num-4', 'NE-ZO2num-6'],
 claim_ids_affected=['ZO2-C13', 'ZO2-C14', 'ZO2-C17', 'ZO-WP06-Q02'])

resp = dict(
 schema_version='ellipsoid-zero-one-round2-response/1.0',
 agent_id='ZO2-WP00-num', work_package_ids=['ZO2-WP00'],
 responds_to=dict(filename='ellipsoid_zero_one_round2_handoff.json', sha256=hsha),
 executive_summary=(
  "ZO2-Q00.3 done. The C13 one-line Hessian fix is applied to a copy of the ZO-WP06 solver; the reviewed diagonal, rotated and repeated-spectrum regressions pass. 79 saved seeds "
  "(53 predeclared + 26 smallest-|V|) re-solved and certified by ||P grad||^2/(2 mu_ridge): old runs have d-scaled value error <= 6.4e-6, corrected+polished runs <= 1.3e-14 with "
  "projected KKT residual <= 1e-11. No reported sign or energy changes materially (|dC|/C <= 1.5e-8, |d dV| <= 3.1e-14). Old runs are relabelled as a comparable quasi-Newton metric; "
  "stop-rule labels corrected; one saved record hit 400 iterations yet was marked converged (its value is fine). Energy C is certified only for d<=24 (weakly at 32); at d=48 agreement is empirical. "
  "C17 normalization ||grad Z||^2 = 2 C_OU confirmed numerically. Completion question: no chain is closed by this numerics package; the outer 0-1 law remains open."),
 answers=[ans_main, ans_c],
 claim_updates=[
  dict(claim_id='ZO-WP06-Q02 solver description', old='damped Newton with exact Hessian; stops at Newton decrement^2 < 1e-20', new='damped Newton in a comparable quasi-Newton metric (A_true <= A_old <= sqrt(2) A_true; eigenbasis-dependent on repeated spectra); ' + stop_rule, status='numerical_evidence_only'),
  dict(claim_id='ZO-WP06-Q02 converged count', old='All solves converged (384/384 per cell)', new='4799/4800 saved records met the implemented stop rule; record d=12, alpha=-1, angle 3, radial 14 hit max_newton=400 (dec=1.6e-15 > 1e-15) but was flagged converged by dec<1e-12. Re-solved: its certified d-scaled value error is 1.2e-9 and V, C agree with the corrected solve to 9e-15 and 1.5e-7.', status='numerical_evidence_only'),
  dict(claim_id='ZO-WP06-Q02 endpoint values and energies', old='float64 Newton optimum', new='Unchanged at reported precision on 79 re-solved seeds; value certified by strong concavity; C certified only for d<=24 (d=32 weakly), empirical agreement at d=48. Historical records are not mutated.', status='numerical_evidence_only'),
  dict(claim_id='ZO-WP06-Q02 Poincare remark', old='Poincare Var Z <= E C', new='Var Z <= E C_OU via evenness of Z in each g_i; generic Poincare gives Var Z <= 2 E C_OU (C17). Both hold empirically in all 13 cells.', status='numerical_evidence_only'),
  dict(claim_id='ZO2-C13', old='reviewer correction', new='confirmed', status='numerical_evidence_only')],
 new_theorems=[dict(id='ZO2num-T1', status='proved_deterministic', statement='For F mu-strongly concave on an affine slice A with maximizer x*: F*-F(x) <= ||P_A grad F(x)||^2/(2mu) and ||x-x*|| <= ||P_A grad F(x)||/mu. Applied with mu=mu_ridge=d^-4 to the regularized endpoint.', proof='See answers[0].proof (standard).')],
 counterexamples=[],
 numerical_evidence=[
  dict(id='NE-ZO2num-1', description='Hessian regression checks (embedded reviewer script, unmodified)', certification='float64 finite differences', data=reg['hessian_regressions']),
  dict(id='NE-ZO2num-2', description='Predeclared 53-seed re-solve: summary', selection='each of 13 (d,alpha) cells x angle{0,1} x radial{0,1}, plus d=12 alpha=-1 angle 3 radial 14 (the only saved record with newton=400)', certification='float64, strong-concavity certificate', data=summ, per_seed_artifact='rerun_comparison.json'),
  dict(id='NE-ZO2num-3', description='Sign-sensitivity supplement: two smallest |V_saved| per cell (data-selected, not predeclared)', certification='float64', data=dict(n=len(sup), sign_changes=sum(x['sign_V_saved'] != x['sign_V_polished'] for x in sup), old_sign_certified=sum(x['sign_V_certified_old'] for x in sup), max_abs_dV=max(x['abs_dV'] for x in sup), max_rel_dC=max(x['rel_dC'] for x in sup), max_orig_obj_err_bound=max(x['orig_obj_err_bound'] for x in sup), min_abs_V=min(abs(x['saved_V']) for x in sup))),
  dict(id='NE-ZO2num-4', description='Per-cell checks on all 4800 saved endpoint records (Poincare both forms, sign(V)=sign(tau_mid) fraction, min |V|, reproduction of handoff empirical_reanalysis)', certification='aggregation of saved float64 records', data=cells),
  dict(id='NE-ZO2num-5', description='40-digit mpmath re-evaluation of the projected gradient and value at 5 polished iterates', certification='high-precision floating point, not interval', data=mps),
  dict(id='NE-ZO2num-6', description='Envelope normalization ||grad_g Z||^2 = 2 C_OU by finite differences', certification='float64', data=env)],
 artifacts=[dict(name='hessian_patch.diff', encoding='utf-8', content=patch, applies_to='ZO-WP06 endpoint.py sha256 55a7c562cd300b97100767aa1a58ea20c6542ea4c29bf599ef68724e3eb0bf72 (byte-identical to the handoff-embedded copy)')]
  + [art(n) for n in ['endpoint_fixed.py', 'rerun.py', 'analyze_rerun.py', 'mp_check.py', 'envelope_check.py', 'cell_checks.py', 'make_response.py', 'zo2_regression_results.json', 'regression_console.txt', 'tasks_sign_supplement.json']]
  + [art(n, text_ok=False) for n in ['rerun_results.jsonl', 'rerun_comparison.json', 'rerun_sign_supplement.jsonl', 'rerun_sign_supplement_comparison.json']],
 remaining_obstructions=[
  'Energy C is not certified at d=48 by the generic bound (1/mu_ridge = d^4 amplifies the float64 gradient floor); a sharper local curvature certificate (e.g. Newton-Kantorovich with a Lipschitz bound on the soft-min Hessian, Lipschitz constant of order beta^2) or extended precision would be needed if certified energies at d>=32 are required.',
  'The 4721 unrerun saved records are not individually certified; extrapolation from 79 seeds with uniform agreement ~1e-8.',
  'Completion question: this package closes no chain. The nested outer-tail limit still requires the open estimates listed by the proof packages (selected-certificate geometry or combined response bound, moments/rare events, adverse angular drift, location/anchor, outer-A bridge).'],
 recommended_next_questions=[
  'If numerics at d>=48 are reused for energy claims, add a polished corrected-Hessian solve with a local curvature certificate or longdouble/mp gradient, and certify C directly.',
  'Use the corrected solver (with polish and the ||P grad||^2/(2 mu_ridge) certificate recorded per record) for any new ZO2-WP04 endpoint runs.'])

s = json.dumps(resp, indent=1)
open(OUT, 'w').write(s)
# validation
R = json.loads(open(OUT).read())
H = json.load(open(HANDOFF))
rc = H['response_contract']
for f in rc['required_top_level_fields']: assert f in R, f
for a in R['answers']:
    for f in rc['answer_required_fields']: assert f in a, (a['question_id'], f)
    assert a['status'] in rc['allowed_statuses']
for t in R['new_theorems']: assert t['status'] in rc['allowed_statuses']
for c in R['claim_updates']: assert c['status'] in rc['allowed_statuses']
for a in R['artifacts']:
    if a.get('encoding') == 'gzip+base64':
        raw = gzip.decompress(base64.b64decode(a['data'])); assert hashlib.sha256(raw).hexdigest() == a['uncompressed_sha256']
print('OK', OUT, len(s))
