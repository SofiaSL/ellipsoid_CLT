"""Build ellipsoid_zo_response_ZO-WP06.json"""
import json, os, glob, gzip, base64, hashlib, math
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
W = os.path.dirname(os.path.abspath(__file__))
OUTP = str(_CLT / 'ellipsoid_clt_answers/zo/ellipsoid_zo_response_ZO-WP06.json')
A = json.load(open(W + '/zo_analysis.json'))


def embed(path, sub):
    b = open(path, 'rb').read()
    return dict(name=os.path.basename(path), path=sub, uncompressed_sha256=hashlib.sha256(b).hexdigest(), uncompressed_bytes=len(b),
                encoding='gzip+base64', data=base64.b64encode(gzip.compress(b, 9)).decode())


arts = [dict(name='extractor', path='extract.py', encoding='plain', content=(
    "import json,gzip,base64,hashlib,pathlib\nj=json.load(open('ellipsoid_zo_response_ZO-WP06.json'))\n"
    "for a in j['artifacts']:\n if a.get('encoding')=='gzip+base64':\n  b=gzip.decompress(base64.b64decode(a['data'])); assert hashlib.sha256(b).hexdigest()==a['uncompressed_sha256']\n"
    "  p=pathlib.Path('zo_wp06_extracted')/a['path']; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(b)\n"),
    purpose='extract and hash-check all embedded artifacts; then run: python3 analyze_zo.py (needs the CC-WP01 and WP01 raw files only for the cross-source tables in Q03)')]
for f in ['ellcore.py', 'hazard_study.py', 'endpoint.py', 'prefix_threshold.py', 'analyze_zo.py', 'make_zo_response.py', 'zo_analysis.json']:
    arts.append(embed(W + '/' + f, f))
for f in sorted(glob.glob(W + '/runs/*')):
    if os.path.isfile(f):
        arts.append(embed(f, 'runs/' + os.path.basename(f)))

hz = A['Q01_hazard']; ep = A['Q02_endpoint']; tl = A['Q03_tails']; tw = A['Q04_two_term']
FLOAT = 'float64 numerical certificates (FAP brackets with a-posteriori FND-C009 bounds); no exact or interval arithmetic'


def ans(qid, status, summary, statement, defs, quant, assum, proof, unproved, errb, numev, refs):
    return dict(question_id=qid, status=status, result_summary=summary, precise_statement=statement, definitions_and_units=defs,
                quantifiers=quant, assumptions=assum, proof=proof, unproved_dependencies=unproved, error_bounds=errb,
                counterexample=None, numerical_evidence=numev, source_references=refs)


def hrow(h):
    r = h['ratio_dDelta_over_p']
    rs = (f"{r:+.2f} [{h['ratio_ci95_cluster'][0]:+.2f},{h['ratio_ci95_cluster'][1]:+.2f}]" if r is not None else 'n/e')
    return f"d={h['d']} th={h['theta']:.1f} a={h['alpha']:+.1f}: {rs}"


answers = []
answers.append(ans('ZO-WP06-Q01', 'empirical', None,
    'Finite-d estimates (d in {12,16,24,32}) of R_theta(m)=d*Delta_theta(m)/p_theta(m) at m=floor(mu_d-alpha d+1/2), theta in {0,1/2,1}, alpha in {-1/2,0,1/2} (alpha=0 only at d=32). Diagnostics only; no asymptotic claim.',
    'Delta_theta(m)=E[1{cavity of m-1 nu_theta rows feasible}(h_H-h_R)], p_theta(m)=q_theta(m-1)-q_theta(m)=E[1{cav feasible}((1-theta)h_H+theta h_R)]; h_H,h_R are kill probabilities of one fresh H or Q=(gg^T-I)/sqrt2 row; sign: Delta<0 means Q rows kill more, i.e. q_theta decreases in theta (partial_theta q_theta(m)=m Delta_theta(m), ZO-L02).',
    'Each cell: C independent cavities (ids 0..C-1), K=8 fresh H and K=8 fresh Q rows per feasible cavity. Unbiased per-cavity estimates a_c, b_c; ratio of means.',
    ['FAP sign certificates are float64 numerical labels', 'fresh rows are independent of the cavity and of each other'],
    ['E a_c=Delta and E b_c=p because, conditional on the cavity, kH/K and kQ/K are unbiased for h_H and h_R.',
     'Clustered errors: nonparametric bootstrap over cavities (2000 resamples) of the pair (mean a, mean b) and of the ratio.',
     'Small-denominator rule (predeclared): ratio reported only if the 95% lower bound of p is >0 and >=30 kills were observed; otherwise not_estimable.',
     'Unresolved solves: interval over both assignments (Delta_interval_over_unresolved, p_interval_over_unresolved).'],
    ['Whether sup over theta and the critical band of |d Delta/p| stays bounded as d->infinity (ZO-L03 hypothesis) is open; finite d cannot decide it.'],
    [dict(quantity='label certification', bound=FLOAT, conditions='all cells', critical_scale_consequence='unresolved solves are counted explicitly')],
    dict(cells=hz, plan='runs/plan_Q01.json', raw='runs/hazard_*.jsonl'),
    [dict(source='ZO-L02, ZO-L03, ZO-C12 (review)', use='definitions and the local-band target')]))
answers.append(ans('ZO-WP06-Q02', 'empirical', None,
    'Finite-d nested-design estimates of E C, Var Z and their radial/angular decomposition for the regularized actual endpoint at ONE regularization beta=d^2, lam=1, mu=d^-4.',
    'Z=kappa d V, C=(kappa d)^2 sum_i y_i^2 ||X g_i||^2, y_i=<Q_i,X>+z (lam=1), Q_i=(g_i g_i^T-I)/sqrt2, kappa=16/(9 pi^2). Radial = r_i=||g_i|| redrawn with directions u_i fixed; angular = between-direction variance of the conditional mean, bias-corrected by within/n_radial.',
    'Per (d,alpha): n_angles x n_radial instances; alpha in {-1,0,1} for d<=32, alpha=0 at d=48.',
    ['Newton optimum of a smooth strictly concave problem, decrement^2<1e-15 relative; float64'],
    ['Exact identity used for the check: Gaussian Poincare gives Var(Z)<=E C for the regularized endpoint (ZO-L05); the measured ratio Var Z/E C is reported per cell.',
     'Value bridge: d|V-tau| with tau from the certified hard margin on the same rows.'],
    ['Uniform-in-d bound on E C at alpha=+-A (ZO-L05 energy target) is open.'],
    [dict(quantity='solver', bound='Newton decrement^2 < 1e-15 |F|; converged counts per cell', conditions='float64', critical_scale_consequence='none observed')],
    dict(cells=ep, plan='runs/plan_Q02_Q03.json', raw='runs/endpoint_*.jsonl'),
    [dict(source='ZO-L05, ZO-L06, model_and_units.regularized_endpoint', use='definitions')]))
answers.append(ans('ZO-WP06-Q03', 'empirical', None,
    'Finite-d quantiles (0.5..0.99) and moments (k=1,2,4) of |N-mu_d|/d for R and H, new predeclared ZO-WP06 cells plus re-aggregated earlier independent sources (listed separately, never pooled across seeds silently).',
    'N = largest feasible prefix of one iid stream (common-level, trace gauge); mu_d=d(d+1)/4; |N-mu_d|/d.',
    'Sources: ZO-WP06 (new master 0x20AE0603), CC-WP01, handoff, WP01; per-source bootstrap CIs.',
    [FLOAT, 'threshold_bracket_collapsed=true means the float64 bisection bracket collapsed to one integer; it is NOT exact arithmetic'],
    ['Moments/quantiles: plain empirical estimators; CIs by 2000 bootstrap resamples within a source cell.'],
    ['Tightness of (N_R-mu_d)/d is the open primary goal; finite-d stability of tails is consistent with but cannot prove it.'],
    [], dict(rows=tl, plan='runs/plan_Q02_Q03.json'), [dict(source='ZO-L01', use='tightness equivalence')]))
answers.append(ans('ZO-WP06-Q04', 'empirical', None,
    'Reproduction of the review two-term sensitivity fit b_N(d)=b_inf+c/sqrt d+e/d (b_inf fixed at 0 and -1/4), plus the same fit after adding the new ZO-WP06 threshold cells. Threshold means only.',
    'b_N(d)=(mean N_R-mu_d-1/2)/d with the EXACT identity E N_H=mu_d+1/2 (CC-C003); no fixed-m margin mean and no alpha+1/(2d) calibration.',
    'd>=16 rows as in the review; inverse-variance pooling of independent sources per d.',
    ['sampling SEs treated as known'], ['Weighted least squares with columns d^-1/2, d^-1; chi-square = weighted residual sum.'],
    [], [], dict(**tw), [dict(source='review empirical_reanalysis.two_term_sensitivity', use='inputs and reference results')]))


import numpy as np
# ---------- Q01 derived diagnostics
def cell(d, th, al):
    for h in hz:
        if h['d'] == d and abs(h['theta'] - th) < 1e-9 and abs(h['alpha'] - al) < 1e-9: return h
slopes = {}
for th, al in [(0.0, 0.0), (0.0, 0.5), (0.0, -0.5), (1.0, 0.0)]:
    D, Y, S = [], [], []
    for d in (12, 16, 24, 32):
        h = cell(d, th, al)
        if h and h['ratio_dDelta_over_p'] is not None and h['ratio_dDelta_over_p'] != 0 and h['ratio_ci95_cluster'][0] * h['ratio_ci95_cluster'][1] > 0:
            r = abs(h['ratio_dDelta_over_p']); se = (h['ratio_ci95_cluster'][1] - h['ratio_ci95_cluster'][0]) / 3.92 / r
            D.append(math.log(d)); Y.append(math.log(r)); S.append(se)
    if len(D) >= 3:
        D, Y, S = map(np.array, (D, Y, S)); w = 1 / S ** 2
        X = np.column_stack([np.ones_like(D), D]); Aw = X.T @ (w[:, None] * X); co = np.linalg.solve(Aw, X.T @ (w * Y)); cv = np.linalg.inv(Aw)
        slopes[f'theta={th},alpha={al}'] = dict(d_used=[int(round(math.exp(x))) for x in D], loglog_slope=float(co[1]), slope_se=float(math.sqrt(cv[1, 1])),
                                                 note='weighted fit of log|d Delta/p| on log d using only cells whose CI excludes 0; delta-method SEs; exploratory')
integ = []
for d in (12, 16, 24, 32):
    hs = [cell(d, th, 0.0) for th in (0.0, 0.5, 1.0)]
    if all(h and h['ratio_dDelta_over_p'] is not None for h in hs):
        R = [h['ratio_dDelta_over_p'] for h in hs]
        simpson = (R[0] + 4 * R[1] + R[2]) / 6
        integ.append(dict(d=d, R_theta0=R[0], R_theta05=R[1], R_theta1=R[2], simpson_integral=simpson,
                          heuristic_b_from_hazard=(d + 1) / (4 * d) * simpson))
SUM1 = ('Yes, measured at every predeclared cell. d*Delta/p at alpha=0: ' + '; '.join(
    f"d={d}: theta=0 {cell(d,0,0)['ratio_dDelta_over_p']:+.2f} [{cell(d,0,0)['ratio_ci95_cluster'][0]:+.2f},{cell(d,0,0)['ratio_ci95_cluster'][1]:+.2f}], "
    f"theta=1/2 {cell(d,.5,0)['ratio_dDelta_over_p']:+.2f} [{cell(d,.5,0)['ratio_ci95_cluster'][0]:+.2f},{cell(d,.5,0)['ratio_ci95_cluster'][1]:+.2f}], "
    f"theta=1 {cell(d,1,0)['ratio_dDelta_over_p']:+.2f} [{cell(d,1,0)['ratio_ci95_cluster'][0]:+.2f},{cell(d,1,0)['ratio_ci95_cluster'][1]:+.2f}]" for d in (12, 16, 24, 32)) +
    '. Main diagnostic finding: the signed hazard changes sign along theta (negative near the Haar end, positive at the rank-one end). At the Haar end theta=0 and alpha=0 its magnitude grows with d on this grid; at alpha=+1/2 the level is already 8-10 and the growth is not significant '
    f"(log-log slope {slopes.get('theta=0.0,alpha=0.0',{}).get('loglog_slope',float('nan')):.2f}+-{slopes.get('theta=0.0,alpha=0.0',{}).get('slope_se',float('nan')):.2f} at alpha=0, "
    f"{slopes.get('theta=0.0,alpha=0.5',{}).get('loglog_slope',float('nan')):.2f}+-{slopes.get('theta=0.0,alpha=0.5',{}).get('slope_se',float('nan')):.2f} at alpha=+1/2). "
    'If this persisted, a theta-pointwise bound |Delta_theta|<=c(theta) p_theta/d with d-independent c (ZO-L03) would fail near theta=0 although the theta-integrated signed effect stays O(1): '
    'Simpson integrals over theta at alpha=0 give heuristic shifts ' + ', '.join(f"d={x['d']}: {x['heuristic_b_from_hazard']:+.2f}" for x in integ) +
    ' (heuristic: band average replaced by alpha=0, three-point quadrature), the same order as the measured threshold shifts b_N about -0.12..-0.16. This is a finite-d diagnostic, not an asymptotic disproof (ZO-C08); '
    'the relative hazard (h_R-h_H)/h at theta=0 is about 0.2-0.26 and decays only slowly on d=12..32. q_theta(m-1) itself is non-monotone in theta (e.g. d=12, alpha=0: 0.653, 0.468, 0.544 at theta=0,1/2,1). '
    'Small denominators: every cell met the predeclared rule (p lower CI>0 and >=241 kills); unresolved solves: ' + str(sum(h['unresolved_fresh_solves'] for h in hz)) +
    f" fresh solves and {sum(h['unresolved_cavities'] for h in hz)} cavities over all cells, propagated as intervals.")
answers[0]['result_summary'] = SUM1
answers[0]['numerical_evidence'].update(loglog_slopes=slopes, theta_integrals_alpha0=integ)

# ---------- Q02
def e(d, al):
    for x in ep:
        if x['d'] == d and abs(x['alpha'] - al) < 1e-9: return x
rows2 = [f"d={x['d']} a={x['alpha']:+.0f}: E C={x['C']['mean']:.3f} [{x['C']['mean_ci95'][0]:.3f},{x['C']['mean_ci95'][1]:.3f}], Var Z={x['Z']['total_var']:.3f}, "
         f"C radial/angular var {x['C']['radial_within_var']:.3g}/{x['C']['angular_between_var_bias_corrected']:.3g}, Z radial/angular var {x['Z']['radial_within_var']:.3f}/{x['Z']['angular_between_var_bias_corrected']:.3f}, E Z={x['Z']['mean']:+.3f}"
         for x in ep]
answers[1]['result_summary'] = ('Yes at one regularization (beta=d^2, lam=1, mu=d^-4) for all d. ' + '; '.join(rows2) +
    '. Observations (finite-d diagnostics): E C is O(1) and does not grow on d=12..48 at alpha=0; it is larger on the infeasible side (alpha=-1) than the feasible side (alpha=+1), as expected for a residual-weighted energy. '
    'Poincare Var Z<=E C holds in every cell (ratio Var Z/E C reported, typically 0.1-0.2, so the Poincare bound is loose). For Z the radial (within-direction) variance dominates and the bias-corrected angular variance of the conditional mean is small; '
    'for C both components are reported, the radial part again dominating, with heavy right tails at alpha=-1 (q99/max listed). E Z moves with alpha with slope about 0.9-1 per unit alpha, supplying the location separation used by ZO-L05 at these d. '
    'All solves converged (Newton decrement criterion); d|V-tau| median ' + ', '.join(f"d={x['d']} a={x['alpha']:+.0f}: {x['value_bridge_d_abs_V_minus_tau']['median']:.3f}" for x in ep if x['alpha'] == 0.0) + ' at alpha=0 (value bridge); sign(V)=sign(tau) in 98-100% of instances per cell (disagreements occur only where |tau| is tiny).')

# ---------- Q03
def t(src, ens, d):
    for x in tl:
        if x['source'] == src and x['ensemble'] == ens and x['d'] == d: return x
new = [x for x in tl if x['source'] == 'ZO-WP06']
answers[2]['result_summary'] = ('Yes. New predeclared cells (ZO-WP06): ' + '; '.join(
    f"{x['ensemble']} d={x['d']} n={x['n']}: q0.9={x['q0.9'][0]:.3f} [{x['q0.9'][1]:.3f},{x['q0.9'][2]:.3f}], q0.99={x['q0.99'][0]:.3f}, E|.|={x['E_abs^1'][0]:.3f}, E|.|^2={x['E_abs^2'][0]:.3f}, E|.|^4={x['E_abs^4'][0]:.4f}, P(>1)={x['P(>1.0)'][0]:.3f}, max={x['max']:.3f}"
    for x in new) + '. Across all sources (table in numerical_evidence) the rank-one normalized absolute deviations are slightly larger than Haar at d=12..32 (E|.| ~0.37-0.39 vs 0.30-0.33; q0.99 ~1.25-1.33 vs ~0.94-1.17) '
    'and show no growth from d=24 to d=96: E|.| is 0.32-0.36 at d=48-64 and the 0.99-quantile stays near 1.0-1.3. No observed |N_R-mu_d|/d exceeds 2.0 in any cell. Two of 2100 new thresholds have a two-point bracket (N in {150,151} for R d=24 rep 277; {254,255} for H d=32 rep 21); '
    'their effect is reported as ambiguity bounds. All labels are float64; "threshold_bracket_collapsed" replaces the old misleading "exact" field. These finite-d tails are consistent with, but cannot establish, O_P(1) tightness.')

# ---------- Q04
uf = tw['updated_fits']
answers[3]['result_summary'] = ('Reproduced exactly: running the review code on its input rows gives chi^2=1.68131 (b_inf=0) and 5.17440 (b_inf=-1/4) with c,e equal to the review values to 3e-14; an independent re-implementation agrees. '
    'Adding the new ZO-WP06 thresholds (R at d=24, 32, 48; threshold means calibrated only by the exact E N_H=mu_d+1/2) gives the updated pooled rows ' +
    ', '.join(f"d={r['d']}: {r['b_N']:+.3f}+-{r['SE']:.3f}" for r in tw['updated_rows']) +
    f". Two-term fits: b_inf=0 chi^2={uf[0]['chi_square']:.2f}/{uf[0]['dof']}, b_inf=-1/4 chi^2={uf[1]['chi_square']:.2f}/{uf[1]['dof']}; one-term (c/sqrt d only): b_inf=0 chi^2={uf[2]['chi_square']:.2f}/{uf[2]['dof']}, b_inf=-1/4 chi^2={uf[3]['chi_square']:.2f}/{uf[3]['dof']}. "
    'These are conditional goodness-of-fit diagnostics within an assumed correction family, not probabilities that a center is correct; with two free correction terms neither center is excluded. '
    'No fixed-m margin mean and no alpha+1/(2d) Haar margin calibration enters these numbers (ZO-C09).')

claim_updates = [
    dict(claim_id='ZO-C10', assessment='confirmed and applied', reason='New threshold records use threshold_bracket_collapsed and an explicit float64 certification string; CC-WP01 statements of -0.13..-0.15 at all larger d are superseded by the per-d values (d=48 -0.140, d=64 -0.090, d=96 -0.068 from CC-WP01; ZO-WP06 adds d=24,32,48).'),
    dict(claim_id='CC-WP01 Q01.2-Q01.6 wording', assessment='corrected', reason='exact=true meant a collapsed float64 bisection bracket, not exact arithmetic; the stale summary "-0.13 to -0.15 at all d" is withdrawn.'),
    dict(claim_id='ZO-L03 hypothesis (local relative hazard)', assessment='finite-d diagnostic against a d-independent c(theta) near theta=0', reason='|d Delta/p| at theta=0 grows from about 3 to 6.5 between d=12 and 32 (alpha=0) and from 8.4 to 9.9 at alpha=+1/2 (d=12..24); not an asymptotic disproof. The aggregate ZO-L02 budget can still be O(d) only if this growth stops; signed cancellation across theta is visible.'),
    dict(claim_id='ZO-L05 energy target', assessment='finite-d support', reason='E C=O(1) on d=12..48 at alpha in {-1,0,1} (one regularization); Var Z<=E C in every cell.')]
remaining = ['Asymptotic boundedness of d*Delta_theta/p_theta near theta=0 (ZO-L03) is in tension with the finite-d trend at alpha=0 but not disproved; the narrowest remaining target compatible with the data is the theta-integrated signed budget of ZO-L02 or a theta-weighted local bound with c(theta) allowed to grow slowly in d.',
             'No uniform-in-d bound on E C at alpha=+-A; the measured O(1) values are finite-d only.',
             'All large-d labels are float64 numerical certificates.']
recq = ['Measure d*Delta_theta/p_theta on a finer theta grid near 0 (theta in {0, 0.05, 0.1, 0.2}) at d=48-64 to see whether the growth is confined to an O(1/d^a) neighbourhood of theta=0 (integrable c(theta) with d-dependent profile).',
        'Joint estimate of the ZO-L02 budget integral_0^1 sum_m m|Delta_theta(m)| at d=16..48 over the full critical band.',
        'Endpoint energy at alpha=+-2,+-3 and d=48-64 to test the uniform-in-A part of ZO-L05.']

doc = dict(schema_version='ellipsoid-zero-one-response/1.0', agent_id='numerical (ZO-WP06)', work_package_ids=['ZO-WP06'], answers=answers,
           claim_updates=claim_updates, artifacts=arts, remaining_obstructions=remaining, recommended_next_questions=recq)
req = ['schema_version','agent_id','work_package_ids','answers','claim_updates','artifacts','remaining_obstructions','recommended_next_questions']
assert all(k in doc for k in req)
fields = ['question_id','status','result_summary','precise_statement','definitions_and_units','quantifiers','assumptions','proof','unproved_dependencies','error_bounds','counterexample','numerical_evidence','source_references']
for a in answers:
    assert all(f in a for f in fields) and a['status'] in ['proved','conditional_result','disproved_with_exact_counterexample','empirical','blocked','not_attempted'] and a['result_summary']
json.dump(doc, open(OUTP, 'w'), indent=1)
print('written', OUTP, os.path.getsize(OUTP))
