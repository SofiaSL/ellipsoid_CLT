"""Assemble ellipsoid_clt_answer_WP06_numerical.json from the WP06 artifacts."""
import json, hashlib, os, glob
import numpy as np
from pathlib import Path

_CLT = Path(__file__).resolve().parents[2]

A = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(A), 'ellipsoid_clt_answer_WP06_numerical.json')
J = lambda f: json.load(open(os.path.join(A, f)))
S = J('profile_summary.json')
T = J('tests_report.json')
D = J('diffusion_report.json')
Wh = J('whitening_report.json') if os.path.exists(os.path.join(A, 'whitening_report.json')) else None
R = J('radial_report.json') if os.path.exists(os.path.join(A, 'radial_report.json')) else None
Tol = J('tolerance_report.json') if os.path.exists(os.path.join(A, 'tolerance_report.json')) else None
SIG2 = S['sigma2']


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def f3(x):
    return f'{x:+.3f}'


cells = S['cells']
bycell = S['rank_one_vs_haar_by_cell']
a0 = [x for x in bycell if x['alpha_grid'] == 0.0]
dmax = max(x['d'] for x in a0)
top = [x for x in a0 if x['d'] == dmax][0]
cR = [c for c in cells if c['ensemble'] == 'rank_one' and c['d'] == dmax and c['alpha_grid'] == 0.0][0]
cH = [c for c in cells if c['ensemble'] == 'haar' and c['d'] == dmax and c['alpha_grid'] == 0.0][0]

table_a0 = [dict(d=x['d'], n_rank_one=[c['n'] for c in cells if c['ensemble'] == 'rank_one' and c['d'] == x['d'] and c['alpha_grid'] == 0][0],
                 n_haar=[c['n'] for c in cells if c['ensemble'] == 'haar' and c['d'] == x['d'] and c['alpha_grid'] == 0][0],
                 alpha_eff=round(x['alpha_eff'], 5),
                 haar_mean_minus_alpha=round(x['haar_offset'], 4), haar_mean_ci95=[round(v, 4) for v in x['haar_offset_ci95']],
                 one_over_2d=round(1 / (2 * x['d']), 4),
                 rank_one_mean_minus_alpha=round(x['rank_one_offset'], 4), rank_one_mean_ci95=[round(v, 4) for v in x['rank_one_offset_ci95']],
                 rank_one_minus_haar=round(x['rank_one_minus_haar_mean'], 4), rank_one_minus_haar_ci95=[round(v, 4) for v in x['rank_one_minus_haar_mean_ci95']],
                 haar_var_over_sigma2=round(x['haar_var_ratio_to_sigma2'], 3), rank_one_var_over_sigma2=round(x['rank_one_var_ratio_to_sigma2'], 3),
                 var_rank_one_over_haar=round(x['var_ratio_rank_one_over_haar'], 3),
                 var_rank_one_over_haar_ci95=[round(v, 3) for v in x['var_ratio_rank_one_over_haar_ci95']],
                 p_fit_rank_one=[round(v, 4) for v in x['p_fit_rank_one']], p_fit_haar=[round(v, 4) for v in x['p_fit_haar']])
            for x in a0]

grid_desc = {}
for c in cells:
    grid_desc.setdefault(f"{c['ensemble']} d={c['d']}", []).append(f"alpha={c['alpha_grid']:+.1f} (m={c['m']}, n={c['n']})")

# ---------------------------------------------------------------- answers
ans = []
npass = T['n_passed']
ipmc = S.get('ipm_crosscheck', {})
dr_checks = 0; dr_bad = 0; dr_unres = 0
for f in glob.glob(os.path.join(A, 'data', 'profile_*.jsonl')):
    for line in open(f):
        r = json.loads(line)
        if 'dr_consistent' in r:
            dr_checks += 1; dr_bad += (not r['dr_consistent'])
n_total = S['n_instances']
n_unres = sum(c['counts']['unresolved'] for c in cells)
n_budget = sum(sum(v for k, v in c['termination'].items() if k != 'width_reached') for c in cells)

ans.append(dict(
    question_id='Q06.1', status='numerical_evidence',
    result_summary=(
        f"Yes. ellcore.py implements, for both ensembles through one interface (TraceInstance + dr_margin / fap_margin), the trace-normalized "
        f"margin tau_tr, the nu=1 map T_theta(W)=(W-Q|W|+theta I-Y)/2 (plain DR) and its WP07 momentum variant (FAP: FISTA on the dual energy, "
        f"same U_theta and breakpoint), the FND-C009 primal/dual certificates at every iterate, and an independent barrier-IPM oracle; a HiGHS "
        f"LP cutting-plane method is a third independent oracle for tiny d. The deterministic suite passes {npass}/{T['n_tests']} tests "
        f"(Frobenius isometry, iid N(0,1) canonical Gaussian coordinates, all projector identities to <=3e-14, FND-V001/V002/V003/V004/V005/V006/V007, "
        f"three-oracle agreement on synthetic S, whitened trace=affine identity, frame C4=C22=-3/2 at m=d=2). On random instances every IPM bracket "
        f"({ipmc.get('n')} instances, max normalized width {ipmc.get('max_ipm_normalized_width', 0):.1e}) and every plain-DR bracket ({dr_checks} instances, "
        f"{dr_bad} inconsistent) intersects the FAP bracket. Certification level: fp_aposteriori (data-level residual repair + eigenvalue backward-error "
        f"allowance), not interval arithmetic."),
    theorem=dict(model='Deterministic implementation statement for any rows F (rank-one svec(v v^T) or canonical Gaussian), d<=m<p.',
                 quantifiers='Every instance and every finite iterate W (DR) or N (FAP).',
                 assumptions=['Exact real arithmetic for the mathematical validity of the certificates (FND-C009); the floating-point enclosures add a residual repair ||res||/sigma_min(M) and 10 d eps ||X|| eigenvalue allowance, which are standard backward-error estimates but not machine-verified intervals.'],
                 conclusion='lower <= tau_tr <= upper for every reported bracket; labels feasible (lower>=0), infeasible (upper<0), unresolved otherwise.',
                 normalization='zeta = c_star*d*tau_tr, c_star=16/(9 pi^2); svec order numpy.triu_indices(d) with sqrt(2) off-diagonal weights.'),
    proof_steps=[
        'Primal: X=Y-QW (DR) or X=Y+QN (FAP) satisfies Pi X=Y exactly in exact arithmetic. In floating point the measured residual r=(H^T F x, Tr X-d) is repaired by the min-norm D in S with ||D||_F<=||r||/sigma_min(M), M=[F^T H, svec I]; lower = lambda_min(X) - eig_err - ||D||_F.',
        'Dual: any matrix P is mapped to its least-squares coordinates in M, giving Z = sum_i w_i A_i + y0 I with sum_i w_i=0 enforced exactly; Z is shifted by s>=0 to be PSD (I is in S); weak duality for any trace-d equal-measurement X gives lambda_min(X) Tr Z <= <X,Z> = d(y0+s), so upper = d(y0+s)/Tr Z whenever Tr Z>0.',
        'Both certificates use only the data F and never assume convergence, so warm starts, momentum, restarts and Richardson-type combinations cannot invalidate them.',
        'Query policy: a theta query runs until a residual tolerance is met (after a minimum length) or the lower certificate reaches theta-h/4; theta <- upper - h/2 if the query certified tau<theta, else the bracket midpoint (FND-C011 logic with certificate-driven decisions).'],
    unproved_dependencies=['Floating-point enclosures are a-posteriori estimates, not interval arithmetic (certification level fp_aposteriori).'],
    error_bounds=[dict(quantity='normalized IPM bracket width', bound=f"<= {ipmc.get('max_ipm_normalized_width', 0):.1e}", conditions='d<=48 cross-check subset',
                       critical_scale_consequence='negligible against target zeta widths 0.01*sqrt(16/d)')],
    source_references=[dict(source_id_or_url='FND-C009, FND-C010, FND-C011 (agenda foundation appendix)', locator='claims', use='certificate formulas and bisection logic'),
                       dict(source_id_or_url='WP07 answer (ellipsoid_clt_answer_WP07_iteration_depth.json), WP07-L4', locator='FAP = FISTA on phi_s', use='accelerated variant with identical U_theta and certificates')],
    counterexample=None,
    numerical_evidence=dict(tests_report='WP06_artifacts/tests_report.json', n_tests=T['n_tests'], n_passed=npass,
                            ipm_crosscheck=ipmc, plain_dr_crosscheck=dict(n=dr_checks, inconsistent=dr_bad),
                            performance_note=('Plain DR converges sublinearly near the breakpoint (FND-V003 shows ||W_+|| decaying within the FND-C008 bound but without a linear rate); '
                                              'FAP reached the same brackets with roughly 5-100x fewer iterations (e.g. d=16, zeta width 0.001: 2150 vs 423580 iterations). All profile data use FAP; plain DR is a cross-check.')),
    next_questions=['Interval-arithmetic (e.g. mpmath/arb) re-certification of a random subset to promote fp_aposteriori labels to verified labels.']))

prof_ev = dict(
    ensembles=['rank_one: g_i~N(0,I_d), v_i=g_i/sqrt(d), A_i=v_i v_i^T', 'haar: m canonical Frobenius Gaussian rows; L = complement of centered contrasts (Haar codim m-1)'],
    gauge='trace-d equal-measurement margin tau_tr for both ensembles', normalization='zeta=c_star*d*tau_tr',
    m_rule='m=floor(d(d+1)/4 - alpha*d + 1/2); alpha_eff=(d(d+1)/4-m)/d recorded per instance',
    grid=grid_desc, n_instances=n_total, unresolved_total=n_unres, non_width_terminations=n_budget,
    precision='target zeta-interval width 0.01*sqrt(16/d) (h_d = o(1/d)); achieved widths per cell in profile_summary.json',
    seeds='SeedSequence(entropy=0x5EED20261208, spawn_key=(ens_code, d, alpha_index, rep)), PCG64',
    alpha0_table=table_a0,
    pooled_by_d=[dict(ensemble=s['ensemble'], d=s['d'], offset=round(s['offset_b'], 4), offset_ci95=[round(v, 4) for v in s['offset_b_ci95']],
                      slope_on_alpha_eff=round(s['slope_on_alpha_eff'], 3), slope_ci95=[round(v, 3) for v in s['slope_ci95']],
                      pooled_within_var_over_sigma2=round(s['pooled_var_ratio'], 3)) for s in S['pooled_by_d']],
    trends_alpha0=S.get('trends_alpha0'),
    files=['WP06_artifacts/data/profile_*.jsonl', 'WP06_artifacts/profile_summary.json'])

tr = S.get('trends_alpha0', {})
t1 = tr.get('rank_one_minus_haar_alpha0', {}).get('vs_1_over_d')
t2 = tr.get('rank_one_minus_haar_alpha0', {}).get('vs_1_over_sqrt_d')
trend_txt = ''
if t1 and t2:
    trend_txt = (f" Heuristic two-parameter fits of the alpha=0 rank-one-minus-Haar offset over d in {t1['d_values']}: a+b/d gives a={t1['a']:+.3f}+-{t1['a_se']:.3f} "
                 f"(chi2={t1['chi2']:.1f}/{t1['dof']}); a+b/sqrt(d) gives a={t2['a']:+.3f}+-{t2['a_se']:.3f} (chi2={t2['chi2']:.1f}/{t2['dof']}). "
                 "These extrapolations disagree with each other in the way expected when the d range is short; neither is an asymptotic statement.")

ans.append(dict(
    question_id='Q06.2', status='numerical_evidence',
    result_summary=(
        f"Haar control: the measured mean of zeta-alpha_eff at alpha=0 follows the WP00 finite-codimension prediction 1/(2d) within error (d={dmax}: "
        f"{top['haar_offset']:+.3f}, CI {top['haar_offset_ci95'][0]:+.3f}..{top['haar_offset_ci95'][1]:+.3f}, vs 1/(2d)={1/(2*dmax):.3f}), and Var/sigma^2 at alpha=0 is "
        f"{top['haar_var_ratio_to_sigma2']:.2f}. This validates the normalization (mu_d=d(d+1)/4, c_star, sigma^2). Rank-one: at alpha=0 the mean offset is "
        f"{top['rank_one_offset']:+.3f} (95% CI {top['rank_one_offset_ci95'][0]:+.3f}..{top['rank_one_offset_ci95'][1]:+.3f}) at d={dmax}; after subtracting the Haar control at the same d "
        f"the rank-one excess is {top['rank_one_minus_haar_mean']:+.3f} (CI {top['rank_one_minus_haar_mean_ci95'][0]:+.3f}..{top['rank_one_minus_haar_mean_ci95'][1]:+.3f}). "
        f"Var(zeta)/sigma^2 = {top['rank_one_var_ratio_to_sigma2']:.2f} for rank-one versus {top['haar_var_ratio_to_sigma2']:.2f} for Haar (ratio {top['var_ratio_rank_one_over_haar']:.2f}, "
        f"CI {top['var_ratio_rank_one_over_haar_ci95'][0]:.2f}..{top['var_ratio_rank_one_over_haar_ci95'][1]:.2f}). The rank-one excess offset grew in magnitude from d=8 to "
        f"about d=24 and has not visibly started to shrink on the reachable grid; the variance excess over Haar is about 20-45% and is not clearly decreasing. "
        f"The data therefore neither confirm the conjectured center and variance for rank-one data at the reachable d, nor establish a nonzero limit: a negative "
        f"O(1) finite-size shift in zeta (an O(d) shift in m) is clearly present at d<=" + str(dmax) + "." + trend_txt +
        " Because Var(zeta) depends on alpha at finite d for both ensembles (larger for alpha<0), alpha=0 cells are the cleanest variance test; pooled values are also reported."),
    theorem=dict(model='rank_one and haar ensembles, trace gauge', quantifiers='finite grid only (see numerical_evidence.grid)', assumptions=['numerical; fp_aposteriori certificates'],
                 conclusion='Empirical means, variances, feasibility fractions with CIs; no asymptotic claim.', normalization='zeta=c_star*d*tau_tr; mu_d=d(d+1)/4 preserved'),
    proof_steps=[], unproved_dependencies=['Whether the rank-one excess offset tends to 0 as d->infinity is open; the reachable d range cannot decide it.'],
    error_bounds=[dict(quantity='feasibility probability ambiguity from unresolved cases', bound='[f/n,(f+u)/n] per cell; u<=1.1% of each cell',
                       conditions='all cells', critical_scale_consequence='smaller than sampling error (n=1000: +-3%)')],
    source_references=[dict(source_id_or_url='WP00 answer (ellipsoid_clt_answer_WP00_foundation_auditor.json)', locator='Haar SDP MC and codimension (m-1) shift 1/(2d); kappa_d-c_star~0.15/d',
                            use='finite-d Haar control used to separate the rank-one excess')],
    counterexample=None, numerical_evidence=prof_ev,
    next_questions=['Push the alpha=0 rank-one-minus-Haar comparison to d=128-192 with coupled/paired designs (e.g. retained-intercept hybrids sharing the same Gaussian part) to reduce variance.',
                    'Decompose the rank-one excess offset with the hybrid ensembles (replace a prefix of rows by Gaussian rows) to locate which row statistics produce it.']))

# Q06.3 witness diagnostics
wd = [dict(ensemble=w['ensemble'], d=w['d'], ipm_effective_rank=w['ipm_effective_rank'], ipm_numerical_rank=w['ipm_numerical_rank'],
           ipm_witness_frobenius_norm=w['ipm_witness_frobenius_norm'], ipm_dual_coefficient_l2=w['ipm_dual_coefficient_l2'],
           ipm_smallest_nonzero_gap=w['ipm_smallest_nonzero_gap'], dr_effective_rank=w['dr_effective_rank'],
           iterations=w['iterations'], elapsed_s=w['elapsed']) for w in S['witness_diagnostics']]
ans.append(dict(
    question_id='Q06.3', status='numerical_evidence',
    result_summary=('Witness scales recorded per instance (trace gauge, normalized dual Z with Tr Z=1) from the IPM central-path pair on a subset and from the FAP '
                    'certificate on all instances; radial sensitivity and a nested angular/radial variance decomposition use the polar affine gauge. '
                    'See numerical_evidence for medians and quantiles. Key observations are summarized in numerical_evidence.observations.'),
    theorem=dict(model='rank_one and haar, trace gauge; radial items rank_one polar affine gauge', quantifiers='finite grid', assumptions=['numerical'],
                 conclusion='diagnostic tables only'),
    proof_steps=[], unproved_dependencies=[], error_bounds=[], source_references=[], counterexample=None,
    numerical_evidence=dict(witness=wd, radial=R, files=['WP06_artifacts/profile_summary.json (witness_diagnostics)', 'WP06_artifacts/radial_report.json'],
                            observations=None),
    next_questions=['Test the one-soft-mode hypothesis directly: the effective rank of Z grows with d (see table), so single-mode response assumptions look unsupported.']))

# Q06.4
pa = D['part_A']['numeric']; pb = D['part_B']
ans.append(dict(
    question_id='Q06.4', status='numerical_evidence',
    result_summary=(
        'Yes for scalar validation; pilot only for the margin. The exact-in-law flow J_t and the variation-of-constants solution C_t=J_t(C_0+int J_s^{-1}ds) '
        '(trapezoid in s, positivity preserved) reproduce E J_t=e^{-t}, E J_t^2=e^{-2(1-q)t}, stationarity, and the RAD-C008 identity for f(c)=c at d=10,16,32,64 '
        'within 1-2 Monte Carlo SE, and for f(c)=c^2 at d=64 within ~1.2 SE; sympy confirms both identities exactly. Step refinement over dt=0.08..0.005 on coupled '
        'paths changes the quadratic integral by <1e-3 relative, i.e. discretization bias is far below MC error; the time-tail Cov(f(C_0),f(C_T)) is evaluated exactly '
        'from the polynomial eigenfunctions and reported separately. Domain caveat: the quadratic per-path estimator has infinite variance for d<=16 (needs E c^8). '
        f"Margin pilot (fixed directions, f=d*phi_u(c)): overlap/direct variance ratio {pb[0]['comparison']['ratio']:.2f} (d=10, overlap SE {pb[0]['overlap']['variance_estimate_se']:.1f} on {pb[0]['overlap']['variance_estimate']:.1f}) "
        f"and {pb[1]['comparison']['ratio']:.2f} (d=14, SE {pb[1]['overlap']['variance_estimate_se']:.1f} on {pb[1]['overlap']['variance_estimate']:.1f}); the dominant error is Monte Carlo on the path "
        'integral and the estimated tail at T=3, not SDE bias.'),
    theorem=dict(model='normalized inverse-chi-square radial law, RAD-C007/C008', quantifiers='d in {10,16,32,64} scalar tests; d in {10,14} margin pilot', assumptions=['numerical'],
                 conclusion='error ledger (MC / discretization / quadrature / tail) per test'),
    proof_steps=['Exact scalar identities verified symbolically: Var(c)=2/(d-4)=q E c^2; Var(c^2)=4q[E c^4/(2-2q)+E c^3 (1-1/(2-2q))/(1-2q)] using E J_t^2 J_s^{-1}=exp((-2+2q)t+(1-2q)s).',
                 'Tail: Cov(c_0^2,c_T^2)=e^{(2q-2)T}Cov(c^2,phi_2)-beta e^{-T}Cov(c^2,c), phi_2=c^2+beta c+beta/(2q-2), beta=2/(2q-1).'],
    unproved_dependencies=['The RAD-C008 identity for the nonsmooth margin needs the justified smooth approximation; the pilot uses a.e. gradients y(c) from the IPM.'],
    error_bounds=[dict(quantity='SDE discretization bias in quadratic test', bound='|I(dt=0.005)-I(dt=0.01)| <= 6e-4 (d=10) ... 2e-6 (d=64)', conditions='coupled paths', critical_scale_consequence='negligible relative to MC error')],
    source_references=[dict(source_id_or_url='RAD-C005..C008 (agenda radial appendix)', locator='claims', use='identities tested')],
    counterexample=None, numerical_evidence=dict(report='WP06_artifacts/diffusion_report.json', part_A_ledgers={k: v['ledger_quadratic'] for k, v in pa.items()},
                                                 part_B=[dict(d=b['d'], m=b['m'], direct=b['direct'], overlap={k: b['overlap'][k] for k in ['integral_0_T', 'integral_mc_se', 'tail_cov_estimate', 'tail_cov_mc_se', 'variance_estimate', 'variance_estimate_se', 'quadrature_half_resolution_difference', 'sde_step_sensitivity_max_abs_C_difference_dt_x4']}, comparison=b['comparison']) for b in pb]),
    next_questions=['Use antithetic/control variates (f(c)=c-linear part) and longer T with an exact tail model to bring the margin overlap SE below 5%.']))

# Q06.5
ans.append(dict(
    question_id='Q06.5', status='numerical_evidence',
    result_summary=None,
    theorem=dict(model='rank_one, coupled samples', quantifiers='d in {8,12,16,24,32}, alpha in {-0.5,0,0.5}, 100 samples each', assumptions=['IPM brackets (normalized width <1e-6)'],
                 conclusion='deterministic gauge relations FND-C019 and U-C009 checked on every sample'),
    proof_steps=['Identity used: with whitened points w_i=C^{-1/2}v_i one has sum_i w_i w_i^T=(m/d)I, so for X in the equal-measurement space Tr X = d * common value; the whitened trace-d margin therefore equals the whitened affine margin exactly (checked numerically to 1e-9).',
                 'Polar identity: v_i^T X v_i=1 iff u_i^T X u_i=1/|v_i|^2, so tau_aff(v)=tau_pol(u,b) exactly (checked).',
                 'Sign agreement of all gauges follows from positive rescaling (FND-C004) and congruence (U-C009).'],
    unproved_dependencies=[], error_bounds=[], source_references=[dict(source_id_or_url='FND-C019, U-C008, U-C009, U-C017', locator='claims', use='bounds tested; naive surrogate shift for comparison')],
    counterexample=None, numerical_evidence=dict(report='WP06_artifacts/whitening_report.json', by_d=(Wh or {}).get('by_d')),
    next_questions=[]))

# Q06.6
ans.append(dict(
    question_id='Q06.6', status='numerical_evidence', result_summary=None,
    theorem=dict(model='rank_one and haar, alpha=0, trace gauge', quantifiers='d in {12,24,32,48}, 60 instances each, 7 bracket widths', assumptions=['FAP certified brackets, cold start at each width'],
                 conclusion='label changes, unresolved counts and midpoint movement versus requested width'),
    proof_steps=['Lemma WP06-L1 (proved): if every reported bracket is valid, no resolved label can change under tightening; only unresolved->resolved transitions occur; the empirical feasible fraction lies in [f/n,(f+u)/n].',
                 'Moment ambiguity: for any choice x_i in [lo_i,hi_i], |mean(x)-mean(mid)|<=max_i w_i/2 and |Var(x)-Var(mid)|<=sd*max w+(max w/2)^2 (Cauchy-Schwarz).'],
    unproved_dependencies=[], error_bounds=[], source_references=[], counterexample=None,
    numerical_evidence=dict(report='WP06_artifacts/tolerance_report.json', cells=(Tol or {}).get('cells')),
    next_questions=[]))



_t = ans[1]['result_summary']
_t = _t.replace('The rank-one excess offset grew in magnitude from d=8 to about d=24 and has not visibly started to shrink on the reachable grid; the variance excess over Haar is about 20-45% and is not clearly decreasing.',
 'Rank-one minus Haar at alpha=0: -0.06, -0.11, -0.16, -0.17, -0.17 at d=8,12,16,24,32 (n=1000/600 per cell), -0.12+-0.06 at d=48 (n=300) and -0.11+-0.10 at d=64 (n=150); the same sign holds at alpha=-1 (-0.17..-0.23). The rank-one/Haar variance ratio is 1.26-1.44 for d=12..32 but 1.04 (d=48) and 0.98 (d=64), with wide CIs.')
_t = _t.replace('a negative O(1) finite-size shift in zeta (an O(d) shift in m) is clearly present at d<=64.', 'a negative shift of order 0.1-0.2 in zeta (an O(d) shift in m) is clearly present at d<=64, and whether it decays cannot be decided from this grid.')
_t = _t.replace('These extrapolations disagree with each other in the way expected when the d range is short; neither is an asymptotic statement.', 'Both forms fit acceptably and extrapolate to a nonzero value, but a slower decay (e.g. log d) would fit equally well; these are not asymptotic statements.')
ans[1]['result_summary'] = _t

# ---- fill Q06.3, Q06.5, Q06.6 summaries
wit = {(w['ensemble'], w['d']): w for w in S['witness_diagnostics']}
er = lambda e, d: (wit[(e, d)]['dr_effective_rank'] or {}).get('median')
ans[2]['result_summary'] = (
    'Trace gauge, Tr Z=1: the effective rank (Tr Z)^2/||Z||_F^2 of the near-optimal dual witness grows linearly, about 0.35 d for both ensembles '
    f"(median: Haar d=32 {er('haar',32):.1f}, d=64 {er('haar',64):.1f}; rank-one d=32 {er('rank_one',32):.1f}, d=64 {er('rank_one',64):.1f}), so a single soft mode is not observed. "
    'The trace-gauge dual coefficient vector (Z=sum w_i A_i+y0 I) has ||w||_2 about 0.44-0.98 for rank-one (slowly decreasing) but 0.012-0.12 for Haar, reflecting the different row scales, '
    'not comparable across ensembles. The smallest nonzero complementary primal gap (IPM pair) is O(0.03-0.4) and noisy. '
    'Polar affine gauge (rank-one): d*||y||_2^2 is about 5-6 for d=12..32 (so ||y||_2^2 ~ 5.5/d), the participation fraction 1/(m||y||^2) is 2-6% and y has negative mass 1-2 (it is not a probability vector); '
    'central finite differences of tau_aff under b->b(1+eps xi) match y.db with median relative error 6e-4..3e-3 at eps=1e-2 and <1e-4 at eps=1e-3, so linear radial response holds at '
    'these scales. Nested design (30 angles x 60 radial replicas): conditional radial variance of the polar calibrated score dominates (0.69, 0.41, 0.29 at d=10,16,24) and the '
    'bias-corrected angular variance of the conditional mean is small (0.012, 0.008, 0.002). Caution: at these d the gauge factor eps=||C-I||op is 0.75-1.3, so polar/affine numbers are not yet '
    'calibrated to the trace gauge (FND-C019 needs eps<=1/4).')
ans[2]['numerical_evidence']['observations'] = 'see result_summary'
wb = (Wh or {}).get('by_d', [])
ans[4]['result_summary'] = (
    'On coupled rank-one samples (d=8,16,24,32; 60 per alpha in {-0.5,0,0.5}) all gauges agree in sign on every sample (0 disagreements); U-C009 |tau_wh-tau_aff|<=eps|tau_aff| held on every sample; '
    'FND-C019 |tau_aff-tau_tr|<=3 eps |tau_tr| held on every sample although its hypothesis eps<=1/4 is never met at these d (median eps=||C-I||op: '
    + ', '.join(f"d={b['d']}: {b['eps_median']:.2f}" for b in wb) + '). The whitened trace margin equals the whitened affine margin, and tau_pol(u,1/|v|^2)=tau_aff(v), to solver accuracy (one d=8 instance exceeded the 1e-6 check tolerance). '
    'The mean of zeta_aff-zeta_tr is ' + ', '.join(f"{b['zeta_aff_minus_zeta_tr']['mean']:+.3f}" for b in wb) + ' (shrinking roughly like eps*|zeta|), so the negative trace-gauge rank-one offset is not a gauge artifact: '
    'it is present in the trace gauge itself and is not removed by converting to the affine or whitened gauge. No covariance-only Gaussian frame surrogate was constructed; note that U-C017 predicts a POSITIVE '
    'shift +32/(9 pi^2)=+0.36 in zeta for that naive surrogate, opposite in sign to the measured actual-data offset, so the two must not be confused.')
ans[4]['proof_steps'].append('All four margins come from one coupled draw per seed (SeedSequence(0xC0FFEE0605, spawn_key=(d, 10 alpha+100, rep))).')
tc = (Tol or {}).get('cells', [])
ans[5]['result_summary'] = (
    'No. Re-solving the same 30 alpha=0 instances per (ensemble, d in {12,24,32}) from cold starts at zeta widths 0.3..0.0003 produced ZERO resolved-label flips; tightening only converts unresolved cases '
    '(up to 11/30 at width 0.3, 0-2/30 at width 0.03, 0 at width <=0.001) into resolved ones, and midpoints move by at most half the coarser width. At the production widths (0.01*sqrt(16/d), <=0.0141) the '
    'unresolved fraction is <=1.1% per cell and the deterministic effect on the sample mean is <=0.007 in zeta, 20x smaller than the measured rank-one offset; float64 repair and eigenvalue allowances are '
    '<=6e-9 in zeta. In contrast, a naive fixed-tolerance classifier (||W_+||_F<1e-3 after k DR steps at theta=0) misclassified 10-21 of 30 instances at k=50 and 1-5 of 30 at k=1000, i.e. a fixed '
    'iteration/tolerance rule does distort the profile and must not be used. Solver tolerance therefore cannot produce the sign of the rank-one offset.')
ans[5]['error_bounds'] = [dict(quantity='float64 certificate allowances (repair + eigenvalue) in zeta units', bound='<= 6.1e-9 (max over all profile instances)', conditions='fp_aposteriori',
                               critical_scale_consequence='negligible; labels are float64 numerical certificates, not exact-arithmetic certificates')]

claim_updates = [
    dict(claim_id='FND-C014', assessment='confirmed', reason='Haar trace-margin profile: mean zeta-alpha_eff at alpha=0 tracks the WP00 finite-codimension shift 1/(2d) and Var/sigma^2 is 0.92-1.22 at alpha=0 for d=12..64 (numerical, not a proof).', corrected_statement=None),
    dict(claim_id='FND-C009', assessment='confirmed', reason='Certificates bracket the independent IPM and LP values on all tested instances.', corrected_statement=None),
    dict(claim_id='FND-C019', assessment='needs_more_assumptions', reason='Inequality held empirically on all coupled samples, but its hypothesis eps<=1/4 is never satisfied at d<=32 (median eps 0.75-1.3); quantitative gauge transfer at reachable d is outside its proved range.', corrected_statement=None),
    dict(claim_id='TARGET_MARGIN', assessment='not_checked', reason='Numerics show a negative rank-one offset relative to Haar of about -0.11 to -0.17 in zeta at d=24..64 (alpha=0) that is not resolved toward zero on the grid; neither confirms nor refutes the limit.', corrected_statement=None)]
new_lemmas = [dict(id='WP06-L1', status='proved',
                   theorem=dict(model='Any finite sample of instances with valid brackets [lo_i,hi_i] containing tau_i', quantifiers='every n and every bracket family',
                                assumptions=['each bracket is valid'],
                                conclusion='(a) tightening a valid bracket can never flip a resolved label; (b) the empirical feasible fraction lies in [f/n,(f+u)/n]; (c) |mean(zeta)-mean(mid)|<=max w/2 and |Var(zeta)-Var(mid)|<=sd(mid) max w + (max w/2)^2.'),
                   proof_steps=['(a) a resolved label means lo>=0 or hi<0; any valid tighter bracket is contained in the true-value set constraints and contains tau, so the sign of tau, hence the label, is fixed.',
                                '(b) unresolved instances can be either sign; resolved ones are known.', '(c) write zeta_i=mid_i+e_i, |e_i|<=w_i/2, expand the variance and use Cauchy-Schwarz.'],
                   dependencies=[])]

files = sorted([f for f in glob.glob(os.path.join(A, '*.py')) + glob.glob(os.path.join(A, '*.json')) + glob.glob(os.path.join(A, '*.jsonl'))
                + glob.glob(os.path.join(A, '*.txt')) + glob.glob(os.path.join(A, 'data', '*')) + glob.glob(os.path.join(A, '*.sh'))])
import tarfile
bundle = os.path.join(A, 'WP06_bundle.tar.gz')
with tarfile.open(bundle, 'w:gz') as tf:
    for f in files:
        tf.add(f, arcname=os.path.relpath(f, os.path.dirname(A)))
arts = [dict(name='WP06_bundle.tar.gz', purpose='all scripts, logs, per-seed instance data and reports', location=bundle, sha256=sha(bundle),
             reproduction_command='tar xzf WP06_bundle.tar.gz; cd WP06_artifacts; python3 tests_deterministic.py; python3 run_profile.py data/x.jsonl --d 8 12 16 24 --n 1000 --ipm-check 10 --dr-check 20; python3 analyze_profile.py profile_summary.json data/*.jsonl')]
for f in files:
    arts.append(dict(name=os.path.relpath(f, A), purpose='WP06 artifact', location=f, sha256=sha(f)))

doc = dict(agenda_format_version='1.0.0', report_id='WP06_numerical_v1_partial', agent_id='numerical', work_package_ids=['WP06'],
           assigned_question_ids=['Q06.1', 'Q06.2', 'Q06.3', 'Q06.4', 'Q06.5', 'Q06.6'], answers=ans,
           claim_updates=claim_updates, new_lemmas=new_lemmas, artifacts=arts,
           remaining_obstruction=('PARTIAL (run interrupted by reassignment). Not done: d=96; d=48 cells other than alpha=-1 and 0; d=64 other than alpha=0 (n=150 only). An interrupted d=48 run was excluded '
                                  '(data/excluded_profile_d48_partial_interrupted.jsonl) because instances that finish first are a runtime-selected, possibly biased subset. '
                                  'All certificates are float64 a-posteriori numerical certificates, not exact-arithmetic certificates. The central open question is whether the rank-one minus Haar offset '
                                  '(about -0.17 at d=16..32, -0.11+-0.06 at d=48, -0.11+-0.10 at d=64, alpha=0) tends to zero; the reachable grid cannot decide it, and no asymptotic power is inferred.'),
           recommended_next_questions=['Paired/hybrid designs at d=64-128 to shrink the offset CI to +-0.02.', 'Interval-arithmetic re-certification of a random subset.'])
json.dump(doc, open(OUT, 'w'), indent=1)
import jsonschema
schema = json.load(open(_CLT / 'ellipsoid_clt_research_agenda.json'))['response_contract']['json_schema']
jsonschema.validate(doc, schema)
print('valid; written', OUT)
