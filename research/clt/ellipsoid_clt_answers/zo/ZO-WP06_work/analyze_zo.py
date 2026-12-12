"""Aggregation for ZO-WP06 Q01-Q04 from raw records -> zo_analysis.json (all numbers float64)."""
import json, glob, math, os
from collections import defaultdict
import numpy as np
from scipy import stats
from scipy.stats import chi2
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]

W = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(20261208)
BOOT = 2000
OUT = {}


def load(pattern):
    R = []
    for f in sorted(glob.glob(pattern)):
        R += [json.loads(l) for l in open(f)]
    return R


# ------------------------------------------------------------------ Q01 hazard
hz = []
cells = defaultdict(list)
for r in load(W + '/runs/hazard_*.jsonl'):
    cells[(r['d'], r['theta'], r['alpha'])].append(r)
for (d, th, al), R in sorted(cells.items()):
    R.sort(key=lambda r: r['cavity'])
    n = len(R)
    a_lo, a_hi, b_lo, b_hi, feas = [], [], [], [], []
    unres_cav = unres_fresh = 0
    kills = 0
    for r in R:
        f = r['cav_feasible']
        if f is None:
            unres_cav += 1
            a_lo.append(-1.0); a_hi.append(1.0); b_lo.append(0.0); b_hi.append(1.0); feas.append(np.nan); continue
        feas.append(float(f))
        if f == 0:
            a_lo.append(0.0); a_hi.append(0.0); b_lo.append(0.0); b_hi.append(0.0); continue
        K = r['K']
        H = r['fresh_H_feasible']; Q = r['fresh_R_feasible']
        uH = sum(x is None for x in H); uQ = sum(x is None for x in Q)
        unres_fresh += uH + uQ
        kH = sum(x == 0 for x in H); kQ = sum(x == 0 for x in Q)
        kills += kH + kQ
        # interval over assignments of unresolved fresh solves
        a_lo.append((kH - (kQ + uQ)) / K); a_hi.append((kH + uH - kQ) / K)
        b_lo.append(((1 - th) * kH + th * kQ) / K); b_hi.append(((1 - th) * (kH + uH) + th * (kQ + uQ)) / K)
    a_lo, a_hi, b_lo, b_hi = map(np.array, (a_lo, a_hi, b_lo, b_hi))
    a = 0.5 * (a_lo + a_hi); b = 0.5 * (b_lo + b_hi)
    idx = rng.integers(0, n, (BOOT, n))
    Am, Bm = a[idx].mean(1), b[idx].mean(1)
    Dl, Pl = a.mean(), b.mean()
    rec = dict(d=d, theta=th, alpha=al, m=R[0]['m'], n_cavities=n, K=R[0]['K'], unresolved_cavities=unres_cav, unresolved_fresh_solves=unres_fresh,
               total_kills_observed=int(kills), q_cavity=float(np.nanmean(feas)),
               Delta=float(Dl), Delta_interval_over_unresolved=[float(a_lo.mean()), float(a_hi.mean())],
               Delta_ci95_cluster=[float(np.percentile(Am, 2.5)), float(np.percentile(Am, 97.5))],
               p=float(Pl), p_interval_over_unresolved=[float(b_lo.mean()), float(b_hi.mean())],
               p_ci95_cluster=[float(np.percentile(Bm, 2.5)), float(np.percentile(Bm, 97.5))])
    ok = rec['p_ci95_cluster'][0] > 0 and kills >= 30
    if ok:
        rat = d * Am / Bm
        rec.update(ratio_dDelta_over_p=float(d * Dl / Pl), ratio_ci95_cluster=[float(np.percentile(rat, 2.5)), float(np.percentile(rat, 97.5))],
                   ratio_status='estimable')
    else:
        rec.update(ratio_dDelta_over_p=None, ratio_ci95_cluster=None, ratio_status='not_estimable (small denominator rule)')
    hz.append(rec)
OUT['Q01_hazard'] = hz

# ------------------------------------------------------------------ Q02 endpoint
ep = []
cells = defaultdict(list)
for r in load(W + '/runs/endpoint_*.jsonl'):
    cells[(r['d'], r['alpha'])].append(r)
for (d, al), R in sorted(cells.items()):
    n = len(R)
    conv = sum(r.get('converged', False) for r in R)
    byA = defaultdict(list)
    for r in R:
        byA[r['angle']].append(r)
    angles = sorted(byA)
    nR = min(len(v) for v in byA.values())

    def decomp(key):
        M = np.array([[x[key] for x in sorted(byA[a], key=lambda t: t['radial'])][:nR] for a in angles])
        within = M.var(axis=1, ddof=1).mean()
        between = M.mean(1).var(ddof=1) - within / nR
        tot = M.reshape(-1).var(ddof=1)
        bs = []
        for _ in range(BOOT):
            S = M[rng.integers(0, len(angles), len(angles))]
            w = S.var(axis=1, ddof=1).mean(); bs.append((w, S.mean(1).var(ddof=1) - w / nR, S.mean()))
        bs = np.array(bs)
        return dict(mean=float(M.mean()), mean_ci95=[float(np.percentile(bs[:, 2], 2.5)), float(np.percentile(bs[:, 2], 97.5))],
                    total_var=float(tot), radial_within_var=float(within),
                    radial_within_var_ci95=[float(np.percentile(bs[:, 0], 2.5)), float(np.percentile(bs[:, 0], 97.5))],
                    angular_between_var_bias_corrected=float(between),
                    angular_between_var_ci95=[float(np.percentile(bs[:, 1], 2.5)), float(np.percentile(bs[:, 1], 97.5))],
                    q99=float(np.quantile(M, 0.99)), max=float(M.max()))
    C = decomp('C'); Z = decomp('Z')
    ep.append(dict(d=d, alpha=al, n=n, n_angles=len(angles), n_radial=nR, converged=int(conv),
                   regularization=R[0]['regularization'], C=C, Z=Z,
                   poincare_check_VarZ_le_EC=bool(Z['total_var'] <= C['mean']),
                   ratio_VarZ_over_EC=float(Z['total_var'] / C['mean']),
                   d2_y_l2sq_median=float(np.median([d * d * r['y_l2sq'] for r in R])),
                   value_bridge_d_abs_V_minus_tau=dict(median=float(np.median([abs(r['d_times_V_minus_tau']) for r in R])),
                                                       max=float(max(abs(r['d_times_V_minus_tau']) for r in R))),
                   sign_agreement_V_tau=float(np.mean([np.sign(r['V']) == np.sign(0.5 * sum(r['tau_bracket'])) for r in R]))))
OUT['Q02_endpoint'] = ep

# ------------------------------------------------------------------ Q03 |N-mu|/d tails
Nsets = defaultdict(list)
for f in glob.glob(W + '/runs/N_*_d*.jsonl'):
    for l in open(f):
        r = json.loads(l); Nsets[('ZO-WP06', r['ensemble'], r['d'])].append((r['N_lower'], r['N_upper']))
CC = str(_CLT / 'ellipsoid_clt_answers/cc/CC-WP01_work')
for f in glob.glob(CC + '/runs/N_*_d*.jsonl'):
    for l in open(f):
        r = json.loads(l); Nsets[('CC-WP01', r['ensemble'], r['d'])].append((r['N_lower'], r['N_upper']))
for l in open(CC + '/numerics/raw_reconstructed.jsonl'):
    r = json.loads(l)
    if r.get('N_interval') is not None and r['ensemble'] in ('R', 'H'):
        Nsets[('handoff', r['ensemble'], r['d'])].append(tuple(r['N_interval']))
for f in glob.glob(str(_CLT / 'ellipsoid_clt_answers/WP01_artifacts/seq_d*.jsonl')):
    for l in open(f):
        r = json.loads(l); Nsets[('WP01', r['kind'], r['d'])].append((r['N'], r['N']))
QS = [0.5, 0.75, 0.9, 0.95, 0.99]
tails = []
for (src, ens, d), v in sorted(Nsets.items(), key=lambda t: (t[0][2], t[0][1], t[0][0])):
    lo = np.array([a for a, b in v], float); hi = np.array([b for a, b in v], float)
    amb = int(np.sum(lo != hi))
    mu = d * (d + 1) / 4
    x = np.abs(lo - mu) / d
    n = len(x)
    idx = rng.integers(0, n, (BOOT, n)); S = x[idx]
    row = dict(source=src, ensemble=ens, d=d, n=n, ambiguous_thresholds=amb)
    for q in QS:
        bq = np.quantile(S, q, axis=1)
        row[f'q{q}'] = [float(np.quantile(x, q)), float(np.percentile(bq, 2.5)), float(np.percentile(bq, 97.5))]
    for k in (1, 2, 4):
        bm = (S ** k).mean(1)
        row[f'E_abs^{k}'] = [float((x ** k).mean()), float(np.percentile(bm, 2.5)), float(np.percentile(bm, 97.5))]
    for A in (0.5, 1.0, 1.5):
        k_ = int(np.sum(x > A)); row[f'P(>{A})'] = [k_ / n, k_, n]
    row['max'] = float(x.max())
    if amb:
        # ambiguity: N in [lo,hi]; |N-mu| can lie anywhere between the two endpoints' values (or 0 if mu inside)
        xa = np.abs(np.where(np.isnan(hi), lo, hi) - mu) / d
        xmin = np.where((lo <= mu) & (hi >= mu), 0.0, np.minimum(x, xa)); xmax = np.maximum(x, xa)
        row['ambiguity_bounds'] = {f'E_abs^{k}': [float((xmin ** k).mean()), float((xmax ** k).mean())] for k in (1, 2, 4)}
        row['ambiguity_bounds'].update({f'q{q}': [float(np.quantile(xmin, q)), float(np.quantile(xmax, q))] for q in QS})
        row['ambiguous_intervals'] = [[float(a), float(b)] for a, b in zip(lo, hi) if a != b]
    tails.append(row)
OUT['Q03_tails'] = tails

# ------------------------------------------------------------------ Q04 two-term sensitivity
Rv = json.load(open(str(_CLT / 'ellipsoid_zero_one_round_review.json')))
two = Rv['empirical_reanalysis']['two_term_sensitivity']
ns = {}
exec(two['reproduction_python'], ns)
fit = ns['fit_fixed_center']
rows = two['input_rows']
rep = [fit(rows, 0.0), fit(rows, -0.25)]
cmp_ = []
for mine, theirs in zip(rep, two['results']):
    cmp_.append(dict(fixed_b_inf=mine['fixed_b_inf'], chi2_mine=mine['chi_square'], chi2_review=theirs['chi_square'],
                     c_mine=mine['c'], c_review=theirs['c'], e_mine=mine['e'], e_review=theirs['e'],
                     max_abs_diff=max(abs(mine['chi_square'] - theirs['chi_square']), abs(mine['c'] - theirs['c']), abs(mine['e'] - theirs['e']))))
# independent re-implementation of the same fit (own code, same inputs)
def own_fit(rows, b0, family='two'):
    d = np.array([r['d'] for r in rows], float); y = np.array([r['b_N'] for r in rows]); se = np.array([r['SE'] for r in rows])
    X = np.column_stack([d ** -0.5, 1 / d]) if family == 'two' else np.column_stack([d ** -0.5])
    w = 1 / se ** 2
    beta = np.linalg.lstsq(X * np.sqrt(w)[:, None], (y - b0) * np.sqrt(w), rcond=None)[0]
    res = y - b0 - X @ beta
    s = float(np.sum(w * res ** 2)); dof = len(d) - X.shape[1]
    return dict(fixed_b_inf=b0, coef=beta.tolist(), chi_square=s, dof=dof, p_value_goodness_of_fit=float(chi2.sf(s, dof)))
own = [own_fit(rows, 0.0), own_fit(rows, -0.25)]
# updated rows: add the NEW ZO-WP06 R threshold cells as independent sources (threshold means only)
upd = []
for r in rows:
    r2 = dict(d=r['d'], sources=[dict(s) for s in r['sources']])
    upd.append(r2)
for t in tails:
    if t['source'] == 'ZO-WP06' and t['ensemble'] == 'R':
        x = np.array([a for a, b in Nsets[('ZO-WP06', 'R', t['d'])]], float)
        mu = t['d'] * (t['d'] + 1) / 4
        bN = (x.mean() - mu - 0.5) / t['d']; se = x.std(ddof=1) / math.sqrt(len(x)) / t['d']
        tgt = [r for r in upd if r['d'] == t['d']]
        src = dict(source='ZO-WP06', n=len(x), b_N=float(bN), SE=float(se))
        if tgt: tgt[0]['sources'].append(src)
        else: upd.append(dict(d=t['d'], sources=[src]))
for r in upd:
    w = np.array([1 / s['SE'] ** 2 for s in r['sources']]); m = np.array([s['b_N'] for s in r['sources']])
    r['b_N'] = float((w * m).sum() / w.sum()); r['SE'] = float(1 / math.sqrt(w.sum()))
upd.sort(key=lambda r: r['d'])
OUT['Q04_two_term'] = dict(reproduced_review_fits=cmp_, own_reimplementation=own, updated_rows=upd,
                           updated_fits=[own_fit(upd, 0.0), own_fit(upd, -0.25), own_fit(upd, 0.0, 'one'), own_fit(upd, -0.25, 'one')],
                           note='Threshold-mean statistic b_N=(E N_R-mu_d-1/2)/d calibrated by the EXACT identity E N_H=mu_d+1/2 only. No fixed-m margin mean or alpha+1/(2d) calibration is used. p-values are conditional goodness-of-fit diagnostics, not probabilities that a center is correct.')
json.dump(OUT, open(W + '/zo_analysis.json', 'w'), indent=1)
print('Q01'); [print(h['d'], h['theta'], h['alpha'], h['n_cavities'], 'q %.3f Delta %.4f p %.4f ratio %s %s kills %d unres %d/%d' % (h['q_cavity'], h['Delta'], h['p'], h['ratio_dDelta_over_p'], h['ratio_ci95_cluster'], h['total_kills_observed'], h['unresolved_cavities'], h['unresolved_fresh_solves'])) for h in hz]
print('Q02'); [print(e['d'], e['alpha'], e['n'], 'EC %.3f VarZ %.3f EZ %.3f Crad %.3f Cang %.3f conv %d bridge %.3f' % (e['C']['mean'], e['Z']['total_var'], e['Z']['mean'], e['C']['radial_within_var'], e['C']['angular_between_var_bias_corrected'], e['converged'], e['value_bridge_d_abs_V_minus_tau']['median'])) for e in ep]
print('Q03'); [print(t['source'], t['ensemble'], t['d'], t['n'], 'q.9 %.3f q.99 %.3f E|.| %.3f E^2 %.3f max %.3f amb %d' % (t['q0.9'][0], t['q0.99'][0], t['E_abs^1'][0], t['E_abs^2'][0], t['max'], t['ambiguous_thresholds'])) for t in tails]
print('Q04', json.dumps(cmp_)); print(json.dumps(OUT['Q04_two_term']['updated_fits']))
