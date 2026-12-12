"""CC-WP01 analysis: reconciliation of fixed-m margin means (WP01 / handoff / WP06),
threshold-N analysis with exact Haar calibration E N_H = mu_d + 1/2, q_R at mu_d and d^2/4,
quantiles, and exploratory finite-size families for CC-Q01.6.  Writes cc_analysis.json."""
import json, glob, math, os
from collections import defaultdict
import numpy as np
from scipy import stats
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]

W = os.path.dirname(os.path.abspath(__file__))
KAP = 16 / (9 * math.pi ** 2)
SIG = math.sqrt(4 / math.pi ** 2 - 0.25)
rng = np.random.default_rng(2026)
OUT = {}


def wilson(k, n, z=1.96):
    p = k / n; den = 1 + z * z / n
    c = (p + z * z / (2 * n)) / den; h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return [c - h, c + h]


def mse(x):
    x = np.asarray(x, float); return float(x.mean()), float(x.std(ddof=1) / math.sqrt(len(x))), len(x)


# ------------------------------------------------------------ 1. reconciliation of fixed-m means
rec = []
WP01 = str(_CLT / 'ellipsoid_clt_answers/WP01_artifacts')
wp01 = defaultdict(list)
for f in glob.glob(WP01 + '/mc_d*.jsonl'):
    for l in open(f):
        r = json.loads(l)
        if abs(r['alpha_eff']) < 1e-9:
            wp01[(r['kind'], r['d'])].append(r['zeta'])
hand = defaultdict(list)
for l in open(W + '/numerics/raw_reconstructed.jsonl'):
    r = json.loads(l)
    if r['ensemble'] in ('R', 'H') and 'haar' in r.get('fixed_m', {}):
        m = r['fixed_m']['haar']; s = r['solves'].get(str(m))
        if s is not None and abs(s['alpha_eff']) < 1e-9:
            hand[(r['ensemble'], r['d'])].append(0.5 * (s['zeta_lower'] + s['zeta_upper']))
wp06 = defaultdict(list)
for f in glob.glob(str(_CLT / 'ellipsoid_clt_answers/WP06_artifacts/data/profile_*.jsonl')):
    if 'excluded' in f:
        continue
    for l in open(f):
        r = json.loads(l)
        if r['alpha_grid'] == 0.0 and abs(r['alpha_eff']) < 1e-9:
            wp06[('R' if r['ensemble'] == 'rank_one' else 'H', r['d'])].append(0.5 * sum(r['normalized_interval_c_star_d_tau']))
for d in [8, 12, 16, 24, 32, 40, 48, 64, 96]:
    row = dict(d=d, haar_reference_1_over_2d=1 / (2 * d))
    pooled_R = []
    for name, src in [('WP01', wp01), ('handoff', hand), ('WP06', wp06)]:
        if (('R', d) in src):
            mR = mse(src[('R', d)])
            e = dict(R_mean=mR[0], R_se=mR[1], n_R=mR[2], R_minus_1_over_2d=mR[0] - 1 / (2 * d))
            if ('H', d) in src:
                mH = mse(src[('H', d)])
                e.update(H_mean=mH[0], H_se=mH[1], n_H=mH[2], R_minus_H=mR[0] - mH[0], R_minus_H_se=math.hypot(mR[1], mH[1]),
                         H_minus_1_over_2d=mH[0] - 1 / (2 * d))
            row[name] = e
            pooled_R.append((mR[0], mR[1]))
    if len(pooled_R) >= 2:
        w = np.array([1 / s ** 2 for _, s in pooled_R]); mu = np.array([m for m, _ in pooled_R])
        pm = float((w * mu).sum() / w.sum()); ps = float(1 / math.sqrt(w.sum()))
        chi2 = float((w * (mu - pm) ** 2).sum())
        row['pooled_R_mean'] = pm; row['pooled_R_se'] = ps
        row['pooled_R_minus_1_over_2d'] = pm - 1 / (2 * d)
        row['heterogeneity_chi2'] = chi2; row['heterogeneity_dof'] = len(pooled_R) - 1
        row['heterogeneity_p'] = float(1 - stats.chi2.cdf(chi2, len(pooled_R) - 1))
    if len(row) > 2:
        rec.append(row)
OUT['reconciliation_fixed_m_alpha0'] = rec

# ------------------------------------------------------------ 2. threshold N
Nsets = defaultdict(list)       # (source, ens, d) -> list of (N_lo, N_hi)
for l in open(W + '/numerics/raw_reconstructed.jsonl'):
    r = json.loads(l)
    if r.get('N_interval') is not None and r['ensemble'] in ('R', 'H'):
        Nsets[('handoff', r['ensemble'], r['d'])].append(tuple(r['N_interval']))
for f in glob.glob(W + '/runs/N_*_d*.jsonl'):
    for l in open(f):
        r = json.loads(l)
        Nsets[('CCWP01', r['ensemble'], r['d'])].append((r['N_lower'], r['N_upper']))
for f in glob.glob(WP01 + '/seq_d*.jsonl'):
    for l in open(f):
        r = json.loads(l)
        Nsets[('WP01', r['kind'], r['d'])].append((r['N'], r['N']))
QS = [0.1, 0.25, 0.5, 0.75, 0.9]
nres = []
for (src, ens, d), v in sorted(Nsets.items(), key=lambda t: (t[0][2], t[0][0], t[0][1])):
    lo = np.array([a for a, b in v], float); hi = np.array([b if b is not None else np.nan for a, b in v], float)
    n = len(v); amb = int(np.sum(lo != hi))
    mu = d * (d + 1) / 4
    x = lo                                                     # exact for all but 'amb'
    EH = mu + 0.5
    shift = (x.mean() - EH) / d
    se = x.std(ddof=1) / math.sqrt(n) / d
    qv = {}
    for q in QS:
        bs = [np.quantile(x[rng.integers(0, n, n)], q) for _ in range(2000)]
        qv[str(q)] = dict(value_over_d=float((np.quantile(x, q) - mu) / d),
                          ci95_over_d=[float((np.percentile(bs, 2.5) - mu) / d), float((np.percentile(bs, 97.5) - mu) / d)])
    m_mu = int(math.floor(mu + 0.5)); m_sq = int(round(d * d / 4))
    k_mu = int(np.sum(x >= m_mu)); k_sq = int(np.sum(x >= m_sq))
    nres.append(dict(source=src, ensemble=ens, d=d, n=n, ambiguous_N_intervals=amb,
                     mean_N_minus_mu_over_d=float((x.mean() - mu) / d),
                     shift_vs_exact_Haar_mean_over_d=float(shift), shift_se=float(se),
                     sd_N_over_d=float(x.std(ddof=1) / d),
                     quantiles_N_minus_mu_over_d=qv,
                     q_at_mu=dict(m=m_mu, alpha_eff=(mu - m_mu) / d, successes=k_mu, n=n, estimate=k_mu / n, wilson95=wilson(k_mu, n)),
                     q_at_d2_over_4=dict(m=m_sq, alpha_eff=(mu - m_sq) / d, successes=k_sq, n=n, estimate=k_sq / n, wilson95=wilson(k_sq, n)),
                     reference_Phi_alpha_over_sigma_at_mu=float(stats.norm.cdf(((mu - m_mu) / d) / SIG)),
                     reference_Phi_at_d2_over_4_if_b0=float(stats.norm.cdf(((mu - m_sq) / d) / SIG)),
                     reference_Phi_at_mu_if_b_minus_quarter=float(stats.norm.cdf(((mu - m_mu) / d - 0.25) / SIG))))
OUT['threshold_N'] = nres

# ------------------------------------------------------------ 3. CC-Q01.6 exploratory families
# per-d estimate of b from N (calibrated against exact Haar mean); pool sources per d (independent samples)
bd = defaultdict(list)
for r in nres:
    if r['ensemble'] == 'R':
        bd[r['d']].append((r['shift_vs_exact_Haar_mean_over_d'], r['shift_se'], r['n'], r['source']))
pooled = []
for d, v in sorted(bd.items()):
    w = np.array([1 / s ** 2 for _, s, _, _ in v]); m_ = np.array([a for a, _, _, _ in v])
    pooled.append((d, float((w * m_).sum() / w.sum()), float(1 / math.sqrt(w.sum())), [x[3] for x in v]))
OUT['b_from_N_pooled_by_d'] = [dict(d=d, b_hat=b, se=s, sources=src, z_vs_b0=b / s, z_vs_b_minus_quarter=(b + 0.25) / s) for d, b, s, src in pooled]
fams = {'const': lambda d: np.ones_like(d) * 0, '1/d': lambda d: 1 / d, '1/sqrt(d)': lambda d: 1 / np.sqrt(d), 'log(d)/d': lambda d: np.log(d) / d}
fits = []
for dmin in [8, 12, 16, 24, 32]:
    P = [x for x in pooled if x[0] >= dmin]
    if len(P) < 3:
        continue
    D = np.array([x[0] for x in P], float); B = np.array([x[1] for x in P]); S = np.array([x[2] for x in P])
    for name, f in fams.items():
        X = np.column_stack([np.ones_like(D)] + ([f(D)] if name != 'const' else []))
        Wt = 1 / S ** 2
        A = X.T @ (Wt[:, None] * X); coef = np.linalg.solve(A, X.T @ (Wt * B)); cov = np.linalg.inv(A)
        chi2 = float(((B - X @ coef) ** 2 * Wt).sum()); dof = len(D) - X.shape[1]
        fits.append(dict(d_min=dmin, family=name, b_inf=float(coef[0]), b_inf_se=float(math.sqrt(cov[0, 0])),
                         slope=float(coef[1]) if len(coef) > 1 else None, chi2=chi2, dof=dof,
                         p_value=float(1 - stats.chi2.cdf(chi2, dof)) if dof > 0 else None))
        # constrained: b_inf fixed at 0 or -1/4, slope free
        for b0 in (0.0, -0.25):
            if name == 'const':
                chi = float(((B - b0) ** 2 * Wt).sum()); df = len(D)
            else:
                x1 = f(D); sl = float(((B - b0) * x1 * Wt).sum() / ((x1 ** 2) * Wt).sum())
                chi = float(((B - b0 - sl * x1) ** 2 * Wt).sum()); df = len(D) - 1
            fits.append(dict(d_min=dmin, family=name, b_inf_fixed=b0, chi2=chi, dof=df, p_value=float(1 - stats.chi2.cdf(chi, df))))
OUT['finite_size_families'] = fits
OUT['caution'] = ('Exploratory: finite-d fits cannot exclude any asymptotic value; a family with a slower correction (or a crossover beyond the '
                  'reachable d) can reconcile any limit. Standard errors are sampling-only; trend-model uncertainty is shown by the spread across families and d_min.')
json.dump(OUT, open(W + '/cc_analysis.json', 'w'), indent=1)
for r in rec:
    print(r['d'], {k: (round(v['R_mean'], 3), round(v.get('R_minus_H', float('nan')), 3), round(v.get('H_mean', float('nan')), 3)) for k, v in r.items() if isinstance(v, dict)},
          'pooledR-1/2d', round(r.get('pooled_R_minus_1_over_2d', float('nan')), 3), 'het p', round(r.get('heterogeneity_p', float('nan')), 3))
for r in nres:
    print(r['source'], r['ensemble'], r['d'], r['n'], 'shift %.3f+-%.3f sd/d %.3f q_mu %.3f q_sq %.3f amb %d' % (r['shift_vs_exact_Haar_mean_over_d'], r['shift_se'], r['sd_N_over_d'], r['q_at_mu']['estimate'], r['q_at_d2_over_4']['estimate'], r['ambiguous_N_intervals']))
for f in fits:
    if 'b_inf' in f:
        print('dmin', f['d_min'], f['family'], 'b_inf %.3f+-%.3f chi2 %.1f/%d' % (f['b_inf'], f['b_inf_se'], f['chi2'], f['dof']))
