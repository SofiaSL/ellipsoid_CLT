"""Analysis of WP06 profile instances -> profile_summary.json.
Usage: python3 analyze_profile.py OUT.json IN1.jsonl [IN2.jsonl ...]"""
import json, sys
from collections import defaultdict
import numpy as np
from scipy import stats
import ellcore as ec

SIG2 = ec.SIGMA2
SIG = np.sqrt(SIG2)
BOOT = 2000
rng = np.random.default_rng(12345)


def wilson(k, n, z=1.96):
    if n == 0:
        return [0.0, 1.0]
    ph = k / n
    den = 1 + z * z / n
    c = (ph + z * z / (2 * n)) / den
    h = z * np.sqrt(ph * (1 - ph) / n + z * z / (4 * n * n)) / den
    return [max(0.0, c - h), min(1.0, c + h)]


def boot_ci(x, fn):
    n = len(x)
    idx = rng.integers(0, n, size=(BOOT, n))
    vals = np.array([fn(x[i]) for i in idx])
    return [float(np.percentile(vals, 2.5)), float(np.percentile(vals, 97.5))]


def cell_stats(rs):
    lo = np.array([r['normalized_interval_c_star_d_tau'][0] for r in rs])
    hi = np.array([r['normalized_interval_c_star_d_tau'][1] for r in rs])
    z = 0.5 * (lo + hi)
    w = hi - lo
    n = len(z)
    a = float(np.mean([r['alpha_eff'] for r in rs]))
    mean, var = float(z.mean()), float(z.var(ddof=1))
    se = float(z.std(ddof=1) / np.sqrt(n))
    tq = stats.t.ppf(0.975, n - 1)
    feas = sum(r['label'].startswith('feasible') for r in rs)
    infe = sum(r['label'] == 'infeasible' for r in rs)
    unr = sum(r['label'] == 'unresolved' for r in rs)
    wl = wilson(feas, n); wu = wilson(feas + unr, n)
    sk = float(stats.skew(z)); ku = float(stats.kurtosis(z))
    # deterministic effect of the residual interval ambiguity on the sample variance:
    # |Var(x)-Var(mid)| <= 2*sd*max(w)/2 + (max(w)/2)^2 for any x_i in [lo_i,hi_i]
    wmax = float(w.max())
    var_amb = float(2 * np.sqrt(var) * wmax / 2 + (wmax / 2) ** 2)
    return dict(
        n=n, alpha_eff=a, m=rs[0]['m'],
        zeta_mean=mean, zeta_mean_ci95=[mean - tq * se, mean + tq * se],
        zeta_mean_bracket_from_interval_endpoints=[float(lo.mean()), float(hi.mean())],
        offset_b=mean - a, offset_b_ci95=[mean - a - tq * se, mean - a + tq * se],
        zeta_var=var, zeta_var_ci95_bootstrap=boot_ci(z, lambda x: x.var(ddof=1)),
        var_ratio_to_sigma2=var / SIG2,
        var_ratio_ci95_bootstrap=[v / SIG2 for v in boot_ci(z, lambda x: x.var(ddof=1))],
        var_interval_ambiguity_bound=var_amb,
        skewness=sk, excess_kurtosis=ku,
        normalized_width_max=wmax, normalized_width_median=float(np.median(w)),
        width_resolved_fraction=float(np.mean([r['width_resolved'] for r in rs])),
        counts=dict(feasible=feas, infeasible=infe, unresolved=unr),
        p_fit_point=feas / n, p_fit_bounds_with_unresolved=[feas / n, (feas + unr) / n],
        p_fit_ci95_including_unresolved=[wl[0], wu[1]],
        p_fit_conjectured_limit_Phi_alpha_over_sigma=float(stats.norm.cdf(a / SIG)),
        p_fit_gaussian_with_measured_mean_var=float(stats.norm.cdf(mean / np.sqrt(var))),
        median_elapsed_s=float(np.median([r['elapsed_seconds'] for r in rs])),
        max_elapsed_s=float(np.max([r['elapsed_seconds'] for r in rs])),
        median_iterations=float(np.median([r['iteration_count'] for r in rs])),
        termination=dict((k, sum(r['termination_reason'] == k for r in rs))
                         for k in set(r['termination_reason'] for r in rs)),
    )


def pooled(rs):
    lo = np.array([r['normalized_interval_c_star_d_tau'][0] for r in rs])
    hi = np.array([r['normalized_interval_c_star_d_tau'][1] for r in rs])
    z = 0.5 * (lo + hi)
    a = np.array([r['alpha_eff'] for r in rs])
    res = z - a
    n = len(z)
    se = res.std(ddof=1) / np.sqrt(n)
    # regression z = c0 + c1*alpha_eff (response slope; conjecture c1 = 1)
    X = np.column_stack([np.ones(n), a])
    coef, *_ = np.linalg.lstsq(X, z, rcond=None)
    rr = z - X @ coef
    s2 = rr @ rr / (n - 2)
    cov = s2 * np.linalg.pinv(X.T @ X)
    # residual variance about alpha_eff, per-alpha centering (removes mean differences)
    groups = defaultdict(list)
    for r, zz in zip(rs, z):
        groups[r['alpha_grid']].append(zz)
    within = sum(((np.array(v) - np.mean(v)) ** 2).sum() for v in groups.values())
    dof = n - len(groups)
    wv = within / dof
    # bootstrap of pooled within-cell variance (resample within cells)
    bvals = []
    gl = [np.array(v) for v in groups.values()]
    for _ in range(BOOT):
        tot = 0.0
        for v in gl:
            x = v[rng.integers(0, len(v), len(v))]
            tot += ((x - x.mean()) ** 2).sum()
        bvals.append(tot / dof)
    return dict(n=n, offset_b=float(res.mean()),
                offset_b_ci95=[float(res.mean() - 1.96 * se), float(res.mean() + 1.96 * se)],
                slope_on_alpha_eff=float(coef[1]),
                slope_ci95=[float(coef[1] - 1.96 * np.sqrt(cov[1, 1])), float(coef[1] + 1.96 * np.sqrt(cov[1, 1]))],
                intercept=float(coef[0]),
                pooled_within_var=float(wv), pooled_var_ratio=float(wv / SIG2),
                pooled_var_ratio_ci95_bootstrap=[float(np.percentile(bvals, 2.5) / SIG2),
                                                 float(np.percentile(bvals, 97.5) / SIG2)])


def wls_trend(ds, ys, ses, form='1/d'):
    ds, ys, ses = map(np.asarray, (ds, ys, ses))
    x = 1.0 / ds if form == '1/d' else 1.0 / np.sqrt(ds)
    X = np.column_stack([np.ones_like(x), x])
    Wt = 1 / ses ** 2
    A = X.T @ (Wt[:, None] * X)
    coef = np.linalg.solve(A, X.T @ (Wt * ys))
    cov = np.linalg.inv(A)
    chi2 = float(((ys - X @ coef) ** 2 * Wt).sum())
    return dict(form=f'y = a + b*({form})', a=float(coef[0]), a_se=float(np.sqrt(cov[0, 0])),
                b=float(coef[1]), b_se=float(np.sqrt(cov[1, 1])), chi2=chi2, dof=len(ds) - 2,
                d_values=[int(v) for v in ds])


def main():
    out = sys.argv[1]
    rs = []
    for f in sys.argv[2:]:
        for line in open(f):
            r = json.loads(line)
            rs.append(r)
    # deduplicate by run_id key (ens,d,alpha,rep); keep last
    key = {}
    for r in rs:
        key[(r['ensemble'], r['d'], r['alpha_grid'], tuple(r['seed_or_rng_state']['spawn_key']))] = r
    rs = list(key.values())
    cells = defaultdict(list)
    for r in rs:
        cells[(r['ensemble'], r['d'], r['alpha_grid'])].append(r)
    summary = dict(sigma2=SIG2, c_star=ec.C_STAR, mu_d='d(d+1)/4', n_instances=len(rs),
                   cells=[], pooled_by_d=[], trends={}, ipm_crosscheck={})
    for (ens, d, al), v in sorted(cells.items()):
        s = cell_stats(v)
        s.update(ensemble=ens, d=d, alpha_grid=al)
        summary['cells'].append(s)
    byd = defaultdict(list)
    for r in rs:
        byd[(r['ensemble'], r['d'])].append(r)
    for (ens, d), v in sorted(byd.items()):
        s = pooled(v)
        s.update(ensemble=ens, d=d, alphas=sorted(set(r['alpha_grid'] for r in v)))
        summary['pooled_by_d'].append(s)
    for ens in ['rank_one', 'haar']:
        P = [s for s in summary['pooled_by_d'] if s['ensemble'] == ens and s['d'] >= 12]
        if len(P) >= 3:
            ds = [s['d'] for s in P]
            bs = [s['offset_b'] for s in P]
            bse = [(s['offset_b_ci95'][1] - s['offset_b_ci95'][0]) / 3.92 for s in P]
            vs = [s['pooled_var_ratio'] for s in P]
            vse = [(s['pooled_var_ratio_ci95_bootstrap'][1] - s['pooled_var_ratio_ci95_bootstrap'][0]) / 3.92 for s in P]
            summary['trends'][ens] = dict(
                offset_b_vs_1_over_d=wls_trend(ds, bs, bse, '1/d'),
                offset_b_vs_1_over_sqrt_d=wls_trend(ds, bs, bse, '1/sqrt(d)'),
                var_ratio_vs_1_over_d=wls_trend(ds, vs, vse, '1/d'),
                caution='Heuristic extrapolation over a finite d grid; not an asymptotic theorem.')
    # rank-one minus Haar offsets
    diffs = []
    for d in sorted(set(r['d'] for r in rs)):
        a = [s for s in summary['pooled_by_d'] if s['ensemble'] == 'rank_one' and s['d'] == d]
        b = [s for s in summary['pooled_by_d'] if s['ensemble'] == 'haar' and s['d'] == d]
        if a and b:
            a, b = a[0], b[0]
            sea = (a['offset_b_ci95'][1] - a['offset_b_ci95'][0]) / 3.92
            seb = (b['offset_b_ci95'][1] - b['offset_b_ci95'][0]) / 3.92
            dd = a['offset_b'] - b['offset_b']
            se = np.hypot(sea, seb)
            diffs.append(dict(d=d, rank_one_minus_haar_offset=dd, ci95=[dd - 1.96 * se, dd + 1.96 * se],
                              var_ratio_rank_one=a['pooled_var_ratio'], var_ratio_haar=b['pooled_var_ratio']))
    summary['rank_one_minus_haar'] = diffs
    # per-cell paired comparison with the Haar control at the same (d, alpha)
    cellmap = {(c['ensemble'], c['d'], c['alpha_grid']): c for c in summary['cells']}
    zmap = defaultdict(list)
    for r in rs:
        zmap[(r['ensemble'], r['d'], r['alpha_grid'])].append(0.5 * sum(r['normalized_interval_c_star_d_tau']))
    bycell = []
    for (ens, d, al), c in sorted(cellmap.items()):
        if ens != 'rank_one' or ('haar', d, al) not in cellmap:
            continue
        h = cellmap[('haar', d, al)]
        zr, zh = np.array(zmap[(ens, d, al)]), np.array(zmap[('haar', d, al)])
        se = np.sqrt(zr.var(ddof=1) / len(zr) + zh.var(ddof=1) / len(zh))
        dm = c['zeta_mean'] - h['zeta_mean']
        bs = []
        for _ in range(BOOT):
            a = zr[rng.integers(0, len(zr), len(zr))]; b = zh[rng.integers(0, len(zh), len(zh))]
            bs.append(a.var(ddof=1) / b.var(ddof=1))
        bycell.append(dict(d=d, alpha_grid=al, alpha_eff=c['alpha_eff'],
                           haar_offset=h['offset_b'], haar_offset_minus_1_over_2d=h['offset_b'] - 1 / (2 * d),
                           haar_offset_ci95=h['offset_b_ci95'],
                           rank_one_offset=c['offset_b'], rank_one_offset_ci95=c['offset_b_ci95'],
                           rank_one_minus_haar_mean=dm, rank_one_minus_haar_mean_ci95=[dm - 1.96 * se, dm + 1.96 * se],
                           haar_var_ratio_to_sigma2=h['var_ratio_to_sigma2'],
                           rank_one_var_ratio_to_sigma2=c['var_ratio_to_sigma2'],
                           var_ratio_rank_one_over_haar=float(zr.var(ddof=1) / zh.var(ddof=1)),
                           var_ratio_rank_one_over_haar_ci95=[float(np.percentile(bs, 2.5)), float(np.percentile(bs, 97.5))],
                           p_fit_rank_one=c['p_fit_bounds_with_unresolved'], p_fit_haar=h['p_fit_bounds_with_unresolved'],
                           p_fit_limit=c['p_fit_conjectured_limit_Phi_alpha_over_sigma']))
    summary['rank_one_vs_haar_by_cell'] = bycell
    # trends for the alpha=0 cells
    tr0 = {}
    for key, getter, seget in [
            ('rank_one_offset_alpha0', lambda x: x['rank_one_offset'], lambda x: (x['rank_one_offset_ci95'][1] - x['rank_one_offset_ci95'][0]) / 3.92),
            ('rank_one_minus_haar_alpha0', lambda x: x['rank_one_minus_haar_mean'], lambda x: (x['rank_one_minus_haar_mean_ci95'][1] - x['rank_one_minus_haar_mean_ci95'][0]) / 3.92)]:
        P = [x for x in bycell if x['alpha_grid'] == 0.0 and x['d'] >= 12]
        if len(P) >= 3:
            tr0[key] = dict(vs_1_over_d=wls_trend([x['d'] for x in P], [getter(x) for x in P], [seget(x) for x in P], '1/d'),
                            vs_1_over_sqrt_d=wls_trend([x['d'] for x in P], [getter(x) for x in P], [seget(x) for x in P], '1/sqrt(d)'),
                            caution='Two-parameter fits over a finite d grid; heuristic, not asymptotic statements.')
    summary['trends_alpha0'] = tr0
    ip = [r for r in rs if 'ipm_lower' in r]
    if ip:
        summary['ipm_crosscheck'] = dict(
            n=len(ip), all_consistent=bool(all(r['ipm_dr_consistent'] for r in ip)),
            n_inconsistent=int(sum(not r['ipm_dr_consistent'] for r in ip)),
            max_ipm_normalized_width=float(max(ec.C_STAR * r['d'] * (r['ipm_upper'] - r['ipm_lower']) for r in ip)))
    # witness diagnostics by ensemble/d (IPM witnesses where available, else DR)
    wd = []
    for (ens, d), v in sorted(byd.items()):
        def col(key, src=None):
            vals = []
            for r in v:
                if src and src in r and key in r[src]:
                    vals.append(r[src][key])
                elif not src and key in r:
                    vals.append(r[key])
            vals = np.array([x for x in vals if x is not None and np.isfinite(x)], float)
            if len(vals) == 0:
                return None
            return dict(n=len(vals), median=float(np.median(vals)), q10=float(np.percentile(vals, 10)),
                        q90=float(np.percentile(vals, 90)), mean=float(vals.mean()))
        wd.append(dict(ensemble=ens, d=d,
                       dr_effective_rank=col('effective_rank'),
                       dr_numerical_rank=col('numerical_rank_rel1e4'),
                       dr_witness_operator_norm=col('witness_operator_norm'),
                       dr_witness_frobenius_norm=col('witness_frobenius_norm'),
                       dr_dual_coefficient_l2=col('dual_coefficient_l2_norm'),
                       ipm_effective_rank=col('effective_rank', 'ipm_witness'),
                       ipm_numerical_rank=col('numerical_rank_rel1e4', 'ipm_witness'),
                       ipm_witness_frobenius_norm=col('witness_frobenius_norm', 'ipm_witness'),
                       ipm_dual_coefficient_l2=col('ipm_dual_coefficient_l2_norm'),
                       ipm_smallest_nonzero_gap=col('smallest_nonzero_complementary_eigenvalue_estimate', 'ipm_witness'),
                       iterations=col('iteration_count'), elapsed=col('elapsed_seconds'),
                       sigma_min_M=col('sigma_min_M'), lam_min_Y_times_d=None))
    summary['witness_diagnostics'] = wd
    json.dump(summary, open(out, 'w'), indent=1)
    for x in bycell:
        print(f"d={x['d']:3d} a={x['alpha_grid']:+.1f} bH={x['haar_offset']:+.3f} bR={x['rank_one_offset']:+.3f} "
              f"R-H={x['rank_one_minus_haar_mean']:+.3f} [{x['rank_one_minus_haar_mean_ci95'][0]:+.3f},{x['rank_one_minus_haar_mean_ci95'][1]:+.3f}] "
              f"vH/s2={x['haar_var_ratio_to_sigma2']:.2f} vR/s2={x['rank_one_var_ratio_to_sigma2']:.2f} vR/vH={x['var_ratio_rank_one_over_haar']:.2f}")
    # console table
    for s in summary['pooled_by_d']:
        print(f"{s['ensemble']:9s} d={s['d']:3d} n={s['n']:5d} b={s['offset_b']:+.4f} "
              f"[{s['offset_b_ci95'][0]:+.4f},{s['offset_b_ci95'][1]:+.4f}] slope={s['slope_on_alpha_eff']:.3f} "
              f"var/sig2={s['pooled_var_ratio']:.3f} [{s['pooled_var_ratio_ci95_bootstrap'][0]:.3f},{s['pooled_var_ratio_ci95_bootstrap'][1]:.3f}]")


if __name__ == '__main__':
    main()
