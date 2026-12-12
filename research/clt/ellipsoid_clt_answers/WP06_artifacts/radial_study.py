"""Q06.3 radial diagnostics (rank-one ensemble, polar affine gauge, IPM oracle):
 (a) sensitivity of tau_aff to small radial perturbations b -> b + eps*xi*b
     compared with the dual linear prediction eps * sum_i y_i xi_i b_i;
 (b) nested angular/radial variance decomposition (RAD-N004) of the calibrated
     polar score zeta_pol = c_star*d*mu_d*phi_u(c), mu_d=d/(d-2), with the
     finite-replica bias correction for the angular variance.
Writes radial_report.json and radial_instances.jsonl."""
import json, os, sys, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from multiprocessing import Pool
import ellcore as ec

MASTER = 0x5AD1A1_06_03


def sens(task):
    d, rep = task
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(1, d, rep))))
    cd = ec.Coords(d)
    m = ec.m_rule(d, 0.0)
    g = rng.standard_normal((m, d))
    v = g / np.sqrt(d)
    r2 = np.sum(v ** 2, 1)
    u = v / np.sqrt(r2)[:, None]
    b = 1 / r2
    aff = ec.AffineInstance(cd, cd.rank_one_rows(u), b=b)
    base = aff.margin()
    t0 = 0.5 * (base['lower'] + base['upper'])
    y = base['y']
    xi = rng.standard_normal(m)
    out = dict(d=d, rep=rep, m=m, tau=t0, width=base['upper'] - base['lower'],
               d_y_l2sq=float(d * np.sum(y ** 2)), y_l2sq=float(np.sum(y ** 2)),
               y_max=float(np.max(np.abs(y))), y_neg_mass=float(-np.sum(y[y < 0])),
               y_participation=float(1.0 / np.sum(y ** 2) / m), fd=[])
    for eps in [1e-2, 1e-3, 1e-4]:
        db = eps * xi * b
        aff.set_rhs(b + db); rp = aff.margin()
        aff.set_rhs(b - db); rm = aff.margin()
        tp, tm = 0.5 * (rp['lower'] + rp['upper']), 0.5 * (rm['lower'] + rm['upper'])
        pred = float(y @ db)
        out['fd'].append(dict(eps=eps, central_diff=(tp - tm) / 2, linear_pred=pred,
                              rel_err=abs((tp - tm) / 2 - pred) / max(abs(pred), 1e-300),
                              curvature_proxy=(tp + tm - 2 * t0) / 2,
                              solver_width=max(rp['upper'] - rp['lower'], rm['upper'] - rm['lower'])))
    return out


def nested(task):
    d, a, nr = task
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(2, d, a))))
    cd = ec.Coords(d)
    m = ec.m_rule(d, 0.0)
    g = rng.standard_normal((m, d))
    u = g / np.linalg.norm(g, axis=1, keepdims=True)
    aff = ec.AffineInstance(cd, cd.rank_one_rows(u))
    vals = []
    for k in range(nr):
        c = (d - 2) / rng.chisquare(d, m)
        aff.set_rhs(c)
        r = aff.margin()
        vals.append(0.5 * (r['lower'] + r['upper']))
    mu = d / (d - 2)
    z = ec.C_STAR * d * mu * np.array(vals)
    return dict(d=d, angle=a, n_radial=nr, mean=float(z.mean()), var=float(z.var(ddof=1)))


def main():
    t0 = time.time()
    rep = dict(master_seed=MASTER, gauge='polar affine: u_i^T X u_i = b_i (b_i=1/|v_i|^2) equals tau_aff for v_i',
               sensitivity=[], nested=[])
    with Pool(16) as pool:
        S = pool.map(sens, [(d, r) for d in (12, 24, 32) for r in range(40)], chunksize=1)
        with open('radial_instances.jsonl', 'w') as fh:
            for s in S:
                fh.write(json.dumps(s) + '\n')
        for d in (12, 24, 32):
            R = [s for s in S if s['d'] == d]
            row = dict(d=d, n=len(R), median_d_y_l2sq=float(np.median([s['d_y_l2sq'] for s in R])),
                       median_y_participation_fraction=float(np.median([s['y_participation'] for s in R])),
                       median_y_negative_mass=float(np.median([s['y_neg_mass'] for s in R])))
            for j, eps in enumerate([1e-2, 1e-3, 1e-4]):
                re = np.array([s['fd'][j]['rel_err'] for s in R])
                row[f'eps={eps:g}'] = dict(median_rel_err=float(np.median(re)), q90_rel_err=float(np.percentile(re, 90)),
                                           max_rel_err=float(re.max()))
            rep['sensitivity'].append(row)
        nA, nR = 30, 60
        Nn = pool.map(nested, [(d, a, nR) for d in (10, 16, 24) for a in range(nA)], chunksize=1)
    for d in (10, 16, 24):
        R = [x for x in Nn if x['d'] == d]
        means = np.array([x['mean'] for x in R]); vars_ = np.array([x['var'] for x in R])
        within = float(vars_.mean())
        between_raw = float(means.var(ddof=1))
        between = between_raw - within / nR   # finite-replica bias correction
        # bootstrap over angles
        rng = np.random.default_rng(1)
        bs = []
        for _ in range(2000):
            idx = rng.integers(0, len(R), len(R))
            bs.append((means[idx].var(ddof=1) - vars_[idx].mean() / nR, vars_[idx].mean()))
        bs = np.array(bs)
        rep['nested'].append(dict(d=d, n_angles=nA, n_radial=nR, mean_zeta_pol=float(means.mean()),
                                  radial_within_var=within, radial_within_var_ci95=[float(np.percentile(bs[:, 1], 2.5)), float(np.percentile(bs[:, 1], 97.5))],
                                  angular_between_var_bias_corrected=between,
                                  angular_var_ci95=[float(np.percentile(bs[:, 0], 2.5)), float(np.percentile(bs[:, 0], 97.5))],
                                  total_var=within + between, sigma2=ec.SIGMA2,
                                  note='zeta_pol = c_star*d*(d/(d-2))*phi_u(c) is the polar version of c_star*d*tau_aff; negative corrected angular variance is reported, not clamped'))
    rep['elapsed_s'] = time.time() - t0
    json.dump(rep, open('radial_report.json', 'w'), indent=1)
    print(json.dumps(rep, indent=1)[:3000])


if __name__ == '__main__':
    main()
