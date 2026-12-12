"""WP06 profile driver: certified trace margins tau_tr for the rank-one and Haar
ensembles on a (d, alpha) grid with reproducible per-instance seeds.

Per-instance seed: numpy SeedSequence(entropy=MASTER, spawn_key=(ens_code, d,
alpha_index_in_GLOBAL_ALPHA, rep)), generator PCG64.  The same (d, alpha, rep)
gives the same instance in every run, independent of worker scheduling.

Usage: python3 run_profile.py OUT.jsonl --d 8 12 --alpha -1 0 1 --n 400
       [--ens rank_one haar] [--workers 16] [--zeta-width W] [--ipm-check K]
"""
import argparse, json, os, sys, time, platform
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from multiprocessing import Pool
import ellcore as ec

MASTER = 0x5EED_2026_1208
GLOBAL_ALPHA = [-1.0, -0.5, 0.0, 0.5, 1.0]
ENS_CODE = {'rank_one': 1, 'haar': 2}


def zeta_width_target(d, base):
    """target normalized interval width c*d*h_d = base*(16/d)^(1/2): h_d = o(1/d)."""
    return base * np.sqrt(16.0 / d)


def one(task):
    ens, d, alpha, rep, zw, tlim, do_ipm, tag, solver, do_dr = task
    ai = GLOBAL_ALPHA.index(alpha)
    ss = np.random.SeedSequence(entropy=MASTER, spawn_key=(ENS_CODE[ens], d, ai, rep))
    rng = np.random.Generator(np.random.PCG64(ss))
    cd = ec.Coords(d)
    m = ec.m_rule(d, alpha)
    t0 = time.time()
    F = ec.sample_rank_one(cd, m, rng) if ens == 'rank_one' else ec.sample_haar(cd, m, rng)
    inst = ec.TraceInstance(cd, F, need_complement=bool(do_ipm))
    tbuild = time.time() - t0
    h = zw / (ec.C_STAR * d)
    o = ec.fap_margin(inst, h, time_limit=tlim) if solver == 'fap' else ec.dr_margin(inst, h, time_limit=tlim)
    lo, hi = o['lower'], o['upper']
    if lo >= 0:
        label = 'feasible_strict' if lo > 0 else 'feasible'
    elif hi < 0:
        label = 'infeasible'
    else:
        label = 'unresolved'
    r = dict(run_id=f'{tag}_{ens}_d{d}_a{alpha:+.1f}_r{rep}', ensemble=ens, d=d, p=cd.p, m=m,
             alpha_grid=alpha, alpha_eff=ec.alpha_eff(d, m),
             seed_or_rng_state=dict(master=MASTER, spawn_key=[ENS_CODE[ens], d, ai, rep], bitgen='PCG64'),
             margin_gauge='trace_d_equal_measurement (tau_tr)',
             margin_lower=lo, margin_upper=hi,
             certification_level='fp_aposteriori (data-level residual repair + eigen backward-error allowance; no interval arithmetic)',
             normalized_interval_c_star_d_tau=[ec.C_STAR * d * lo, ec.C_STAR * d * hi],
             target_zeta_width=zw, h_d=h, d_times_h_d=d * h,
             label=label, unresolved=(label == 'unresolved'),
             width_resolved=bool(o['termination_reason'] == 'width_reached'),
             solver=('FAP: nu=1 map with FISTA momentum on the negative part (WP07-L4), adaptive restart, certificate-driven theta queries (ellcore.fap_margin)' if solver == 'fap' else 'plain nu=1 Douglas-Rachford, certificate-driven theta queries (ellcore.dr_margin)'),
             solver_version=f'numpy {np.__version__}, python {platform.python_version()}',
             iteration_count=o['iterations'], theta_queries=o['theta_queries'],
             projector_error_bound=float(np.abs(inst.Qm.T @ inst.Qm - np.eye(m)).max()),
             constraint_residual_bound=o['primal_rec']['constraint_residual'],
             primal_repair_bound=o['primal_rec']['repair_bound'],
             psd_eigenvalue_bound=o['primal_rec']['eig_err'],
             dual_shift=(o['dual_rec'] or {}).get('shift'),
             sigma_min_M=float(inst.sigma_min_M), cond_M=float(inst.cond_M),
             norm_PiL_I=float(inst.defect), lam_min_Y=o['lamY'],
             elapsed_seconds=o['elapsed'] + tbuild, termination_reason=o['termination_reason'])
    dr = o['dual_rec']
    if dr is not None and not dr.get('fallback', True):
        diag = ec.witness_diagnostics(inst, o['X_best'], dr['Z'], dr['Zeig'])
        r.update(diag)
        r['dual_coefficient_l2_norm'] = float(np.linalg.norm(dr['w']))
        r['dual_coefficient_gauge'] = 'Z=sum_i w_i A_i + y0 I, sum_i w_i=0, Tr Z=1 (trace gauge)'
        r['dual_y0'] = dr['y0']
        r['witness_note'] = 'DR dual certificate at best upper bound (near-optimal, not exact optimizer)'
    if do_dr:
        o2 = ec.dr_margin(inst, h, time_limit=tlim)
        r['dr_lower'], r['dr_upper'] = o2['lower'], o2['upper']
        r['dr_iterations'], r['dr_elapsed'] = o2['iterations'], o2['elapsed']
        r['dr_termination'] = o2['termination_reason']
        r['dr_consistent'] = bool(o2['lower'] <= hi + 1e-12 and lo <= o2['upper'] + 1e-12)
    if do_ipm:
        ip = ec.ipm_trace_margin(inst)
        r['ipm_lower'], r['ipm_upper'] = ip['lower'], ip['upper']
        r['ipm_elapsed'] = ip['elapsed']
        r['ipm_dr_consistent'] = bool(ip['lower'] <= hi + 1e-12 and lo <= ip['upper'] + 1e-12)
        dz = ip['dual_rec']
        if not dz.get('fallback', True):
            dg = ec.witness_diagnostics(inst, ip['X'], dz['Z'], dz['Zeig'])
            r['ipm_witness'] = dg
            r['ipm_dual_coefficient_l2_norm'] = float(np.linalg.norm(dz['w']))
            r['ipm_Z_eigs_top'] = [float(x) for x in np.sort(dz['Zeig'])[::-1][:min(d, 12)]]
            r['ipm_X_gaps'] = [float(x) for x in (np.linalg.eigvalsh(ip['X']) - np.linalg.eigvalsh(ip['X'])[0])[:min(d, 12)]]
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('--d', type=int, nargs='+', required=True)
    ap.add_argument('--alpha', type=float, nargs='+', default=GLOBAL_ALPHA)
    ap.add_argument('--ens', nargs='+', default=['rank_one', 'haar'])
    ap.add_argument('--n', type=int, default=400)
    ap.add_argument('--rep0', type=int, default=0)
    ap.add_argument('--workers', type=int, default=16)
    ap.add_argument('--zeta-width', type=float, default=0.01)
    ap.add_argument('--time-limit', type=float, default=600)
    ap.add_argument('--ipm-check', type=int, default=0, help='IPM cross-check for reps < K')
    ap.add_argument('--tag', default='prof')
    ap.add_argument('--solver', default='fap', choices=['fap', 'dr'])
    ap.add_argument('--dr-check', type=int, default=0, help='plain-DR cross-check for reps < K')
    a = ap.parse_args()
    tasks = []
    for d in a.d:
        for alpha in a.alpha:
            for ens in a.ens:
                for rep in range(a.rep0, a.rep0 + a.n):
                    tasks.append((ens, d, alpha, rep, ec_zw(d, a.zeta_width), a.time_limit,
                                  rep < a.ipm_check, a.tag, a.solver, rep < a.dr_check))
    # big d first for load balance
    tasks.sort(key=lambda t: -t[1])
    t0 = time.time()
    with Pool(a.workers) as pool, open(a.out, 'a') as fh:
        for k, r in enumerate(pool.imap_unordered(one, tasks, chunksize=1)):
            fh.write(json.dumps(r) + '\n')
            fh.flush()
            if k % 200 == 0:
                print(f'{k}/{len(tasks)} {time.time() - t0:.0f}s', flush=True)
    print('done', time.time() - t0)


def ec_zw(d, base):
    return float(zeta_width_target(d, base))


if __name__ == '__main__':
    main()
