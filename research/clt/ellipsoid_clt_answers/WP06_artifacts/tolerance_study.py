"""Q06.6: are solver tolerances changing the apparent profile?
(a) Re-solve the same instances (same seeds as run_profile.py) with progressively
    tighter certified brackets; report label changes, unresolved counts, the
    probability ambiguity induced by unresolved cases, and the movement of the
    normalized midpoints.
(b) A deliberately naive classifier (fixed iteration budget at theta=0 and a
    fixed threshold on ||W_+||_F) compared with certified labels.
Writes tolerance_instances.jsonl and tolerance_report.json."""
import json, os, sys, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from multiprocessing import Pool
import ellcore as ec
import run_profile as rp

WIDTHS = [0.3, 0.1, 0.03, 0.01, 0.003, 0.001, 0.0003]
NAIVE_K = [50, 200, 1000]
NAIVE_TOL = 1e-3


def label(lo, hi):
    return 'feasible' if lo >= 0 else ('infeasible' if hi < 0 else 'unresolved')


def one(task):
    ens, d, alpha, rep, tlim = task
    ai = rp.GLOBAL_ALPHA.index(alpha)
    ss = np.random.SeedSequence(entropy=rp.MASTER, spawn_key=(rp.ENS_CODE[ens], d, ai, rep))
    rng = np.random.Generator(np.random.PCG64(ss))
    cd = ec.Coords(d)
    m = ec.m_rule(d, alpha)
    F = ec.sample_rank_one(cd, m, rng) if ens == 'rank_one' else ec.sample_haar(cd, m, rng)
    inst = ec.TraceInstance(cd, F)
    out = dict(ensemble=ens, d=d, alpha_grid=alpha, rep=rep, m=m, alpha_eff=ec.alpha_eff(d, m),
               spawn_key=[rp.ENS_CODE[ens], d, ai, rep], runs=[])
    for zw in WIDTHS:
        h = zw / (ec.C_STAR * d)
        o = ec.fap_margin(inst, h, time_limit=tlim)     # cold start at every width
        out['runs'].append(dict(zeta_width_target=zw, zeta=[ec.C_STAR * d * o['lower'], ec.C_STAR * d * o['upper']],
                                label=label(o['lower'], o['upper']), iterations=o['iterations'],
                                termination=o['termination_reason'], elapsed=o['elapsed']))
    # naive fixed-tolerance classifier at theta = 0 from W0 = 0
    W = np.zeros((d, d))
    naive = {}
    for k in range(1, max(NAIVE_K) + 1):
        W, lam, V = inst.dr_step(W, 0.0)
        if k in NAIVE_K:
            lam, V = np.linalg.eigh(W)
            pn = float(np.sqrt(np.sum(np.clip(lam, 0, None) ** 2)))
            naive[k] = dict(normP=pn, label='feasible' if pn < NAIVE_TOL else 'infeasible')
    out['naive'] = naive
    return out


def main():
    dlist = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [12, 24, 32, 48]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    tasks = [(ens, d, 0.0, r, 300.0) for d in dlist for ens in ('rank_one', 'haar') for r in range(n)]
    tasks.sort(key=lambda t: -t[1])
    t0 = time.time()
    if os.environ.get('SUMMARIZE_ONLY'):
        recs = [json.loads(l) for l in open('tolerance_instances.jsonl')]
    else:
        with Pool(16) as pool:
            recs = pool.map(one, tasks, chunksize=1)
        recs = json.loads(json.dumps(recs))   # str keys, as after reload
        with open('tolerance_instances.jsonl', 'w') as fh:
            for r in recs:
                fh.write(json.dumps(r) + '\n')
    rep = dict(widths=WIDTHS, naive_iterations=NAIVE_K, naive_threshold=NAIVE_TOL, cells=[], elapsed_s=time.time() - t0)
    for d in dlist:
        for ens in ('rank_one', 'haar'):
            R = [r for r in recs if r['d'] == d and r['ensemble'] == ens]
            nR = len(R)
            per_w = []
            finest = [r['runs'][-1] for r in R]
            for j, zw in enumerate(WIDTHS):
                labs = [r['runs'][j]['label'] for r in R]
                f = labs.count('feasible'); u = labs.count('unresolved'); i = labs.count('infeasible')
                # sign flips relative to the finest run (only resolved-vs-resolved disagreements are flips)
                flips = sum(1 for r in R if r['runs'][j]['label'] != 'unresolved' and r['runs'][-1]['label'] != 'unresolved'
                            and r['runs'][j]['label'] != r['runs'][-1]['label'])
                mids = np.array([np.mean(r['runs'][j]['zeta']) for r in R])
                fmid = np.array([np.mean(r['runs'][-1]['zeta']) for r in R])
                per_w.append(dict(zeta_width_target=zw, feasible=f, infeasible=i, unresolved=u,
                                  p_fit_bounds=[f / nR, (f + u) / nR], resolved_sign_flips_vs_finest=flips,
                                  widths_reached=int(sum(r['runs'][j]['termination'] == 'width_reached' for r in R)),
                                  max_abs_midpoint_shift_vs_finest=float(np.abs(mids - fmid).max()),
                                  mean_midpoint=float(mids.mean()), var_midpoint=float(mids.var(ddof=1)),
                                  median_iterations=float(np.median([r['runs'][j]['iterations'] for r in R]))))
            nv = []
            for k in NAIVE_K:
                wrong = sum(1 for r in R if r['runs'][-1]['label'] != 'unresolved'
                            and r['naive'][str(k)]['label'] != r['runs'][-1]['label'])
                fn = sum(1 for r in R if r['naive'][str(k)]['label'] == 'feasible')
                nv.append(dict(iterations=k, naive_p_fit=fn / nR, misclassified_vs_certified=wrong))
            rep['cells'].append(dict(d=d, ensemble=ens, n=nR, by_width=per_w, naive=nv))
    json.dump(rep, open('tolerance_report.json', 'w'), indent=1)
    for c in rep['cells']:
        print(c['d'], c['ensemble'], [(w['zeta_width_target'], w['unresolved'], w['resolved_sign_flips_vs_finest']) for w in c['by_width']],
              [(x['iterations'], x['misclassified_vs_certified']) for x in c['naive']])


if __name__ == '__main__':
    main()
