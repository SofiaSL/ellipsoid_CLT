"""ZO2-WP04 Experiment B: coupled-prefix thresholds N_theta of the row mixture
nu_theta=(1-theta)Law(H)+theta Law(Q) on a fixed theta grid, with common random numbers.

Per rep: U_i ~ Unif(0,1), H_i canonical Frobenius Gaussian (iid N(0,1) svec coords),
g_i ~ N(0,I_d), Q_i = (svec(g_i g_i^T) - svec I)/sqrt2, i=1..Mmax.  row_i(theta)=Q_i if U_i<theta.
Threshold = largest feasible prefix (common-level event, trace-d gauge), found with the ZO-WP06
certified sign oracle (prefix_threshold.PrefixInstance / sign_query, FAP sign-only), by
bracketing from the previous grid value and bisection.  Exact reuse: if no label among the first
N_prev+1 rows changes between consecutive grid points, N is unchanged (feasibility of every prefix
m<=N_prev+1 is identical, and feasibility is monotone in m).
Labels are float64 a-posteriori certificates, not exact arithmetic; unresolved -> interval.
Usage: python3 mixture_threshold.py OUT.jsonl d n [workers] [rep0]
"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import scipy.linalg as sla
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ellcore as ec
import prefix_threshold as pt
from multiprocessing import Pool

MASTER = 0x20B204
THETAS = [0.0, 1/256, 1/128, 1/64, 1/32, 1/16, 1/8, 3/16, 1/4, 3/8, 1/2, 5/8, 3/4, 7/8, 1.0]
BUDGET = 300.0


def threshold(cd, Frows, start, Mmax, d):
    Mfull = np.column_stack([cd.vecI, (Frows[1:] - Frows[0]).T])
    Qf, Rf = sla.qr(Mfull, mode='economic')
    cache = {}

    def lab(m):
        if m not in cache:
            cache[m] = pt.sign_query(cd, Frows, Qf, Rf, m, d, BUDGET)
        return cache[m][0]
    lo = hi = None
    unresolved = []
    m0 = start
    # bracket: find lo feasible, hi infeasible, starting at m0 (test m0 and m0+1 first)
    a = lab(m0)
    if a == 1:
        lo = m0
        step = 1
        m = m0
        while True:
            m = min(m + step, Mmax)
            L = lab(m)
            if L == 0: hi = m; break
            if L == 1: lo = m
            else: unresolved.append(m)
            if m >= Mmax: break
            step *= 2
    elif a == 0:
        hi = m0
        step = 1
        m = m0
        while True:
            m = max(m - step, 1)
            L = lab(m)
            if L == 1: lo = m; break
            if L == 0: hi = m
            else: unresolved.append(m)
            if m <= 1: break
            step *= 2
    else:
        unresolved.append(m0)
        # walk outward to find certified labels on both sides
        k = 1
        while lo is None or hi is None:
            if lo is None and m0 - k >= 1:
                if lab(m0 - k) == 1: lo = m0 - k
            if hi is None and m0 + k <= Mmax:
                if lab(m0 + k) == 0: hi = m0 + k
            k *= 2
            if k > Mmax: break
    if lo is not None and hi is not None:
        # bisection; unresolved midpoints shrink the bracket from the other side if possible
        while hi - lo > 1:
            mid = (lo + hi) // 2
            L = lab(mid)
            if L == 1: lo = mid
            elif L == 0: hi = mid
            else:
                unresolved.append(mid)
                # try all integers in (lo,hi) except resolved ones, nearest to mid first
                cand = sorted(range(lo + 1, hi), key=lambda x: abs(x - mid))
                moved = False
                for c in cand:
                    if c in cache and cache[c][0] is None: continue
                    Lc = lab(c)
                    if Lc == 1 and c > lo: lo = c; moved = True; break
                    if Lc == 0 and c < hi: hi = c; moved = True; break
                if not moved: break
    nq = len(cache)
    secs = sum(v[4] for v in cache.values())
    return lo, (hi - 1 if hi is not None else None), nq, secs, sorted(set(unresolved))


def run_one(task):
    d, rep = task
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(d, rep))))
    cd = ec.Coords(d)
    mu = d * (d + 1) / 4
    Mmax = min(cd.p - 1, int(np.ceil(mu + 5 * d)))
    U = rng.random(Mmax)
    Hr = rng.standard_normal((Mmax, cd.p))
    g = rng.standard_normal((Mmax, d))
    Qr = (cd.rank_one_rows(g) - cd.vecI[None, :]) / np.sqrt(2)
    t0 = time.time()
    out = []
    prev_lab = None; prev = None
    for th in THETAS:
        labq = U < th
        if prev is not None and prev[0] is not None and prev[1] is not None:
            upto = min(prev[1] + 2, Mmax)          # rows 1..N_hi+1 determine N
            if np.array_equal(labq[:upto], prev_lab[:upto]):
                out.append(dict(theta=th, N_lower=prev[0], N_upper=prev[1], queries=0, solve_seconds=0.0,
                                unresolved=[], reused=True, nQ_prefix=int(labq[:upto].sum())))
                prev_lab = labq
                continue
        F = np.where(labq[:, None], Qr, Hr)
        start = int(round(mu)) if prev is None or prev[0] is None else prev[0]
        lo, hi, nq, secs, unr = threshold(cd, F, start, Mmax, d)
        upto = min((hi if hi is not None else Mmax) + 1, Mmax)
        out.append(dict(theta=th, N_lower=lo, N_upper=hi, queries=nq, solve_seconds=round(secs, 3),
                        unresolved=unr, reused=False, nQ_prefix=int(labq[:upto].sum())))
        prev = (lo, hi); prev_lab = labq
    return dict(d=d, rep=rep, seed=dict(master=MASTER, spawn_key=[d, rep]), mu_d=mu, Mmax=Mmax,
                certification='float64 a-posteriori FAP sign certificates; not exact arithmetic',
                grid=out, elapsed=round(time.time() - t0, 3))


if __name__ == '__main__':
    out, d, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    rep0 = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    done = set()
    if os.path.exists(out):
        for l in open(out):
            try: done.add(json.loads(l)['rep'])
            except Exception: pass
    tasks = [(d, r) for r in range(rep0, rep0 + n) if r not in done]
    t0 = time.time()
    with Pool(workers) as pool, open(out, 'a') as fh:
        for k, r in enumerate(pool.imap(run_one, tasks, chunksize=1)):
            fh.write(json.dumps(r) + '\n'); fh.flush()
            if k % 20 == 0:
                print(k, r['rep'], [(x['N_lower'], x['N_upper']) for x in r['grid']][::4], r['elapsed'],
                      round(time.time() - t0, 1), flush=True)
    print('done', time.time() - t0, flush=True)
