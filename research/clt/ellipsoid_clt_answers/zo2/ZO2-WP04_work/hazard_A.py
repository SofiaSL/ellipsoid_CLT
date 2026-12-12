"""ZO2-WP04 Experiment A (derived verbatim from ZO-WP06 hazard_study.py; only MASTER, THETAS, ALPHAS, and the
imap order changed): local signed hazard on a prespecified (d, theta, alpha) grid.

Model (ZO model_and_units): rows of the mixture nu_theta = (1-theta) Law(H) + theta Law(Q),
H canonical Gaussian on Sym_d, Q=(g g^T - I)/sqrt2.  Common-level event E_m (trace-d gauge).
Cavity = m-1 iid nu_theta rows.  For a feasible cavity, K fresh H rows and K fresh Q rows
are each appended separately and the m-row event is tested.  Per cavity c:
   a_c = 1{cav feasible} (kH/K - kR/K)              E a_c = Delta_theta(m)
   b_c = 1{cav feasible} ((1-theta) kH/K + theta kR/K)  E b_c = p_theta(m) = q(m-1)-q(m)
Ratio statistic d*Delta/p with cavity-clustered (bootstrap over cavities) intervals.
Every feasibility label is a float64 numerical certificate (FAP sign-only bracket, FND-C009
certificates evaluated a posteriori); NOT exact arithmetic.  A solve whose bracket still
contains 0 at its budget is recorded as None ('unresolved') and propagated as an interval.
Seeds: SeedSequence(0x20B2A4, spawn_key=(d, theta_index, alpha_index, cavity)).
Usage: python3 hazard_study.py OUT.jsonl d theta_index alpha_index C K [workers]"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import ellcore as ec
from multiprocessing import Pool
MASTER = 0x20B2A4
THETAS = [0.0, 1/64, 1/16, 1/8, 1/4, 1/2, 1.0]
ALPHAS = [0.0]


def rows(cd, n, kind, rng):
    if kind == 'H':
        return rng.standard_normal((n, cd.p))
    g = rng.standard_normal((n, cd.d))
    return (cd.rank_one_rows(g) - cd.vecI[None, :]) / np.sqrt(2)


def feasible(cd, F, budget=600.0):
    inst = ec.TraceInstance(cd, F, need_complement=False)
    o = ec.fap_margin(inst, 1e-4 / (ec.C_STAR * cd.d * cd.d), time_limit=budget, sign_only=True)
    if o['lower'] >= 0: return 1
    if o['upper'] < 0: return 0
    return None


def one(task):
    d, ti, ai, c, K = task
    theta, alpha = THETAS[ti], ALPHAS[ai]
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(d, ti, ai, c))))
    cd = ec.Coords(d)
    m = ec.m_rule(d, alpha)
    lab = rng.random(m - 1) < theta          # True -> Q row
    nQ = int(lab.sum())
    Fc = np.empty((m - 1, cd.p))
    Fc[lab] = rows(cd, nQ, 'Q', rng)
    Fc[~lab] = rows(cd, m - 1 - nQ, 'H', rng)
    t0 = time.time()
    f = feasible(cd, Fc)
    rec = dict(d=d, theta=theta, alpha=alpha, m=m, cavity=c, n_Q_in_cavity=nQ, K=K,
               seed=[MASTER, d, ti, ai, c], cav_feasible=f, kills_H=None, kills_R=None)
    FH = rows(cd, K, 'H', rng); FR = rows(cd, K, 'Q', rng)   # drawn always (stream stability)
    if f == 1:
        outH = [feasible(cd, np.vstack([Fc, FH[k:k+1]])) for k in range(K)]
        outR = [feasible(cd, np.vstack([Fc, FR[k:k+1]])) for k in range(K)]
        rec['fresh_H_feasible'] = outH; rec['fresh_R_feasible'] = outR
    rec['seconds'] = time.time() - t0
    return rec


if __name__ == '__main__':
    out, d, ti, ai, C, K = sys.argv[1], *map(int, sys.argv[2:7])
    w = int(sys.argv[7]) if len(sys.argv) > 7 else 12
    with Pool(w) as pool, open(out, 'a') as fh:
        for r in pool.imap(one, [(d, ti, ai, c, K) for c in range(C)], chunksize=4):
            fh.write(json.dumps(r) + '\n'); fh.flush()
    print('done', out)
