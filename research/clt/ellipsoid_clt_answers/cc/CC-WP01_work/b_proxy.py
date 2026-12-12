"""CC-Q01.4 direct-SDP check of the radial-preserving angular-Gaussian proxy
B_i = T_i e + s_i H_i^0 (e=I/sqrt(d), R_i~chi2_d, T_i=(R_i-d)/sqrt(2d), s_i=R_i/sqrt(d(d+2)),
H_i^0 traceless part of an independent canonical Gaussian), at fixed m=round(mu_d-alpha d).
Margin: same raw trace-d gauge, certified by ellcore.fap_margin (float64 a-posteriori).
Seeds: SeedSequence(0xCC0104, spawn_key=(d, alpha_index, rep)).
Usage: python3 b_proxy.py OUT.jsonl d n alpha [workers]"""
import os, sys, json, time
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
sys.path.insert(0, str(_CLT / 'ellipsoid_clt_answers/WP06_artifacts'))
import ellcore as ec
from multiprocessing import Pool
MASTER = 0xCC0104
ALPHAS = [0.0, 0.25]


def one(task):
    d, alpha, rep = task
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(d, ALPHAS.index(alpha), rep))))
    cd = ec.Coords(d)
    m = int(np.floor(d * (d + 1) / 4 - alpha * d + 0.5))
    R = rng.chisquare(d, m)
    T = (R - d) / np.sqrt(2 * d)
    s = R / np.sqrt(d * (d + 2))
    H = rng.standard_normal((m, cd.p))
    tr = cd.trace_of_svec(H)
    H0 = H - np.outer(tr / d, cd.vecI)
    F = np.outer(T / np.sqrt(d), cd.vecI) + s[:, None] * H0
    inst = ec.TraceInstance(cd, F, need_complement=False)
    zw = 0.01
    o = ec.fap_margin(inst, zw / (ec.C_STAR * d), time_limit=1800)
    lo, hi = o['lower'], o['upper']
    return dict(ensemble='B', d=d, m=m, alpha_eff=(d * (d + 1) / 4 - m) / d, rep=rep,
                seed=[MASTER, d, ALPHAS.index(alpha), rep], zeta=[ec.C_STAR * d * lo, ec.C_STAR * d * hi],
                label=1 if lo >= 0 else (0 if hi < 0 else None), termination=o['termination_reason'])


if __name__ == '__main__':
    out, d, n, alpha = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    w = int(sys.argv[5]) if len(sys.argv) > 5 else 12
    with Pool(w) as pool, open(out, 'a') as fh:
        for r in pool.imap_unordered(one, [(d, alpha, r) for r in range(n)]):
            fh.write(json.dumps(r) + '\n'); fh.flush()
    print('done')
