"""Single-sample influence and row-block Hessians of F = c_star*d*tau_tr (g coordinates).
For each instance: (i) resampling influence |F(g with g_i resampled) - F(g)| for all i,
(ii) the d x d row-block Hessian (FD of the envelope gradient) for the 3 samples with
largest |y_i|; its operator norm is a lower bound for ||Hess F||_op.
Usage: python3 wp04_influence.py OUT.json"""
import os
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json
import numpy as np
from multiprocessing import Pool
from wp04_core import *
from wp04_grad_hess import gradF_g


def Fval(G):
    d = G.shape[0]
    return CSTAR * d * tau_of_V(G / np.sqrt(d))


def inst(args):
    d, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = p // 2
    G = rng.standard_normal((d, m))
    g0, sol, geo, y = gradF_g(G)
    F0 = CSTAR * d * sol['tau']
    r2 = (G ** 2).sum(0) / d
    infl = np.zeros(m)
    for i in range(m):
        GG = G.copy(); GG[:, i] = rng.standard_normal(d)
        infl[i] = Fval(GG) - F0
    blocks = []
    h = 1e-5
    for i in np.argsort(-np.abs(y))[:3]:
        Hb = np.zeros((d, d))
        for a in range(d):
            E = np.zeros_like(G); E[a, i] = h
            Hb[:, a] = (gradF_g(G + E)[0][:, i] - gradF_g(G - E)[0][:, i]) / (2 * h)
        ev = np.linalg.eigvalsh(sym(Hb))
        blocks.append(dict(i=int(i), y_times_m=float(y[i] * m), r2=float(r2[i]),
                           block_op=float(np.abs(ev).max()),
                           direct=float(2 * CSTAR * abs(y[i]) * np.abs(np.linalg.eigvalsh(sol['X'])).max())))
    return dict(d=d, m=m, seed=seed, F=F0, infl_abs_median=float(np.median(np.abs(infl))),
                infl_abs_mean=float(np.mean(np.abs(infl))), infl_abs_max=float(np.abs(infl).max()),
                infl_sum_sq=float((infl ** 2).sum()), infl_sum_cube=float((np.abs(infl) ** 3).sum()),
                r2_at_max_infl=float(r2[np.argmax(np.abs(infl))]), r2_min=float(r2.min()),
                corr_absinfl_r2=float(np.corrcoef(np.abs(infl), r2)[0, 1]),
                blocks=blocks, row_block_op_max=max(b['block_op'] for b in blocks))


if __name__ == '__main__':
    jobs = [(d, 7000 + 10 * d + s) for d in [8, 12, 16, 20, 24] for s in range(4)]
    with Pool(7) as pool:
        res = pool.map(inst, jobs)
    json.dump(res, open(sys.argv[1], 'w'), indent=0)
    print('done')
