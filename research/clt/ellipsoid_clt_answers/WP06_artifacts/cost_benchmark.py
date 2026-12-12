"""Per-iteration cost (separate from iteration counts): projector build (Householder QR
of the p x m matrix M), application of Q in svec coordinates, PSD projection (eigh),
and one full FAP step; single thread.  Writes cost_benchmark.json.
Note: machine shared with other jobs; timings are medians of repeated runs."""
import os, json, time
os.environ['OMP_NUM_THREADS'] = '1'; os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np
import ellcore as ec

out = []
rng = np.random.default_rng(99)
for d in [8, 16, 24, 32, 48, 64, 96]:
    cd = ec.Coords(d); m = ec.m_rule(d, 0.0)
    F = ec.sample_rank_one(cd, m, rng)
    t = time.perf_counter(); inst = ec.TraceInstance(cd, F, need_complement=False); tb = time.perf_counter() - t
    x = rng.standard_normal(cd.p)
    W = cd.smat(x)
    reps = max(5, int(2000 / d))
    def med(fn):
        ts = []
        for _ in range(reps):
            t = time.perf_counter(); fn(); ts.append(time.perf_counter() - t)
        return float(np.median(ts))
    tq = med(lambda: inst.Qp(x))
    te = med(lambda: np.linalg.eigh(W))
    tsv = med(lambda: cd.smat(cd.svec(W)))
    def fap_step():
        G = cd.smat(inst.Qp(cd.svec(W))) - W
        lam, E = np.linalg.eigh(G)
        return (E * np.clip(lam, 0, None)) @ E.T
    ts_ = med(fap_step)
    tdr = med(lambda: inst.dr_step(W, 0.1))
    out.append(dict(d=d, p=cd.p, m=m, build_QR_s=tb, apply_Q_s=tq, flops_apply_Q_approx=4 * cd.p * m,
                    eigh_s=te, svec_smat_s=tsv, fap_step_s=ts_, dr_step_s=tdr,
                    note='FAP certificate checks (every 10 steps) add one extra Q application and two eigvalsh'))
    print(out[-1], flush=True)
json.dump(out, open('cost_benchmark.json', 'w'), indent=1)
