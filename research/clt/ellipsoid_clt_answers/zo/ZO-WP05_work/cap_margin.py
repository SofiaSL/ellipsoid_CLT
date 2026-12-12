"""ZO-WP05-Q04 diagnostic: cone-capped trace margin
  tau_cap(L)=max{s: X in trace-d common-level slice, X-sI in K_L},  K_L={W>=0, W<=(L/d)Tr(W) I},
(equivalently lambda_min(X)>=s and lambda_max(X)<=s+(1-s)L), versus tau. Block SDP with variable
diag(W,V), V=(L/d)TrW I-W, off-diagonal block forced to zero. Actual rows, m=round(p/2).
Float64 diagnostics only. Usage: python3 cap_margin.py OUT.json"""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from multiprocessing import Pool
from wp04_core import geometry, solve_tau, sdp_ipm

LS = [1.0, 1.1, 1.25, 1.5, 2.0]


def tau_cap(geo, L):
    d = geo['d']; n = 2 * d; Bm = geo['Bmats']; Y = geo['Y']
    A = []; b = []
    def blk(Wp=None, Vp=None, F=None):
        Mx = np.zeros((n, n))
        if Wp is not None: Mx[:d, :d] = Wp
        if Vp is not None: Mx[d:, d:] = Vp
        if F is not None: Mx[:d, d:] = F; Mx[d:, :d] = F.T
        return Mx
    for k in range(len(Bm)):
        A.append(blk(Wp=Bm[k])); b.append(np.sum(Bm[k] * (Y - np.eye(d))))
    for i in range(d):          # V + W - (L/d) Tr(W) I = 0, entrywise (upper triangle)
        for j in range(i, d):
            E = np.zeros((d, d)); E[i, j] = E[j, i] = (1.0 if i == j else 0.5)
            Wp = E.copy()
            if i == j: Wp = Wp - (L / d) * np.eye(d)
            A.append(blk(Wp=Wp, Vp=E)); b.append(0.0)
    for i in range(d):
        for j in range(d):
            F = np.zeros((d, d)); F[i, j] = 0.5
            A.append(blk(F=F)); b.append(0.0)
    A = np.array(A); b = np.array(b)
    C = blk(Wp=np.eye(d))
    c = 2.0 + max(0.0, (np.linalg.eigvalsh(Y).max() - 1) / (L - 1))
    W0 = Y + (c - 1) * np.eye(d); V0 = (L / d) * np.trace(W0) * np.eye(d) - W0
    X0 = blk(Wp=W0, Vp=V0)
    Xs, y, S, it = sdp_ipm(A, b, C, tol=1e-11, maxit=120, X0=X0)
    W = Xs[:d, :d]
    return 1 - np.trace(W) / d, float(np.sum(Xs * S)), float(np.abs(np.einsum('kij,ij->k', A, Xs) - b).max())


def run(args):
    d, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = int(round(p / 2))
    V = rng.standard_normal((d, m)) / np.sqrt(d)
    geo = geometry(V); sol = solve_tau(geo)
    tau = sol['tau']; Xop = float(np.abs(np.linalg.eigvalsh(sol['X'])).max())
    rows = []
    for f in LS:
        L = f * 1.5 * np.pi
        tc, gap, res = tau_cap(geo, L)
        rows.append(dict(L_over_3pi2=f, L=L, tau_cap=float(tc), d_gap=float(d * (tau - tc)), ipm_gap=gap, ipm_res=res,
                         cap_inactive_expected=bool(Xop <= tau + (1 - tau) * L)))
    return dict(d=d, m=m, seed=seed, tau=float(tau), Xop=Xop, rows=rows)


if __name__ == '__main__':
    jobs = [(d, 120000 + 100 * d + s) for d in [8, 12, 16] for s in range(6)] + [(20, 122000 + s) for s in range(4)]
    with Pool(4) as pool:
        out = pool.map(run, jobs)
    json.dump(out, open(sys.argv[1], 'w'), indent=0)
    print('done')
