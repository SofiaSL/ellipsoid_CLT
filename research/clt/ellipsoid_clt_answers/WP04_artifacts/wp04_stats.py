"""Witness statistics at criticality m = round(p/2 - alpha*d).
Usage: python3 wp04_stats.py OUT.json  (seeds fixed inside)."""
import sys, json, time
import numpy as np
from wp04_core import *

def one(d, m, rng, do_qp=True):
    V = rng.standard_normal((d, m)) / np.sqrt(d)
    geo = geometry(V); sol = solve_tau(geo)
    tau = sol['tau']; X, Z, W, Y = sol['X'], sol['Z'], sol['W'], geo['Y']
    ew = np.linalg.eigvalsh(W); ez = np.linalg.eigvalsh(Z)
    EP, wP, EQ, zQ = split_blocks(sol)
    rho, r = len(wP), len(zQ)
    y, res = dual_coeffs(geo, sol)
    # Gram of centered features on 1^perp
    K = geo['Tm'].T @ geo['Tm']
    kev = np.linalg.eigvalsh(K); lamK = kev[1]  # kev[0] ~ 0 (direction 1)
    C = (d / m) * V @ V.T
    gQ, gP = nondegeneracy(geo, sol, EP, EQ)
    p = d * (d + 1) // 2
    out = dict(d=d, m=m, tau=tau, F=CSTAR * d * tau, cert_gap=float(sol['gap']),
               minW=float(ew.min()), minZ=float(ez.min()),
               rankW=rho, rankZ=r, strict_compl=(rho + r == d),
               pataki_W=(rho * (rho + 1) // 2 <= m - 1), pataki_Z=(r * (r + 1) // 2 <= p - m + 1),
               d_lmaxZ=float(d * ez.max()), d_froZ2=float(d * (Z ** 2).sum()),
               d_zmin=float(d * zQ.min()), wmin=float(wP.min()), d_wmin=float(d * wP.min()),
               Xop=float(np.abs(np.linalg.eigvalsh(X)).max()), Xfro2_over_d=float((X ** 2).sum() / d),
               YmI_fro2_over_d=float(((Y - np.eye(d)) ** 2).sum() / d),
               d_y2=float(d * (y @ y)), deloc_y=float(np.sqrt(m) * np.abs(y).max() / np.linalg.norm(y)),
               m_ymax=float(m * np.abs(y).max()), lamminK=float(lamK), CmI=float(np.abs(np.linalg.eigvalsh(C - np.eye(d))).max()),
               gammaQ=float(gQ), gammaP=float(gP), dual_resid=float(res))
    if do_qp:
        # random unit Ydot in S_0
        c = rng.standard_normal(geo['B0'].shape[1]); c /= np.linalg.norm(c)
        Yd = np.tensordot(c, geo['Bmats'], axes=(0, 0))
        val, lamS, dimred, dimPP = qp_curvature(geo, sol, Yd, EP, wP, EQ, zQ)
        h = 2e-3
        tp = solve_tau(geo, Y + h * Yd)['tau']; tm = solve_tau(geo, Y - h * Yd)['tau']
        fd2 = (tp - 2 * tau + tm) / h ** 2
        out.update(qp_minus_d2tau=float(val), fd_minus_d2tau=float(-fd2), schur_lammin=float(lamS),
                   schur_dim=dimred, crude_bound=float(2 * zQ.max() / wP.min() / gQ ** 2))
    return out

if __name__ == '__main__':
    outpath = sys.argv[1]
    res = []
    t0 = time.time()
    for d, N in [(6, 60), (8, 60), (10, 50), (12, 40), (14, 30), (16, 24), (20, 12)]:
        p = d * (d + 1) // 2
        for alpha in [0.0]:
            m = int(round(p / 2 - alpha * d))
            rng = np.random.default_rng(1000 * d + 7)
            for k in range(N):
                try:
                    o = one(d, m, rng, do_qp=(d <= 16)); o['seed_index'] = k; res.append(o)
                except Exception as ex:
                    res.append(dict(d=d, m=m, seed_index=k, error=repr(ex)))
        print(d, 'done', round(time.time() - t0, 1), flush=True)
    json.dump(res, open(outpath, 'w'), indent=0)
