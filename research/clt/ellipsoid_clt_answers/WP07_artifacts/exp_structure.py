"""Structural quantities controlling the depth: ||N*||_F, Tr N*, dual spread ||U_s||_F/(s-tau),
spectral gap of N*-U at zero, and the local linear rate rho_loc = second eigenvalue of J^{1/2} Q J^{1/2}
(linearized alternating-projection map at the limit).  Numerical evidence."""
import numpy as np, json, sys
from wp07_core import *
from tau_ipm import solve_tau_ipm
from tau_solver import fista_restart

def lin_rate(ops, M):
    """M = N*-U (symmetric, assumed nonsingular). Return eigenvalues of J^{1/2}QJ^{1/2} in svec coords."""
    d, p = ops.d, ops.p
    lam, V = np.linalg.eigh(M)
    lp = np.maximum(lam, 0)
    Lm = lam[:, None] - lam[None, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        G = (lp[:, None] - lp[None, :]) / Lm
    same = np.abs(Lm) < 1e-12
    G[same] = (lam[:, None] > 0).repeat(d, 1)[same]
    # J in svec coords: columns J(E_a)
    Jm = np.zeros((p, p))
    for a in range(p):
        e = np.zeros(p); e[a] = 1
        H = smat(e, d)
        Jm[:, a] = svec(V @ (G * (V.T @ H @ V)) @ V.T)
    Jm = 0.5 * (Jm + Jm.T)
    w, U = np.linalg.eigh(Jm); w = np.maximum(w, 0)
    Jh = (U * np.sqrt(w)) @ U.T
    ev = np.linalg.eigvalsh(Jh @ ops.Qm @ Jh)
    return ev

out = []
for d in [int(x) for x in sys.argv[1].split(',')]:
    p = d*(d+1)//2; m = int(round(p/2))
    for model in ['rank1', 'haar']:
        for seed in range(int(sys.argv[2])):
            rng = np.random.default_rng(5000*d+seed+(0 if model=='rank1' else 77))
            ops = Ops(instance(d, m, model, rng))
            lo, hi, info = solve_tau_ipm(ops); tau = 0.5*(lo+hi)
            rec = dict(d=d, model=model, seed=seed, d_tau=d*tau, tau_width=hi-lo)
            for x in [1.0, -1.0]:
                s = tau + x/d; B = s*np.eye(d) - ops.Y
                N, vals = fista_restart(ops, s, 30000, tol=1e-28)
                U = B + ops.Pi(N)
                evN = np.linalg.eigvalsh(N); evU = np.linalg.eigvalsh(U)
                Mx = N - U; evM = np.linalg.eigvalsh(Mx)
                r = dict(NF_over_sqrtd=float(np.linalg.norm(N)/np.sqrt(d)), trN_over_d=float(np.trace(N)/d),
                         rankN=int((evN > 1e-7*evN.max()).sum()),
                         UF=float(np.linalg.norm(U)), spread=float(np.linalg.norm(U)/max(s-tau,1e-300)/np.sqrt(d)) if x>0 else None,
                         rankU=int((evU > 1e-7*max(evU.max(),1e-300)).sum()), gap0_times_d=float(np.abs(evM).min()*d),
                         final_phi=float(vals[-1]))
                if x > 0 and d <= 48:
                    ev = lin_rate(ops, Mx)
                    nonneutral = ev[ev < 1 - 1e-6]
                    r['n_neutral'] = int((ev >= 1 - 1e-6).sum())
                    r['rho_loc'] = float(nonneutral.max())
                    r['one_minus_rho_loc'] = float(1 - nonneutral.max())
                rec[f'x{x}'] = r
            print(json.dumps(rec), flush=True); out.append(rec)
json.dump(out, open(f'structure_full_{sys.argv[1].replace(",","_")}.json', 'w'), indent=1)
