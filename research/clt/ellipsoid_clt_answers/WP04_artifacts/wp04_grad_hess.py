"""Gradient identities, congruence invariance, and full Hessians of F = c_star*d*tau_tr
in the original Gaussian coordinates g (v = g/sqrt(d)).
Usage: python3 wp04_grad_hess.py OUT.json"""
import os
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json, time
import numpy as np
from multiprocessing import Pool
from wp04_core import *


def gradF_g(G):
    d, m = G.shape
    V = G / np.sqrt(d)
    gv, sol, geo, y = grad_tau(V)
    return CSTAR * np.sqrt(d) * gv, sol, geo, y


def identity_checks(d, seed):
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = p // 2
    V = rng.standard_normal((d, m)) / np.sqrt(d)
    gv, sol, geo, y = grad_tau(V)
    tau, X, Z = sol['tau'], sol['X'], sol['Z']
    out = dict(d=d, m=m, seed=seed, tau=tau)
    h = 1e-6
    # 1. envelope gradient vs FD in a random direction
    D = rng.standard_normal(V.shape)
    fd = (tau_of_V(V + h * D) - tau_of_V(V - h * D)) / (2 * h)
    out['grad_fd'] = fd; out['grad_formula'] = float(np.sum(gv * D))
    # 2. common-coordinate identity sum_i grad_i v_i^T = -2 tau (Z - X/d)
    Gmat = gv @ V.T
    out['identity_err'] = float(np.abs(Gmat - (-2 * tau * (Z - X / d))).max())
    out['identity_scale'] = float(np.abs(Gmat).max())
    M = rng.standard_normal((d, d))
    fdM = (tau_of_V(V + h * M @ V) - tau_of_V(V - h * M @ V)) / (2 * h)
    out['common_dir_fd'] = fdM; out['common_dir_formula'] = float(-2 * tau * np.sum((Z - X / d) * M))
    # 3. congruence-normalized margin at a whitened configuration
    Vw, _ = whiten(V)
    gvw, solw, geow, yw = grad_tau(Vw)
    tw, Xw, Zw = solw['tau'], solw['X'], solw['Z']
    Gw = -2 * tw * (Zw - Xw / d)
    grad_hat = gvw - (d / m) * Gw @ Vw            # = P_{V-perp} grad tau_tr at C = I
    tau_hat = lambda U: tau_of_V(whiten(U)[0])
    D2 = rng.standard_normal(V.shape)
    out['hat_grad_fd'] = (tau_hat(Vw + h * D2) - tau_hat(Vw - h * D2)) / (2 * h)
    out['hat_grad_formula'] = float(np.sum(grad_hat * D2))
    out['hat_identity_norm'] = float(np.abs(grad_hat @ Vw.T).max())
    out['hat_invariance_fd'] = (tau_hat(Vw + h * M @ Vw) - tau_hat(Vw - h * M @ Vw)) / (2 * h)
    out['tau_hat'] = tw
    # relative gauge comparison
    out['tau_tr_minus_hat_over_tau'] = float((tau - tw) / tau)
    out['CmI'] = float(np.abs(np.linalg.eigvalsh((d / m) * V @ V.T - np.eye(d))).max())
    # covariance-sector share of the gradient norm (g units)
    gF = CSTAR * np.sqrt(d) * gv
    Cm = V @ V.T
    Mproj = (gF @ V.T) @ np.linalg.inv(Cm)
    out['grad_norm2_g'] = float((gF ** 2).sum())
    out['grad_common_share2_g'] = float(((Mproj @ V) ** 2).sum())
    return out


def hessian_instance(args):
    d, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = p // 2
    G = rng.standard_normal((d, m))
    g0, sol, geo, y = gradF_g(G)
    n = d * m; H = np.zeros((n, n)); h = 1e-5
    for j in range(n):
        E = np.zeros(n); E[j] = h; E = E.reshape(d, m, order='F')
        gp = gradF_g(G + E)[0]; gm = gradF_g(G - E)[0]
        H[:, j] = ((gp - gm) / (2 * h)).reshape(-1, order='F')
    asym = np.abs(H - H.T).max() / np.abs(H).max()
    Hs = sym(H)
    ev, U = np.linalg.eigh(Hs)
    top = U[:, np.argmax(np.abs(ev))].reshape(m, d)   # rows = samples (order F: index = i*d + a)
    mass = (top ** 2).sum(1)
    EP, wP, EQ, zQ = split_blocks(sol)
    X = sol['X']
    direct = 2 * CSTAR * np.abs(y).max() * np.abs(np.linalg.eigvalsh(X)).max()
    return dict(d=d, m=m, seed=seed, tau=sol['tau'], F=CSTAR * d * sol['tau'],
                grad_norm=float(np.linalg.norm(g0)), hess_op=float(np.abs(ev).max()),
                hess_fro=float(np.linalg.norm(Hs)), hess_asym_rel=float(asym),
                hess_top_eigs=[float(x) for x in ev[np.argsort(-np.abs(ev))[:5]]],
                top_vec_max_sample_mass=float(mass.max()), direct_term_op_bound=float(direct),
                wmin=float(wP.min()), zmin=float(zQ.min()), rankZ=len(zQ))


if __name__ == '__main__':
    out = dict(identity=[], hessian=[])
    for d in [6, 8, 10, 12]:
        for s in range(3):
            out['identity'].append(identity_checks(d, 500 + 10 * d + s))
    print('identities done', flush=True)
    jobs = [(6, 900 + s) for s in range(8)] + [(8, 910 + s) for s in range(8)] + \
           [(10, 920 + s) for s in range(6)] + [(12, 930 + s) for s in range(4)]
    with Pool(7) as pool:
        out['hessian'] = pool.map(hessian_instance, jobs)
    json.dump(out, open(sys.argv[1], 'w'), indent=0)
    print('done')
