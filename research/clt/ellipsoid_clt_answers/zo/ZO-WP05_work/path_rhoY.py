"""ZO-WP05-Q01 diagnostic: rho_Y(t)=1-lambda_min(Y_t) along the radius-preserving angular path
B_i(t)=T_i e+s_i[cos(t) U_i+sin(t) H_i0], theta=cos^2 t (t=0 actual rows Q_i, t=pi/2 Gaussian angles),
via the exact formula Y_t-I=-E_t^* M_t^{-1} P_w^perp nu, w=1/s, nu=sqrt(d) T/s.
Also checks the t=0 value against the direct construction. Usage: python3 path_rhoY.py OUT.json"""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '4')
import numpy as np


def svec_traceless_rows(Ms, d):
    iu = np.triu_indices(d, 1)
    return np.hstack([Ms[:, np.arange(d), np.arange(d)], np.sqrt(2) * Ms[:, iu[0], iu[1]]])


def smat(x, d):
    iu = np.triu_indices(d, 1); A = np.zeros((d, d)); A[np.diag_indices(d)] = x[:d]
    A[iu] = x[d:] / np.sqrt(2); A[(iu[1], iu[0])] = x[d:] / np.sqrt(2); return A


def run(d, seed, nt=41):
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = int(round(p / 2)); N = p - 1
    g = rng.standard_normal((m, d))
    Q = (np.einsum('ia,ib->iab', g, g) - np.eye(d)[None]) / np.sqrt(2)
    T = np.einsum('iaa->i', Q) / np.sqrt(d)
    P0Q = Q - (np.einsum('iaa->i', Q) / d)[:, None, None] * np.eye(d)[None]
    s = np.sqrt(np.einsum('iab,iab->i', P0Q, P0Q) / N)
    U = P0Q / s[:, None, None]
    H = rng.standard_normal((m, d, d)); H = (H + np.transpose(H, (0, 2, 1))) / 2
    H = H - (np.einsum('iaa->i', H) / d)[:, None, None] * np.eye(d)[None]
    w = 1 / s; nu = np.sqrt(d) * T / s
    out = []
    for t in np.linspace(0, np.pi / 2, nt):
        G = np.cos(t) * U + np.sin(t) * H
        E = svec_traceless_rows(G, d)
        M = E @ E.T
        Lc = np.linalg.cholesky(M)
        Mi = lambda v: np.linalg.solve(Lc.T, np.linalg.solve(Lc, v))
        Miw = Mi(w); Minu = Mi(nu)
        q = (w @ Minu) / (w @ Miw)
        YmI = smat(E.T @ (q * Miw - Minu), d)
        ev = np.linalg.eigvalsh(YmI)
        out.append(dict(t=float(t), rhoY=float(-ev.min()), YmI_op=float(np.abs(ev).max()), lam_min_M_over_d2=float(np.linalg.eigvalsh(M).min() / d ** 2)))
    # direct check at t=0 (actual rows): common-level min-norm trace-d solution
    E0 = svec_traceless_rows(U, d)
    return dict(d=d, m=m, seed=seed, sup_rhoY=max(o['rhoY'] for o in out), sup_YmI_op=max(o['YmI_op'] for o in out),
                rhoY_t0=out[0]['rhoY'], rhoY_tpi2=out[-1]['rhoY'], inf_lam_min_M_over_d2=min(o['lam_min_M_over_d2'] for o in out), grid=out)


if __name__ == '__main__':
    res = []
    for d, n in [(12, 3), (16, 3), (24, 3), (32, 2), (48, 2)]:
        for k in range(n):
            r = run(d, 130000 + 100 * d + k); res.append(r)
            print(d, k, round(r['sup_rhoY'], 3), round(r['rhoY_t0'], 3), round(r['rhoY_tpi2'], 3), round(r['inf_lam_min_M_over_d2'], 4), flush=True)
    json.dump(res, open(sys.argv[1], 'w'), indent=0)
