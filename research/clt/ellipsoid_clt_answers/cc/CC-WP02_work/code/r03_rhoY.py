"""R07-03: operator norm of Y - I for rank-one data via the exact polar decomposition
   Y - I = (1+mu)^{-1} [ X_c - c_theta R_b ],
   X_c = E^* M^{-1} zeta_c,  R_b = E^* M^{-1} b,  c_theta = <zeta_c,b>_{M^-1}/<b,b>_{M^-1},
where E_i = u_i u_i^T - I/d (unit directions), M = Gram(E_i), b_i = 1/r_i^2 = 1+zeta_i,
mu = E zeta = 2/(d-2), zeta_c = zeta - mu.  Conditional on directions, zeta_c is an iid
vector independent of the design.  Also checks Y against the direct construction.
Usage: python3 r03_rhoY.py OUT.json"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '4'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '4')
import numpy as np


def svec_rows(U, d):
    """rows: svec(u u^T - I/d) with sqrt2 off-diagonal scaling; returns m x p."""
    iu = np.triu_indices(d, 1)
    diag = U ** 2 - 1.0 / d                          # m x d  (U is m x d of unit rows)
    off = np.sqrt(2) * U[:, iu[0]] * U[:, iu[1]]
    return np.hstack([diag, off])


def smat(x, d):
    iu = np.triu_indices(d, 1)
    A = np.zeros((d, d)); A[np.diag_indices(d)] = x[:d]
    A[iu] = x[d:] / np.sqrt(2); A[(iu[1], iu[0])] = x[d:] / np.sqrt(2)
    return A


def one(d, m, rng, check_direct=False):
    G = rng.standard_normal((m, d))
    r2 = (G ** 2).sum(1) / d
    U = G / np.sqrt((G ** 2).sum(1))[:, None]
    b = 1.0 / r2
    mu = 2.0 / (d - 2)
    zc = b - 1 - mu
    E = svec_rows(U, d)
    M = E @ E.T
    ev = np.linalg.eigvalsh(M)
    Lc = np.linalg.cholesky(M)
    Minv = lambda v: np.linalg.solve(Lc.T, np.linalg.solve(Lc, v))
    one_ = np.ones(m)
    Mi1 = Minv(one_); Mib = Minv(b); Mizc = Minv(zc)
    s = one_ @ Mi1
    kappa = (b @ Mi1) / (b @ Mib)
    YmI = smat(E.T @ (Minv(kappa * b - one_)), d)
    Xc = smat(E.T @ Mizc, d)
    Rb = smat(E.T @ Mib, d)
    R1 = smat(E.T @ Mi1, d)
    cth = (zc @ Mib) / (b @ Mib)
    recon = (Xc - cth * Rb) / (1 + mu)
    eY = np.linalg.eigvalsh(YmI)
    # sigma_X^2 = Var(zeta) || sum_i W_i^2 ||, W_i = E^* M^{-1} e_i
    varz = 2.0 * d * d / ((d - 2) ** 2 * (d - 4))
    Wcoef = np.linalg.solve(Lc.T, np.linalg.solve(Lc, np.eye(m)))   # M^{-1}
    # sum_i W_i^2 = sum_{jk} (M^{-2})_{jk} E_j E_k ; compute via W_i matrices
    S2 = np.zeros((d, d))
    for i in range(m):
        Wi = smat(E.T @ Wcoef[:, i], d)
        S2 += Wi @ Wi
    sigX = np.sqrt(varz * np.linalg.eigvalsh(S2).max())
    out = dict(d=d, m=m, rhoY=float(-eY.min()), YmI_op=float(np.abs(eY).max()), lam_max_YmI=float(eY.max()),
               YmI_fro2_over_d=float((YmI ** 2).sum() / d), recon_err=float(np.abs(recon - YmI).max()),
               Xc_op=float(np.abs(np.linalg.eigvalsh(Xc)).max()), Xc_lmin=float(np.linalg.eigvalsh(Xc).min()),
               corr_op=float(np.abs(np.linalg.eigvalsh(cth * Rb / (1 + mu))).max()),
               c_theta_times_d=float(cth * d), R1_op_over_sqrtd=float(np.abs(np.linalg.eigvalsh(R1)).max() / np.sqrt(d)),
               R1_fro_over_d=float(np.sqrt(s) / d), s_over_m=float(s / m), oneMone_over_m=float(one_ @ M @ one_ / m),
               lam_min_M=float(ev.min()), lam_max_M=float(ev.max()), sigma_X=float(sigX),
               bound_main=float(2 * np.sqrt(varz * d / ev.min())), bound_corr=float(ev.min() ** -1.5),
               zeta_max=float((b - 1).max()), zeta_min=float((b - 1).min()))
    if check_direct:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from wp04_core import geometry
        geo = geometry((G / np.sqrt(d)).T)
        out['direct_vs_polar_maxdiff'] = float(np.abs(geo['Y'] - np.eye(d) - YmI).max())
    return out


if __name__ == '__main__':
    res = []
    t0 = time.time()
    for d, N in [(10, 6), (16, 6), (24, 6), (32, 5), (48, 4), (64, 3), (80, 2)]:
        p = d * (d + 1) // 2
        for alpha in [-1.0, 0.0, 1.0]:
            m = int(round(p / 2 - alpha * d))
            rng = np.random.default_rng(31000 + 100 * d + int(10 * (alpha + 5)))
            for k in range(N):
                o = one(d, m, rng, check_direct=(d <= 16 and k == 0))
                o.update(alpha=alpha, seed_base=31000 + 100 * d + int(10 * (alpha + 5)), rep=k)
                res.append(o)
        print(d, round(time.time() - t0, 1), flush=True)
    json.dump(res, open(sys.argv[1], 'w'), indent=0)
