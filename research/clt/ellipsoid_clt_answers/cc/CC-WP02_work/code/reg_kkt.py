"""Regularized retained-intercept KKT Hessian at the actual endpoint (rows B_i=Q_i=(gg^T-I)/sqrt2),
V=max_{TrX=d,z}[s_beta(X)-(mu/2)||X-I||^2-(1/(2lam))sum(<B_i,X>+z)^2], beta=d^2, mu=d^-4, lam=1, m=round(p/2).
Reports: global lambda_min of the (z-eliminated) Hessian H, its compression to ker T (equal-measurement
directions), Sherman-Morrison leverages ell_i and 1/(1+ell_i), contracted inverse on random traceless
directions and on row directions, residual scale sum y_i^2, dual flatness of the Gibbs density.
Usage: python3 reg_kkt.py OUT.json"""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from multiprocessing import Pool


def sym0_basis(d):
    B = []
    for i in range(d - 1):           # traceless diagonal: orthonormalize e_i e_i^T - I/d
        pass
    D = np.zeros((d, d - 1))
    for k in range(d - 1):
        v = np.zeros(d); v[:k + 1] = 1; v[k + 1] = -(k + 1); D[:, k] = v / np.linalg.norm(v)
    for k in range(d - 1):
        B.append(np.diag(D[:, k]))
    for i in range(d):
        for j in range(i + 1, d):
            E = np.zeros((d, d)); E[i, j] = E[j, i] = 1 / np.sqrt(2); B.append(E)
    return np.array(B)


def gibbs(X, beta):
    x, O = np.linalg.eigh(X)
    a = -beta * (x - x.min()); w = np.exp(a); z = w / w.sum()
    return x.min() - np.log(w.sum()) / beta, x, O, z


def kappa(x, z, beta):
    n = len(x); K = np.empty((n, n))
    for i in range(n):
        for j in range(n):
            dx = x[j] - x[i]
            K[i, j] = z[i] * beta if (i == j or abs(dx) < 1e-14) else (z[i] - z[j]) / dx
    return K


def run(args):
    d, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = int(round(p / 2)); beta = float(d * d); mu = float(d) ** -4; lam = 1.0
    g = rng.standard_normal((m, d))
    Bs = (np.einsum('ia,ib->iab', g, g) - np.eye(d)[None]) / np.sqrt(2)
    Bas = sym0_basis(d); n0 = len(Bas)
    A0 = np.einsum('iab,kab->ik', Bs, Bas)
    bI = np.einsum('iaa->i', Bs)
    P = np.eye(m) - np.ones((m, m)) / m
    TT = A0.T @ P @ A0
    y = -np.linalg.lstsq(P @ A0, P @ bI, rcond=None)[0]       # exact affine (min-norm) start = Y - I
    Ymin = np.tensordot(y, Bas, axes=(0, 0))
    def obj(y):
        X = np.eye(d) + np.tensordot(y, Bas, axes=(0, 0))
        s = gibbs(X, beta)[0]; r = P @ (A0 @ y + bI)
        return s - mu / 2 * y @ y - (r @ r) / (2 * lam)
    for it in range(200):
        X = np.eye(d) + np.tensordot(y, Bas, axes=(0, 0))
        s, x, O, z = gibbs(X, beta)
        Zb = (O * z) @ O.T
        zc = np.einsum('ab,kab->k', Zb, Bas)
        r = P @ (A0 @ y + bI)
        grad = zc - mu * y - A0.T @ r / lam
        Bt = np.einsum('ai,kab,bj->kij', O, Bas, O)
        K = kappa(x, z, beta)
        Hk = np.einsum('ij,kij,lij->kl', K, Bt, Bt) - beta * np.outer(zc, zc)
        H = Hk + mu * np.eye(n0) + TT / lam
        step = np.linalg.solve(H, grad)
        f0 = obj(y); t = 1.0
        while obj(y + t * step) < f0 - 1e-14 and t > 1e-10: t /= 2
        y = y + t * step
        if np.linalg.norm(grad) < 1e-11 and t == 1.0: break
    X = np.eye(d) + np.tensordot(y, Bas, axes=(0, 0))
    s, x, O, z = gibbs(X, beta); Zb = (O * z) @ O.T
    zc = np.einsum('ab,kab->k', Zb, Bas)
    Bt = np.einsum('ai,kab,bj->kij', O, Bas, O); K = kappa(x, z, beta)
    Hk = np.einsum('ij,kij,lij->kl', K, Bt, Bt) - beta * np.outer(zc, zc)
    H = Hk + mu * np.eye(n0) + TT / lam
    eH = np.linalg.eigvalsh(H)
    # kernel of T (equal-measurement traceless directions)
    U_, sv, Vt = np.linalg.svd(P @ A0, full_matrices=True)
    rk = int((sv > 1e-9 * sv[0]).sum()); Nk = Vt[rk:].T
    Ck = Nk.T @ (Hk) @ Nk; eCk = np.linalg.eigvalsh(Ck)
    Hinv = np.linalg.inv(H)
    # retained-intercept full Hessian and leverages
    a = np.hstack([A0, np.ones((m, 1))])
    Hf = np.zeros((n0 + 1, n0 + 1)); Hf[:n0, :n0] = Hk + mu * np.eye(n0); Hf += a.T @ a / lam
    Hfi = np.linalg.inv(Hf)
    lev = []
    for i in range(m):
        ai = a[i]; q = ai @ Hfi @ ai / lam      # = ell/(1+ell)
        lev.append(q)
    lev = np.array(lev); ell = lev / (1 - lev)
    Ar = rng.standard_normal((20, n0)); Ar /= np.linalg.norm(Ar, axis=1)[:, None]
    contr = np.einsum('tk,kl,tl->t', Ar, Hinv, Ar)
    rowdir = A0 / np.linalg.norm(A0, axis=1)[:, None]
    contr_row = np.einsum('ik,kl,il->i', rowdir, Hinv, rowdir)
    r = P @ (A0 @ y + bI); yv = r / lam
    return dict(d=d, m=m, seed=seed, newton_its=it, grad_norm=float(np.linalg.norm(grad)),
                V=float(obj(y)), lmin_X=float(x.min()), Xop=float(np.abs(x).max()), X_fro_over_sqrtd=float(np.linalg.norm(X) / np.sqrt(d)),
                Ymin_lmin=float(1 + np.linalg.eigvalsh(Ymin).min()),
                d_lmaxZ=float(d * z.max()), d_froZ2=float(d * (z ** 2).sum()),
                H_lmin=float(eH.min()), H_lmin_over_mu=float(eH.min() / mu), H_lmax=float(eH.max()),
                ker_dim=int(Nk.shape[1]), ker_curv_lmin=float(eCk.min()), ker_curv_lmin_times_d=float(d * eCk.min()),
                Tgram_min_over_d2=float(sv[:rk].min() ** 2 / d ** 2),
                inv_one_plus_ell_median=float(np.median(1 / (1 + ell))), inv_one_plus_ell_max=float(np.max(1 / (1 + ell))),
                ell_median=float(np.median(ell)),
                contracted_random_median=float(np.median(contr)), contracted_random_max=float(contr.max()),
                contracted_row_median=float(np.median(contr_row)), global_inv_norm=float(1 / eH.min()), ridge_inv=float(1 / mu),
                sum_y2=float(yv @ yv), d3_sum_y2=float(d ** 3 * (yv @ yv)), d2_sum_y2=float(d ** 2 * (yv @ yv)))


if __name__ == '__main__':
    jobs = [(d, 88000 + 100 * d + s) for d in [8, 10, 12, 14, 16] for s in range(3)]
    with Pool(4) as pool:
        out = pool.map(run, jobs)
    json.dump(out, open(sys.argv[1], 'w'), indent=0)
    print('done')
