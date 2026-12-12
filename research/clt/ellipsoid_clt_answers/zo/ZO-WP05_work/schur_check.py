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
    # ---- ZO-WP05-Q03: explicit kernel/range Schur complement ----
    U_, sv, Vt = np.linalg.svd(P @ A0, full_matrices=True)
    rk = int((sv > 1e-9 * sv[0]).sum()); Rg = Vt[:rk].T; Kr = Vt[rk:].T
    Kt = Hk                                   # -D^2 smin_beta on Sym0 (PSD)
    eK = np.linalg.eigvalsh(Kt)
    Ablk = Kr.T @ (Kt + mu * np.eye(n0)) @ Kr
    Bblk = Kr.T @ Kt @ Rg
    Cblk = Rg.T @ Kt @ Rg
    Dblk = Rg.T @ (TT / lam) @ Rg
    DC = Dblk + Cblk + mu * np.eye(rk)
    Sk = Ablk - Bblk @ np.linalg.solve(DC, Bblk.T)
    Ah = np.linalg.cholesky(Ablk); Ahi = np.linalg.inv(Ah)
    rel = np.linalg.eigvalsh(Ahi @ (Bblk @ np.linalg.solve(DC, Bblk.T)) @ Ahi.T)
    eps_actual = float(rel.max())
    normK = float(eK.max()); dmin = float(np.linalg.eigvalsh(Dblk).min())
    eps_bound = lam * normK / (lam * normK + dmin * lam) if False else normK / (normK + dmin)
    # <Z,h> on ker T equals mu <Y,h>
    X = np.eye(d) + np.tensordot(y, Bas, axes=(0, 0)); s_, x_, O_, z_ = gibbs(X, beta); Zb = (O_ * z_) @ O_.T
    zc = np.einsum('ab,kab->k', Zb, Bas)
    kerZ = float(np.linalg.norm(Kr.T @ zc)); kerZpred = float(mu * np.linalg.norm(Kr.T @ y))
    # contracted inverse of random traceless directions: exact vs Schur two-sided and representation bound
    Hinv = np.linalg.inv(H)
    rows = []
    Kd = kappa(x_, z_, beta)
    Bt = np.einsum('ai,kab,bj->kij', O_, Bas, O_)
    for t in range(10):
        v = rng.standard_normal(n0); v /= np.linalg.norm(v)
        exact = float(v @ Hinv @ v)
        vK = Kr.T @ v; vR = Rg.T @ v
        kerpart = float(vK @ np.linalg.solve(Ablk, vK))
        upper = 2 * kerpart / (1 - eps_actual) + float(vR @ vR) / dmin * (1 + 0.5 / (1 - eps_actual))
        # representation bound with threshold delta on eigen-pair weights: min ||w||^2/delta, P_K Pi_delta w = vK
        reps = {}
        for delta in [1e-3, 1e-2, 1e-1]:
            mask = (Kd >= delta).astype(float)
            # coordinates of basis directions restricted to large-weight entries
            Pm = np.einsum('kij,ij,lij->kl', Bt, mask, Bt)      # Pi_delta in Sym0 coords
            G = Kr.T @ Pm                                       # w -> P_K Pi_delta w
            wsol = np.linalg.lstsq(G, vK, rcond=None)[0]
            ok = np.linalg.norm(G @ wsol - vK) < 1e-8
            reps[str(delta)] = float(wsol @ wsol / delta) if ok else None
        rows.append(dict(exact=exact, ker_part=kerpart, schur_upper=upper, rep_bounds=reps))
    return dict(d=d, m=m, seed=seed, eps_actual=eps_actual, eps_bound=float(eps_bound), normK_over_beta=normK / beta,
                normK_over_d=normK / d, dmin_over_d2=dmin / d ** 2, ker_Z_norm=kerZ, ker_Z_pred=kerZpred,
                d_lmaxZ=float(d * z_.max()), contracted=rows)


if __name__ == '__main__':
    jobs = [(d, 88000 + 100 * d + s) for d in [8, 12, 16] for s in range(3)]
    with Pool(4) as pool:
        out = pool.map(run, jobs)
    json.dump(out, open(sys.argv[1], 'w'), indent=0)
    print('done')
