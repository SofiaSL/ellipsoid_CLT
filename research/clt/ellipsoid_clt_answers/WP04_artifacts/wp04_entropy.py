"""Entropy-regularized trace margin phi_eps(Y') = min_{Z in D_S} <Y',Z> + eps Tr Z log Z
               = max_{N in S^perp} -eps log Tr exp(-(Y'+N)/eps)   (Gibbs duality).
Checks the exact curvature formula
   -d2 phi_eps[Ydot] = min_{N in S_0^perp} sum_{ij} kappa_ij (Ydot+N)_ij^2,
   kappa_ij = (z_i-z_j)/(x_j-x_i) (i!=j), kappa_ii = z_i/eps,
in the eigenbasis of the soft-min optimizer X_eps, against finite differences, the
unregularized block QP, and the crude RAD-C012 bound lambda_max(Z)||Ydot||^2/eps.
Usage: python3 wp04_entropy.py OUT.json"""
import os
os.environ.setdefault('OMP_NUM_THREADS', '2')
import sys, json
import numpy as np
from wp04_core import *


def perp_S_basis(geo):
    basis = geo['basis']; d = geo['d']
    Sb = np.column_stack([geo['UT'], geo['Iv'] / np.sqrt(d)])
    Q, _ = np.linalg.qr(Sb)
    U, s, _ = np.linalg.svd(Q, full_matrices=True)
    Np = U[:, Q.shape[1]:]
    return np.array([smat(Np[:, l], basis) for l in range(Np.shape[1])])


def gibbs(X, eps):
    x, E = np.linalg.eigh(X)
    a = -(x - x.min()) / eps
    w = np.exp(a); z = w / w.sum()
    val = x.min() - eps * np.log(w.sum())
    return val, x, E, z


def kappa_matrix(x, z, eps):
    n = len(x)
    K = np.empty((n, n))
    for i in range(n):
        for j in range(n):
            if i == j:
                K[i, j] = z[i] / eps
            else:
                dx = x[j] - x[i]
                if abs(dx) < 1e-12:
                    K[i, j] = z[i] / eps
                else:
                    K[i, j] = (z[i] - z[j]) / dx
    return K


def entropic(geo, Yp, eps, Nb, c0=None, iters=200):
    k = len(Nb)
    c = np.zeros(k) if c0 is None else c0.copy()
    for it in range(iters):
        X = Yp + np.tensordot(c, Nb, axes=(0, 0))
        val, x, E, z = gibbs(X, eps)
        Nt = np.einsum('ai,lab,bj->lij', E, Nb, E)        # basis in eigenbasis
        g = np.einsum('i,lii->l', z, Nt)                   # <Z, N_l>
        Kp = kappa_matrix(x, z, eps)
        Hm = -np.einsum('ij,lij,kij->lk', Kp, Nt, Nt) + np.outer(g, g) / eps
        step = np.linalg.solve(Hm, -g)
        # backtracking on the concave objective
        t = 1.0
        while t > 1e-8:
            v2 = gibbs(Yp + np.tensordot(c + t * step, Nb, axes=(0, 0)), eps)[0]
            if v2 >= val - 1e-15:
                break
            t /= 2
        c = c + t * step
        if np.linalg.norm(g) < 1e-13 and t == 1.0:
            break
    X = Yp + np.tensordot(c, Nb, axes=(0, 0))
    val, x, E, z = gibbs(X, eps)
    return val, X, x, E, z, c


def curvature_formula(geo, x, E, z, eps, Yd):
    d = geo['d']; basis = geo['basis']
    N0 = complement_basis(geo['B0'])          # S_0^perp in svec coords
    Nm = np.array([smat(N0[:, l], basis) for l in range(N0.shape[1])])
    Kp = kappa_matrix(x, z, eps)
    Ydt = E.T @ Yd @ E
    Nt = np.einsum('ai,lab,bj->lij', E, Nm, E)
    A = np.einsum('ij,lij,kij->lk', Kp, Nt, Nt)
    bvec = np.einsum('ij,lij,ij->l', Kp, Nt, Ydt)
    cc = np.linalg.lstsq(A, -bvec, rcond=None)[0]
    H = Ydt + np.tensordot(cc, Nt, axes=(0, 0))
    return float(np.sum(Kp * H ** 2))


def run(d, seed, eps_list):
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = p // 2
    V = rng.standard_normal((d, m)) / np.sqrt(d)
    geo = geometry(V); sol = solve_tau(geo)
    EP, wP, EQ, zQ = split_blocks(sol)
    cvec = rng.standard_normal(geo['B0'].shape[1]); cvec /= np.linalg.norm(cvec)
    Yd = np.tensordot(cvec, geo['Bmats'], axes=(0, 0))
    qp, lamS, _, _ = qp_curvature(geo, sol, Yd, EP, wP, EQ, zQ)
    Nb = perp_S_basis(geo)
    rows = []
    c0 = None
    for eps in eps_list:
        val, X, x, E, z, c0 = entropic(geo, geo['Y'], eps, Nb, c0)
        h = min(1e-3, 0.05 * eps)
        vp = entropic(geo, geo['Y'] + h * Yd, eps, Nb, c0)[0]
        vm = entropic(geo, geo['Y'] - h * Yd, eps, Nb, c0)[0]
        fd = -(vp - 2 * val + vm) / h ** 2
        form = curvature_formula(geo, x, E, z, eps, Yd)
        rows.append(dict(eps=eps, phi=val, phi_minus_tau=val - sol['tau'], value_window=[-eps * np.log(d), 0.0],
                         fd_minus_d2phi=fd, formula_minus_d2phi=form,
                         crude_RADC012=float(z.max() / eps), gap_soft=float(np.sort(x)[len(zQ)] - x.min())))
    return dict(d=d, m=m, seed=seed, tau=sol['tau'], unreg_qp_minus_d2tau=qp, wmin=float(wP.min()),
                rankZ=len(zQ), rows=rows)


if __name__ == '__main__':
    out = []
    eps_list = [0.1, 0.03, 0.01, 0.003, 0.001]
    for d, seed in [(6, 11), (8, 12), (8, 13), (10, 14), (12, 15)]:
        out.append(run(d, seed, eps_list))
        print(d, 'done', flush=True)
    json.dump(out, open(sys.argv[1], 'w'), indent=0)
