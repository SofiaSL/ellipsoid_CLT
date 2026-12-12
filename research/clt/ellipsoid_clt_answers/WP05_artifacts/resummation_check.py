#!/usr/bin/env python3
"""Q05.4 numerical illustration: exact one-row insertion for the smooth proxy of U-C011/ROOT_C07,
V(s)=max_{TrX=d}[s_beta(X)-||P_c A(X)||^2/(2 lambda)-(mu/2)||X-I||_F^2] with row s(B,c) appended.
Compares the exact V(1) with (i) the fourth-order s-Taylor polynomial of ROOT_C07 and
(ii) the resummed one-dimensional Legendre formula V0 - r^2/(2(q+lambda(1+c^2/C0)))."""
import os
os.environ.setdefault('OMP_NUM_THREADS', '4')
import numpy as np, json
from scipy.optimize import minimize

def sym_basis(d):
    Bs = []
    for i in range(d):
        for j in range(i, d):
            E = np.zeros((d, d))
            if i == j: E[i, i] = 1.0
            else: E[i, j] = E[j, i] = 1/np.sqrt(2)
            Bs.append(E)
    return np.array(Bs)

def traceless_onb(d):
    Bs = sym_basis(d).reshape(-1, d*d)
    I = np.eye(d).reshape(-1)/np.sqrt(d)
    P = Bs - np.outer(Bs @ I, I)
    U, S, Vt = np.linalg.svd(P, full_matrices=False)
    return Vt[:d*(d+1)//2 - 1].reshape(-1, d, d)

def softmin_and_grad(X, beta):
    w, V = np.linalg.eigh(X)
    a = -beta*w; amax = a.max()
    e = np.exp(a - amax); Z = e.sum()
    val = -(amax + np.log(Z))/beta
    p = e/Z
    return val, (V*p) @ V.T

def make_obj(rows, cs, d, beta, lam, mu, E0):
    cs = np.asarray(cs, float); c2 = cs @ cs
    Bmat = np.array([B.reshape(-1) for B in rows])
    def F(y):
        X = np.eye(d) + np.tensordot(y, E0, 1)
        sv, sg = softmin_and_grad(X, beta)
        a = Bmat @ X.reshape(-1)
        pa = a - cs*(cs @ a)/c2
        val = sv - pa @ pa/(2*lam) - 0.5*mu*np.sum((X - np.eye(d))**2)
        G = sg - (Bmat.T @ pa).reshape(d, d)/lam - mu*(X - np.eye(d))
        g = np.einsum('kab,ab->k', E0, G)
        return -val, -g
    return F

def solve(rows, cs, d, beta, lam, mu, E0, y0=None):
    F = make_obj(rows, cs, d, beta, lam, mu, E0)
    y0 = np.zeros(len(E0)) if y0 is None else y0
    r = minimize(F, y0, jac=True, method='BFGS', options={'gtol': 1e-11, 'maxiter': 20000})
    return -r.fun, r.x, F

def hessian(F, y, h=1e-5):
    n = len(y); H = np.zeros((n, n))
    for k in range(n):
        e = np.zeros(n); e[k] = h
        H[:, k] = (F(y + e)[1] - F(y - e)[1])/(2*h)
    return 0.5*(H + H.T)   # Hessian of -F0, i.e. the positive "H" of ROOT_C07

def run(seed, d=4, mcav=4, beta=4.0, lam=0.05, mu=0.2, rank_one=True):
    rng = np.random.default_rng(seed)
    E0 = traceless_onb(d)
    def gauss():
        Z = rng.standard_normal((d, d)); return (Z + Z.T)/2
    def q_row():
        g = rng.standard_normal(d); return (np.outer(g, g) - np.eye(d))/np.sqrt(2)
    rows = [gauss() for _ in range(mcav)]
    cs = list(rng.choice([-1.0, 1.0], size=mcav))
    B = q_row() if rank_one else gauss(); c = 1.0
    V0, y0, F0 = solve(rows, cs, d, beta, lam, mu, E0)
    X0 = np.eye(d) + np.tensordot(y0, E0, 1)
    C0 = float(np.dot(cs, cs))
    barB = sum(cj*Bj for cj, Bj in zip(cs, rows))/C0
    D = B - c*barB
    r = float(np.sum(D*X0))
    H = hessian(F0, y0)
    D0 = np.einsum('kab,ab->k', E0, D)
    qv = float(D0 @ np.linalg.solve(H, D0))
    out = {'seed': seed, 'd': d, 'm_cavity': mcav, 'beta': beta, 'lambda': lam, 'mu': mu, 'rank_one_row': rank_one,
           'r': r, 'q': qv, 'q_over_lambda': qv/lam}
    V1, _, _ = solve(rows + [B], cs + [c], d, beta, lam, mu, E0, y0)
    taylor2 = V0 - r**2/(2*lam)
    taylor4 = taylor2 + c**2*r**2/(2*lam*C0) + r**2*qv/(2*lam**2)
    resummed = V0 - r**2/(2*(qv + lam*(1 + c**2/C0)))
    # exact 1-D Legendre form: V(1)=min_u [u^2/(2w)+Phi(uD)], Phi(Y)=max_X[F0(X)-<Y,X>]
    w = C0/(lam*(C0 + c**2))
    def Phi(u):
        Fu = make_obj(rows, cs, d, beta, lam, mu, E0)
        def G(y):
            v, g = Fu(y)
            X = np.eye(d) + np.tensordot(y, E0, 1)
            return v + u*np.sum(D*X), g + u*D0
        rr = minimize(G, y0, jac=True, method='BFGS', options={'gtol': 1e-11, 'maxiter': 20000})
        return -rr.fun
    from scipy.optimize import minimize_scalar
    us = minimize_scalar(lambda u: u**2/(2*w) + Phi(u), bracket=(0, r/(qv + 1/w)), tol=1e-12)
    out.update({'V0': V0, 'V1_exact': V1, 'V1_legendre_1d': float(us.fun), 'u_star': float(us.x),
                'u_star_quadratic_prediction': r/(qv + 1/w),
                'taylor_order2_at_s=1': taylor2, 'taylor_order4_at_s=1_ROOT_C07': taylor4,
                'resummed_quadratic': resummed,
                'err_taylor4': taylor4 - V1, 'err_resummed': resummed - V1, 'err_legendre': float(us.fun) - V1})
    return out

if __name__ == '__main__':
    res = []
    for seed in range(4):
        for lam in (0.5, 0.05, 0.005):
            o = run(seed, lam=lam)
            res.append(o)
            print({k: (round(v, 6) if isinstance(v, float) else v) for k, v in o.items()})
    json.dump(res, open('resummation_check_results.json', 'w'), indent=1)
