"""ZO2-WP03 float64 diagnostics of the exact one-row deletion identities for the exact radial margin
phi_u(c)=sup{lambda_min(X): u_i^T X u_i=c_i, i<=m} (dual: min{c.y: sum y_i=1, sum y_i u_i u_i^T>=0}).
F=kappa d beta_d phi. NOT certificates; finite-d diagnostics only. Solver: log-barrier Newton (ho_core.solve_tau,
reused unchanged from ZO-WP04), stopping at barrier parameter 1e-10; the reported primal/dual bracket 'gap' bounds the
value error of each solve.
Per instance (alpha fixed, m=round(D/2-alpha d)):
  full problem (m rows): phi, dual y (y_m = fresh-row weight)
  cavity (rows 1..m-1): phi_cav, primal optimizer X_cav, cavity prediction t*=u_m^T X_cav u_m
  delta=phi_cav-phi, r=c_m-t*
  checks: (T1) phi(c_m:=t*) = phi_cav             [phi(m-1)=sup_t phi_m(t), attained at t*]
          (T2) 0<=delta<=y_m (t*-c_m)              [subgradient bound]
          (T3) |y_m r| <= delta_dil:=phi_cav-phi(c_m:=2c_m-t*)   [dilation sandwich]
  records secant susceptibility N_sec=r/(-y_m)... in phi units, d^4 delta^2, d^4 y_m^2 r^2, residual split.
Usage: python3 deletion_check.py d alpha n seed out.json
"""
import sys, json, numpy as np
from multiprocessing import Pool
from ho_core import svec, smat, solve_tau

kappa = 16 / (9 * np.pi ** 2)

def margin_full(U, c, d):
    A = np.array([svec(np.outer(u, u)) for u in U])
    Xp = np.linalg.lstsq(A, c, rcond=None)[0]
    Q, _ = np.linalg.qr(A.T, mode='complete'); r = A.shape[0]
    N = Q[:, r:]; Qm = N @ N.T
    lo, hi, Ev, W, Xs = solve_tau(Qm, smat(Xp, d))
    y = np.linalg.lstsq(A.T, svec(W), rcond=None)[0]
    feas = float(np.max(np.abs(A @ svec(Xs) - c)))
    return dict(phi=0.5 * (lo + hi), gap=hi - lo, y=y, W=W, X=Xs, feas=feas)

def one(args):
    d, alpha, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = int(round(p / 2 - alpha * d)); beta = d / (d - 2)
    G = rng.standard_normal((m, d)); U = G / np.linalg.norm(G, axis=1, keepdims=True)
    c = (d - 2) / np.linalg.norm(G, axis=1) ** 2
    full = margin_full(U, c, d)
    cav = margin_full(U[:-1], c[:-1], d)
    u = U[-1]; tstar = float(u @ cav['X'] @ u)
    c1 = c.copy(); c1[-1] = tstar; ext = margin_full(U, c1, d)
    c2 = c.copy(); c2[-1] = 2 * c[-1] - tstar; dil = margin_full(U, c2, d)
    delta = cav['phi'] - full['phi']; r = c[-1] - tstar; ym = float(full['y'][-1])
    delta_dil = cav['phi'] - dil['phi']
    trX = float(np.trace(cav['X'])); X0 = cav['X'] - trX / d * np.eye(d)
    return dict(seed=seed, d=d, m=m, phi=full['phi'], phi_cav=cav['phi'], gaps=[full['gap'], cav['gap'], ext['gap'], dil['gap']],
                feas=[full['feas'], cav['feas']],
                T1_err=float(ext['phi'] - cav['phi']), delta=float(delta), ym=ym, r=float(r),
                fresh=float(c[-1] - 1), cavpart=float(1 - tstar), subgrad=float(ym * (tstar - c[-1])),
                delta_dil=float(delta_dil), ym_ext=float(ext['y'][-1]),
                trX_over_d=trX / d, X0F2_over_d=float(np.sum(X0 * X0)) / d, lmaxXcav=float(np.linalg.eigvalsh(cav['X'])[-1]),
                dy2=float(d * np.sum(full['y'] ** 2)), dW2=float(d * np.sum(full['W'] ** 2)),
                F=kappa * d * beta * full['phi'], dF=kappa * d * beta * delta)

if __name__ == '__main__':
    d, alpha, n, seed, out = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    with Pool(2) as P: res = P.map(one, [(d, alpha, seed + i) for i in range(n)])
    json.dump(dict(params=dict(d=d, alpha=alpha, n=n, seed0=seed), instances=res), open(out, 'w'))
