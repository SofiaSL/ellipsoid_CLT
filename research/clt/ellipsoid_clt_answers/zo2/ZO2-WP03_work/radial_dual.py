"""ZO-WP04 diagnostics (float64, finite d; diagnostics only).
Polar affine margin phi_u(c)=sup{lambda_min(X): u_i^T X u_i=c_i}, c_i=(d-2)/||g_i||^2, F=kappa d beta_d phi.
Dual: phi=min{sum y_i c_i: W=sum y_i u_i u_i^T>=0, sum y_i=1}; y_i=d phi/d c_i.
Per angle draw u (seed), R radius draws: record F, sum c^2 y^2, ||W||_F^2, lambda_min(G0(u)) (Gram of u u^T - I/d),
max c, and the one-angle resample (u_1 -> fresh, radii fixed) squared change of F.
Usage: python3 radial_dual.py d alpha n_u R seed out.json"""
import sys, json, numpy as np
from multiprocessing import Pool
from ho_core import svec, smat, solve_tau

kappa = 16 / (9 * np.pi ** 2)

def margin(U, c, d):
    A = np.array([svec(np.outer(u, u)) for u in U])          # m x D, <svec(uu^T),svec(X)> = u^T X u
    D = A.shape[1]
    Xp = np.linalg.lstsq(A, c, rcond=None)[0]
    Q, Rr = np.linalg.qr(A.T, mode='complete'); r = A.shape[0]
    N = Q[:, r:]                                             # null space basis of A
    Qm = N @ N.T
    lo, hi, Ev, W, Xs = solve_tau(Qm, smat(Xp, d))
    y = np.linalg.lstsq(A.T, svec(W), rcond=None)[0]
    return 0.5 * (lo + hi), hi - lo, y, W, float(np.linalg.norm(A.T @ y - svec(W)))

def one(args):
    d, alpha, R, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; mu = p / 2; m = int(round(mu - alpha * d)); beta = d / (d - 2); q = 2 / (d - 2)
    G = rng.standard_normal((m, d)); U = G / np.linalg.norm(G, axis=1, keepdims=True)
    E = np.array([svec(np.outer(u, u) - np.eye(d) / d) for u in U])
    lmin_G0 = float(np.linalg.eigvalsh(E @ E.T)[0])
    recs = []
    for r in range(R):
        Rad = np.linalg.norm(G, axis=1) ** 2 if r == 0 else rng.chisquare(d, m)
        c = (d - 2) / Rad
        phi, gap, y, W, res = margin(U, c, d)
        F = kappa * d * beta * phi
        rec = dict(F=float(F), phi=float(phi), gap=float(gap), sum_y=float(y.sum()), lsq_res=res,
                   S=float(np.sum(c ** 2 * y ** 2)), dS=float(d * np.sum(c ** 2 * y ** 2)), sum_y2=float(np.sum(y ** 2)),
                   W2=float(np.sum(W * W)), dW2=float(d * np.sum(W * W)), lmaxW=float(np.linalg.eigvalsh(W)[-1]),
                   rankW=int((np.linalg.eigvalsh(W) > 1e-6).sum()), maxc=float(c.max()), maxabs_cy=float(np.max(np.abs(c * y))))
        if r == 0:
            U2 = U.copy(); v = rng.standard_normal(d); U2[0] = v / np.linalg.norm(v)
            phi2 = margin(U2, c, d)[0]
            rec['dF_angle1_sq'] = float((kappa * d * beta * (phi2 - phi)) ** 2)
        recs.append(rec)
    Fs = np.array([x['F'] for x in recs]); Ss = np.array([x['S'] for x in recs])
    return dict(seed=seed, d=d, m=m, alpha=alpha, lmin_G0=lmin_G0, recs=recs,
                varF_r=float(Fs.var(ddof=1)) if R > 1 else None,
                poincare_rhs=float((kappa * d * beta) ** 2 * q * Ss.mean()))

if __name__ == '__main__':
    d, alpha, nu_, R, seed, out = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    with Pool(4) as P:
        res = P.map(one, [(d, alpha, R, seed + i) for i in range(nu_)])
    json.dump(dict(params=dict(d=d, alpha=alpha, n_u=nu_, R=R, seed0=seed), instances=res), open(out, 'w'))
