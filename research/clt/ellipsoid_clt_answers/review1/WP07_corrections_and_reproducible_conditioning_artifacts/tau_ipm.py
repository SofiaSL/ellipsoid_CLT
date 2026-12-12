"""Reference margin via a log-barrier Newton method:  maximize t + mu*logdet(Y+E-tI), E in S^perp.
At a central point Z=mu X^{-1} is trace-one, in S, PD; tau in [t, <Y,Z_cert>] certified up to float error."""
import numpy as np
from wp07_core import svec, smat, certificates

def solve_tau_ipm(ops, mu_final=1e-11, verbose=False):
    d, p = ops.d, ops.p
    w, V = np.linalg.eigh(ops.Qm)
    Eb = V[:, w > 0.5]                                  # orthonormal basis of S^perp (svec)
    n = Eb.shape[1]
    F = [smat(Eb[:, j], d) for j in range(n)] + [-np.eye(d)]
    Fv = np.column_stack([Eb, -svec(np.eye(d))])       # p x (n+1)
    z = np.zeros(n + 1); z[-1] = np.linalg.eigvalsh(ops.Y)[0] - 1.0
    def Xof(z): return ops.Y + smat(Fv @ z, d)
    mu = 1.0
    while True:
        for it in range(100):
            X = Xof(z)
            lw, lV = np.linalg.eigh(X)
            L = lV / np.sqrt(lw)
            Xi = L @ L.T
            G = np.column_stack([svec(L.T @ Fa @ L) for Fa in F])
            grad = mu * (Fv.T @ svec(Xi)); grad[-1] += 1.0
            H = -mu * (G.T @ G)
            dz = np.linalg.solve(H, -grad)
            lam2 = grad @ dz
            # backtracking keeping X PD
            a = 1.0
            fz = z[-1] + mu * np.linalg.slogdet(X)[1]
            while True:
                zn = z + a * dz; Xn = Xof(zn)
                if np.linalg.eigvalsh(Xn)[0] > 0:
                    fn = zn[-1] + mu * np.linalg.slogdet(Xn)[1]
                    if fn >= fz + 0.25 * a * lam2: break
                a *= 0.5
                if a < 1e-14: zn = z; break
            z = zn
            if lam2 < 1e-14 * max(1, mu): break
        if mu <= mu_final: break
        mu = max(mu * 0.2, mu_final)
    X = Xof(z)
    lower = np.linalg.eigvalsh(ops.Y + smat(Eb @ (Eb.T @ svec(X - ops.Y)), d))[0]
    lw, lV = np.linalg.eigh(X); Z = mu * (lV / lw) @ lV.T
    Zs = Z - smat(ops.Qm @ svec(Z), d)
    Zs = Zs + max(-np.linalg.eigvalsh(Zs)[0], 0) * np.eye(d)
    upper = np.sum(ops.Y * Zs) / np.trace(Zs)
    return lower, upper, dict(Zrank=int((np.linalg.eigvalsh(Zs) > 1e-6 * np.trace(Zs)).sum()),
                              Xrank_def=int((np.linalg.eigvalsh(X - lower * np.eye(d)) < 1e-6).sum()))
