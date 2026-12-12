"""history_overlap core (review1, R07-07/R07-08). Pure numpy float64. Numerical evidence only.
Frobenius geometry of Sym_d via svec (orthonormal coordinates; canonical isotropic Gaussian = iid N(0,1) svec)."""
import numpy as np

def svec(X):
    d = X.shape[0]; iu = np.triu_indices(d, 1)
    return np.concatenate([np.diag(X), np.sqrt(2.0) * X[iu]])

def smat(v, d):
    X = np.zeros((d, d)); X[np.diag_indices(d)] = v[:d]
    iu = np.triu_indices(d, 1); X[iu] = v[d:] / np.sqrt(2.0)
    return X + np.triu(X, 1).T

def psd_part(X):
    w, V = np.linalg.eigh(X); return (V * np.maximum(w, 0)) @ V.T

def orth(A, tol=1e-10):
    if A.shape[1] == 0: return A
    U, s, _ = np.linalg.svd(A, full_matrices=False)
    return U[:, s > tol * max(1.0, s[0])]

def geometry_from_T(Tm, d):
    """Tm: p x k spanning T. Returns dict with Qm (proj onto S^perp), Y (matrix), Yv, Iv, UT, US."""
    p = d * (d + 1) // 2
    UT = orth(Tm); Iv = svec(np.eye(d))
    PLI = Iv - UT @ (UT.T @ Iv)
    Yv = d * PLI / (PLI @ PLI)
    US = orth(np.column_stack([UT, Iv]))
    Qm = np.eye(p) - US @ US.T
    return dict(d=d, p=p, Qm=Qm, Yv=Yv, Y=smat(Yv, d), Iv=Iv, UT=UT, US=US)

def gaussian_rows(d, m, rng):
    p = d * (d + 1) // 2
    return rng.standard_normal((m, p))          # rows = svec(G_i), canonical isotropic Gaussian

def rankone_rows(d, m, rng, g=None):
    if g is None: g = rng.standard_normal((m, d))
    return np.array([svec(np.outer(x, x)) for x in g]), g   # F_i = g g^T (scale irrelevant for T)

def T_from_rows(R):
    return (R - R.mean(0)).T                    # p x m, span = T (dim m-1)

def haar_projector(Vp, r, rng):
    """Haar rank-r projector on span(Vp) (orthonormal columns), as p x p matrix."""
    n = Vp.shape[1]
    if r == 0: return np.zeros((Vp.shape[0],) * 2)
    U = np.linalg.qr(rng.standard_normal((n, r)))[0]
    W = Vp @ U; return W @ W.T

def solve_tau(Qm, Y, mu_final=1e-10, rank_tol=0.5):
    """max t s.t. Y+E-tI >= 0, E in range(Qm). Log-barrier Newton. Returns lower, upper, Estar (svec), W (dual,
    trace one, in S, PSD; matrix), X* = Y+E (matrix)."""
    d = Y.shape[0]; p = Qm.shape[0]
    w, V = np.linalg.eigh(Qm); Eb = V[:, w > rank_tol]; n = Eb.shape[1]
    Iv = svec(np.eye(d))
    Fv = np.column_stack([Eb, -Iv])
    F = np.array([smat(Fv[:, j], d) for j in range(n + 1)])
    Yv = svec(Y)
    z = np.zeros(n + 1); z[-1] = np.linalg.eigvalsh(Y)[0] - 1.0
    Xof = lambda z: smat(Yv + Fv @ z, d)
    iu = np.triu_indices(d, 1)
    def sv_batch(M):
        return np.concatenate([np.diagonal(M, axis1=1, axis2=2), np.sqrt(2.0) * M[:, iu[0], iu[1]]], axis=1)
    mu = 1.0
    while True:
        for it in range(80):
            X = Xof(z); lw, lV = np.linalg.eigh(X)
            L = lV / np.sqrt(lw); Xi = L @ L.T
            G = sv_batch(np.einsum('ji,ajk,kl->ail', L, F, L))   # (n+1) x p
            grad = mu * (Fv.T @ svec(Xi)); grad[-1] += 1.0
            H = -mu * (G @ G.T)
            dz = np.linalg.solve(H, -grad); lam2 = grad @ dz
            a = 1.0; fz = z[-1] + mu * np.sum(np.log(lw))
            while True:
                zn = z + a * dz; ln = np.linalg.eigvalsh(Xof(zn))
                if ln[0] > 0:
                    fn = zn[-1] + mu * np.sum(np.log(ln))
                    if fn >= fz + 0.25 * a * lam2: break
                a *= 0.5
                if a < 1e-14: zn = z; break
            z = zn
            if lam2 < 1e-13 * max(1, mu): break
        if mu <= mu_final: break
        mu = max(mu * 0.15, mu_final)
    X = Xof(z)
    Ev = Eb @ z[:n]
    lower = np.linalg.eigvalsh(Y + smat(Ev, d))[0]
    lw, lV = np.linalg.eigh(X); Z = mu * (lV / lw) @ lV.T
    Zv = svec(Z); Zv = Zv - Qm @ Zv; Zs = smat(Zv, d)
    Zs = Zs + max(-np.linalg.eigvalsh(Zs)[0], 0) * np.eye(d)
    upper = np.sum(Y * Zs) / np.trace(Zs)
    return lower, upper, Ev, Zs / np.trace(Zs), Y + smat(Ev, d)

def tau_and_grad_rows(R, d, kind='gauss', g=None):
    """tau of data rows R (m x p svec rows), and Frobenius gradients wrt rows via envelope formula
    grad_{G_i} tau = (beta_i - mean beta) X*, where W* = mu I - sum beta_i H_i, H_i = R_i - mean."""
    m = R.shape[0]
    geo = geometry_from_T(T_from_rows(R), d)
    lo, hi, Ev, W, Xs = solve_tau(geo['Qm'], geo['Y'])
    H = (R - R.mean(0)).T                               # p x m
    A = np.column_stack([geo['Iv'], -H])                # W = mu I - sum beta_i H_i
    coef, *_ = np.linalg.lstsq(A, svec(W), rcond=None)
    mu, beta = coef[0], coef[1:]
    cb = beta - beta.mean()
    res = np.linalg.norm(A @ coef - svec(W))
    return dict(lo=lo, hi=hi, tau=0.5 * (lo + hi), X=Xs, cb=cb, mu=mu, W=W, lsq_res=res, geo=geo)
