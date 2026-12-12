"""Exact trace-margin oracle tau_tr for rank-one and Haar (retained-intercept Gaussian) ensembles.
tau_tr = max lambda_min(X) s.t. Tr X = d, <F_i - Fbar, X> = 0, where F_i = g_i g_i^T (rank-one)
or F_i = canonical Frobenius Gaussian G_i (Haar benchmark, exactly Haar codim m-1).
Solved as an LMI over the affine slice with Clarabel (interior point)."""
import numpy as np, scipy.linalg as sla
import clarabel, scipy.sparse as sp

def svec_idx(d):
    iu = np.triu_indices(d)
    w = np.where(iu[0] == iu[1], 1.0, np.sqrt(2.0))
    return iu, w

def svec(X, iu, w):
    return X[..., iu[0], iu[1]] * w

def smat(v, d, iu, w):
    X = np.zeros(v.shape[:-1] + (d, d))
    X[..., iu[0], iu[1]] = v / w
    X = X + np.swapaxes(X, -1, -2)
    X[..., np.arange(d), np.arange(d)] /= 2
    return X

def features(kind, d, m, rng):
    iu, w = svec_idx(d)
    if kind == 'R':
        g = rng.standard_normal((m, d))
        F = np.einsum('ia,ib->iab', g, g)
    elif kind == 'H':
        Z = rng.standard_normal((m, d, d))
        F = (Z + np.swapaxes(Z, 1, 2)) / 2
    elif kind == 'Z':
        # rows (eps'_i Q_i, 1): matrix sign independent of the intercept; kills the mixed
        # intercept x odd-cycle sector (8 sqrt2 a0 TrB^3 etc.) but keeps 12 TrB^4 and 80 (TrB^3)^2
        g = rng.standard_normal((m, d))
        e = rng.choice([-1.0, 1.0], size=m)
        F = e[:, None, None] * (np.einsum('ia,ib->iab', g, g) - np.eye(d)[None])
    elif kind == 'W':
        # rank-two Wishart features g g^T + h h^T: all normalized cumulant corrections halved
        g = rng.standard_normal((m, d)); h = rng.standard_normal((m, d))
        F = np.einsum('ia,ib->iab', g, g) + np.einsum('ia,ib->iab', h, h)
    else:
        raise ValueError(kind)
    return svec(F, iu, w)

def tau_tr(Fv, d, tol=1e-9, return_X=False):
    """Fv: (m, p) svec features. Returns tau_tr."""
    iu, w = svec_idx(d)
    p = Fv.shape[1]
    m = Fv.shape[0]
    C = Fv - Fv.mean(0)                      # contrasts, rank m-1
    Ivec = svec(np.eye(d), iu, w)
    # constraint matrix rows: contrasts and identity -> S; L∩{Tr=d} = Y + (S^perp)
    U, s, Vt = np.linalg.svd(np.vstack([C, Ivec[None, :]]), full_matrices=True)
    r = int((s > s[0] * 1e-10).sum())
    N = Vt[r:].T                             # basis of S^perp (p - r)
    # Y: min-norm element of {X: CX=0, <I,X>=d}: project I onto T^perp then scale
    Ut, st, Vtt = np.linalg.svd(C, full_matrices=False)
    rt = int((st > st[0] * 1e-10).sum())
    Vt_T = Vtt[:rt]
    e = Ivec - Vt_T.T @ (Vt_T @ Ivec)
    Yv = d * e / (e @ Ivec)
    # variables x=(z (k), t); maximize t s.t. smat(Y + N z) - t I >= 0
    k = N.shape[1]
    # Clarabel PSD triangle cone uses svec of upper triangle column-major with sqrt2 scaling.
    # Build ordering for clarabel: upper triangle, column-wise: (0,0),(0,1),(1,1),(0,2),...
    rows, cols = [], []
    for j in range(d):
        for i in range(j + 1):
            rows.append(i); cols.append(j)
    rows = np.array(rows); cols = np.array(cols)
    wc = np.where(rows == cols, 1.0, np.sqrt(2.0))
    # map our svec (row-major triu) to clarabel order
    pos = {(a, b): t for t, (a, b) in enumerate(zip(iu[0], iu[1]))}
    perm = np.array([pos[(a, b)] for a, b in zip(rows, cols)])
    # our svec already has sqrt2 scaling on off-diagonal, same convention
    Ncl = N[perm]            # (p, k)
    Ycl = Yv[perm]
    Icl = Ivec[perm]
    # cone constraint: s = b - A x in PSD; s = Y + N z - t I  => A = [-N, I], b = Y
    A = np.hstack([-Ncl, Icl[:, None]])
    P = sp.csc_matrix((k + 1, k + 1))
    q = np.zeros(k + 1); q[-1] = -1.0
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = tol; settings.tol_gap_rel = tol; settings.tol_feas = tol
    settings.max_iter = 400
    solver = clarabel.DefaultSolver(P, q, sp.csc_matrix(A), Ycl, [clarabel.PSDTriangleConeT(d)], settings)
    sol = solver.solve()
    x = np.array(sol.x)
    z, t = x[:k], x[-1]
    X = smat(Yv + N @ z, d, iu, w)
    lam = np.linalg.eigvalsh(X)[0]
    status = str(sol.status)
    if return_X:
        return lam, t, status, X
    return lam, t, status
