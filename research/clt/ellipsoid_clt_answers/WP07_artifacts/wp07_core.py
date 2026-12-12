"""WP07 core: trace-gauge margin, nu=1 DR iteration, its exact alternating-projection /
dual-projected-gradient form, and the accelerated (FISTA) dual variant.  Pure numpy, float64.
Numerical evidence only (no interval arithmetic)."""
import numpy as np

def svec_basis(d):
    idx = [(i, i) for i in range(d)] + [(i, j) for i in range(d) for j in range(i + 1, d)]
    return idx

def svec(X):
    d = X.shape[0]
    iu = np.triu_indices(d, 1)
    return np.concatenate([np.diag(X), np.sqrt(2.0) * X[iu]])

def smat(v, d):
    X = np.zeros((d, d))
    X[np.diag_indices(d)] = v[:d]
    iu = np.triu_indices(d, 1)
    X[iu] = v[d:] / np.sqrt(2.0)
    X = X + np.triu(X, 1).T
    return X

def psd_part(X):
    w, V = np.linalg.eigh(X)
    return (V * np.maximum(w, 0)) @ V.T

def instance(d, m, model, rng):
    """Return dict with Qm (projector onto S^perp, p x p), Y (matrix), p."""
    p = d * (d + 1) // 2
    if model == 'rank1':
        g = rng.standard_normal((m, d)) / np.sqrt(d)
        F = np.array([svec(np.outer(x, x)) for x in g])          # m x p
        Tm = (F - F.mean(0)).T                                    # p x m, span = T (dim m-1)
    elif model == 'haar':
        Tm = rng.standard_normal((p, m - 1))
    else:
        raise ValueError(model)
    Iv = svec(np.eye(d))
    # orthonormal basis of T (rank m-1)
    U_, s_, _ = np.linalg.svd(Tm, full_matrices=False)
    r = int((s_ > s_[0] * 1e-10).sum())
    UT = U_[:, :r]
    PLI = Iv - UT @ (UT.T @ Iv)                                   # Pi_L I
    Yv = d * PLI / (PLI @ PLI)
    # S = T + R I ; orthonormal basis
    US = np.linalg.qr(np.column_stack([UT, PLI / np.linalg.norm(PLI)]))[0]
    Qm = np.eye(p) - US @ US.T
    return dict(d=d, m=m, p=p, Qm=Qm, Y=smat(Yv, d), Yv=Yv, Iv=Iv, rankT=r)

class Ops:
    def __init__(self, inst):
        self.__dict__.update(inst)
    def Q(self, X):
        return smat(self.Qm @ svec(X), self.d)
    def Pi(self, X):
        return X - self.Q(X)

def dr_original(ops, s, W0, k):
    """Original nu=1 map T_s(W)=(W+B-Q|W|)/2, returns list of iterates."""
    d = ops.d; B = s * np.eye(d) - ops.Y
    W = W0.copy(); out = [W.copy()]
    for _ in range(k):
        w, V = np.linalg.eigh(W); absW = (V * np.abs(w)) @ V.T
        W = 0.5 * (W + B - ops.Q(absW)); out.append(W.copy())
    return out

def phi(ops, N, B):
    X = B + ops.Pi(N)
    return 0.5 * np.sum(X * X), X

def pgd(ops, s, k, N0=None):
    """Dual projected gradient = alternating projections = DR started in B+S^perp."""
    d = ops.d; B = s * np.eye(d) - ops.Y
    N = np.zeros((d, d)) if N0 is None else N0.copy()
    vals = []
    for _ in range(k):
        N = psd_part(ops.Q(N) - B)
        vals.append(phi(ops, N, B)[0])
    return N, np.array(vals)

def fista(ops, s, k):
    d = ops.d; B = s * np.eye(d) - ops.Y
    Nprev = np.zeros((d, d)); V = Nprev.copy(); t = 1.0
    vals = []
    for _ in range(k):
        N = psd_part(ops.Q(V) - B)
        tn = 0.5 * (1 + np.sqrt(1 + 4 * t * t))
        V = N + ((t - 1) / tn) * (N - Nprev)
        Nprev, t = N, tn
        vals.append(phi(ops, N, B)[0])
    return N, np.array(vals)

def certificates(ops, N, s):
    """Valid for ANY N: lower = lambda_min(Y+QN) <= tau; upper from Z = X+||X_-||I in K."""
    d = ops.d; B = s * np.eye(d) - ops.Y
    lower = np.linalg.eigvalsh(ops.Y + ops.Q(N))[0]
    X = B + ops.Pi(N)
    lm = np.linalg.eigvalsh(X)[0]
    Z = X + max(-lm, 0) * np.eye(d)
    trZ = np.trace(Z)
    upper = np.sum(ops.Y * Z) / trZ if trZ > 1e-14 else 1.0
    return lower, upper

def tau_bracket(ops, iters=4000, rounds=40, method=fista):
    """Bracket tau by certificate intersection over a bisection in s (numerical, float64)."""
    lo = np.linalg.eigvalsh(ops.Y)[0]; hi = 1.0
    for _ in range(rounds):
        s = 0.5 * (lo + hi)
        N, vals = method(ops, s, iters)
        l, u = certificates(ops, N, s)
        lo = max(lo, l); hi = min(hi, u)
        if hi - lo < 1e-9:
            break
        # decide side by energy value
        if vals[-1] > 1e-14 and u < s:
            hi = min(hi, u)
        s2 = 0.5 * (lo + hi)
        if abs(s2 - s) < 1e-15:
            break
    return lo, hi
