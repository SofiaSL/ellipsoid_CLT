"""WP04 core numerics: trace-margin SDP via a primal-dual interior point method
(numpy only), KKT witnesses, block response, gradient identities, entropy response.

Conventions (agenda notation): g_i ~ N(0,I_d), v_i = g_i/sqrt(d), A_i = v_i v_i^T,
T = span{A_i - barA}, S = T + R I, S_0 = S cap I^perp, L = T^perp,
Y = d Pi_L I / ||Pi_L I||^2, tau_tr = max{lambda_min X : X in L, Tr X = d}
       = min{<Y,Z> : Z in S, Z PSD, Tr Z = 1}.
W-form:  min Tr W  s.t. P_{S_0} W = Y - I,  W PSD;  tau = 1 - Tr W / d,  X = W + tau I.
Dual:    max <Y - I, Lam>, Lam in S_0, I - Lam PSD;  Z = (I - Lam)/d.
"""
import numpy as np

CSTAR = 16.0 / (9.0 * np.pi ** 2)


def sym(M):
    return 0.5 * (M + M.T)


def svec_basis(d):
    """Orthonormal basis of Sym_d (Frobenius)."""
    B = []
    for i in range(d):
        E = np.zeros((d, d)); E[i, i] = 1.0; B.append(E)
    for i in range(d):
        for j in range(i + 1, d):
            E = np.zeros((d, d)); E[i, j] = E[j, i] = 1 / np.sqrt(2); B.append(E)
    return np.array(B)


def svec(M, basis):
    return np.tensordot(basis, M, axes=([1, 2], [0, 1]))


def smat(x, basis):
    return np.tensordot(x, basis, axes=(0, 0))


def geometry(V):
    """V: d x m matrix of columns v_i. Returns dict with S_0 basis, Y, etc."""
    d, m = V.shape
    basis = svec_basis(d)
    A = np.einsum('ai,bi->iab', V, V)              # m x d x d
    Abar = A.mean(0)
    Ac = A - Abar                                    # centered features
    Tm = np.array([svec(a, basis) for a in Ac]).T    # p x m (rank m-1)
    Iv = svec(np.eye(d), basis)
    # orthonormal basis of T
    U, s, _ = np.linalg.svd(Tm, full_matrices=False)
    rT = int((s > 1e-10 * s[0]).sum())
    UT = U[:, :rT]
    PiL_I = Iv - UT @ (UT.T @ Iv)
    Yv = d * PiL_I / (PiL_I @ PiL_I)
    Y = smat(Yv, basis)
    # S_0 = S cap I^perp: span of traceless parts of T plus nothing else
    # (S = T + R I, so S cap I^perp = {t - (<t,I>/d) I : t in T})
    e = Iv / np.sqrt(d)
    T0 = UT - np.outer(e, e @ UT)
    U0, s0, _ = np.linalg.svd(T0, full_matrices=False)
    r0 = int((s0 > 1e-10 * s0[0]).sum())
    B0 = U0[:, :r0]                                  # p x (m-1) orthonormal
    Bmats = np.array([smat(B0[:, k], basis) for k in range(r0)])
    return dict(d=d, m=m, basis=basis, A=A, Abar=Abar, Ac=Ac, Tm=Tm, UT=UT,
                Y=Y, B0=B0, Bmats=Bmats, Iv=Iv)


def sdp_ipm(Amats, b, C, tol=1e-11, maxit=70, verbose=False, X0=None):
    """min <C,X> s.t. <A_k,X>=b_k, X PSD.  HKM Mehrotra predictor-corrector."""
    k, n, _ = Amats.shape
    X = np.eye(n) if X0 is None else X0.copy(); S = np.eye(n) * 1.0; y = np.zeros(k)
    Aflat = Amats.reshape(k, -1)
    AX = lambda M: Aflat @ M.reshape(-1)
    ATy = lambda yy: (yy @ Aflat).reshape(n, n)
    for it in range(maxit):
        rp = b - AX(X)
        Rd = C - ATy(y) - S
        mu = np.sum(X * S) / n
        relgap = abs(np.sum(C * X) - b @ y) / (1 + abs(b @ y))
        if verbose:
            print(it, mu, np.linalg.norm(rp), np.linalg.norm(Rd), relgap)
        if mu < tol and np.linalg.norm(rp) < 1e-11 and np.linalg.norm(Rd) < 1e-11:
            break
        try:
            Si = np.linalg.inv(S); Si = sym(Si)
        except np.linalg.LinAlgError:
            break
        if mu < 1e-14 and np.linalg.norm(rp) < 1e-6:
            break
        # Schur complement M_kl = Tr(A_k X A_l S^-1)
        XA = np.einsum('ij,kjl->kil', X, Amats)           # X A_l
        XASi = np.einsum('kil,lm->kim', XA, Si)            # X A_l S^-1
        M = Aflat @ XASi.reshape(k, -1).T
        M = sym(M)
        try:
            Lc = np.linalg.cholesky(M)
            solve = lambda r: np.linalg.solve(Lc.T, np.linalg.solve(Lc, r))
        except np.linalg.LinAlgError:
            solve = lambda r: np.linalg.lstsq(M, r, rcond=None)[0]

        def direction(sig_mu, corr):
            Rc = sig_mu * Si - X - sym(X @ Rd @ Si) - corr
            dy = solve(rp - AX(Rc))
            dS = Rd - ATy(dy)
            dX = Rc + sym(X @ ATy(dy) @ Si)
            return sym(dX), dy, sym(dS)

        def steplen(P, dP):
            ew, Uw = np.linalg.eigh(P)
            ew = np.maximum(ew, 1e-15 * ew.max())
            Ph = Uw @ np.diag(ew ** -0.5) @ Uw.T
            ev = np.linalg.eigvalsh(sym(Ph @ dP @ Ph))
            mn = ev.min()
            return 1.0 if mn >= 0 else min(1.0, -1.0 / mn)

        try:
            dXa, dya, dSa = direction(0.0, 0.0)
            ap = steplen(X, dXa); ad = steplen(S, dSa)
        except (np.linalg.LinAlgError, FloatingPointError, ValueError):
            break
        if not (np.isfinite(ap) and np.isfinite(ad)):
            break
        mua = np.sum((X + ap * dXa) * (S + ad * dSa)) / n
        sig = (mua / mu) ** 3
        corr = sym(dXa @ dSa @ Si)
        try:
            dX, dy, dS = direction(sig * mu, corr)
            ap = min(1.0, 0.98 * steplen(X, dX)); ad = min(1.0, 0.98 * steplen(S, dS))
        except (np.linalg.LinAlgError, FloatingPointError, ValueError):
            break
        if not (np.isfinite(ap) and np.isfinite(ad) and np.all(np.isfinite(dX))):
            break
        X = sym(X + ap * dX); y = y + ad * dy; S = sym(S + ad * dS)
    return X, y, S, it


def aho_polish(Amats, b, C, X, y, S, iters=4):
    """Newton on (A X = b, A^T y + S = C, XS+SX = 0); quadratic near a
    strictly complementary nondegenerate solution (Alizadeh-Haeberly-Overton)."""
    k, n, _ = Amats.shape
    basis = svec_basis(n); p = len(basis)
    Aflat = np.array([svec(a, basis) for a in Amats])      # k x p
    def L(Pm, H):  # Lyapunov P H + H P in svec
        return svec(Pm @ H + H @ Pm, basis)
    LS = np.array([L(S, basis[j]) for j in range(p)]).T   # p x p
    for _ in range(iters):
        LS = np.array([L(S, basis[j]) for j in range(p)]).T
        LX = np.array([L(X, basis[j]) for j in range(p)]).T
        rp = b - Aflat @ svec(X, basis)
        Rd = svec(C - np.tensordot(y, Amats, axes=(0, 0)) - S, basis)
        Rc = -svec(X @ S + S @ X, basis)
        # unknowns dX (p), dy (k); dS = Rd - A^T dy
        J = np.zeros((p + k, p + k)); r = np.zeros(p + k)
        J[:k, :p] = Aflat; r[:k] = rp
        J[k:, :p] = LS; J[k:, p:] = -LX @ Aflat.T; r[k:] = Rc - LX @ Rd
        sol = np.linalg.lstsq(J, r, rcond=None)[0]
        dX = smat(sol[:p], basis); dy = sol[p:]; dS = smat(Rd - Aflat.T @ dy, basis)
        X = sym(X + dX); y = y + dy; S = sym(S + dS)
    return X, y, S


def solve_tau(geo, Yprime=None, polish=True):
    d = geo['d']
    Y = geo['Y'] if Yprime is None else Yprime
    Bm = geo['Bmats']
    b = np.einsum('kij,ij->k', Bm, Y)
    W0 = Y + (1.0 - np.linalg.eigvalsh(Y).min()) * np.eye(d)   # strictly feasible primal start
    W, lam, Sd, it = sdp_ipm(Bm, b, np.eye(d), X0=W0)
    if polish:
        W, lam, Sd = aho_polish(Bm, b, np.eye(d), W, lam, Sd)
    tau = 1 - np.trace(W) / d
    Z = Sd / d
    X = W + tau * np.eye(d)
    return dict(tau=tau, W=W, Z=Z, X=X, lam=lam, it=it,
                tau_dual=np.sum(Y * Z), gap=np.sum(W * Sd))


def tau_of_V(V):
    geo = geometry(V)
    return solve_tau(geo)['tau']


def dual_coeffs(geo, sol):
    """Centered y with Z - (tau/d) I = sum_i y_i (A_i - barA)."""
    d = geo['d']
    target = svec(sol['Z'] - sol['tau'] / d * np.eye(d), geo['basis'])
    y, res, rk, sv = np.linalg.lstsq(geo['Tm'], target, rcond=None)
    resid = np.linalg.norm(geo['Tm'] @ y - target)
    return y, resid


def grad_tau(V, geo=None, sol=None):
    """Envelope gradient: grad_{v_i} tau = -2 y_i X v_i (y centered)."""
    if geo is None:
        geo = geometry(V)
    if sol is None:
        sol = solve_tau(geo)
    y, _ = dual_coeffs(geo, sol)
    G = -2 * (sol['X'] @ V) * y[None, :]
    return G, sol, geo, y


def whiten(V):
    d, m = V.shape
    C = (d / m) * V @ V.T
    ev, U = np.linalg.eigh(C)
    Cmh = U @ np.diag(ev ** -0.5) @ U.T
    return Cmh @ V, C


# ---------------------------------------------------------------------------
# Witness / KKT diagnostics
# ---------------------------------------------------------------------------

def split_blocks(sol, rel=1e-7):
    d = sol['W'].shape[0]
    ew, Ew = np.linalg.eigh(sol['W'])
    ez, Ez = np.linalg.eigh(sol['Z'])
    P = ew > rel * max(ew.max(), 1e-300)
    Qz = ez > rel * ez.max()
    EP, wP = Ew[:, P], ew[P]
    EQ, zQ = Ez[:, Qz], ez[Qz]
    return EP, wP, EQ, zQ


def complement_basis(B0):
    """Orthonormal basis (columns, svec coords) of the orthogonal complement of span(B0) in Sym."""
    p = B0.shape[0]
    U, s, Vt = np.linalg.svd(B0, full_matrices=True)
    return U[:, B0.shape[1]:]


def block_proj_svec(E, basis):
    """Matrix (svec coords) of H -> E E^T H E E^T (compression to the range of E)."""
    Pm = E @ E.T
    return np.array([svec(Pm @ b @ Pm, basis) for b in basis]).T


def nondegeneracy(geo, sol, EP, EQ):
    basis = geo['basis']
    B0 = geo['B0']                       # S_0
    N0 = complement_basis(B0)            # S_0^perp = S^perp + R I
    PQQ = block_proj_svec(EQ, basis)
    PPP = block_proj_svec(EP, basis)
    # gamma_Q^2 = min over unit Lam in S_0 of ||Lam||^2 - ||Lam_QQ||^2
    gQ = np.linalg.eigvalsh(B0.T @ (np.eye(len(basis)) - PQQ) @ B0).min()
    gP = np.linalg.eigvalsh(N0.T @ (np.eye(len(basis)) - PPP) @ N0).min()
    return np.sqrt(max(gQ, 0)), np.sqrt(max(gP, 0))


def qp_curvature(geo, sol, Ydot0, EP, wP, EQ, zQ):
    """Unregularized fixed-S second derivative of tau along Ydot0 in S_0:
       -d2tau = min 2 sum (z_q/w_p) B_pq^2  s.t. P_{S0} Wdot = Ydot0, Wdot_QQ = 0.
       Returns (value, lambda_min of Schur operator on the reduced space)."""
    basis = geo['basis']; B0 = geo['B0']; Bm = geo['Bmats']
    rho, r = EP.shape[1], EQ.shape[1]
    cols_PP = []
    for i in range(rho):
        for j in range(i, rho):
            H = np.outer(EP[:, i], EP[:, j]); H = H + H.T
            if i == j: H = H / 2
            cols_PP.append(np.einsum('kab,ab->k', Bm, H))
    cols_B = []; om = []
    for i in range(rho):
        for j in range(r):
            H = np.outer(EP[:, i], EQ[:, j]); H = H + H.T
            cols_B.append(np.einsum('kab,ab->k', Bm, H)); om.append(2 * zQ[j] / wP[i])
    GPP = np.array(cols_PP).T if cols_PP else np.zeros((Bm.shape[0], 0))
    GB = np.array(cols_B).T; om = np.array(om)
    e = np.einsum('kab,ab->k', Bm, Ydot0)
    # projector onto complement of range(GPP)
    if GPP.shape[1]:
        Uq, sq, _ = np.linalg.svd(GPP, full_matrices=True)
        rk = int((sq > 1e-10 * sq[0]).sum())
        Pc = Uq[:, rk:]
    else:
        Pc = np.eye(len(e))
    Sred = Pc.T @ GB @ np.diag(1 / om) @ GB.T @ Pc
    lam = np.linalg.eigvalsh(Sred)
    er = Pc.T @ e
    val = er @ np.linalg.solve(Sred, er)
    return val, lam.min(), Pc.shape[1], GPP.shape[1]
