"""ZO2-WP01b: checks for the quadratic spectral selector endpoint (ZO2-L05).
Float64 finite-difference and identity checks (diagnostic verification of exact formulas).
Run: OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 python3 -I qendpoint_checks.py
"""
import json, sys
import numpy as np

rng = np.random.default_rng(20261208)

def sym_basis(d):
    B = []
    for i in range(d):
        E = np.zeros((d, d)); E[i, i] = 1.0; B.append(E)
    for i in range(d):
        for j in range(i + 1, d):
            E = np.zeros((d, d)); E[i, j] = E[j, i] = 1 / np.sqrt(2); B.append(E)
    return np.array(B)

def traceless_basis(d):
    B = sym_basis(d)
    n = len(B)
    M = np.array([b.ravel() for b in B])          # orthonormal rows
    v = np.eye(d).ravel() / np.sqrt(d)
    P = np.eye(d * d) - np.outer(v, v)
    C = M @ P @ M.T                                # in Sym coordinates
    w, U = np.linalg.eigh(C)
    U = U[:, w > 0.5]
    return np.einsum('kn,kij->nij', U, B)          # orthonormal basis of Sym_0

def proj_simplex(v):
    u = np.sort(v)[::-1]
    css = np.cumsum(u) - 1
    k = np.arange(1, len(v) + 1)
    rho = np.nonzero(u - css / k > 0)[0][-1]
    t = css[rho] / (rho + 1.0)
    return np.maximum(v - t, 0), t

def m_eta(X, eta):
    lam, V = np.linalg.eigh(X)
    p, _ = proj_simplex(-lam / eta)
    P = (V * p) @ V.T
    return float(np.sum(lam * p) + eta / 2 * np.sum(p ** 2)), P, lam, V, p

def kcurv_form(X, eta, H):
    """Kcurv[H,H] = -D^2 m_eta(X)[H,H] (spectral divided-difference formula)."""
    lam, V = np.linalg.eigh(X)
    p, _ = proj_simplex(-lam / eta)
    act = p > 0
    k = act.sum()
    t = (1 + np.sum(lam[act]) / eta) / k        # p_j = t - lam_j/eta on active set
    Ht = V.T @ H @ V
    Ha = Ht[np.ix_(act, act)]
    val = (np.sum(Ha ** 2) - np.trace(Ha) ** 2 / k) / eta
    ia = np.nonzero(act)[0]; ii = np.nonzero(~act)[0]
    for i in ia:
        for j in ii:
            val += 2 * (t - lam[i] / eta) / (lam[j] - lam[i]) * Ht[i, j] ** 2
    return val

def kcurv_matrix(X, eta, B0):
    n = len(B0)
    K = np.zeros((n, n))
    for a in range(n):
        K[a, a] = kcurv_form(X, eta, B0[a])
    for a in range(n):
        for b in range(a + 1, n):
            K[a, b] = K[b, a] = (kcurv_form(X, eta, B0[a] + B0[b]) - K[a, a] - K[b, b]) / 2
    return K

class Endpoint:
    """V = max_{x in Sym_0} m_eta(I+x) - mu/2||x||^2 - ||Tx+b||^2/(2 lam),
    (Tx)_i = <Q_i,x> - mean, b_i = Tr Q_i - mean (z eliminated)."""
    def __init__(self, Q, eta, mu, lam):
        self.Q, self.eta, self.mu, self.lam = Q, eta, mu, lam
        self.d = Q.shape[1]; self.m = Q.shape[0]
        self.B0 = traceless_basis(self.d)
        Tr = np.einsum('mij,nij->mn', Q, self.B0)
        self.T = Tr - Tr.mean(0)
        tq = np.trace(Q, axis1=1, axis2=2)
        self.b = tq - tq.mean()
    def X(self, x):
        return np.eye(self.d) + np.einsum('n,nij->ij', x, self.B0)
    def phi(self, x):
        val, P, *_ = m_eta(self.X(x), self.eta)
        r = self.T @ x + self.b
        g = np.einsum('nij,ij->n', self.B0, P) - self.mu * x - self.T.T @ r / self.lam
        return val - self.mu / 2 * x @ x - r @ r / (2 * self.lam), g, P, r
    def solve(self, tol=1e-14):
        x = np.zeros(len(self.B0))
        for it in range(200):
            f, g, P, r = self.phi(x)
            K = kcurv_matrix(self.X(x), self.eta, self.B0)
            H = K + self.mu * np.eye(len(x)) + self.T.T @ self.T / self.lam
            step = np.linalg.solve(H, g)
            s = 1.0
            while self.phi(x + s * step)[0] < f - 1e-16 and s > 1e-12:
                s /= 2
            x = x + s * step
            if np.linalg.norm(g) < tol:
                break
        f, g, P, r = self.phi(x)
        self.x, self.V, self.P, self.r, self.grad = x, f, P, r, g
        self.y = r / self.lam
        self.Hess = kcurv_matrix(self.X(x), self.eta, self.B0) + self.mu * np.eye(len(x)) + self.T.T @ self.T / self.lam
        return self

def dual_obj(E, P, y):
    P0 = np.einsum('nij,ij->n', E.B0, P)
    res = P0 - E.T.T @ y
    return 1 + E.eta / 2 * np.sum(P * P) - E.b @ y + E.lam / 2 * y @ y + res @ res / (2 * E.mu)

def rows_from_g(g):
    d = g.shape[1]
    return np.array([(np.outer(v, v) - np.eye(d)) / np.sqrt(2) for v in g])

out = {}
d, m = 4, 5
eta, mu, lam = 0.7, 0.05, 1.0

# ---- T1: m_eta gradient, Hessian, bounds
X = rng.standard_normal((d, d)); X = (X + X.T) / 2
H = rng.standard_normal((d, d)); H = (H + H.T) / 2
f0, P0, lam_, V_, p_ = m_eta(X, eta)
h = 1e-6
fd_grad = (m_eta(X + h * H, eta)[0] - m_eta(X - h * H, eta)[0]) / (2 * h)
fd_hess = (m_eta(X + h * H, eta)[0] - 2 * f0 + m_eta(X - h * H, eta)[0]) / h ** 2
gp = np.sum(m_eta(X + 1e-5 * H, eta)[1] * H); gm = np.sum(m_eta(X - 1e-5 * H, eta)[1] * H)
out['T1_m_eta'] = dict(active_rank=int((p_ > 0).sum()), grad_formula=float(np.sum(P0 * H)), grad_fd=fd_grad,
                       minus_hess_formula=kcurv_form(X, eta, H), minus_hess_fd_from_grad=-(gp - gm) / 2e-5,
                       lower_bound_ok=bool(lam_[0] + eta / (2 * d) <= f0 + 1e-15), upper_bound_ok=bool(f0 <= lam_[0] + eta / 2 + 1e-15))
# random tests of 0 <= Kcurv <= 1/eta
mx = 0; mn = 1e9
for _ in range(200):
    Xr = rng.standard_normal((d, d)); Xr = (Xr + Xr.T) * rng.uniform(0.1, 3)
    Kr = kcurv_matrix(Xr, eta, sym_basis(d))
    w = np.linalg.eigvalsh(Kr); mx = max(mx, w.max() * eta); mn = min(mn, w.min())
out['T1_kcurv_range'] = dict(max_eig_times_eta=mx, min_eig=mn)

# ---- endpoint on actual rank-one rows
g = rng.standard_normal((m, d))
Q = rows_from_g(g)
E = Endpoint(Q, eta, mu, lam).solve()
# T2: strong duality at (P_eta = grad m_eta(X*), y = r/lam)
out['T2_duality'] = dict(primal=E.V, dual_at_P_y=dual_obj(E, E.P, E.y), kkt_residual=float(np.linalg.norm(E.grad)),
                         sum_y=float(E.y.sum()))
# perturbation check: dual objective larger at perturbed feasible points
worse = []
for _ in range(20):
    yp = E.y + 1e-3 * rng.standard_normal(m); yp -= yp.mean()
    Pp = E.P + 1e-3 * np.diag(rng.standard_normal(d)); Pp = Pp - np.trace(Pp - E.P) / d * np.eye(d)
    if np.linalg.eigvalsh(Pp).min() >= 0:
        worse.append(dual_obj(E, Pp, yp) - dual_obj(E, E.P, E.y))
out['T2_duality']['min_dual_increase_at_perturbation'] = float(min(worse)) if worse else None

# T3: Gaussian gradient grad_{g_i} V = -sqrt2 y_i X g_i
Xs = E.X(E.x)
def Vg(gg):
    return Endpoint(rows_from_g(gg), eta, mu, lam).solve().V
errs = []
for i in range(m):
    for a in range(d):
        e = np.zeros_like(g); e[i, a] = 1
        fd = (Vg(g + 1e-6 * e) - Vg(g - 1e-6 * e)) / 2e-6
        form = -np.sqrt(2) * E.y[i] * (Xs @ g[i])[a]
        errs.append(abs(fd - form))
out['T3_gaussian_gradient'] = dict(max_abs_err=float(max(errs)))
# identity sum_i sqrt2 y_i g_i^T X g_i = 2 lam ||y||^2
s = sum(np.sqrt(2) * E.y[i] * g[i] @ Xs @ g[i] for i in range(m))
out['T3_identity_sum_y_gXg'] = dict(lhs=float(s), rhs=float(2 * lam * E.y @ E.y))

# T4: OU generator L V = (1/2)(Lap - g.grad) V vs formula lam||y||^2 + (1/2) sum_{i,a} D2V[E_a(g_i),E_a(g_i)]
# D2V along a row-direction dQ (all rows): Phi_dd + Phi_dx H^{-1} Phi_xd
def D2V_rows(E, dQ):
    """second derivative of V along Q -> Q + s dQ (dQ: m x d x d)."""
    dTr = np.einsum('mij,nij->mn', dQ, E.B0); dT = dTr - dTr.mean(0)
    dtq = np.trace(dQ, axis1=1, axis2=2); db = dtq - dtq.mean()
    x, r = E.x, E.r
    dr = dT @ x + db                       # d r / ds at fixed x
    phi_dd = -(dr @ dr) / E.lam            # second s-derivative of -||r||^2/(2lam) at fixed x
    phi_xd = -(dT.T @ r + E.T.T @ dr) / E.lam
    return phi_dd + phi_xd @ np.linalg.solve(E.Hess, phi_xd)
lap = 0.0; gdot = 0.0; form2 = 0.0
hh = 1e-4
V0 = E.V
for i in range(m):
    for a in range(d):
        e = np.zeros_like(g); e[i, a] = 1
        lap += (Vg(g + hh * e) - 2 * V0 + Vg(g - hh * e)) / hh ** 2
        Ea = (np.outer(np.eye(d)[a], g[i]) + np.outer(g[i], np.eye(d)[a])) / np.sqrt(2)
        dQ = np.zeros_like(Q); dQ[i] = Ea
        form2 += D2V_rows(E, dQ)
    gdot += g[i] @ (-np.sqrt(2) * E.y[i] * Xs @ g[i])
LV_fd = 0.5 * (lap - gdot)
LV_formula = lam * E.y @ E.y + 0.5 * form2
out['T4_generator'] = dict(LV_fd=float(LV_fd), LV_formula=float(LV_formula))

# T4b: row Hessian (IFT) vs finite differences in a random row direction
dQ = rng.standard_normal(Q.shape); dQ = (dQ + dQ.transpose(0, 2, 1)) / 2
VQ = lambda s: Endpoint(Q + s * dQ, eta, mu, lam).solve().V
fdh = (VQ(1e-4) - 2 * V0 + VQ(-1e-4)) / 1e-8
out['T4b_row_hessian'] = dict(fd=float(fdh), ift_formula=float(D2V_rows(E, dQ)))

# T4c: resummed single-row form  D_i^2 V[dB,dB] = -<w_i,dB>^2/(lam+q_i) + y_i^2 J_{-i}[dB,dB]
# Work in (x, z) variables with z explicit: Phi(x,z)=m(I+x)-mu/2|x|^2-(1/2lam) sum (<Q_i,I+x>+z)^2.
def full_vars(E):
    n = len(E.B0)
    Qc = np.einsum('mij,nij->mn', E.Q, E.B0)               # traceless coords of rows
    tq = np.trace(E.Q, axis1=1, axis2=2)
    bh = np.hstack([Qc, np.ones((E.m, 1))])                 # bhat_i = (Q_i^0, 1) in (x,z)
    K = kcurv_matrix(E.X(E.x), E.eta, E.B0)
    Hfull = np.zeros((n + 1, n + 1)); Hfull[:n, :n] = K + E.mu * np.eye(n)
    Hfull += bh.T @ bh / E.lam
    return Qc, tq, bh, Hfull
Qc, tq, bh, Hfull = full_vars(E)
z = -np.mean(Qc @ E.x + tq)
i0 = 2
Hm = Hfull - np.outer(bh[i0], bh[i0]) / lam
J = np.linalg.inv(Hm)
qi = bh[i0] @ J @ bh[i0]
dB = rng.standard_normal((d, d)); dB = (dB + dB.T) / 2
dB0 = np.einsum('nij,ij->n', E.B0, dB); dBtr = np.trace(dB)
ext = np.hstack([dB0, 0.0])
# directional data: <dB, X> = dB0.x + dBtr (since X=I+x, x traceless)
Xfull = np.hstack([E.x, z])
dl_fixed = dB0 @ E.x + dBtr
wi_dot = dl_fixed - E.y[i0] * bh[i0] @ J @ ext                 # <w_i, dB>
resummed = -wi_dot ** 2 / (lam + qi) + E.y[i0] ** 2 * ext @ J @ ext
dQs = np.zeros_like(Q); dQs[i0] = dB
out['T4c_resummed_row_hessian'] = dict(ift=float(D2V_rows(E, dQs)), resummed=float(resummed))

# ---- T5: transfer bounds (L05) with a hard candidate from the hard quadratic dual at small eta'
# hard slice: {X: <Q_i - Q_1, X> = 0, Tr X = d}; Y_anchor = min-Frobenius point; tau_eta' = max_slice m_eta'(X)
n = len(E.B0)
Tm = E.T
# x in Sym_0 with T x + b = 0 (hard feasible); parametrize x = x0 + N c, N basis of ker T
x0 = np.linalg.lstsq(Tm, -E.b, rcond=None)[0]
U_, S_, Vt_ = np.linalg.svd(Tm)
Nk = Vt_[np.sum(S_ > 1e-10):].T
def hard_solve(etap, iters=40000):
    """gradient ascent of the concave C^{1,1} map c -> m_eta'(X(c)) on the hard slice (step eta')."""
    c = np.zeros(Nk.shape[1])
    for it in range(iters):
        Xh = E.X(x0 + Nk @ c)
        P = m_eta(Xh, etap)[1]
        gr = Nk.T @ np.einsum('nij,ij->n', E.B0, P)
        c = c + etap * gr
        if np.linalg.norm(gr) < 1e-12:
            break
    Xh = E.X(x0 + Nk @ c)
    return Xh, m_eta(Xh, etap)[1], float(np.linalg.norm(gr)), it
Yanc = E.X(x0)  # min-norm x0 => minimum-Frobenius trace-d affine witness
Xh, Wt, hard_grad, hard_it = hard_solve(0.05)
Wt0 = np.einsum('nij,ij->n', E.B0, Wt)
yt = np.linalg.lstsq(Tm.T, Wt0, rcond=None)[0]; yt -= yt.mean()
check_range = float(np.linalg.norm(Tm.T @ yt - Wt0))
obj_W = float(np.sum(Yanc * Wt))
one_minus_by = float(1 - E.b @ yt)
lmin_h = float(np.linalg.eigvalsh(Xh)[0])
apluse = obj_W - lmin_h
R2 = float(np.sum((Xh - np.eye(d)) ** 2))
pur_bound = float(np.sum(Wt * Wt) + (2 * apluse + mu * R2 + lam * yt @ yt) / eta)
out['T5_transfer'] = dict(hard_stationarity=hard_grad, hard_iters=hard_it, W_tilde_in_range_resid=check_range, Yanchor_dot_W=obj_W, one_minus_b_dot_y=one_minus_by,
                          lmin_Xhard=lmin_h, gap_a_plus_e=apluse, V_eta=E.V,
                          V_lower=lmin_h + eta / (2 * d) - mu * R2 / 2,
                          V_upper=obj_W + eta / 2 * float(np.sum(Wt * Wt)) + lam / 2 * float(yt @ yt),
                          purity_P_eta=float(np.sum(E.P * E.P)), purity_bound=pur_bound)

# ---- T6: exact flat kernel sector of the quadratic selector
# choose small eta so that rank(P_eta) is small; check lambda_min(P_K0 H P_K0) = mu when
# n0(n0+1)/2 - m + 1 > 0, n0 = d - rank
res6 = []
for (dd, mm, et) in [(5, 6, 0.05), (6, 8, 0.03), (6, 8, 2.0)]:
    gg = rng.standard_normal((mm, dd))
    EE = Endpoint(rows_from_g(gg), et, 0.01, 1.0).solve()
    k = int(np.sum(np.linalg.eigvalsh(EE.P) > 1e-12))
    n0 = dd - k
    U_, S_, Vt_ = np.linalg.svd(EE.T)
    N0 = Vt_[np.sum(S_ > 1e-10):].T
    A = N0.T @ (EE.Hess) @ N0
    res6.append(dict(d=dd, m=mm, eta=et, rank_P=k, forced_dim=n0 * (n0 + 1) // 2 - mm + 1,
                     lambda_min_A=float(np.linalg.eigvalsh(A)[0]), mu=0.01))
out['T6_flat_sector'] = res6

# ---- T7: mollified m: m_eps(X)=E m_eta(X+eps G) <= m_eta(X), gap <= eps E||G||_op; gradient is a density
G = rng.standard_normal((4000, d, d)); G = (G + G.transpose(0, 2, 1)) / np.sqrt(2)
G[:, range(d), range(d)] /= np.sqrt(2) / 1.0  # diag N(0,1)*... keep simple standard Frobenius Gaussian below
G = np.array([np.einsum('n,nij->ij', rng.standard_normal(d * (d + 1) // 2), sym_basis(d)) for _ in range(4000)])
eps = 0.05
vals = [m_eta(X + eps * Gk, eta) for Gk in G]
meps = np.mean([v[0] for v in vals]); Peps = np.mean([v[1] for v in vals], axis=0)
opn = np.mean([np.abs(np.linalg.eigvalsh(Gk)).max() for Gk in G])
out['T7_mollifier_MC'] = dict(m_eta=f0, m_eps_MC=float(meps), gap=float(f0 - meps), eps_E_op=float(eps * opn),
                              grad_trace=float(np.trace(Peps)), grad_min_eig=float(np.linalg.eigvalsh(Peps)[0]))
print(json.dumps(out, indent=1))
json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else 'qendpoint_checks_out.json', 'w'), indent=1)
