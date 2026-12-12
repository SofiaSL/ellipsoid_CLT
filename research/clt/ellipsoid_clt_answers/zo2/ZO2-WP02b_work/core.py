"""ZO2-WP02b core: regularized endpoint, exact Newton refits, leave-one-out refits,
row Hessian / third derivative, angular Stein bracket.

Problem (model_and_units.regularized_endpoint, binding sign convention):
  V(B) = max_{Tr X = d, z} smin_beta(X) - (mu_ridge/2)||X-I||_F^2 - (1/(2 lam)) sum_j (<B_j,X>+z)^2
Coordinates: X = I + sum_k x_k E_k, (E_k) orthonormal basis of Sym0 (n = D-1), tangent vector v=(x,z).
Row j enters only through l_j = a_j + b_j.x + z,  a_j = Tr(B_j), b_j = coords of traceless part of B_j.
bhat_j = (b_j, 1).  Hessian of -F_{-i}: Kcurv(X) (+) 0 + mu_ridge (I (+) 0) + sum_{j != i} bhat_j bhat_j^T / lam.
Diagnostics only; floating point.
"""
import math
import numpy as np


def sym0_basis(d):
    Es = []
    for a in range(d):
        for b in range(a + 1, d):
            E = np.zeros((d, d)); E[a, b] = E[b, a] = 1 / math.sqrt(2); Es.append(E)
    for k in range(1, d):  # Helmert traceless diagonal
        v = np.zeros(d); v[:k] = 1.0; v[k] = -k; v /= np.linalg.norm(v)
        Es.append(np.diag(v))
    return np.array(Es)


class Problem:
    def __init__(self, d, beta=None, mu=None, lam=1.0):
        self.d = d
        self.beta = float(d * d if beta is None else beta)
        self.mu = float(d ** -4 if mu is None else mu)
        self.lam = float(lam)
        self.E = sym0_basis(d)
        self.n = len(self.E)
        self.c0 = math.sqrt(d * (d + 2) / 2.0)

    # ---------- matrices <-> coordinates
    def mat(self, x):
        return np.eye(self.d) + np.tensordot(x, self.E, 1)

    def coords(self, M):
        return np.einsum('kab,ab->k', self.E, M)

    # ---------- soft minimum
    def smin(self, X, want_hess=True):
        beta = self.beta
        lam, V = np.linalg.eigh(X)
        s = lam - lam[0]
        g = np.exp(-beta * s); T = g.sum(); p = g / T
        val = lam[0] - math.log(T) / beta
        P = (V * p) @ V.T
        if not want_hess:
            return val, P, None, (lam, V, p)
        li, lj = np.meshgrid(lam, lam, indexing='ij')
        pi, pj = np.meshgrid(p, p, indexing='ij')
        with np.errstate(divide='ignore', invalid='ignore'):
            dd = (pi - pj) / (li - lj)
        close = np.abs(li - lj) < 1e-11 * max(1.0, abs(lam).max())
        dd[close] = (-beta * 0.5 * (pi + pj))[close]
        # D^2 smin[H,H] = sum_ab dd_ab Ht_ab^2 + beta <P,H>^2, Ht = V^T H V
        Et = np.einsum('ia,kab,bj->kij', V.T, self.E, V)
        Ef = Et.reshape(self.n, -1)
        Hs = (Ef * dd.reshape(-1)) @ Ef.T
        pe = np.einsum('kii,i->k', Et, p)
        Hs += beta * np.outer(pe, pe)
        Kcurv = -0.5 * (Hs + Hs.T)
        return val, P, Kcurv, (lam, V, p)

    # ---------- objective pieces
    def F(self, v, a, b, want=2):
        n = self.n
        x, z = v[:n], v[n]
        X = self.mat(x)
        val, P, Kc, _ = self.smin(X, want_hess=(want >= 2))
        l = a + b @ x + z
        Fv = val - 0.5 * self.mu * x @ x - (l @ l) / (2 * self.lam)
        if want == 0:
            return Fv
        g = np.empty(n + 1)
        g[:n] = self.coords(P) - self.mu * x - b.T @ l / self.lam
        g[n] = -l.sum() / self.lam
        if want == 1:
            return Fv, g
        bh = np.hstack([b, np.ones((len(a), 1))])
        K = bh.T @ bh / self.lam
        K[:n, :n] += Kc + self.mu * np.eye(n)
        return Fv, g, K, l

    def solve(self, a, b, v0=None, tol=1e-12, maxit=200):
        n = self.n
        v = np.zeros(n + 1) if v0 is None else v0.copy()
        if v0 is None:
            v[n] = -a.mean() if len(a) else 0.0
        Fv, g, K, _ = self.F(v, a, b)
        for it in range(maxit):
            step = np.linalg.solve(K, g)
            dec = g @ step
            if dec < tol ** 2 and np.linalg.norm(g) < tol * 10:
                break
            t = 1.0
            while True:
                vn = v + t * step
                Fn = self.F(vn, a, b, want=0)
                if Fn >= Fv + 0.25 * t * dec or t < 1e-12:
                    break
                t *= 0.5
            v = vn
            Fv, g, K, _ = self.F(v, a, b)
            if np.linalg.norm(g) < tol:
                # one more Newton polish
                step = np.linalg.solve(K, g); v = v + step
                Fv, g, K, _ = self.F(v, a, b)
                break
        return v, Fv, g, K

    # ---------- row Hessian (resummed) at full optimizer
    def row_parts(self, v, a, b, i, K_full=None):
        """Return y_i, q_i, w_i (Sym0 coords), J_{-i} (full tangent), J00 block, Phi_i = D^2_{i0}V."""
        n = self.n
        if K_full is None:
            K_full = self.F(v, a, b)[2]
        bh = np.append(b[i], 1.0)
        Km = K_full - np.outer(bh, bh) / self.lam
        J = np.linalg.inv(Km); J = 0.5 * (J + J.T)
        l = a[i] + b[i] @ v[:n] + v[n]
        y = l / self.lam
        Jb = J @ bh
        q = bh @ Jb
        w = v[:n] - y * Jb[:n]
        Phi = y * y * J[:n, :n] - np.outer(w, w) / (self.lam + q)
        return dict(y=y, q=q, w=w, J=J, Jb=Jb, Phi=Phi, l=l)

    # ---------- angular Stein kernel bracket (S_u - Id) : M  for M on Sym0 coords
    def stein_matrix(self, u):
        Mu = np.einsum('kab,b->ka', self.E, u)  # E_k u
        p = Mu @ u
        S = (self.d + 2) * (Mu @ Mu.T - np.outer(p, p))
        return S - np.eye(self.n)

    def U_of(self, u):
        return self.c0 * self.coords(np.outer(u, u))  # traceless part automatically (E_k traceless)


def actual_rows(P, G, theta=1.0, H=None):
    """Rows B_j = T_j e + s_j (sqrt(theta) U_j + sqrt(1-theta) H_j0); returns a, b, plus radial data."""
    d = P.d
    r2 = (G ** 2).sum(1)
    U = (G / np.sqrt(r2)[:, None])
    s = r2 / math.sqrt(d * (d + 2))
    a = (r2 - d) / math.sqrt(2)  # = Tr Q_j = <B_j, I>
    Uc = np.array([P.U_of(u) for u in U])
    b = s[:, None] * math.sqrt(theta) * Uc
    if theta < 1:
        b = b + s[:, None] * math.sqrt(1 - theta) * H
    return a, b, s, U, Uc
