"""Finite-difference / actual-refit verification of the exact identities of ZO2-WP02b.
(I1) resummed row Hessian D_i^2 V = y^2 J_{-i} - w w^T/(lam+q)       [FD of refitted values]
(I2) genuine leave-one-out refit identity  x* = x^(i) - y Kbar^{-1} bhat,  y = l^(i)/(lam+qbar)
     with Kbar = int_0^1 K_{-i}(x^(i)+t(x*-x^(i))) dt                    [actual refit without row i]
(I3) resolvent identity  J_{-i}(x*) - J^(i) = J_{-i}(x*) [Kcurv(X^(i)) - Kcurv(X*)] J^(i)
(I4) row third derivative D_i^3 V[A^3] = 6 y om J[A,A] + 6 om^2 <(J bhat)_X,A> - S3[(J xi)_X^3],
     om=<w,A>/(lam+q), xi = y Abar + om bhat, S3 = D^3 smin_beta          [FD of (I1) at refits]
(I5) sphere Stein constants: E[(S_u-Id)(A,B) <U,C>] = 2 c0 Tr(ABC)/(d+4)   [exact formula vs MC]
Diagnostic floating-point checks only.
"""
import json, math, sys
import numpy as np
from core import Problem, actual_rows

rng = np.random.default_rng(20261208)
out = {}

def setup(d, m, beta=None, mu=None):
    P = Problem(d, beta=beta, mu=mu)
    G = rng.standard_normal((m, d))
    a, b, s, U, Uc = actual_rows(P, G)
    v, Fv, g, K = P.solve(a, b)
    return P, a, b, v, Fv, g, K

res = []
for (d, m, beta, mu) in [(3, 4, 3.0, 0.3), (5, 8, None, None), (6, 10, None, None)]:
    P, a, b, v, Fv, g, K = setup(d, m, beta, mu)
    n = P.n
    i = 0
    rp = P.row_parts(v, a, b, i, K)
    rec = {'d': d, 'm': m, 'beta': P.beta, 'mu_ridge': P.mu, 'grad_norm': float(np.linalg.norm(g))}
    # (I1)
    errs = []
    for t in range(3):
        A = rng.standard_normal(n); A /= np.linalg.norm(A)
        eps = 1e-3
        vals = []
        for sgn in (+1, -1):
            b2 = b.copy(); b2[i] = b[i] + sgn * eps * A
            vals.append(P.solve(a, b2, v0=v)[1])
        fd = (vals[0] - 2 * Fv + vals[1]) / eps ** 2
        fo = A @ rp['Phi'] @ A
        errs.append((float(fd), float(fo)))
    rec['I1_row_hessian_fd_vs_formula'] = errs
    # (I2) genuine refit without row i
    keep = np.arange(len(a)) != i
    vl, Fl, gl, Kl = P.solve(a[keep], b[keep], v0=v)
    bh = np.append(b[i], 1.0)
    ll = a[i] + b[i] @ vl[:n] + vl[n]
    tg, wg = np.polynomial.legendre.leggauss(12); tg = 0.5 * (tg + 1); wg = 0.5 * wg
    Kbar = np.zeros_like(K)
    for t, wt in zip(tg, wg):
        Kt = P.F(vl + t * (v - vl), a[keep], b[keep])[2]
        Kbar += wt * Kt
    Kbinv_b = np.linalg.solve(Kbar, bh)
    qbar = bh @ Kbinv_b
    rec['I2_refit_displacement_residual'] = float(np.linalg.norm(v - vl + rp['y'] * Kbinv_b) / np.linalg.norm(v - vl))
    rec['I2_y_vs_l_loo_over_lam_plus_qbar'] = (float(rp['y']), float(ll / (P.lam + qbar)))
    # (I3) resolvent
    Jl = np.linalg.inv(Kl)
    Kc_star = P.smin(P.mat(v[:n]))[2]; Kc_loo = P.smin(P.mat(vl[:n]))[2]
    D = np.zeros_like(K); D[:n, :n] = Kc_loo - Kc_star
    lhs = rp['J'] - Jl; rhs = rp['J'] @ D @ Jl
    rec['I3_resolvent_rel_err'] = float(np.linalg.norm(lhs - rhs) / max(1e-300, np.linalg.norm(lhs)))
    rec['q_full_vs_qbar_vs_qloo'] = (float(rp['q']), float(qbar), float(bh @ Jl @ bh))
    # (I4) third derivative
    def S3(X, h, eps=1e-5):
        Kp = P.smin(X + eps * np.tensordot(h, P.E, 1))[2]
        Km = P.smin(X - eps * np.tensordot(h, P.E, 1))[2]
        return -(Kp - Km) / (2 * eps)  # D(D^2 smin)[h] as matrix
    errs3 = []
    for t in range(2):
        A = rng.standard_normal(n); A /= np.linalg.norm(A)
        eps = 1e-4
        ph = []
        for sgn in (+1, -1):
            b2 = b.copy(); b2[i] = b[i] + sgn * eps * A
            v2 = P.solve(a, b2, v0=v)[0]
            ph.append(A @ P.row_parts(v2, a, b2, i)['Phi'] @ A)
        fd = (ph[0] - ph[1]) / (2 * eps)
        J = rp['J']; y = rp['y']; om = rp['w'] @ A / (P.lam + rp['q'])
        Abar = np.append(A, 0.0)
        xi = y * Abar + om * bh
        hX = (J @ xi)[:n]
        s3 = hX @ S3(P.mat(v[:n]), hX) @ hX
        fo = 6 * y * om * (Abar @ J @ Abar) + 6 * om ** 2 * (rp['Jb'][:n] @ A) - s3
        errs3.append((float(fd), float(fo)))
    rec['I4_row_third_derivative_fd_vs_formula'] = errs3
    res.append(rec)
out['identity_checks'] = res

# (I5) sphere Stein / third cumulant constants (Monte Carlo vs exact formula)
d = 5; P = Problem(d)
A, B, C = [(lambda Z: Z + Z.T)(rng.standard_normal((d, d))) for _ in range(3)]
A, B, C = [M - np.trace(M) / d * np.eye(d) for M in (A, B, C)]
N = 400000
u = rng.standard_normal((N, d)); u /= np.linalg.norm(u, axis=1)[:, None]
pA = np.einsum('na,ab,nb->n', u, A, u); pB = np.einsum('na,ab,nb->n', u, B, u); pC = np.einsum('na,ab,nb->n', u, C, u)
AB = 0.5 * (A @ B + B @ A)
SAB = (d + 2) * (np.einsum('na,ab,nb->n', u, AB, u) - pA * pB)
mc = np.mean((SAB - np.trace(A @ B)) * P.c0 * pC)
se = np.std((SAB - np.trace(A @ B)) * P.c0 * pC) / math.sqrt(N)
exact = 2 * P.c0 * np.trace(A @ B @ C) / (d + 4)
mc3 = np.mean(P.c0 ** 3 * pA * pB * pC); se3 = np.std(P.c0 ** 3 * pA * pB * pC) / math.sqrt(N)
out['I5_stein_third_cumulant'] = {'d': d, 'mc_E[(S-Id)(A,B)<U,C>]': float(mc), 'mc_se': float(se),
                                  'exact_2c0TrABC/(d+4)': float(exact),
                                  'mc_E<U,A><U,B><U,C>': float(mc3), 'mc3_se': float(se3),
                                  'exact_4c0TrABC/(d+4)': float(2 * exact)}
print(json.dumps(out, indent=1))
json.dump(out, open('check_identities_out.json', 'w'), indent=1)
