"""R02-05, theta=0 endpoint: statistical-dimension defect of the one-row section C_u = PSD cap u^perp.

Exact reduction (lemma SC-L1 in the answer JSON): with n-1 Gaussian cavity rows and one
inserted row b, the n-row common-level problem is feasible iff (T + R v)^perp meets PSD
nontrivially, where T is a Haar (n-2)-subspace of Sym_d, independent of v = b - barG,
barG ~ N(0, I/(n-1)).  Hence, for u = v/|v|,
    P(feasible | u) = Psi_{C_u}(n-2) = 2 sum_{j odd} v_{n-2+j}(C_u)     (kinematic formula in u^perp)
and the theta=0 signed hazard integral is E[1(h_G-h_Q)] = E Psi_{C_{u_Q}}(n-2) - E Psi_{C_U}(n-2).
To first order this is (hazard) * eps_d with eps_d = E delta(C_{u_Q}) - E delta(C_U),
and Crofton gives E delta(C_U) = delta(PSD) - 1 + v_0(PSD) = p/2 - 1 + 2^{-?} (v_0 negligible).

delta(C_u) = E_Z |Pi_{C_u}(Z)|^2 with Pi_{C_u}(Z) = (Z - s u)_+, <u,(Z - s u)_+> = 0  (KKT).
We estimate D(u,Z) = |(Z-su)_+|^2 - |Z_+|^2 (control variate: E|Z_+|^2 = p/2 exactly)
with common Z for u_Q and for an independent uniform u_U.

Usage: python3 -I section_statdim.py d nsamp seed [mode]
mode = 'Q'   : u_Q = dir(Q + W'), W' ~ N(0,I/(n-1))  (exact theta=0 cavity law)
       'Q0'  : u = dir(Q) (W' dropped)
Outputs one JSON line per batch to stdout.
"""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np


def sym_gauss(d, rng):
    A = rng.standard_normal((d, d))
    return (A + A.T) / 2.0          # canonical: diag var 1, offdiag var 1/2 (Frobenius-isotropic)


def proj_section(Z, u, tol=1e-13, maxit=200):
    """Return s, X=(Z-su)_+ with <u,X>=0. f(s)=<u,(Z-su)_+> is nonincreasing; safeguarded Newton."""
    def f_and_df(s):
        w, V = np.linalg.eigh(Z - s * u)
        ut = V.T @ u @ V
        pos = w > 0
        Xp = (V[:, pos] * w[pos]) @ V[:, pos].T
        f = np.sum(u * Xp)
        # derivative of Pi_+ in eigenbasis: weights W_ij = (w_i^+ - w_j^+)/(w_i - w_j)
        wp = np.maximum(w, 0)
        diff = w[:, None] - w[None, :]
        num = wp[:, None] - wp[None, :]
        with np.errstate(divide='ignore', invalid='ignore'):
            W = np.where(np.abs(diff) > 1e-14, num / np.where(diff == 0, 1, diff), (w[:, None] > 0) * 1.0)
        df = -np.sum(W * ut * ut)
        return f, df, Xp
    lo, hi = -1.0, 1.0
    flo, _, _ = f_and_df(lo)
    while flo < 0:
        lo *= 2; flo, _, _ = f_and_df(lo)
    fhi, _, _ = f_and_df(hi)
    while fhi > 0:
        hi *= 2; fhi, _, _ = f_and_df(hi)
    s = 0.0
    for it in range(maxit):
        f, df, Xp = f_and_df(s)
        if abs(f) < tol:
            break
        if f > 0: lo = s
        else: hi = s
        snew = s - f / df if df < 0 else 0.5 * (lo + hi)
        if not (lo < snew < hi):
            snew = 0.5 * (lo + hi)
        s = snew
    return s, Xp, f


def main():
    d = int(sys.argv[1]); N = int(sys.argv[2]); seed = int(sys.argv[3])
    mode = sys.argv[4] if len(sys.argv) > 4 else 'Q'
    p = d * (d + 1) // 2
    n = int(round(d * (d + 1) / 4.0))     # alpha = 0 critical count
    rng = np.random.default_rng(np.random.SeedSequence([20261208, d, seed]))
    I = np.eye(d)
    DQ = np.empty(N); DU = np.empty(N); SQ = np.empty(N); SU = np.empty(N)
    for k in range(N):
        Z = sym_gauss(d, rng)
        wz = np.linalg.eigvalsh(Z)
        Zp2 = np.sum(np.maximum(wz, 0) ** 2)
        g = rng.standard_normal(d)
        Q = (np.outer(g, g) - I) / np.sqrt(2.0)
        if mode == 'P':  # radial proxy row T e + s H0 (actual radius, Gaussian angle)
            T = np.trace(Q) / np.sqrt(d); Q0 = Q - (np.trace(Q) / d) * I
            H0 = sym_gauss(d, rng); H0 = H0 - (np.trace(H0) / d) * I
            s = np.linalg.norm(Q0) / np.sqrt(p - 1)
            Q = T * I / np.sqrt(d) + s * H0
        if mode in ('Q', 'P'):
            Q = Q + sym_gauss(d, rng) / np.sqrt(n - 1)
        uQ = Q / np.linalg.norm(Q)
        U = sym_gauss(d, rng); uU = U / np.linalg.norm(U)
        sq, XQ, _ = proj_section(Z, uQ)
        su, XU, _ = proj_section(Z, uU)
        DQ[k] = np.sum(XQ * XQ) - Zp2
        DU[k] = np.sum(XU * XU) - Zp2
        SQ[k] = sq; SU[k] = su
    out = dict(d=d, p=p, n=n, mode=mode, seed=seed, N=N,
               mean_DQ=DQ.mean(), sd_DQ=DQ.std(ddof=1), mean_DU=DU.mean(), sd_DU=DU.std(ddof=1),
               mean_diff=(DQ - DU).mean(), sd_diff=(DQ - DU).std(ddof=1),
               mean_sQ2=np.mean(SQ ** 2), mean_sU2=np.mean(SU ** 2))
    print(json.dumps(out), flush=True)


if __name__ == '__main__':
    main()
