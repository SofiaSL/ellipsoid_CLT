"""ZO2-WP01a diagnostics (float64, finite d, numerical evidence only).
Actual rank-one rows A_i=g_i g_i^T, S=span(I,A_i-A_1), Y=Y_anchor, tau via log-barrier (ho_core.solve_tau).
For s=tau+a0/d: U_s=Proj_{S cap PSD}(sI-Y) via FISTA (restart) on phi_s(N)=||Pi N+sI-Y||^2/2, N>=0
(the ZO2 iteration N<-(QN+Y-sI)_+ with momentum). Reports f, t_s, purity, gap and the computable
certificate sandwich f_low<=f<=||r_k|| (Theorem WP01a-T3).  Usage: python3 proj_diag.py d alpha nseeds seed0 out.json"""
import sys, json, numpy as np
from ho_core import svec, smat, geometry_from_T, rankone_rows, T_from_rows, solve_tau

def psd(X):
    w, V = np.linalg.eigh(X); return (V * np.maximum(w, 0)) @ V.T

def project(US, Y, s, d, iters=200000, tol=1e-13, N0=None):
    P = lambda X: smat(US @ (US.T @ svec(X)), d)
    I = np.eye(d); B = s * I - Y
    N = np.zeros((d, d)) if N0 is None else N0.copy(); Z = N.copy(); tk = 1.0
    r_old = None; fprev = np.inf
    for k in range(iters):
        r = P(Z) + B
        Nn = psd(Z - r)
        tn = (1 + np.sqrt(1 + 4 * tk * tk)) / 2
        val = 0.5 * np.sum((P(Nn) + B) ** 2)
        if val > fprev:            # adaptive restart
            tn = 1.0; Z = N.copy(); tk = 1.0; fprev = np.inf; continue
        Z = Nn + ((tk - 1) / tn) * (Nn - N)
        if k % 50 == 0 and k > 0 and np.linalg.norm(Nn - N) < tol * max(1, np.linalg.norm(N)):
            N = Nn; break
        N = Nn; tk = tn; fprev = val
    r = P(N) + B
    return N, r, k

def certificates(r, N, Y, s, d):
    w = np.linalg.eigvalsh(r); e = max(-w[0], 0.0)
    W = r + e * np.eye(d); W = W / np.trace(W)
    f_low = max(s - np.sum(Y * W), 0) / np.linalg.norm(W)
    f_up = np.linalg.norm(r)
    X = s * np.eye(d) + N - r                       # primal feasible: Pi X = Y
    f_up2 = np.linalg.norm(psd(s * np.eye(d) - X))
    return f_low, min(f_up, f_up2), np.linalg.eigvalsh(X)[0], np.sum(Y * W)

def one(d, alpha, seed, a0s):
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; mu_d = p / 2; m = int(round(mu_d - alpha * d))
    R, g = rankone_rows(d, m, rng)
    geo = geometry_from_T(T_from_rows(R), d)
    lo, hi, Ev, Wc, Xs = solve_tau(geo['Qm'], geo['Y'])
    tau = 0.5 * (lo + hi); Y = geo['Y']
    lx = np.linalg.eigvalsh(Xs)
    out = dict(d=d, m=m, alpha=alpha, seed=seed, tau=tau, tau_bracket=hi - lo, d_tau=d * tau,
               lminY=float(np.linalg.eigvalsh(Y)[0]), recs=[])
    N0 = None
    for a0 in sorted(a0s, reverse=True):
        a = a0 / d; s = tau + a
        N, r, k = project(geo['US'], Y, s, d, N0=N0); N0 = N
        U = r                                              # converged residual = U_s
        fl, fu, lminX, objW = certificates(r, N, Y, s, d)
        wU = np.linalg.eigvalsh(U)
        t = float(np.trace(U)); f = float(np.linalg.norm(U))
        Zs = U / t
        out['recs'].append(dict(a0=a0, iters=k, f=f, f_low=fl, f_up=fu, c=f / (a * np.sqrt(d)),
            c_low=fl / (a * np.sqrt(d)), t_over_da=t / (d * a), d_purity=d * f * f / t / t,
            d_opnorm=d * wU[-1] / t, gap_over_a=(np.sum(Y * Zs) - tau) / a, lminU=float(wU[0]),
            opU_over_a=wU[-1] / a, rankU=int((wU > 1e-8 * wU[-1]).sum()),
            n_eig_Xstar_below=int((lx < tau + a).sum()), hinge_Xstar=float(np.linalg.norm(np.maximum(tau + a - lx, 0))),
            lminX_k=float(lminX), objW_k=float(objW)))
    return out

if __name__ == '__main__':
    d, alpha, ns, s0, outf = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    a0s = [0.125, 0.25, 0.5, 1.0, 2.0, 4.0]
    res = []
    for i in range(ns):
        res.append(one(d, alpha, s0 + i, a0s)); print(json.dumps(res[-1]['recs'][-1]), flush=True)
        json.dump(dict(params=dict(d=d, alpha=alpha, nseeds=ns, seed0=s0, a0s=a0s), instances=res), open(outf, 'w'))
