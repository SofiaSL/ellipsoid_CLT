"""ZO2-WP02b diagnostic: genuine leave-one-out refits and own/double resampling of the angular
drift field at theta (default 1, actual rows), m = round(mu_d - A d).

b = (kappa d/2) sum_i s_i^2 (S_{u_i}-Id):Phi_i,  Phi_i = D^2_{i0} V (exact resummed row Hessian).
zeta_i   = row term;  Phibar_i = E_{u'} Phi_i(u_i -> u')  (estimated with K genuine refits, two halves)
eta_i    = (kappa d/2) s_i^2 (S_{u_i}-Id):Phibar_i     (own-decoupled, exactly centered given the rest)
mu_i     = zeta_i - eta_i                                (one-row angular sensitivity; E b = sum E mu_i)
Phi^quad_i(U) = LOO-quadratic row Hessian built from (x^(i), J^(i)) only (genuinely independent of u_i);
mu^quad_i = E_u[(S_u-Id):Phi^quad_i(U)] * (kappa d/2) s_i^2 -> by Monte Carlo over u (no refits).
Floating-point diagnostics only.  Usage: python3 drift_diag.py d n_inst K A theta seed
"""
import json, math, sys, time
import numpy as np
from core import Problem, actual_rows

KAPPA = 16 / (9 * math.pi ** 2)

def run(d, n_inst, K, A, theta, seed):
    rng = np.random.default_rng(seed)
    P = Problem(d)
    n = P.n
    mu_d = d * (d + 1) / 4
    m = int(round(mu_d - A * d))
    pref = KAPPA * d / 2
    recs = []
    t0 = time.time()
    for inst in range(n_inst):
        G = rng.standard_normal((m, d))
        H = None
        if theta < 1:
            H = rng.standard_normal((m, n))
        a, b, s, U, Uc = actual_rows(P, G, theta, H)
        v, Fv, g, Kf = P.solve(a, b)
        X = P.mat(v[:n])
        ev = np.linalg.eigvalsh(X)
        _, Pw, _, (lam, V, p) = P.smin(X)
        zeta = np.zeros(m); eta1 = np.zeros(m); eta2 = np.zeros(m); muq = np.zeros(m)
        qs = np.zeros(m); qloo = np.zeros(m); ys = np.zeros(m); dXop = np.zeros(m); dXF = np.zeros(m)
        trw4 = np.zeros(m); rank1 = np.zeros(m); opterm = np.zeros(m)
        for i in range(m):
            rp = P.row_parts(v, a, b, i, Kf)
            Sm = P.stein_matrix(U[i])
            zeta[i] = pref * s[i] ** 2 * np.sum(Sm * rp['Phi'])
            opterm[i] = pref * s[i] ** 2 * rp['y'] ** 2 * np.sum(Sm * rp['J'][:n, :n])
            rank1[i] = zeta[i] - opterm[i]
            qs[i] = rp['q']; ys[i] = rp['y']
            W0 = np.tensordot(rp['w'], P.E, 1); trw4[i] = np.trace(W0 @ W0 @ W0 @ W0)
            # genuine leave-one-out refit
            keep = np.arange(m) != i
            vl, Fl, gl, Kl = P.solve(a[keep], b[keep], v0=v)
            dX = np.tensordot(v[:n] - vl[:n], P.E, 1)
            dXop[i] = P.beta * np.abs(np.linalg.eigvalsh(dX)).max(); dXF[i] = np.linalg.norm(dX)
            Jl = np.linalg.inv(Kl); Jl = 0.5 * (Jl + Jl.T)
            bh = np.append(b[i], 1.0); qloo[i] = bh @ Jl @ bh
            # own resampling with genuine refits (two independent halves)
            Phis = []
            for k in range(K):
                u2 = rng.standard_normal(d); u2 /= np.linalg.norm(u2)
                b2 = b.copy()
                b2[i] = s[i] * math.sqrt(theta) * P.U_of(u2) + (s[i] * math.sqrt(1 - theta) * H[i] if theta < 1 else 0)
                v2, _, _, K2 = P.solve(a, b2, v0=v)
                Phis.append(P.row_parts(v2, a, b2, i, K2)['Phi'])
            h = K // 2
            Pb1 = np.mean(Phis[:h], 0); Pb2 = np.mean(Phis[h:], 0)
            eta1[i] = pref * s[i] ** 2 * np.sum(Sm * Pb1)
            eta2[i] = pref * s[i] ** 2 * np.sum(Sm * Pb2)
            # LOO-quadratic sphere integral (MC over u, no refits)
            xl, zl = vl[:n], vl[n]
            hrow = (s[i] * math.sqrt(1 - theta) * H[i]) if theta < 1 else np.zeros(n)
            NU = 200
            acc = 0.0
            for r in range(NU):
                uu = rng.standard_normal(d); uu /= np.linalg.norm(uu)
                bb = s[i] * math.sqrt(theta) * P.U_of(uu) + hrow
                bhq = np.append(bb, 1.0)
                Jbq = Jl @ bhq; qq = bhq @ Jbq
                yq = (a[i] + bb @ xl + zl) / (P.lam + qq)
                wq = xl - 2 * yq * Jbq[:n]
                Phq = yq * yq * Jl[:n, :n] - np.outer(wq, wq) / (P.lam + qq)
                acc += np.sum(P.stein_matrix(uu) * Phq)
            muq[i] = pref * s[i] ** 2 * acc / NU
        recs.append(dict(V=float(Fv), Z=float(KAPPA * d * Fv), b=float(zeta.sum()),
                         b_rank1=float(rank1.sum()), b_op=float(opterm.sum()),
                         sum_eta1=float(eta1.sum()), sum_eta2=float(eta2.sum()),
                         diag_eta=float(np.sum(eta1 * eta2)),
                         sum_mu=float(zeta.sum() - 0.5 * (eta1.sum() + eta2.sum())),
                         sum_muq=float(muq.sum()),
                         q_med=float(np.median(qs)), q_min=float(qs.min()), qloo_med=float(np.median(qloo)),
                         y_rms=float(np.sqrt(np.mean(ys ** 2))),
                         beta_dX_op_med=float(np.median(dXop)), beta_dX_op_max=float(dXop.max()),
                         dX_F_med=float(np.median(dXF)),
                         trw4_med=float(np.median(trw4)),
                         Xop=float(np.abs(ev - 1).max()), d_purity=float(d * np.sum(p ** 2)),
                         grad=float(np.linalg.norm(g))))
        print(inst, round(time.time() - t0, 1), {k: round(v_, 5) for k, v_ in recs[-1].items()}, flush=True)
    return dict(d=d, m=m, A=A, theta=theta, K=K, n_inst=n_inst, seed=seed, beta=P.beta, mu_ridge=P.mu, lam=P.lam,
                records=recs)

if __name__ == '__main__':
    d, n_inst, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    A, theta, seed = float(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
    out = run(d, n_inst, K, A, theta, seed)
    json.dump(out, open(f'drift_d{d}_A{A}_th{theta}.json', 'w'), indent=1)
