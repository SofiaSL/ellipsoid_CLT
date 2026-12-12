"""R07-07 experiment. Fixed-data exact Haar history for the canonical projected-gradient iteration
N_{k+1}=(Q N_k - B)_+, B=sI-Y, s=x_s/d deterministic (no tau-anticipating choice).
Query filtration (recorded): x_j=N_j (j>=1), responses Q x_j; V_0=span{I,Y}.
Predictable degeneracy rule: a query is treated as degenerate (no reveal) iff ||x_perp|| <= 1e-8*max(1,||x||),
or residual exhausted (r_j in {0,n_j}). Stop after Kmax queries or exhaustion.
Per query we record n_j, r_j, ||x||, ||x_perp||, step ||N_j-N_{j-1}||, a=<u,Qu>, Beta parameters, PIT,
invariance error. At pre-registered depths J we draw M exact conditional resamples
Q'=P_{R_j}+Haar_{r_j}(V_j^perp) (REV-L09) and compute tau(Q',Y), Z*(Q') -> Var(tau|G_j) and the
conditional Poincare bound 4/(n_j-2) E[||P_{V_j^perp} Z*||^2 | G_j].
Usage: python3 exp_history.py d m x_s n_inst M seed0 out.json"""
import sys, json, numpy as np
from multiprocessing import Pool
from scipy.stats import beta as Beta
from ho_core import *

DEPTHS = [0, 1, 2, 3, 4, 6, 8, 11, 15, 20, 26, 33, 41, 50]

def one(args):
    d, m, xs, M, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2
    R = gaussian_rows(d, m, rng)
    geo = geometry_from_T(T_from_rows(R), d)
    Qm, Y = geo['Qm'], geo['Y']
    s = xs / d; B = s * np.eye(d) - Y
    lo, hi, Ev, W, Xs = solve_tau(Qm, Y)
    tau = 0.5 * (lo + hi)
    # long run for a fixed point N* (any fixed point is valid in the averagedness bound)
    N = np.zeros((d, d))
    for _ in range(20000):
        N = psd_part(smat(Qm @ svec(N), d) - B)
    Nstar = N; fp_res = np.linalg.norm(psd_part(smat(Qm @ svec(N), d) - B) - N)
    V = orth(np.column_stack([geo['Iv'], geo['Yv']]))
    rres = p - m                      # residual rank of Q on V^perp
    rng_res = np.random.default_rng(seed + 10**6)
    prof = []; steps = []
    def profile(j):
        n = p - V.shape[1]
        if n == 0 or rres == 0 or rres == n:
            prof.append(dict(depth=j, n=n, r=rres, var=0.0, var_se=0.0, EPZ2=None, poinc=0.0, exhausted=True)); return
        Vp = orth(np.eye(p) - V @ V.T)[:, :n]
        PR = Qm @ V; PR = orth(PR); PR = PR @ PR.T
        taus, PZ2, Ls, S2 = [], [], [], []
        for _ in range(M):
            Qc = PR + haar_projector(Vp, rres, rng_res)
            l, h, E, _, _ = solve_tau(Qc, Y)
            taus.append(0.5 * (l + h)); PZ2.append(np.sum((Vp.T @ E) ** 2))
            if j < KL:   # trajectory functional L_KL = lambda_min(Y+Q N_KL) under the conditional Q
                Nc = Ncur.copy(); S = 0.0
                for i in range(j, KL):
                    Nc = psd_part(smat(Qc @ svec(Nc), d) - B)
                    S += np.linalg.norm(svec(Nc) - V @ (V.T @ svec(Nc)))
                Ls.append(np.linalg.eigvalsh(Y + smat(Qc @ svec(Nc), d))[0]); S2.append(S * S)
        taus = np.array(taus); PZ2 = np.array(PZ2)
        trajL = {}
        if j < KL:
            Ls = np.array(Ls); S2 = np.array(S2)
            trajL = dict(KL=KL, var_L=float(Ls.var(ddof=1)), ES2=float(S2.mean()),
                         traj_bound=float(16 * S2.mean() / (n - 2)) if n > 2 else None, L_true=float(L_true))
        v = taus.var(ddof=1)
        # SE of sample variance via fourth moment
        se = np.sqrt(max(np.mean((taus - taus.mean()) ** 4) - v ** 2, 0) / M)
        prof.append(dict(depth=j, n=n, r=rres, cond_mean=float(taus.mean()), var=float(v), var_se=float(se),
                         EPZ2=float(PZ2.mean()), poinc=float(4 * PZ2.mean() / (n - 2)) if n > 2 else None,
                         tau_true_in_range=bool(taus.min() - 1e-6 <= tau <= taus.max() + 1e-6), exhausted=False, **trajL))
    KL = 40
    Nt = np.zeros((d, d))
    for _ in range(KL): Nt = psd_part(smat(Qm @ svec(Nt), d) - B)
    L_true = np.linalg.eigvalsh(Y + smat(Qm @ svec(Nt), d))[0]
    N = np.zeros((d, d)); j = 0; Kmax = 400
    Ncur = N
    if 0 in DEPTHS: profile(0)
    nondeg = 0
    while j < Kmax:
        Nn = psd_part(smat(Qm @ svec(N), d) - B)
        step = np.linalg.norm(Nn - N); N = Nn; j += 1
        x = svec(N); xn = np.linalg.norm(x)
        xp = x - V @ (V.T @ x); xp = xp - V @ (V.T @ xp); xpn = np.linalg.norm(xp)
        n = p - V.shape[1]
        rec = dict(j=j, n=n, r=rres, xnorm=float(xn), xperp=float(xpn), step=float(step))
        exhausted = (n == 0 or rres == 0 or rres == n)
        if xpn <= 1e-8 * max(1.0, xn) or exhausted:
            rec.update(degenerate=True, exhausted=bool(exhausted))
        else:
            u = xp / xpn; Qu = Qm @ u; a = float(u @ Qu)
            wv = Qu - a * u; wv = wv - V @ (V.T @ wv); wn = np.linalg.norm(wv)
            al, be = rres / 2, (n - rres) / 2
            rec.update(degenerate=False, a=a, beta_alpha=al, beta_beta=be, pit=float(Beta.cdf(a, al, be)),
                       a_mean=rres / n, a_sd=float(np.sqrt(2 * (rres / n) * (1 - rres / n) / (n + 2))),
                       innov_energy_pred=float((rres / n) * (1 - rres / n) * xpn ** 2),
                       innov_energy=float(xpn ** 2 * ((a - rres / n) ** 2 + a * (1 - a))))
            V = orth(np.column_stack([V, u, wv / wn])); rres -= 1; nondeg += 1
            inv = np.linalg.norm(Qm @ V - V @ (V.T @ Qm @ V))
            rec['invariance_err'] = float(inv)
        steps.append(rec)
        Ncur = N
        if j in DEPTHS: profile(j)
        if steps[-1].get('exhausted'): break
        if step < 1e-13: break
    sx2 = float(sum(r['xperp'] ** 2 for r in steps))
    return dict(seed=seed, d=d, m=m, p=p, s=s, tau=float(tau), tau_gap=float(hi - lo),
                lambda_min_Y=float(np.linalg.eigvalsh(Y)[0]), Zstar_norm=float(np.linalg.norm(Ev)),
                sum_xperp2=sx2, two_Nstar2=float(2 * np.sum(Nstar ** 2)), fixed_point_residual=float(fp_res),
                nondegenerate_reveals=nondeg, steps=steps, profile=prof)

if __name__ == '__main__':
    d, m, xs, ni, M, s0 = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    out = sys.argv[7]
    with Pool(8) as P:
        res = P.map(one, [(d, m, xs, M, s0 + i) for i in range(ni)])
    json.dump(dict(params=dict(d=d, m=m, x_s=xs, n_inst=ni, M=M, seed0=s0, depths=DEPTHS,
                               degeneracy_rule='||x_perp||<=1e-8*max(1,||x||) or r in {0,n}', Kmax=400,
                               policy='canonical PG N_{k+1}=(QN_k-B)_+, s=x_s/d, queries x_j=N_j'),
                   instances=res), open(out, 'w'))
