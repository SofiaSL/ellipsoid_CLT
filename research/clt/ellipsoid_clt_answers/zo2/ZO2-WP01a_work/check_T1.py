"""Numerical sanity check (float64) of the deterministic theorems T1-T3 of ZO2-WP01a on actual rank-one geometry.
T1: f(s)=min_{Pi X=Y}||(sI-X)_+||_F, attained at X_s=sI+N_s-U_s; lambda_min(X_s)=s-||U_s||op; (sI-X)_+=U_s.
T2: a^2/f(tau+a)^2 nonincreasing; Pur(Z_s)=(a-gap)/t_s<=a^2/f^2.
Random feasible perturbations X_s+Delta, Delta in ker Pi, must have hinge >= f."""
import numpy as np, json
from ho_core import svec, smat, geometry_from_T, rankone_rows, T_from_rows, solve_tau
from proj_diag import project, psd
out = []
for seed in range(3):
    d = 10; rng = np.random.default_rng(1000 + seed); m = int(round(d * (d + 1) / 4))
    R, g = rankone_rows(d, m, rng); geo = geometry_from_T(T_from_rows(R), d)
    lo, hi, Ev, Wc, Xs = solve_tau(geo['Qm'], geo['Y']); tau = 0.5 * (lo + hi); Y = geo['Y']
    prev = np.inf; rows = []
    for a0 in [0.1, 0.3, 1.0, 3.0]:
        a = a0 / d; s = tau + a
        N, U, k = project(geo['US'], Y, s, d)
        X = s * np.eye(d) + N - U
        feas = np.linalg.norm(smat(geo['US'] @ (geo['US'].T @ svec(X)), d) - Y)
        f = np.linalg.norm(U); hingeX = np.linalg.norm(psd(s * np.eye(d) - X))
        lam = np.linalg.eigvalsh(X)[0]; opU = np.linalg.eigvalsh(U)[-1]
        worst = np.inf
        for j in range(200):
            Dv = geo['Qm'] @ rng.standard_normal(geo['p']); Dv *= 10 ** rng.uniform(-4, 0) / np.linalg.norm(Dv)
            worst = min(worst, np.linalg.norm(psd(s * np.eye(d) - X - smat(Dv, d))) - f)
        t = np.trace(U); gap = np.sum(Y * U) / t - tau
        ratio = a * a / f / f
        rows.append(dict(a0=a0, feas_resid=feas, f=f, hinge_Xs_minus_f=hingeX - f, lmin_Xs=lam, s_minus_opU=s - opU,
                         min_hinge_excess_random_feasible=worst, pur=f * f / t / t, pur_formula=(a - gap) / t,
                         a2_over_f2=ratio, monotone_ok=bool(ratio <= prev * (1 + 1e-9)), sandwich_Uplus=np.linalg.norm(psd(s*np.eye(d)-X)-U)))
        prev = ratio
    out.append(dict(seed=1000 + seed, d=d, m=m, tau=tau, rows=rows))
print(json.dumps(out, indent=1))
json.dump(out, open('check_T1.json', 'w'), indent=1)
