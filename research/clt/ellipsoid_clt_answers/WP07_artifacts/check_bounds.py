"""Sanity check of proved inequalities along trajectories (float64):
 T1: E <= phi(N_k) <= E + R^2/(2k) (DR = PGD from 0);  ||(W_k)_+ - U|| <= R(1/sqrt(k+1)+2/(k-1))
 T2: phi(N_k) <= E + 2R^2/(k+1)^2 (FISTA);  L2: 0.5||X(N)-U||^2 <= phi(N)-E;
 L3: <B,Z>-0.5||Z||^2 <= E for Z = X(N)+lambda_min(X(N))_- I;  R <= TrU + d(1-s) <= d*rhoY.
R is replaced by ||N_ref||_F for a computed minimizer N_ref (>= true R_0)."""
import numpy as np, json
from wp07_core import *
from tau_ipm import solve_tau_ipm
from tau_solver import fista_restart
res = []
for d, model, seed in [(10,'rank1',1),(10,'haar',2),(16,'rank1',3),(16,'haar',4),(24,'rank1',5)]:
    p = d*(d+1)//2; m = int(round(p/2))
    ops = Ops(instance(d, m, model, np.random.default_rng(seed)))
    lo, hi, _ = solve_tau_ipm(ops); tau = 0.5*(lo+hi); rhoY = 1-np.linalg.eigvalsh(ops.Y)[0]
    for x in [-1.0, 1.0, 3.0]:
        s = tau + x/d; B = s*np.eye(d)-ops.Y
        Nref, v = fista_restart(ops, s, 60000, tol=1e-30)
        Uref = B + ops.Pi(Nref); E = 0.5*np.sum(Uref*Uref)
        R = np.linalg.norm(Nref)
        viol = dict(T1=0, T1shadow=0, T2=0, L2=0, L3=0)
        # DR via original map from W0 = B
        W = B.copy(); N = np.zeros((d,d))
        for k in range(1, 3001):
            Nn = psd_part(ops.Q(N) - B)
            # W_{k-1} = B - Q N_{k-1}; its positive part:
            P = psd_part(B - ops.Q(N))
            if k-1 >= 3 and np.linalg.norm(P - Uref) > R*(1/np.sqrt(k)+2/(k-2)) + 1e-9: viol['T1shadow'] += 1
            N = Nn
            f, X = phi(ops, N, B)
            if f > E + R**2/(2*k) + 1e-10 or f < E - 1e-10: viol['T1'] += 1
            if 0.5*np.sum((X-Uref)**2) > f - E + 1e-9: viol['L2'] += 1
            Z = X + max(-np.linalg.eigvalsh(X)[0], 0)*np.eye(d)
            if np.sum(B*Z) - 0.5*np.sum(Z*Z) > E + 1e-10: viol['L3'] += 1
        Nf, vals = (lambda: None, None)
        Nprev = np.zeros((d,d)); V = Nprev.copy(); t = 1.0
        for k in range(1, 3001):
            Nk = psd_part(ops.Q(V) - B); tn = 0.5*(1+np.sqrt(1+4*t*t)); V = Nk + ((t-1)/tn)*(Nk-Nprev); Nprev, t = Nk, tn
            f = phi(ops, Nk, B)[0]
            if f > E + 2*R**2/(k+1)**2 + 1e-10: viol['T2'] += 1
        r = dict(d=d, model=model, x=x, R_ref=R, trN_identity_err=abs(np.trace(Nref)-(np.trace(Uref)+d*(1-s))),
                 R_over_d_rhoY=R/(d*rhoY), E=E, violations=viol)
        print(json.dumps(r), flush=True); res.append(r)
json.dump(res, open('check_bounds.json','w'), indent=1)
