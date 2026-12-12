"""R07-04: dual spread at the breakpoint and multiplier radius R_0(s) at deterministic
critical queries s = tau + x/d (x recorded), computed with Dykstra projections.
The queries are tau-centered (oracle-centred, exploratory diagnostics of deterministic
quantities; no adaptive filtration is involved).
Usage: python3 r04_spread.py OUT.json"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wp04_core import geometry, solve_tau, svec, smat, sym

XS = [-4.0, -2.0, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0, 4.0]


def psd_part(M):
    w, V = np.linalg.eigh(sym(M))
    return (V * np.maximum(w, 0)) @ V.T


def dykstra(x0, projA, iters, tol=1e-13):
    x = x0.copy(); pA = np.zeros_like(x0); pC = np.zeros_like(x0)
    for k in range(iters):
        y = projA(x + pA); pA = x + pA - y
        xn = psd_part(y + pC); pC = y + pC - xn
        if k % 200 == 0 and np.abs(xn - x).max() < tol and np.abs(y - xn).max() < tol:
            x = xn; break
        x = xn
    return x, k


def run(args):
    d, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = int(round(p / 2))
    V = rng.standard_normal((d, m)) / np.sqrt(d)
    geo = geometry(V); sol = solve_tau(geo)
    tau, Z, W, Y = sol['tau'], sol['Z'], sol['W'], geo['Y']
    basis = geo['basis']
    Sb = np.column_stack([geo['UT'], geo['Iv'] / np.sqrt(d)])
    Qs, _ = np.linalg.qr(Sb)
    Pi = Qs @ Qs.T
    PiM = lambda X: smat(Pi @ svec(X, basis), basis)
    rows = []
    for x in XS:
        s = tau + x / d
        Bq = s * np.eye(d) - Y
        if x <= 0:
            Us = np.zeros((d, d)); itU = 0
        else:
            Us, itU = dykstra(Bq, PiM, 60000)
        c = Us - Bq
        neutral_dim = None
        if x < 0:
            projA = lambda N: N - PiM(N) + c
            N, itN = dykstra(np.zeros((d, d)), projA, 60000)
        elif x == 0:
            N, itN = W.copy(), 0          # unique primal witness W = X - tau I (min-norm multiplier)
        else:
            # every minimizer satisfies N U = 0: solve the linear system on Sym(ker U)
            wU, VU = np.linalg.eigh(Us)
            Vk = VU[:, wU < 1e-8 * wU.max()]
            k = Vk.shape[1]
            cols = []
            for a in range(k):
                for bb in range(a, k):
                    H = np.outer(Vk[:, a], Vk[:, bb]); H = H + H.T
                    if a == bb: H = H / 2
                    cols.append(Pi @ svec(H, basis))
            Amat = np.array(cols).T
            sv = np.linalg.svd(Amat, compute_uv=False)
            neutral_dim = int((sv < 1e-9 * sv[0]).sum()) + max(0, Amat.shape[1] - Amat.shape[0])
            coef = np.linalg.lstsq(Amat, svec(c, basis), rcond=None)[0]
            # rebuild N from coefficients directly
            N = np.zeros((d, d)); idx = 0
            for a in range(k):
                for bb in range(a, k):
                    H = np.outer(Vk[:, a], Vk[:, bb]); H = H + H.T
                    if a == bb: H = H / 2
                    N += coef[idx] * H; idx += 1
            itN = 0
        res_aff = float(np.abs(PiM(N) - c).max()); lminN = float(np.linalg.eigvalsh(N).min())
        R0 = float(np.linalg.norm(N))
        trU = float(np.trace(Us))
        row = dict(x=x, s=float(s), R0=R0, R0_over_sqrtd=R0 / np.sqrt(d), lower_bound_over_sqrtd=float((trU + d * (1 - s)) / d),
                   trN=float(np.trace(N)), trN_pred=trU + d * (1 - s), res_aff=res_aff, lminN=lminN, itN=itN, itU=itU,
                   rankN=int((np.linalg.eigvalsh(N) > 1e-7 * max(1e-300, np.abs(N).max())).sum()),
                   N_op=float(np.abs(np.linalg.eigvalsh(N)).max()), neutral_dim=neutral_dim)
        if x > 0:
            Zs = Us / trU
            row.update(U_fro=float(np.linalg.norm(Us)), U_over_stau_sqrtd=float(np.linalg.norm(Us) / ((s - tau) * np.sqrt(d))),
                       d_Zs_fro2=float(d * (Zs ** 2).sum()), spread_lemma_ok=bool(np.linalg.norm(Zs) <= np.linalg.norm(Z) * (1 + 1e-6)),
                       gap_Zs=float(np.sum(Y * Zs) - tau), U_in_K_res=float(np.abs(PiM(Us) - Us).max()), U_lmin=float(np.linalg.eigvalsh(Us).min()),
                       cos_Zs_Zstar=float(np.sum(Zs * Z) / (np.linalg.norm(Zs) * np.linalg.norm(Z))))
        rows.append(row)
    return dict(d=d, m=m, seed=seed, tau=float(tau), d_Zstar_fro2=float(d * (Z ** 2).sum()), d_lmaxZ=float(d * np.linalg.eigvalsh(Z).max()),
                W_fro_over_sqrtd=float(np.linalg.norm(W) / np.sqrt(d)), W_op=float(np.linalg.eigvalsh(W).max()),
                rhoY=float(1 - np.linalg.eigvalsh(Y).min()), rows=rows)


if __name__ == '__main__':
    jobs = [(d, 40000 + 100 * d + s) for d in [8, 10, 12, 14] for s in range(6)]
    with Pool(7) as pool:
        out = pool.map(run, jobs)
    json.dump(out, open(sys.argv[1], 'w'), indent=0)
    print('done')
