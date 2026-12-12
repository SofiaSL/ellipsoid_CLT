"""R07-05: contracted KKT response in the REV-L08 variables.
Per instance (trace gauge, m=round(p/2)):
 (1) first-order envelope in projector language, delta tau = <dY,Z> + <X-Y,(dQ)Z>, checked by
     finite differences for one-row, Gaussian (OU-direction) and true-radial perturbations;
 (2) spectrum of C=J^{1/2}QJ^{1/2} at s=tau+x/d: neutral count, 1-rho, the first-order
     prediction (s-tau)*mu_pred, mu_pred = lambda_min of the compression of the weights
     z_q/(||Z||^2 w_p) to V0 = S^perp cap T_P; norms of delta N and delta U for a unit delta B in S;
 (3) breakpoint Schur operator Sc: lambda_min, normalized trace moments, mean isotropic curvature;
 (4) Hutchinson estimates of the contracted second derivatives of F=c_star*d*tau:
     Laplacian in g (OU) and the radial trace sum_i d^2F/d(log r_i)^2.
Queries s=tau+x/d are oracle-centred deterministic diagnostics (exploratory).
Usage: python3 r05_response.py OUT.json"""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wp04_core import geometry, solve_tau, svec, smat, sym, split_blocks, qp_curvature, CSTAR
from r04_spread import dykstra

XS = [0.25, 0.5, 1.0, 2.0]


def proj_S(geo):
    d = geo['d']
    Sb = np.column_stack([geo['UT'], geo['Iv'] / np.sqrt(d)])
    Qs, _ = np.linalg.qr(Sb)
    return Qs @ Qs.T


def tauF(G):
    d = G.shape[0]
    geo = geometry(G / np.sqrt(d)); sol = solve_tau(geo)
    return sol['tau'], geo, sol


def eig_basis(O, basis):
    d = O.shape[0]; cols = []; pairs = []
    for a in range(d):
        for b in range(a, d):
            H = np.outer(O[:, a], O[:, b]); H = H + H.T
            if a == b: H = H / 2
            else: H = H / np.sqrt(2)
            cols.append(svec(H, basis)); pairs.append((a, b))
    return np.array(cols).T, pairs


def run(args):
    d, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = int(round(p / 2))
    G = rng.standard_normal((d, m))
    tau, geo, sol = tauF(G)
    basis = geo['basis']; Pi = proj_S(geo); Qp = np.eye(p) - Pi
    X, Z, W, Y = sol['X'], sol['Z'], sol['W'], geo['Y']
    out = dict(d=d, m=m, seed=seed, tau=float(tau))
    # (1) envelope in projector language
    h = 1e-6; env = []
    for kind in ['one_row', 'ou', 'radial']:
        D = np.zeros_like(G)
        if kind == 'one_row':
            j = rng.integers(m); D[:, j] = rng.standard_normal(d)
        elif kind == 'ou':
            D = rng.standard_normal(G.shape)
        else:
            D = G * rng.choice([-1.0, 1.0], size=m)[None, :]
        tp, gp, _ = tauF(G + h * D); tm, gm, _ = tauF(G - h * D)
        dY = (gp['Y'] - gm['Y']) / (2 * h)
        dQ = -(proj_S(gp) - proj_S(gm)) / (2 * h)
        form = float(np.sum(dY * Z) + svec(X - Y, basis) @ (dQ @ svec(Z, basis)))
        env.append(dict(kind=kind, fd=float((tp - tm) / (2 * h)), formula=form))
    out['envelope'] = env
    # (3) breakpoint Schur operator
    EP, wP, EQ, zQ = split_blocks(sol)
    c = rng.standard_normal(geo['B0'].shape[1]); c /= np.linalg.norm(c)
    Yd = np.tensordot(c, geo['Bmats'], axes=(0, 0))
    val, lamS, dimred, _ = qp_curvature(geo, sol, Yd, EP, wP, EQ, zQ)
    # full spectrum of Sc (recompute pieces)
    Bm = geo['Bmats']; rho, r = EP.shape[1], EQ.shape[1]
    colsPP = []
    for i in range(rho):
        for k in range(i, rho):
            H = np.outer(EP[:, i], EP[:, k]); H = H + H.T
            if i == k: H = H / 2
            colsPP.append(np.einsum('kab,ab->k', Bm, H))
    colsB = []; om = []
    for i in range(rho):
        for k in range(r):
            H = np.outer(EP[:, i], EQ[:, k]); H = H + H.T
            colsB.append(np.einsum('kab,ab->k', Bm, H)); om.append(2 * zQ[k] / wP[i])
    GPP = np.array(colsPP).T; GB = np.array(colsB).T; om = np.array(om)
    Uq, sq, _ = np.linalg.svd(GPP, full_matrices=True); rk = int((sq > 1e-10 * sq[0]).sum()); Pc = Uq[:, rk:]
    Sred = Pc.T @ GB @ np.diag(1 / om) @ GB.T @ Pc
    ls = np.linalg.eigvalsh(Sred)
    out['schur'] = dict(dim=int(len(ls)), lam_min=float(ls.min()), mean_inv=float(np.mean(1 / ls)), mean_inv2=float(np.mean(ls ** -2.0)),
                        iso_curv_times_d=float(d * np.trace(np.linalg.inv(Sred)) / (m - 1)), random_dir_curv_times_d=float(d * val),
                        worst_dir_curv_times_d=float(d / ls.min()), wmin=float(wP.min()), zmin=float(zQ.min()))
    # V0 = S^perp cap T_P at the breakpoint, in the (P,Q) eigenbasis
    O = np.column_stack([EP, EQ]); Bq, pairs = eig_basis(O, basis)
    Qe = Bq.T @ Qp @ Bq
    nP = rho
    isTP = np.array([not (a >= nP and b >= nP) for a, b in pairs])
    wt = np.zeros(len(pairs)); Zn2 = float((Z ** 2).sum())
    for idx, (a, b) in enumerate(pairs):
        if a < nP and b >= nP:
            wt[idx] = zQ[b - nP] / (Zn2 * wP[a])
    Tcols = np.where(isTP)[0]
    Psub = np.eye(len(pairs))[:, Tcols]
    # vectors h in T_P with Q h = h:  null space of (I-Q) restricted to T_P
    A = (np.eye(len(pairs)) - Qe) @ Psub
    ua, sa, vat = np.linalg.svd(A, full_matrices=True)
    null = vat[int((sa > 1e-9).sum()):].T            # coords in T_P
    V0 = Psub @ null
    mu_pred = float(np.linalg.eigvalsh(V0.T @ np.diag(wt) @ V0).min()) if V0.shape[1] else float('nan')
    out['V0_dim'] = int(V0.shape[1]); out['mu_pred'] = mu_pred
    # (2) C spectrum at positive displacement
    rowsC = []
    for x in XS:
        s = tau + x / d
        Bmat = s * np.eye(d) - Y
        PiM = lambda Mx: smat(Pi @ svec(Mx, basis), basis)
        Us, itU = dykstra(Bmat, PiM, 80000)
        wU, VU = np.linalg.eigh(Us)
        Vk = VU[:, wU < 1e-8 * wU.max()]; k = Vk.shape[1]
        cols = []
        for a in range(k):
            for b in range(a, k):
                H = np.outer(Vk[:, a], Vk[:, b]); H = H + H.T
                if a == b: H = H / 2
                cols.append(Pi @ svec(H, basis))
        Am = np.array(cols).T
        coef = np.linalg.lstsq(Am, svec(Us - Bmat, basis), rcond=None)[0]
        N = np.zeros((d, d)); idx = 0
        for a in range(k):
            for b in range(a, k):
                H = np.outer(Vk[:, a], Vk[:, b]); H = H + H.T
                if a == b: H = H / 2
                N += coef[idx] * H; idx += 1
        Mm = N - Us
        lam, Om = np.linalg.eigh(Mm)
        Be, prs = eig_basis(Om, basis)
        jd = np.array([((max(lam[a], 0) - max(lam[b], 0)) / (lam[a] - lam[b])) if a != b else float(lam[a] > 0) for a, b in prs])
        Qe2 = Be.T @ Qp @ Be
        Cm = np.sqrt(jd)[:, None] * Qe2 * np.sqrt(jd)[None, :]
        ec, vc = np.linalg.eigh(sym(Cm))
        neutral = int((ec > 1 - 1e-9).sum())
        nonneu = ec[ec <= 1 - 1e-9]
        rho_loc = float(nonneu.max())
        # response to a unit delta B in S (fixed geometry)
        dB = Pi @ rng.standard_normal(p); dB /= np.linalg.norm(dB)
        dBe = Be.T @ dB
        rhs = -np.sqrt(jd) * dBe
        keep = ec <= 1 - 1e-9
        yv = vc[:, keep] @ ((vc[:, keep].T @ rhs) / (1 - ec[keep]))
        dNe = np.sqrt(jd) * yv
        dN = Be @ dNe
        dU = dB + Pi @ dN
        # changing-geometry type forcing: arbitrary unit f in Sym (not in S)
        f = rng.standard_normal(p); f /= np.linalg.norm(f)
        rhs2 = -np.sqrt(jd) * (Be.T @ f)
        y2 = vc[:, keep] @ ((vc[:, keep].T @ rhs2) / (1 - ec[keep]))
        dN2 = Be @ (np.sqrt(jd) * y2)
        rowsC.append(dict(x=x, neutral=neutral, one_minus_rho=float(1 - rho_loc), d_one_minus_rho=float(d * (1 - rho_loc)),
                          pred_one_minus_rho=float(x / d * mu_pred), n_near1=int((ec > 1 - 10 * x / d * max(mu_pred, 1e-12)).sum()),
                          dN_norm=float(np.linalg.norm(dN)), dU_norm=float(np.linalg.norm(dU)),
                          dN_general_norm=float(np.linalg.norm(dN2)), Pi_dN_general_norm=float(np.linalg.norm(Pi @ dN2)), strict_compl=bool(np.abs(lam).min() > 1e-9),
                          res_N=float(np.abs(Pi @ svec(N, basis) - svec(Us - Bmat, basis)).max()), lminN=float(np.linalg.eigvalsh(N).min())))
    out['C_rows'] = rowsC
    # (4) Hutchinson contracted second derivatives of F
    hh = 2e-4; F0 = CSTAR * d * tau
    lap = []; rad = []
    for t in range(12):
        xi = rng.standard_normal(G.shape)
        fp = CSTAR * d * tauF(G + hh * xi)[0]; fm = CSTAR * d * tauF(G - hh * xi)[0]
        lap.append((fp - 2 * F0 + fm) / hh ** 2)
        eps = rng.choice([-1.0, 1.0], size=m)
        fp = CSTAR * d * tauF(G * np.exp(hh * eps)[None, :])[0]; fm = CSTAR * d * tauF(G * np.exp(-hh * eps)[None, :])[0]
        rad.append((fp - 2 * F0 + fm) / hh ** 2)
    out['hutchinson'] = dict(laplacian_mean=float(np.mean(lap)), laplacian_se=float(np.std(lap) / np.sqrt(len(lap))),
                             radial_trace_mean=float(np.mean(rad)), radial_trace_se=float(np.std(rad) / np.sqrt(len(rad))),
                             md=int(m * d), m=m)
    return out


if __name__ == '__main__':
    jobs = [(d, 50000 + 100 * d + s) for d in [8, 10, 12] for s in range(5)]
    with Pool(7) as pool:
        res = pool.map(run, jobs)
    json.dump(res, open(sys.argv[1], 'w'), indent=0)
    print('done')
