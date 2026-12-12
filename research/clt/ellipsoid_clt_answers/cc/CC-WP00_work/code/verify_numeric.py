"""CC-WP00 float64 checks (numerical evidence only). Seeds fixed below."""
import numpy as np, json
out = {}
def canon_H(d, rng):
    A = rng.standard_normal((d, d)); return (A + A.T) / 2     # diag var 1, offdiag var 1/2
kappa = 16 / (9 * np.pi ** 2)
# N1: deterministic remainder |F_t-F_0-tD| <= 112 t^2 ||H||^2, projection onto A_t PSD by FISTA
def proj_At(H, t, iters=3000):
    d = H.shape[0]; I = np.eye(d)
    A = lambda X: X + t * np.trace(X) / d * I
    L = max(1.0, (1 + t) ** 2); X = np.zeros_like(H); Y = X.copy(); th = 1
    for _ in range(iters):
        G = A(A(Y) - H)                      # A self-adjoint
        Z = Y - G / L; w, V = np.linalg.eigh(Z); Xn = (V * np.maximum(w, 0)) @ V.T
        thn = (1 + np.sqrt(1 + 4 * th * th)) / 2; Y = Xn + (th - 1) / thn * (Xn - X); X, th = Xn, thn
    P = A(X); return np.sum(P * P), np.sum(H * H) - np.sum((H - P) ** 2), X
rng = np.random.default_rng(20261208); rows = []
for d in (6, 12, 20):
    for rep in range(3):
        H = canon_H(d, rng); w, V = np.linalg.eigh(H)
        F0 = np.sum(np.maximum(w, 0) ** 2); D = -2 / d * np.maximum(w, 0).sum() * np.maximum(-w, 0).sum()
        for t in (0.5, 0.1, 0.02, -0.1, -0.4):
            Ft, Ft_alt, _ = proj_At(H, t)
            rows.append(dict(d=d, rep=rep, t=t, ratio=float((Ft - F0 - t * D) / (t * t * np.sum(H * H))),
                             proj_consistency=float(abs(Ft - Ft_alt))))
out['N1_remainder'] = dict(max_abs_ratio=max(abs(r['ratio']) for r in rows), bound=112, max_proj_inconsistency=max(r['proj_consistency'] for r in rows), rows=rows)
# N2: E D/d^2 -> -kappa
rng = np.random.default_rng(1); n2 = {}
for d in (25, 50, 100, 200):
    v = []
    for _ in range(max(20, 4000 // d)):
        w = np.linalg.eigvalsh(canon_H(d, rng)); v.append(-2 / d * np.maximum(w, 0).sum() * np.maximum(-w, 0).sum() / d ** 2)
    n2[d] = [float(np.mean(v)), float(np.std(v) / np.sqrt(len(v)))]
out['N2_ED_over_d2'] = dict(values=n2, target=-kappa)
# N3: C007 coupling S_d - S_G + 2 eta m/d = O_P(1)
rng = np.random.default_rng(2); n3 = {}
for d in (20, 40, 80):
    m = int(round(d * (d + 1) / 4)); eta = 1.0; beta = 2 * eta / d; res = []
    for _ in range(400):
        T = rng.standard_normal(m); s2 = 1 + beta * (1 - np.sqrt(np.e) * np.cos(T)); w = 1 / s2
        Sd = np.sum(w * T * T) - np.sum(w * T) ** 2 / np.sum(w); SG = np.sum((T - T.mean()) ** 2)
        res.append(Sd - SG + 2 * eta * m / d)
    n3[d] = dict(mean=float(np.mean(res)), sd=float(np.std(res)), shift_scale_2eta_m_over_d=2 * eta * m / d)
out['N3_C007_coupling'] = n3
# N4: radial proxy (d/2k)(S-k) mean/var vs (kappa_nu/2=2, v=2) with exact finite-d nu
rng = np.random.default_rng(3); n4 = {}
for d in (30, 60, 120):
    m = int(round(d * (d + 1) / 4)); k = m - 1; vals = []
    for _ in range(4000):
        R = rng.chisquare(d, m); T = (R - d) / np.sqrt(2 * d); w = d * (d + 2) / R ** 2
        S = np.sum(w * T * T) - np.sum(w * T) ** 2 / np.sum(w); vals.append(d / (2 * k) * (S - k))
    nu = (d + 2) / (d - 2); vp = 2 * (d + 2) ** 2 * (d * d - 16) / ((d - 2) ** 2 * (d - 6) * (d - 8))
    n4[d] = dict(mean=float(np.mean(vals)), mean_se=float(np.std(vals) / np.sqrt(len(vals))), var=float(np.var(vals)),
                 pred_mean_finite=float(d / (2 * k) * (m * nu - k)), pred_var_finite=float((d / (2 * k)) ** 2 * m * vp), limit=[2.0, 2.0])
out['N4_radial_trace_length'] = n4
json.dump(out, open('verify_numeric.json', 'w'), indent=1)
print(json.dumps({k: (v if k != 'N1_remainder' else {kk: vv for kk, vv in v.items() if kk != 'rows'}) for k, v in out.items()}, indent=1))
