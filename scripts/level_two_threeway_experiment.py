"""Operator-level split of OLC(W1), W1 = OLC(I):  Half = gamma_ce W1[c,e],  Single,  Disjoint = rest."""
import numpy as np
rng = np.random.default_rng(7)
op = lambda X: np.abs(np.linalg.eigvalsh((X + X.T) / 2)).max()
off = lambda X: X - np.diag(np.diag(X))
for d, m in [(40, 400), (60, 900), (80, 1600), (110, 3025)]:
    v = rng.normal(size=(m, d)) / np.sqrt(d)
    gam = 2 * m / d**2
    eta = (v**2).sum(1) - 1
    q = np.einsum('ra,rb->r', v, v)
    S = off(v.T @ v); Le = off((v.T * eta) @ v)
    W1 = off((v.T * (1 + eta)) @ v)
    tot = off((v.T * np.einsum('ra,ab,rb->r', v, W1, v)) @ v)
    gce = 2 * (v**2).T @ (v**2)
    Half = off(gce * W1)
    XV = v @ W1                                  # (X v_r)_c = XV[r,c]
    # Single[c,e] = 2 sum_r v_r[c]v_r[e] ( v_r[c]((X v_r)_c - v_r[e]X[c,e]) + v_r[e]((X v_r)_e - v_r[c]X[e,c]) )
    A = v * XV                                    # v_r[c](Xv_r)_c
    Single = 2 * (v.T * 1) @ (v[:, :, None] * 0 + 0).sum(0) if False else None
    Single = np.zeros((d, d))
    Vc = v
    for c in range(d):
        for e in range(d):
            if c == e: continue
            t = v[:, c]**2 * (XV[:, c] - v[:, e] * W1[c, e]) + v[:, e]**2 * (XV[:, e] - v[:, c] * W1[e, c])
            Single[c, e] = 2 * (v[:, c] * v[:, e] * 0).sum() + 2 * (v[:, c] * v[:, e] * 0).sum()
            Single[c, e] = 2 * ((v[:, c] * v[:, e]) * ((v[:, c] * (XV[:, c] - v[:, e] * W1[c, e])) + (v[:, e] * (XV[:, e] - v[:, c] * W1[e, c])))).sum()
    Dis = tot - Half - Single
    A2 = np.vstack([S.ravel(), Le.ravel()]).T
    cD, *_ = np.linalg.lstsq(A2, Dis.ravel(), rcond=None)
    print(f"d={d}: |W1|={op(W1):.1f} |Half|={op(Half):.1f} (gamma|W1|={gam*op(W1):.1f}) |Single|={op(Single):.2f} (4/d|Δ|²≈{4/d*(op(S)**2):.1f}) "
          f"|Disjoint|={op(Dis):.1f}  Disjoint~{cD[0]:.2f}S+{cD[1]:.2f}Leta resid {op(Dis-cD[0]*S-cD[1]*Le):.1f}")
