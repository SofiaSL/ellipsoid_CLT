"""Does offdiag[(OLC)^2 I - (1+2g) OLC I] equal the proper level-2 graph matrices M_wrap(pure) + M_wrap(leaf)?"""
import numpy as np
rng = np.random.default_rng(1)
op = lambda X: np.abs(np.linalg.eigvalsh((X + X.T) / 2)).max()
off = lambda X: X - np.diag(np.diag(X))
def OLC(v, X):
    q = np.einsum('ra,ab,rb->r', v, X, v)
    return off((v.T * q) @ v)
import sys
for d, m in [tuple(map(int, a.split(","))) for a in sys.argv[1:]] or [(14, 49), (20, 100), (26, 169)]:
    v = rng.normal(size=(m, d)) / np.sqrt(d)
    gam = 2 * m / d**2
    I = np.eye(d)
    W1 = OLC(v, I)
    W2 = OLC(v, W1)
    Q = off(W2) - (1 + 2 * gam) * W1
    h2 = v**2 - 1.0 / d
    Mp = np.zeros((d, d)); Ml = np.zeros((d, d))
    for i in range(d):
        for j in range(d):
            if i == j: continue
            mask = np.ones(d, bool); mask[[i, j]] = False
            u = v[:, mask]
            K = (u @ u.T)**2 - (u**2) @ (u**2).T            # sum_{c0!=c1}
            np.fill_diagonal(K, 0)
            w = v[:, i] * v[:, j]
            Mp[i, j] = w @ K @ np.ones(m)
            Hb = h2[:, mask].sum(1)                          # sum_{c not in {i,j}} h2_b[c]
            # sum_{c0!=c1} v_a[c0]v_a[c1]v_b[c0]v_b[c1](h2_b[c0]+h2_b[c1]) = 2[(sum_c v_a v_b h2_b)(u_a.u_b) - sum_c v_a^2 v_b^2 h2_b]
            t1 = (u * 1.0) @ (u * h2[:, mask]).T             # [a,b] = sum_c u_a[c] u_b[c] h2_b[c]
            t = 2 * (t1 * (u @ u.T) - (u**2) @ ((u**2) * h2[:, mask]).T)
            Kl = Hb[None, :] * K - t
            np.fill_diagonal(Kl, 0)
            Ml[i, j] = w @ Kl @ np.ones(m)
    P = Mp + Ml
    print(f"d={d} m={m} gamma={gam:.2f}  |W1|={op(W1):.2f} |Q|={op(Q):.2f} |Mwrap_pure|={op(Mp):.2f} |Mwrap_leaf|={op(Ml):.2f}")
    print(f"   |Q-(Mp+Ml)|={op(Q-P):.2f}   |Q-Mp|={op(Q-Mp):.2f}")
    for c in [0.0, 1.0, 2.0]:
        Qc = off(W2) - (c + 2 * gam * 0 + (1 + 2*gam - c)) * W1
    # best linear fit of off(W2) - P on W1
    R = off(W2) - P
    Sm = off(v.T @ v); Le = off((v.T * ((v**2).sum(1) - 1)) @ v)
    A = np.vstack([Sm.ravel(), Le.ravel()]).T
    c2, *_ = np.linalg.lstsq(A, R.ravel(), rcond=None)
    print(f"   R ~ {c2[0]:.3f} S + {c2[1]:.3f} Leta  (pure sector predicts S coeff 1+gamma={1+gam:.2f}); resid {op(R - c2[0]*Sm - c2[1]*Le):.2f}")
    coef = (R * W1).sum() / (W1 * W1).sum()
    print(f"   off(W2)-P ~ {coef:.3f} * W1   (g2 predicts 1+2g = {1+2*gam:.3f}); residual {op(R - coef*W1):.2f}")
