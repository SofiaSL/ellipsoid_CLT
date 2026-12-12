"""Pieces of the level-2 collision matrix of the pure terminal:
(S^2 etc.) halfDiamond, squareOnly (a=b, c avoids i,j), circleColl (c touches exactly one of i,j)."""
import numpy as np
rng = np.random.default_rng(0)
import sys
for d, m in [tuple(map(int, a.split(","))) for a in sys.argv[1:]] or [(16, 64), (24, 144), (32, 256)]:
    v = rng.normal(size=(m, d)) / np.sqrt(d)
    gamma = 2 * m / d**2
    S = v.T @ v
    off = lambda X: X - np.diag(np.diag(X))
    Sx = off(S)
    # halfDiamond = gamma_ij * S_ij
    q = (v**2).T @ (v**2)            # sum_a v_a[i]^2 v_a[j]^2
    half = off(2 * q * S)
    # squareOnly[i,j] = sum_a v_a[i]v_a[j] * sum_{c0!=c1, both not in {i,j}} v_a[c0]^2 v_a[c1]^2
    sq = np.zeros((d, d))
    n2 = (v**2).sum(1)
    n4 = (v**4).sum(1)
    for i in range(d):
        for j in range(d):
            if i == j: continue
            mask = np.ones(d, bool); mask[[i, j]] = False
            u = (v[:, mask]**2)
            t = u.sum(1)**2 - (u**2).sum(1)   # sum over c0!=c1 not in {i,j}
            sq[i, j] = (v[:, i] * v[:, j] * t).sum()
    # circleColl = 2 sum_{z not in {i,j}} [ (sum_a v_a[i]^2 v_a[j] v_a[z]) S_iz + (sum_a v_a[i] v_a[j]^2 v_a[z]) S_jz ]
    cc = np.zeros((d, d))
    for i in range(d):
        for j in range(d):
            if i == j: continue
            z = [k for k in range(d) if k not in (i, j)]
            a1 = (v[:, [i]]**2 * v[:, [j]] * v[:, z]).sum(0)
            a2 = (v[:, [i]] * v[:, [j]]**2 * v[:, z]).sum(0)
            cc[i, j] = 2 * (a1 @ S[i, z] + a2 @ S[j, z])
    op = lambda X: np.abs(np.linalg.eigvalsh((X + X.T) / 2)).max()
    coef = lambda X: (X * Sx).sum() / (Sx * Sx).sum()
    print(f"d={d} m={m} gamma={gamma:.3f} |S_off|={op(Sx):.1f}")
    print(f"  half   coef on S_off={coef(half):.3f} (expect gamma={gamma:.3f})  |half|={op(half):.2f}")
    print(f"  square coef on S_off={coef(sq):.3f} (expect 1)  |sq|={op(sq):.2f}  |sq - S_off|={op(sq - Sx):.2f}")
    print(f"  circle coef on S_off={coef(cc):.3f}  |circle|={op(cc):.2f}  (4/d)|S^2 off|~{4/d*op(off(S@S)):.2f}")
