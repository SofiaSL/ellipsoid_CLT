"""sup_u ||G^{-1} a_u||_inf = max_r ||Q_r||_op with Q_r = sum_s (G^{-1})_{rs} v_s v_s^T."""
import numpy as np
rng = np.random.default_rng(1)
for d in [12, 16, 24, 32, 40]:
    m = int(0.2 * d * d)
    v = rng.normal(size=(m, d)) / np.sqrt(d)
    G = (v @ v.T) ** 2
    Gi = np.linalg.inv(G)
    best = 0; typ = 0
    for r in range(m):
        Q = (v.T * Gi[r]) @ v
        best = max(best, np.abs(np.linalg.eigvalsh(Q)).max())
        if r < 20:
            u = rng.normal(size=d); u /= np.linalg.norm(u)
            typ = max(typ, abs(u @ Q @ u))
    cM = np.linalg.solve(G, (v ** 2).sum(1))
    print(f"d={d} m={m} sup_u|c^N|_inf*d={best*d:.2f} typical_u*d={typ*d:.2f} |c^M|_inf*d={np.abs(cM).max()*d:.2f}", flush=True)
