"""Leave-one-out quantities: rho_r = dist(A_r, span{A_s}_{s!=r}); 1/||rho_r||_F^2 = (G^{-1})_{rr}, ||Q_r||_op = ||rho_r||_op/||rho_r||_F^2."""
import numpy as np
rng = np.random.default_rng(2)
for d in [16, 32, 64, 96]:
    m = int(0.2 * d * d)
    v = rng.normal(size=(m, d)) / np.sqrt(d)
    G = (v @ v.T) ** 2
    Gi = np.linalg.inv(G)
    rho2 = 1 / np.diag(Gi)           # ||rho_r||_F^2
    ratio = []
    for r in range(m):
        Q = (v.T * Gi[r]) @ v
        ratio.append(np.abs(np.linalg.eigvalsh(Q)).max() / (Gi[r, r]))   # ||rho||_op
    ratio = np.array(ratio)
    print(f"d={d} m={m} min||rho||_F^2={rho2.min():.3f} mean={rho2.mean():.3f} max||rho||_op*d={ratio.max()*d:.2f} mean||rho||_op*d={ratio.mean()*d:.2f}", flush=True)
