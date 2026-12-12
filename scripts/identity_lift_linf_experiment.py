"""P1 = offdiagLift(G_off^{-1}(1+eta)).  Is z = G_off^{-1}(1+eta) = c*1 + w with ||w||_inf ~ d^{-1/2}?
Then ||P1|| <= |c| ||off S|| + 2 ||w||_inf ||S||  (Loewner)."""
import numpy as np, sys
rng = np.random.default_rng(5)
op = lambda X: np.abs(np.linalg.eigvalsh((X + X.T) / 2)).max()
off = lambda X: X - np.diag(np.diag(X))
for d, m in [(24, 144), (40, 400), (56, 784), (80, 1600)]:
    v = rng.normal(size=(m, d)) / np.sqrt(d)
    eta = (v**2).sum(1) - 1
    Gf = (v @ v.T)**2 - (v**2) @ (v**2).T       # offdiag Gram: sum_{a!=b}
    z = np.linalg.solve(Gf, 1 + eta)
    c = z.mean()
    w = z - c
    S = v.T @ v
    P1 = off((v.T * z) @ v)
    print(f"d={d} m={m}  c={c:.3f}  |w|_inf*sqrt(d)={np.abs(w).max()*np.sqrt(d):.2f}  |w|_2={np.linalg.norm(w):.2f}  |P1|={op(P1):.2f}"
          f"  bound |c||offS|+2|w|_inf|S| = {abs(c)*op(off(S))+2*np.abs(w).max()*op(S):.2f}  (sqrt(d)={np.sqrt(d):.1f})")
