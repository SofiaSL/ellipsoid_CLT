"""Second-order (linear-response) prediction for the theta=0 section defect:
D(u,Z) ~ -a^2/b, a=<u,Z_+>, b=<u,DPi_+(Z)[u]>; prints E[-a^2/b] for u_Q=dir(Q) and uniform u, and
the closed-form large-d prediction eps_quad -> 2 c_star = 32/(9 pi^2) = 0.3603 (from Var a_Q -> 1/2 - c_star, b -> 1/2)."""
import sys, numpy as np
def sym_gauss(d, rng):
    A = rng.standard_normal((d, d)); return (A + A.T) / 2.0
def ab(Z, u):
    w, V = np.linalg.eigh(Z); ut = V.T @ u @ V
    wp = np.maximum(w, 0); diff = w[:, None] - w[None, :]; num = wp[:, None] - wp[None, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        W = np.where(np.abs(diff) > 1e-14, num / np.where(diff == 0, 1, diff), (w[:, None] > 0) * 1.0)
    return np.sum(np.diag(ut) * wp), np.sum(W * ut * ut)
rng = np.random.default_rng(7)
for d in [int(x) for x in sys.argv[1:]]:
    RQ, RU = [], []
    for k in range(3000):
        Z = sym_gauss(d, rng); g = rng.standard_normal(d)
        Q = (np.outer(g, g) - np.eye(d)) / np.sqrt(2); uQ = Q / np.linalg.norm(Q)
        U = sym_gauss(d, rng); uU = U / np.linalg.norm(U)
        a, b = ab(Z, uQ); RQ.append(-a * a / b)
        a, b = ab(Z, uU); RU.append(-a * a / b)
    RQ, RU = np.array(RQ), np.array(RU)
    print(d, 'E[-a^2/b] Q %.4f U %.4f  eps_quad %.4f +- %.4f' % (RQ.mean(), RU.mean(), (RQ - RU).mean(), (RQ - RU).std() / np.sqrt(len(RQ))), flush=True)
