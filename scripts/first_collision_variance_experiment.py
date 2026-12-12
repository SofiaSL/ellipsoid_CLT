"""Proxy experiment for first_collision_trace_moment: Var(||P(W)||_F^2 - d) for P = Chebyshev U_K of a
Wigner-normalized matrix W, with W the off-diagonal Gram of m = d^2/4 + d^1.5 samples ("gram") or a GOE ("goe").
It is a proxy: the true witness uses injective-tree corrections that this W does not have.
usage: python3 scripts/first_collision_variance_experiment.py D TRIALS"""
import numpy as np, sys
from concurrent.futures import ProcessPoolExecutor
def trial(args):
    d, Kmax, seed, kind = args
    rng = np.random.default_rng(seed)
    if kind == "gram":
        m = int(d**2 / 4 + d**1.5)
        v = rng.normal(size=(m, d)) / np.sqrt(d)
        S = v.T @ v; S -= np.diag(np.diag(S)); W = S * np.sqrt(d / m)
    else:  # GOE with variance-1/d off-diagonal entries
        G = rng.normal(size=(d, d)) / np.sqrt(d); W = (G + G.T) / np.sqrt(2); np.fill_diagonal(W, 0)
    I = np.eye(d); Us = [I, W.copy()]
    for t in range(2, Kmax + 1): Us.append(W @ Us[-1] - Us[-2])
    return [np.sum(U * U) - d for U in Us[1:]], np.linalg.eigvalsh(W)[[0, -1]]
if __name__ == "__main__":
    d, trials = int(sys.argv[1]), int(sys.argv[2])
    with ProcessPoolExecutor(24) as ex:
        for kind in ("gram", "goe"):
            R = list(ex.map(trial, [(d, 7, 7 * s + 1, kind) for s in range(trials)]))
            X = np.array([r[0] for r in R]); E = np.array([r[1] for r in R])
            print(f"d={d} {kind}: edge eigs mean ({E[:,0].mean():.3f}, {E[:,1].mean():.3f})")
            prev = None
            for K in range(1, 8):
                x = X[:, K - 1]; var = x.var()
                print(f"  K={K}  bias={x.mean():9.3f}  Var={var:12.3f}  Var ratio to K-1: {'' if prev is None else f'{var/prev:6.2f}'}")
                prev = var
