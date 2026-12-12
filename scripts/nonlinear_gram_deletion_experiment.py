"""Toy-model check of the row-deletion moments behind nonlinear_gram_fluctuation: H = sum_{j>=2} b_j U_j(W) with W the
Wigner-normalized off-diagonal Gram of m = d^2/4 rows. Prints sum_r E(X - X_{-r})^2, the alignment sum_r E<A,Delta_r>^2,
sum_r E||Delta_r||^2, sum_r E||Delta_r||^4 and Var X. At K=2 all but the second are O(1) in d (target: <= d^(1+eta)).
usage: python3 scripts/nonlinear_gram_deletion_experiment.py K TRIALS"""
import numpy as np, sys
from concurrent.futures import ProcessPoolExecutor

def nonlin_H(S, c, K, b):
    d = S.shape[0]
    W = (S - np.diag(np.diag(S))) * c
    I = np.eye(d); U = [I, W]
    for t in range(2, K + 1):
        U.append(W @ U[-1] - U[-2])
    H = sum(b[j] * U[j] for j in range(2, K + 1))
    return H

def trial(args):
    d, K, seed = args
    rng = np.random.default_rng(seed)
    m = d * d // 4
    v = rng.normal(size=(m, d)) / np.sqrt(d)
    c = np.sqrt(d / m)
    b = np.zeros(K + 1); b[2:] = 1 / np.sqrt(K - 1)
    S = v.T @ v
    H = nonlin_H(S, c, K, b)
    X = np.sum(H * H) - d
    dX2 = 0.0; align = 0.0; dnorm4 = 0.0; dnorm2 = 0.0
    for r in range(m):
        Sr = S - np.outer(v[r], v[r])
        A = nonlin_H(Sr, c, K, b)
        Dl = H - A
        Xr = np.sum(A * A) - d
        dX2 += (X - Xr) ** 2
        align += np.sum(A * Dl) ** 2
        n2 = np.sum(Dl * Dl); dnorm2 += n2; dnorm4 += n2 * n2
    return dX2, align, dnorm2, dnorm4, X

if __name__ == "__main__":
    K, trials = int(sys.argv[1]), int(sys.argv[2])
    print(f"K={K}")
    print(f"{'d':>4} {'sum_r E(dX)^2':>15} {'/d':>8} {'alignment sum':>14} {'/d':>8} {'sum E|D|^2':>11} {'sum E|D|^4':>11} {'Var X':>8}")
    with ProcessPoolExecutor(24) as ex:
        for d in (16, 24, 32, 48, 72, 96):
            R = np.array(list(ex.map(trial, [(d, K, 7 * d + s) for s in range(trials)])))
            M = R.mean(0)
            print(f"{d:4d} {M[0]:15.3f} {M[0]/d:8.3f} {M[1]:14.4f} {M[1]/d:8.4f} {M[2]:11.3f} {M[3]:11.4f} {R[:,4].var():8.3f}")
