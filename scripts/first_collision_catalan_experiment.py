"""Single-edge model of the first random collision E_1 (the a=b collision of W^2 at s=1): checks that
E tr(E E^T)^q * d^(q-1) -> 4^q * Catalan(q) (4, 32, 320), i.e. the leading (minimum-deficit) diagrams are the
non-crossing pairings of the 2q collision copies, each with variance 4/d. usage: python3 scripts/first_collision_catalan_experiment.py TRIALS"""
import numpy as np, sys
from concurrent.futures import ProcessPoolExecutor
def trial(args):
    d, seed = args
    rng = np.random.default_rng(seed)
    m = d * d // 4
    v = rng.normal(size=(m, d)) / np.sqrt(d)
    c2 = d / m
    S = v.T @ v; W = S - np.diag(np.diag(S))
    # W^2 minus proper two-chain W2 (a != b, middle k distinct from i,j), minus identity
    W2sq = W @ W
    # a = b terms of W@W restricted to k != i,j : sum_a v_a[i] v_a[j] sum_{k != i,j} v_a[k]^2  (i != j)
    n2 = (v**2).sum(1)                                   # |v_a|^2
    A = (v * n2[:, None]).T @ v                          # sum_a |v_a|^2 v_a[i] v_a[j]
    B = (v**3).T @ v + (v.T) @ (v**3)                    # k=i and k=j terms inside |v_a|^2 (sum_a v_a[i]^3 v_a[j] + v_a[i] v_a[j]^3)
    Coll = A - B
    np.fill_diagonal(Coll, 0)
    E = c2 * Coll                                         # random + mean part of the a=b collision at s=1 (off-diagonal)
    # compensate by its mean (the deterministic half-diamond mean is 0 off-diagonal; entries are mean zero)
    out = []
    X = E @ E.T; P = np.eye(d)
    for q in (1, 2, 3):
        P = P @ X
        out.append(np.trace(P))
    return out, np.linalg.norm(E, 2)
if __name__ == "__main__":
    trials = int(sys.argv[1])
    with ProcessPoolExecutor(24) as ex:
        for d in (24, 48, 96, 160):
            R = list(ex.map(trial, [(d, 91 * d + s) for s in range(trials)]))
            M = np.array([r[0] for r in R]).mean(0); op = np.mean([r[1] for r in R])
            print(f"d={d:4d} op-norm*sqrt(d)={op*np.sqrt(d):.3f}  " + "  ".join(
                f"q={q}: E tr(EEt)^q * d^(q-1)={M[q-1]*d**(q-1):.3f}" for q in (1, 2, 3)))
