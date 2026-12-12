"""ZO-WP04 diagnostic: one-row increments delta_m=F_{m-1}-F_m>=0 (nested rows, same data), F=kappa d beta_d phi_u(c).
Records m*delta^2 (Efron-Stein budget: Var F_m <= 2 m E delta_m^2, Var M <= m E delta_m^2) and d*delta (slope).
Usage: python3 increment.py d alpha n seed out.json"""
import sys, json, numpy as np
from multiprocessing import Pool
from radial_dual import margin, kappa

def one(args):
    d, alpha, seed = args
    rng = np.random.default_rng(seed)
    p = d * (d + 1) // 2; m = int(round(p / 2 - alpha * d)); beta = d / (d - 2)
    G = rng.standard_normal((m, d)); U = G / np.linalg.norm(G, axis=1, keepdims=True); c = (d - 2) / np.linalg.norm(G, axis=1) ** 2
    F = kappa * d * beta * margin(U, c, d)[0]; Fm1 = kappa * d * beta * margin(U[:-1], c[:-1], d)[0]
    return dict(seed=seed, m=m, F=float(F), Fm1=float(Fm1), delta=float(Fm1 - F))

if __name__ == '__main__':
    d, alpha, n, seed, out = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    with Pool(4) as P: res = P.map(one, [(d, alpha, seed + i) for i in range(n)])
    json.dump(dict(params=dict(d=d, alpha=alpha, n=n, seed0=seed), instances=res), open(out, 'w'))
