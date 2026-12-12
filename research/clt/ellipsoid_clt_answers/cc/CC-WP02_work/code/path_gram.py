"""CC-Q02.1 diagnostic: inf over t in [0,pi/2] (grid of 41) of sigma_min(cos t A + sin t diag(s) G)/d,
A_{i,(a,b)}=g_ia g_ib (a<b), s_i=||g_i||^2/sqrt(d(d+2)), G iid N(0,1) m x N, m=round(p/2) (rho~1/4).
Prediction from the MP edge: 1/sqrt2-sqrt(rho)=0.2071 (rho=1/4). Usage: python3 path_gram.py OUT.json"""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '4')
import numpy as np
out = []
for d in [10, 20, 30, 40]:
    p = d * (d + 1) // 2; m = int(round(p / 2)); iu = np.triu_indices(d, 1)
    for k in range(3):
        rng = np.random.default_rng(91000 + 100 * d + k)
        g = rng.standard_normal((m, d)); A = g[:, iu[0]] * g[:, iu[1]]
        s = (g ** 2).sum(1) / np.sqrt(d * (d + 2)); G = rng.standard_normal(A.shape)
        ts = np.linspace(0, np.pi / 2, 41)
        sm = [np.linalg.svd(np.cos(t) * A + np.sin(t) * s[:, None] * G, compute_uv=False).min() / d for t in ts]
        smax = np.linalg.svd(A, compute_uv=False).max() / d
        out.append(dict(d=d, m=m, seed=91000 + 100 * d + k, inf_smin_over_d=float(min(sm)), argmin_t=float(ts[int(np.argmin(sm))]),
                        smin_t0=float(sm[0]), smin_tpi2=float(sm[-1]), smax_A_over_d=float(smax), rho=m / d ** 2,
                        mp_lower_edge=float(1 / np.sqrt(2) - np.sqrt(m / d ** 2)), mp_upper_edge=float(1 / np.sqrt(2) + np.sqrt(m / d ** 2))))
        print(out[-1], flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=0)
