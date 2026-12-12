"""Hard trace-margin optimizer at the actual endpoint (alpha=0, m=round(p/2)):
||X||op, d*lambda_max(Z), d*||Z||_F^2, lambda_min(Y), certificate gap. Compare ||X||op with 3*pi/2.
Usage: python3 opnorm_scan.py OUT.json"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '4'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '4')
import numpy as np
from wp04_core import geometry, solve_tau
res = []
for d, N in [(16, 4), (20, 4), (24, 4), (28, 3), (32, 2)]:
    p = d * (d + 1) // 2; m = int(round(p / 2))
    for k in range(N):
        seed = 77000 + 100 * d + k
        rng = np.random.default_rng(seed)
        V = rng.standard_normal((d, m)) / np.sqrt(d)
        t = time.time(); geo = geometry(V); sol = solve_tau(geo)
        X, Z, W = sol['X'], sol['Z'], sol['W']
        ez = np.linalg.eigvalsh(Z); ew = np.linalg.eigvalsh(W)
        res.append(dict(d=d, m=m, seed=seed, tau=float(sol['tau']), Xop=float(np.abs(np.linalg.eigvalsh(X)).max()),
                        Xop_over_3pi2=float(np.abs(np.linalg.eigvalsh(X)).max() / (1.5 * np.pi)),
                        d_lmaxZ=float(d * ez.max()), d_froZ2=float(d * (Z ** 2).sum()), lminY=float(np.linalg.eigvalsh(geo['Y']).min()),
                        gap=float(sol['gap']), minW=float(ew.min()), minZ=float(ez.min()), dual_minus_primal=float(sol['tau_dual'] - sol['tau']),
                        rankZ=int((ez > 1e-7 * ez.max()).sum()), secs=time.time() - t))
        print(res[-1], flush=True)
json.dump(res, open(sys.argv[1], 'w'), indent=0)
