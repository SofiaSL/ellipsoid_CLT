import sys, time, numpy as np
sys.path.insert(0, '.')
from margin_lib import *
rng = np.random.default_rng(1)
for d in [8, 16, 24, 32, 40]:
    p = d*(d+1)//2; m = round(d*(d+1)/4)
    for kind in 'RH':
        t0 = time.time()
        Fv = features(kind, d, m, rng)
        lam, t, st = tau_tr(Fv, d)
        print(d, m, kind, f"lam={lam:.6f} t={t:.6f} zeta={16/(9*np.pi**2)*d*lam:.4f}", st, f"{time.time()-t0:.2f}s", flush=True)
