import os
for v in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS']: os.environ[v]='1'
import sys, time, numpy as np
sys.path.insert(0, '.')
from margin_lib import *
rng = np.random.default_rng(3)
for d in [48, 64]:
    m = round(d*(d+1)/4)
    t0 = time.time(); Fv = features('R', d, m, rng); lam, t, st = tau_tr(Fv, d); print(d, lam, st, time.time()-t0, flush=True)
