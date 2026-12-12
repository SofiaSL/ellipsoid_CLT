import sys, numpy as np, cvxpy as cp
sys.path.insert(0, '.')
from margin_lib import *
rng = np.random.default_rng(7)
iu, w = svec_idx(6)
maxerr = 0
for trial in range(10):
    d = 6; m = int(rng.integers(3, 20)); kind = 'RH'[trial % 2]
    Fv = features(kind, d, m, rng)
    lam, t, st = tau_tr(Fv, d)
    F = smat(Fv, d, iu, w)
    X = cp.Variable((d, d), symmetric=True); tt = cp.Variable()
    cons = [X - tt*np.eye(d) >> 0, cp.trace(X) == d]
    cons += [cp.trace((F[i]-F.mean(0)) @ X) == 0 for i in range(m)]
    cp.Problem(cp.Maximize(tt), cons).solve(solver='SCS', eps=1e-9, max_iters=200000)
    maxerr = max(maxerr, abs(tt.value - lam))
    print(kind, m, lam, tt.value)
# regression: m=1 -> S = span(I) ... L = everything with Tr = d -> tau=1
lam, t, st = tau_tr(features('R', 6, 1, rng), 6); print('m=1 tau', lam)
print('maxerr', maxerr)
