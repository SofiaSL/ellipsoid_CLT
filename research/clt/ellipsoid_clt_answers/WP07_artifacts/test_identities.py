import numpy as np, sys
sys.path.insert(0, '.')
from wp07_core import *
rng = np.random.default_rng(1)
for model in ['rank1', 'haar']:
    d = 10; p = d*(d+1)//2; m = p//2 - 1
    ops = Ops(instance(d, m, model, rng))
    s = 0.05; B = s*np.eye(d) - ops.Y
    print(model, 'rankT', ops.rankT, 'QI', np.linalg.norm(ops.Q(np.eye(d))), 'QY', np.linalg.norm(ops.Q(ops.Y)), 'TrY', np.trace(ops.Y))
    Ws = dr_original(ops, s, B.copy(), 50)
    # identities: Pi W_k = B ; W_{k+1} = B - Q (W_k)_- ; N_{k+1} = (Q N_k - B)_+
    err1 = max(np.linalg.norm(ops.Pi(W) - B) for W in Ws)
    negs = [psd_part(-W) for W in Ws]
    err2 = max(np.linalg.norm(Ws[k+1] - (B - ops.Q(negs[k]))) for k in range(50))
    err3 = max(np.linalg.norm(negs[k+1] - psd_part(ops.Q(negs[k]) - B)) for k in range(50))
    # P_k - X(N_k) = Q(N_k - N_{k-1})
    err4 = max(np.linalg.norm(psd_part(Ws[k]) - (B + ops.Pi(negs[k])) - ops.Q(negs[k]-negs[k-1])) for k in range(1,50))
    print('  PiW=B', err1, ' W+=B-QN', err2, ' AP/PGD', err3, ' shadow identity', err4)
    # general W0: Pi W_k - B = 2^-k (Pi W0 - B)
    W0 = rng.standard_normal((d,d)); W0 = W0+W0.T
    Ws = dr_original(ops, s, W0, 20)
    print('  geometric S-transient', max(abs(np.linalg.norm(ops.Pi(Ws[k])-B) - 2.0**-k*np.linalg.norm(ops.Pi(W0)-B)) for k in range(20)))
