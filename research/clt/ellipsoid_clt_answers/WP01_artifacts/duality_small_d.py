"""Q01.5 diagnostic: Haar self-duality q_H(d,m)+q_H(d,p+2-m)=1 holds exactly; test it for rank-one.
Also d=2,m=3 closed form check."""
import os
os.environ['OMP_NUM_THREADS']='1'
import sys, json, numpy as np
sys.path.insert(0,'.')
from margin_lib import *
rng = np.random.default_rng(2026)
res = {}
for d, n in [(2, 40000), (3, 20000), (4, 10000)]:
    p = d*(d+1)//2
    for kind in 'RH':
        q = {}
        for m in range(2, p+1):
            cnt = 0
            for _ in range(n):
                lam = tau_tr(features(kind, d, m, rng), d)[0]
                cnt += lam >= 0
            q[m] = cnt/n
        res[f'{kind}_d{d}'] = q
        pairs = {f'{m}+{p+2-m}': round(q[m] + q.get(p+2-m, 1.0 if p+2-m < 2 else np.nan), 4) for m in range(2, p+1) if m <= p+2-m}
        print(kind, 'd', d, 'q', {k: round(v,4) for k,v in q.items()}, 'dual sums', pairs, 'se~', round(0.5/np.sqrt(n),4), flush=True)
json.dump(res, open('duality_small_d.json','w'), indent=1)
