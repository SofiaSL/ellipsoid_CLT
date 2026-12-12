"""ZO2-WP04 Experiment A analysis: pointwise R_theta(m)=d Delta/p at m=floor(mu_d+1/2).
Cavity-cluster bootstrap (2000, seed 777); small-p rule; unresolved fresh solves as intervals."""
import json, sys, os, glob
import numpy as np
W = os.path.dirname(os.path.abspath(__file__))
THETAS = [0.0, 1/64, 1/16, 1/8, 1/4, 1/2, 1.0]


def cell(f):
    L = []
    recs = {}
    for l in open(f):
        r = json.loads(l); recs[r['cavity']] = r
    n = 0
    while n in recs: n += 1
    R = [recs[i] for i in range(n)]
    d, th, K, m = R[0]['d'], R[0]['theta'], R[0]['K'], R[0]['m']
    a = np.zeros((n, 2)); b = np.zeros((n, 2)); unc = 0; unf = 0; kills = 0
    for i, r in enumerate(R):
        if r['cav_feasible'] is None: unc += 1
        if r['cav_feasible'] != 1: continue
        for s, (lab) in enumerate([0, 1]):
            # unresolved -> s=0: treat as feasible (no kill); s=1: treat as kill
            kH = sum(1 if x == 0 or (x is None and s == 1) else 0 for x in r['fresh_H_feasible'])
            kR = sum(1 if x == 0 or (x is None and s == 1) else 0 for x in r['fresh_R_feasible'])
            if s == 0:
                unf += sum(x is None for x in r['fresh_H_feasible'] + r['fresh_R_feasible'])
                kills += kH + kR
            a[i, s] = (kH - kR) / K
            b[i, s] = ((1 - th) * kH + th * kR) / K
    rng = np.random.default_rng(777)
    idx = rng.integers(0, n, size=(2000, n))
    A = a[:, 0][idx].mean(1); B = b[:, 0][idx].mean(1)
    Delta, p = a[:, 0].mean(), b[:, 0].mean()
    ok = np.quantile(B, 0.025) > 0 and kills >= 30
    rat = d * A / B
    out = dict(d=d, theta=th, m=m, K=K, n_cavities=n, unresolved_cavities=unc, unresolved_fresh_solves=unf,
               total_kills=kills, q_cavity=float(np.mean([r['cav_feasible'] == 1 for r in R])),
               Delta=float(Delta), Delta_ci95=[float(np.quantile(A, .025)), float(np.quantile(A, .975))],
               Delta_interval_over_unresolved=sorted([float(a[:, 0].mean()), float(a[:, 1].mean())]),
               p=float(p), p_ci95=[float(np.quantile(B, .025)), float(np.quantile(B, .975))],
               p_interval_over_unresolved=sorted([float(b[:, 0].mean()), float(b[:, 1].mean())]),
               ratio=float(d * Delta / p) if ok else None,
               ratio_ci95=[float(np.quantile(rat, .025)), float(np.quantile(rat, .975))] if ok else None,
               ratio_status='estimable' if ok else 'not_estimable')
    return out


if __name__ == '__main__':
    res = []
    for f in sorted(glob.glob(os.path.join(W, 'runs', 'A_d*_t*.jsonl'))):
        try: res.append(cell(f))
        except Exception as e: print('skip', f, e)
    res.sort(key=lambda x: (x['d'], x['theta']))
    json.dump(res, open(sys.argv[1], 'w'), indent=1)
    for c in res:
        print(c['d'], round(c['theta'], 4), c['n_cavities'], 'R', None if c['ratio'] is None else round(c['ratio'], 2),
              c['ratio_ci95'] and [round(x, 2) for x in c['ratio_ci95']], 'p', round(c['p'], 4), 'unres', c['unresolved_fresh_solves'])
