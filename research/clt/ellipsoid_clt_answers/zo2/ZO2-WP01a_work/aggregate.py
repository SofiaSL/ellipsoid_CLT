import json, glob, numpy as np
rows = []
for f in sorted(glob.glob('pd_d*_a*.json')):
    o = json.load(open(f)); p = o['params']
    for a0 in p['a0s']:
        R = [r for ins in o['instances'] for r in ins['recs'] if r['a0'] == a0]
        c = np.array([r['c'] for r in R]); dp = np.array([r['d_purity'] for r in R])
        tda = np.array([r['t_over_da'] for r in R]); g = np.array([r['gap_over_a'] for r in R])
        cert = max(abs(r['f_low'] / r['f'] - 1) for r in R); nb = np.array([r['n_eig_Xstar_below'] / p['d'] for r in R])
        rows.append(dict(d=p['d'], alpha=p['alpha'], a0=a0, n=len(R), c_mean=c.mean(), c_min=c.min(), dpur_mean=dp.mean(), dpur_max=dp.max(),
                         t_over_da_mean=tda.mean(), gap_over_a_mean=g.mean(), frac_eig_Xstar_below=nb.mean(), max_rel_cert_gap=cert))
rows.sort(key=lambda r: (r['alpha'], r['a0'], r['d']))
json.dump(rows, open('summary.json', 'w'), indent=1)
for r in rows:
    if r['a0'] in (0.125, 1.0, 4.0): print({k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})
