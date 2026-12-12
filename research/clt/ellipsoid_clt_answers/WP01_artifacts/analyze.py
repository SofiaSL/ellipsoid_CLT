import json, glob, sys, numpy as np
from collections import defaultdict
from scipy.stats import norm
files = sorted(glob.glob(sys.argv[1] if len(sys.argv) > 1 else 'mc_d*.jsonl'), key=lambda f: int(f.split('_d')[1].split('.')[0].split('_')[0]))
sig = np.sqrt(4/np.pi**2 - 0.25)
out = {}
for f in files:
    data = defaultdict(list); bad = 0
    for line in open(f):
        r = json.loads(line)
        if r['status'] not in ('Solved', 'AlmostSolved'): bad += 1; continue
        data[(r['kind'], r['alpha_eff'])].append(r['zeta'])
    d = int(f.split('_d')[1].split('.')[0].split('_')[0])
    alphas = sorted(set(a for _, a in data))
    print(f"d={d} (excluded non-converged={bad}; AlmostSolved included)")
    for a in alphas:
        row = {}
        for k in 'RHSZWPC':
            z = np.array(data.get((k, a), []))
            if len(z) == 0: continue
            row[k] = (z.mean(), z.std(ddof=1)/np.sqrt(len(z)), z.std(ddof=1), (z >= 0).mean(), len(z))
        s = f"  alpha_eff={a:+.4f}"
        for k, (mn, se, sd, q, n) in row.items():
            s += f" | {k}: E zeta={mn:+.4f}±{se:.4f} sd={sd:.3f} P(fit)={q:.4f} n={n}"
        print(s)
        if 'R' in row and 'H' in row:
            dm = row['R'][0]-row['H'][0]; dse = np.hypot(row['R'][1], row['H'][1])
            print(f"     R-H mean zeta: {dm:+.4f} ± {dse:.4f};  probit shift sigma*(Phi^-1 qR - Phi^-1 qH) = {sig*(norm.ppf(row['R'][3])-norm.ppf(row['H'][3])):+.4f}")
        if 'S' in row and 'H' in row:
            dm = row['S'][0]-row['H'][0]; dse = np.hypot(row['S'][1], row['H'][1])
            print(f"     S-H mean zeta: {dm:+.4f} ± {dse:.4f};  probit shift = {sig*(norm.ppf(row['S'][3])-norm.ppf(row['H'][3])):+.4f}")
        out[f"{d}_{a}"] = {k: dict(mean=v[0], se=v[1], sd=v[2], pfit=v[3], n=v[4]) for k, v in row.items()}
json.dump(out, open('summary_' + (sys.argv[2] if len(sys.argv) > 2 else 'main') + '.json', 'w'), indent=1)
