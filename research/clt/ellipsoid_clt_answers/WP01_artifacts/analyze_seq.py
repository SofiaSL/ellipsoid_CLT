import json, glob, numpy as np
from collections import defaultdict
out = {}
for f in sorted(glob.glob('seq_d*.jsonl'), key=lambda f: int(f[5:-6])):
    D = defaultdict(list)
    for l in open(f):
        r = json.loads(l); D[r['kind']].append(r['N'])
    d = int(f[5:-6]); mu = d*(d+1)/4
    row = {}
    for k, v in D.items():
        v = np.array(v, float)
        row[k] = dict(n=len(v), mean_shift_over_d=(v.mean()-mu)/d, se=v.std(ddof=1)/np.sqrt(len(v))/d, sd_over_d=v.std(ddof=1)/d)
    s = f"d={d}: " + " | ".join(f"{k}: (E N-mu)/d={x['mean_shift_over_d']:+.4f}±{x['se']:.4f} sd(N)/d={x['sd_over_d']:.4f} n={x['n']}" for k, x in row.items())
    if 'R' in row and 'H' in row:
        diff = row['R']['mean_shift_over_d'] - row['H']['mean_shift_over_d']; se = np.hypot(row['R']['se'], row['H']['se'])
        s += f"  ||  (E N_R - E N_H)/d = {diff:+.4f} ± {se:.4f}"
        row['R_minus_H'] = dict(value=diff, se=se)
    print(s); out[d] = row
json.dump(out, open('summary_seq.json', 'w'), indent=1)
