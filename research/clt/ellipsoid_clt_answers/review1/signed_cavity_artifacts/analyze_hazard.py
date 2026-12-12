"""Cluster (cavity- and seed-) level analysis of hazard_sdp.py output.
gamma_hat(theta) = sum_c [mean kill_G - mean kill_Q] / sum_c [(1-theta) mean kill_G + theta mean kill_Q]
(sums over all cavities incl. infeasible ones, which contribute 0), with a cavity-cluster
delta-method SE and a seed-cluster jackknife SE."""
import json, glob, sys, collections
import numpy as np
D = collections.defaultdict(list)
for f in glob.glob('data/hazard/h_*.jsonl'):
    for l in open(f):
        r = json.loads(l)
        hg = np.mean(r['kill_G']) if 'kill_G' in r else 0.0
        hq = np.mean(r['kill_Q']) if 'kill_Q' in r else 0.0
        D[(r['d'], r['theta'])].append((r['seed'], int(r['tau_cav'] >= 0), hg, hq))
out = {}
for (d, th) in sorted(D):
    A = np.array(D[(d, th)], dtype=float)
    s, f, hg, hq = A.T
    num = hg - hq; den = (1 - th) * hg + th * hq
    N = len(A)
    g = num.sum() / den.sum()
    # delta method, cavity clusters
    z = (num - g * den)
    se = np.sqrt(np.sum(z ** 2)) / den.sum()
    # seed jackknife
    seeds = np.unique(s); jk = []
    for sd in seeds:
        mk = s != sd
        jk.append(num[mk].sum() / den[mk].sum())
    jk = np.array(jk); k = len(seeds)
    sej = np.sqrt((k - 1) / k * np.sum((jk - jk.mean()) ** 2)) if k > 1 else float('nan')
    out[f'{d}_{th}'] = dict(d=d, theta=th, ncav=N, P_cav_feasible=f.mean(), p_hat=den.mean(),
                            hG=hg.mean(), hQ=hq.mean(), gamma=g, se_cavity=se, se_seed_jackknife=sej,
                            d_gamma=d * g)
    print(f'd={d:2d} th={th:4.2f} ncav={N:5d} Pfeas={f.mean():.3f} E[1hG]={hg.mean():.4f} E[1hQ]={hq.mean():.4f} '
          f'gamma={g:+.3f} se={se:.3f} sej={sej:.3f}')
if len(sys.argv) > 1:
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
