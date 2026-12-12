import numpy as np, json, sys
from ho_core import *
rng = np.random.default_rng(12345)
out = []
for d, m in [(5, 7), (6, 10)]:
    for rep in range(3):
        R = gaussian_rows(d, m, rng)
        t = tau_and_grad_rows(R, d)
        # finite-difference check of grad wrt row 0 along random direction
        E = rng.standard_normal(R.shape[1]); E /= np.linalg.norm(E); h = 1e-3
        Rp = R.copy(); Rp[0] += h * E; Rm = R.copy(); Rm[0] -= h * E
        tp = tau_and_grad_rows(Rp, d)['tau']; tm = tau_and_grad_rows(Rm, d)['tau']
        fd = (tp - tm) / (2 * h)
        pred = t['cb'][0] * (svec(t['X']) @ E)
        out.append(dict(d=d, m=m, rep=rep, tau=t['tau'], gap=t['hi'] - t['lo'], mu_times_d=t['mu'] * d,
                        lsq_res=t['lsq_res'], fd=fd, envelope=pred))
        print(out[-1])
json.dump(out, open('test_core.json', 'w'), indent=1)
