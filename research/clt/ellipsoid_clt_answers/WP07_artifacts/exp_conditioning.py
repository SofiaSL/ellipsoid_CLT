"""Q07.3 check of the exact Haar-projector conditioning lemma along the actual (shared-data) iteration,
for one run and for two runs (queries s1,s2) sharing the same projector.  For each new Q-input x_k:
  V_k = span{I, Y, all previous inputs and outputs of Q from both runs}   (Q-invariant)
  x_perp = x_k - P_V x_k,   a_k = <x_perp, Q x_perp>/||x_perp||^2
Haar prediction: a_k | history ~ Beta(r/2,(n-r)/2), r=(p-m)-tr(P_V Q P_V), n=p-dim V.
Also reports the memory fraction ||Q P_V x_k||^2/||Q x_k||^2 (zero under a 'fresh noise' model)."""
import numpy as np, json, sys
from wp07_core import *
from tau_ipm import solve_tau_ipm

def run(d, model, seed, K, runs_x):
    p = d*(d+1)//2; m = int(round(p/2))
    rng = np.random.default_rng(seed)
    ops = Ops(instance(d, m, model, rng))
    lo, hi, _ = solve_tau_ipm(ops); tau = 0.5*(lo+hi)
    Qm = ops.Qm
    Vb = np.linalg.qr(np.column_stack([ops.Iv, ops.Yv]))[0]
    def add(v, Vb):
        for _ in range(2):
            v = v - Vb @ (Vb.T @ v)
        nv = np.linalg.norm(v)
        return np.column_stack([Vb, v/nv])
    Ns = [np.zeros((d, d)) for _ in runs_x]
    Bs = [(tau + x/d)*np.eye(d) - ops.Y for x in runs_x]
    recs = []
    for k in range(K):
        for r_i, x in enumerate(runs_x):
            Nk = psd_part(ops.Q(Ns[r_i]) - Bs[r_i]); Ns[r_i] = Nk
            xv = svec(Nk)
            xp = xv - Vb @ (Vb.T @ xv); xp = xp - Vb @ (Vb.T @ xp)
            nxp = np.linalg.norm(xp)
            if nxp < 1e-6*np.linalg.norm(xv):
                continue      # numerically inside V: add nothing (V stays Q-invariant)
            a = xp @ (Qm @ xp) / nxp**2
            rankQV = np.trace(Vb.T @ Qm @ Vb)
            n = p - Vb.shape[1]; r = (p - m) - rankQV
            mean = r/n; sd = np.sqrt(2*mean*(1-mean)/(n+2))
            Qx = Qm @ xv; QPx = Qm @ (xv - xp)
            inv_err = np.linalg.norm(Qm @ Vb - Vb @ (Vb.T @ Qm @ Vb))
            if nxp > 1e-3*np.linalg.norm(xv):
              recs.append(dict(k=k, run=r_i, a=a, mean=mean, z=(a-mean)/sd, n=n, r=r,
                             mem_frac=float(QPx @ QPx / (Qx @ Qx)), xperp_rel=float(nxp/np.linalg.norm(xv)),
                             inv_err=float(inv_err)))
            if nxp < 1e-6*np.linalg.norm(xv): pass
            Qxp = Qm @ xp
            Vb = add(xp, Vb)
            if np.linalg.norm(Qxp - Vb @ (Vb.T @ Qxp)) > 1e-8*nxp: Vb = add(Qxp, Vb)
    return recs

if __name__ == '__main__':
    d = int(sys.argv[1]); K = int(sys.argv[2]); nseed = int(sys.argv[3])
    res = {}
    for model in ['haar', 'rank1']:
        for runs_x in [(1.0,), (1.0, -1.0)]:
            zs = []; mems = []; allrec = []
            for seed in range(nseed):
                recs = run(d, model, 900+seed, K, runs_x)
                allrec.append(recs)
                zs += [r['z'] for r in recs]; mems.append([r['mem_frac'] for r in recs])
            zs = np.array(zs)
            key = f'{model}_runs{len(runs_x)}'
            res[key] = dict(n_z=len(zs), z_mean=float(zs.mean()), z_var=float(zs.var()),
                            z_mean_se=float(zs.std()/np.sqrt(len(zs))),
                            max_inv_err=max(r['inv_err'] for rr in allrec for r in rr),
                            mem_frac_first=[float(np.mean([mm[i] for mm in mems if len(mm) > i])) for i in range(0, min(len(x) for x in mems), max(1, min(len(x) for x in mems)//8))],
                            xperp_rel_by_step=[float(np.mean([rr[i]['xperp_rel'] for rr in allrec if len(rr) > i])) for i in range(0, min(len(x) for x in allrec), max(1, min(len(x) for x in allrec)//8))])
            print(key, json.dumps(res[key]), flush=True)
    json.dump(res, open(f'conditioning_d{d}.json', 'w'), indent=1)
