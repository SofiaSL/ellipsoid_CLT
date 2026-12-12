import numpy as np, json, sys, time
from wp07_core import *
from tau_solver import solve_tau, fista_restart
out = []
for d in [int(x) for x in sys.argv[1].split(',')]:
    p = d*(d+1)//2; m = int(round(p/2))
    for model in ['rank1','haar']:
        for seed in range(int(sys.argv[2])):
            rng = np.random.default_rng(1000*d+seed+(0 if model=='rank1' else 77))
            ops = Ops(instance(d, m, model, rng))
            t0=time.time()
            lo, hi = solve_tau(ops)
            tau = 0.5*(lo+hi)
            lamY = np.linalg.eigvalsh(ops.Y)[0]
            rec = dict(d=d, m=m, model=model, seed=seed, tau_lo=lo, tau_hi=hi, d_tau=d*tau,
                       rhoY=1-lamY, Yop=np.abs(np.linalg.eigvalsh(ops.Y)).max(), YF=np.linalg.norm(ops.Y))
            # N* at s = tau + 1/d (infeasible) and s = tau - 1/d (feasible): norms and rank
            for lab, s in [('plus', tau+1.0/d), ('minus', tau-1.0/d)]:
                N, vals = fista_restart(ops, s, 20000, tol=1e-30)
                B = s*np.eye(d)-ops.Y
                ev = np.linalg.eigvalsh(N)
                U = B + ops.Pi(N); evU = np.linalg.eigvalsh(U)
                rec[lab] = dict(s=s, E=vals[-1], trN=float(np.trace(N)), trN_pred=float(np.trace(U)+d*(1-s)),
                                NF=float(np.linalg.norm(N)), rankN=int((ev>1e-6*ev.max()).sum()),
                                rankU=int((evU>1e-6*max(evU.max(),1e-300)).sum()), UF=float(np.linalg.norm(U)))
            rec['time']=time.time()-t0
            out.append(rec); print(json.dumps(rec), flush=True)
json.dump(out, open(f'scaling_{sys.argv[1].replace(",","_")}.json','w'), indent=1)
