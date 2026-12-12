"""Per-query certified decision depth for DR(=alternating projections=dual PGD) and FISTA,
at s = tau + x/d, compared with the proved a priori bounds.  Numerical evidence (float64)."""
import numpy as np, json, sys, time
from wp07_core import *
from tau_ipm import solve_tau_ipm

def run_until(ops, s, method, kmax, eps, tau_side):
    d = ops.d; B = s*np.eye(d) - ops.Y
    Nprev = np.zeros((d,d)); V = Nprev.copy(); t = 1.0
    gaps = []; steps=[]
    for k in range(1, kmax+1):
        if method == 'dr':
            N = psd_part(ops.Q(Nprev) - B)
        else:
            N = psd_part(ops.Q(V) - B)
            tn = 0.5*(1+np.sqrt(1+4*t*t)); V = N + ((t-1)/tn)*(N-Nprev); t = tn
        steps.append(np.linalg.norm(N-Nprev))
        Nprev = N
        f = phi(ops, N, B)[0]; gaps.append(f)
        if k % 5 == 0 or k < 50:
            l, u = certificates(ops, N, s)
            if tau_side > 0 and u < s:   # certified tau < s
                return k, gaps, steps, (l,u)
            if tau_side < 0 and l >= s - eps:  # certified tau >= s-eps
                return k, gaps, steps, (l,u)
    return None, gaps, steps, certificates(ops, Nprev, s)

out=[]
d_list=[int(x) for x in sys.argv[1].split(',')]; nseed=int(sys.argv[2]); kmax=int(sys.argv[3])
for d in d_list:
    p=d*(d+1)//2; m=int(round(p/2))
    for model in ['rank1','haar']:
        for seed in range(nseed):
            rng=np.random.default_rng(1000*d+seed+(0 if model=='rank1' else 77))
            ops=Ops(instance(d,m,model,rng))
            lo,hi,_=solve_tau_ipm(ops); tau=0.5*(lo+hi)
            rhoY=1-np.linalg.eigvalsh(ops.Y)[0]
            rec=dict(d=d,m=m,model=model,seed=seed,tau=tau,tau_w=hi-lo,d_tau=d*tau,rhoY=rhoY)
            eps=1.0/(40*d)
            for x in [-1.0,-0.25,0.25,1.0]:
                s=tau+x/d
                # R0 proxy: Tr N* = Tr U + d(1-s) >= ||N*||_F >= R0
                Rbar=d*(1-min(s,tau))
                for meth in ['dr','fista']:
                    k,gaps,steps,c=run_until(ops,s,meth,kmax,eps,np.sign(x))
                    # empirical late linear rate of DR step lengths
                    rate=None
                    if meth=='dr' and len(steps)>200:
                        a=np.array(steps[-100:]); rate=float(np.exp(np.mean(np.diff(np.log(a+1e-300)))))
                    rec[f'{meth}_x{x}']=dict(k=k, cert=c, rate=rate,
                        bound_k=(2*Rbar**2/eps**2 if meth=='dr' else 2*np.sqrt(2)*Rbar/eps))
            print(json.dumps(rec),flush=True); out.append(rec)
json.dump(out,open(f'depth_{sys.argv[1].replace(",","_")}.json','w'),indent=1)
