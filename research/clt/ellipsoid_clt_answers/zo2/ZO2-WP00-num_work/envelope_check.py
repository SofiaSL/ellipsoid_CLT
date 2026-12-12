"""C17 normalization check: ||grad_g Z||^2 = 2 C_OU (envelope theorem), by central finite differences
of the corrected-Hessian polished solve along the unit gradient direction and a random direction."""
import json, math, numpy as np, sys
import rerun as RR, ellcore as ec, endpoint_fixed as EF
out=[]
for (d,ai,a,k) in [(12,1,0,0),(16,0,1,1),(24,2,0,1)]:
    cd,m,G,Fq=RR.build(d,ai,a,k); beta,lam_,mu=d**2,1.0,d**-4.0
    inst=ec.TraceInstance(cd,Fq,need_complement=False); o=ec.fap_margin(inst,1e-3/(ec.C_STAR*d),time_limit=600)
    def solve(Gm,X0):
        Fq_=(cd.rank_one_rows(Gm)-cd.vecI[None,:])/math.sqrt(2)
        s=EF.solve_endpoint(cd,Fq_,beta,lam_,mu,X0=X0); x,_=RR.polish(cd,Fq_,cd.svec(s['X']),beta,lam_,mu)
        c=RR.certify(cd,Fq_,Gm,x,beta,lam_,mu); return c,cd.smat(x)
    c0,X=solve(G,o['X_best'])
    Fc=Fq-Fq.mean(0); y=Fc@cd.svec(X)
    grad=-(RR.KAP*d)*math.sqrt(2)*y[:,None]*(G@X)          # grad_{g_i} Z
    rng=np.random.default_rng(7); dirs={'gradient':grad/np.linalg.norm(grad),'random':rng.standard_normal(G.shape)}
    dirs['random']/=np.linalg.norm(dirs['random'])
    rec=dict(d=d,alpha=RR.ALPHAS[ai],angle=a,radial=k,C=c0['C'],sqrt_2C=math.sqrt(2*c0['C']),grad_norm=float(np.linalg.norm(grad)))
    for nm,D in dirs.items():
        h=1e-5
        cp,_=solve(G+h*D,X); cm,_=solve(G-h*D,X)
        rec['fd_'+nm]=(cp['Z']-cm['Z'])/(2*h); rec['analytic_'+nm]=float(np.sum(grad*D))
    out.append(rec); print(rec)
json.dump(out,open('envelope_check.json','w'),indent=1)
