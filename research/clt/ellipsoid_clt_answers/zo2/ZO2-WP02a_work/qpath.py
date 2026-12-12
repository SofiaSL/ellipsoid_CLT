"""ZO2-WP02a diagnostics (float64, not certified).
(1) Quadratic spectral statistic V_eta=max_{TrX=d} m_eta(X)-(mu/2)||X-I||^2-(1/2lam)||P_1perp(<B_i,X>)||^2,
    m_eta(X)=min_{P density}<X,P>+(eta/2)||P||^2, eta=eta0/d, mu=d^-4, lam=1; semismooth Newton, exact generalized Hessian.
(2) Bridge check against certified hard bracket (ellcore.fap_margin) at theta=0,1.
(3) Angular-path curvature field c=(kd)^2 sum s_i^2 y_i^2 Gamma_i(H), split c=cS-cG, plus F_P, ||H||op, d^3||y||^2.
Rows B_i(theta)=T_i e+s_i[sqrt(theta)U_i+sqrt(1-theta)H_i0] (actual radii). Seeds: SeedSequence(0x2A02, spawn_key=(d,ai,k))."""
import os, sys, json, math, time
os.environ.setdefault('OMP_NUM_THREADS','1'); os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import numpy as np, ellcore as ec
KAP=16/(9*math.pi**2)

def proj_simplex(v):
    u=np.sort(v)[::-1]; cs=np.cumsum(u); k=np.arange(1,len(v)+1)
    rho=np.nonzero(u-(cs-1)/k>0)[0][-1]; t=(cs[rho]-1)/(rho+1)
    return np.maximum(v-t,0)

def cong(cd,V):
    B=cd.smat(np.eye(cd.p)); return cd.svec(V.T@B@V).T

def meta_parts(cd,x,eta):
    X=cd.smat(x); lam,V=np.linalg.eigh(X)
    p=proj_simplex(-lam/eta); val=float(lam@p+0.5*eta*p@p)
    G=(V*p)@V.T
    li,lj=np.meshgrid(lam,lam,indexing='ij'); pi,pj=np.meshgrid(p,p,indexing='ij')
    with np.errstate(divide='ignore',invalid='ignore'): dd=(pi-pj)/(li-lj)
    act=p>0; ai,aj=np.meshgrid(act,act,indexing='ij')
    close=np.abs(li-lj)<1e-12*max(1.0,abs(lam).max())
    dd[close]=np.where((ai&aj)[close],-1/eta,0.0)
    a=cd.svec(np.diag(act.astype(float))); P=cong(cd,V)
    Hs=P.T@(dd[cd.iu][:,None]*P+np.outer(a,a@P)/(eta*act.sum()))
    return val,cd.svec(G),0.5*(Hs+Hs.T),p

def solve(cd,F,eta,lam_=1.0,mu=None,maxit=300):
    d=cd.d; p=cd.p; mu=d**-4. if mu is None else mu
    Fc=F-F.mean(0); Pen=Fc.T@Fc/lam_; e=cd.vecI/math.sqrt(d); xI=cd.vecI.copy(); x=xI.copy()
    def obj(x):
        r=Fc@x; return meta_parts(cd,x,eta)[0]-0.5*mu*np.sum((x-xI)**2)-0.5*r@r/lam_
    Fx=obj(x)
    for it in range(maxit):
        v,gs,Hs,pw=meta_parts(cd,x,eta); r=Fc@x
        g=gs-mu*(x-xI)-Fc.T@r/lam_; H=Hs-mu*np.eye(p)-Pen
        K=np.zeros((p+1,p+1)); K[:p,:p]=H; K[:p,p]=e; K[p,:p]=e
        dx=np.linalg.solve(K,np.concatenate([-g,[0.]]))[:p]; dec=float(g@dx)
        gt=g-(g@e)*e
        if np.linalg.norm(gt)<1e-11: break
        t=1.0
        while True:
            xn=x+t*dx; Fn=obj(xn)
            if Fn>=Fx+1e-4*t*dec or t<1e-12: break
            t*=0.5
        x,Fx=xn,Fn
    r=Fc@x; v,gs,Hs,pw=meta_parts(cd,x,eta)
    gt=gs-mu*(x-xI)-Fc.T@r/lam_; gt=gt-(gt@e)*e
    return dict(V=float(Fx),X=cd.smat(x),y=r/lam_,P=pw,it=it+1,kkt=float(np.linalg.norm(gt)),
                obj_err_bound=float(np.linalg.norm(gt)**2/(2*mu)))

def rows(cd,R,u,H0,theta):
    d=cd.d; e=cd.vecI/math.sqrt(d)
    T=(R-d)/math.sqrt(2*d); s=R/math.sqrt(d*(d+2))
    U=math.sqrt(d*(d+2)/2)*(cd.rank_one_rows(u)-cd.vecI[None,:]/d)
    return T[:,None]*e[None,:]+s[:,None]*(math.sqrt(theta)*U+math.sqrt(1-theta)*H0), s

def one(d,ai,alpha,k,thetas,eta0,bridge):
    cd=ec.Coords(d); m=ec.m_rule(d,alpha)
    rng=np.random.Generator(np.random.PCG64(np.random.SeedSequence(0x2A02,spawn_key=(d,ai,k))))
    u=rng.standard_normal((m,d)); u/=np.linalg.norm(u,axis=1,keepdims=True); R=rng.chisquare(d,m)
    H0=rng.standard_normal((m,cd.p)); e=cd.vecI/math.sqrt(d); H0-=np.outer(H0@e,e)
    g=u*np.sqrt(R)[:,None]; out=[]
    for th in thetas:
        F,s=rows(cd,R,u,H0,th); sol=solve(cd,F,eta0/d)
        X=sol['X']; H=X-np.eye(d); y=sol['y']
        Hu=u@H; uHu=np.sum(Hu*u,1); uH2u=np.sum(Hu**2,1); HF2=float(np.sum(H*H))
        cS=(KAP*d)**2*float(np.sum(s**2*y**2*(d+2)*(uH2u-uHu**2))); cG=(KAP*d)**2*HF2*float(np.sum(s**2*y**2))
        Fc=F-F.mean(0); sv=np.linalg.svd(Fc - np.outer(Fc@e,e),compute_uv=False)
        rec=dict(d=d,alpha=alpha,m=m,k=k,theta=th,Z=KAP*d*sol['V'],c=cS-cG,cS=cS,cG=cG,
                 FP=float(d*sol['P']@sol['P']-1),Hop=float(np.abs(np.linalg.eigvalsh(H)).max()),HF2_over_d=HF2/d,
                 d3y2=float(d**3*y@y),Ctilde=(KAP*d)**2*float(np.sum(y**2*np.sum((g@X)**2,1))),
                 smin_over_d=float(sv[min(m-1,len(sv))-1]/d) ,kkt=sol['kkt'],obj_err_bound=sol['obj_err_bound'],newton=sol['it'])
        if bridge and th in (0.0,1.0):
            inst=ec.TraceInstance(cd,F,need_complement=False)
            o=ec.fap_margin(inst,1e-3/(KAP*d),time_limit=300)
            lo,hi=o['lower'],o['upper']; eta=eta0/d; mu=d**-4.
            sst=float(sv[min(m-1,len(sv))-1])
            rec.update(tau_lo=lo,tau_hi=hi,
              bridge_lower_ok=bool(sol['V']+sol['obj_err_bound']>=lo+eta/(2*d)-0.5*mu*d*(d-1)*(1-lo)**2-1e-9),
              bridge_upper_ok=bool(sol['V']<=hi+eta/2+0.5/sst**2+1e-9),
              dV_minus_tau=d*(sol['V']-0.5*(lo+hi)))
        out.append(rec)
    return out

if __name__=='__main__':
    outf,d,ai,n0,n1=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
    bridge=len(sys.argv)>6 and sys.argv[6]=='bridge'
    alpha=[-1.0,0.0,1.0][ai]; th=[0.0,0.25,0.5,0.75,1.0]
    with open(outf,'a') as fh:
        for k in range(n0,n1):
            for r in one(d,ai,alpha,k,th,1.0,bridge): fh.write(json.dumps(r)+'\n'); fh.flush()
