# WP03 nested radial/angular variance decomposition: rank-one (true inverse-chi-square radii and Gaussianized radii)
# in polar-affine and trace gauges, plus the Haar/Gaussian analogue (trace channel t_i vs traceless rows G_i^0).
import os, sys, json, numpy as np
os.environ.setdefault('OMP_NUM_THREADS','1')
from multiprocessing import Pool
from margin import PolarMargin, sample_u, sample_c
from margin2 import TraceMarginRows, HaarMargin
CSTAR=16/(9*np.pi**2)
def ncov(F,X):
    """noise-corrected sum_i Cov(F,X_i)^2 estimate and sum_i Cov(F,X_i)"""
    n=len(F); Fc=F-F.mean(); Xc=X-X.mean(0)
    cov=(Fc[:,None]*Xc).sum(0)/(n-1)
    varcov=(Fc[:,None]*Xc).var(0,ddof=1)/n
    return float((cov**2-varcov).sum()), float(cov.sum())
def moments(F):
    return dict(m=float(F.mean()),v=float(F.var(ddof=1)),m3=float(((F-F.mean())**3).mean()),m4=float(((F-F.mean())**4).mean()))
def one(args):
    d,m,nr,seed=args
    rng=np.random.default_rng(seed)
    q=2/(d-2); v2=2/(d-4); beta=d/(d-2); Vg=8*d*(d+6)/(d-2)**4
    U=sample_u(rng,m,d); P=PolarMargin(U); R=np.einsum('ia,ib->iab',U,U); T=TraceMarginRows(R)
    Z=rng.standard_normal((m,d,d)); G=(Z+Z.transpose(0,2,1))/2
    G0=G-np.einsum('i,ab->iab',np.trace(G,axis1=1,axis2=2)/d,np.eye(d))
    H=HaarMargin(G0)
    nbad=[0]
    rec={k:[] for k in ['phi','tau','kap','phiG','tauG','tauH']}; C=[];Y=[];GT=[];TT=[]
    nfail=0
    while len(C)<nr and nfail<nr:
        c=sample_c(rng,m,d); ph,y=P(c); ta,ka,gt=T(c)
        cg=1+np.sqrt(v2)*rng.standard_normal(m); phg=P(cg)[0]; tag=T(cg)[0]
        t=rng.standard_normal(m); th=H(t)
        if any(x is None for x in (ph,ta,ka,phg,tag,th)) or y is None or gt is None or not np.all(np.isfinite(gt)):
            nfail+=1; continue
        gt=-gt
        rec['phi'].append(ph); rec['tau'].append(ta); rec['kap'].append(ka); C.append(c); Y.append(y); GT.append(gt)
        rec['phiG'].append(phg); rec['tauG'].append(tag)
        TT.append(t); rec['tauH'].append(th)
        bad=[o.status for o in (P,T,H) if o.status not in ('optimal',)]
        if bad: nbad[0]+=1
    rec={k:np.array(v) for k,v in rec.items()}; C=np.array(C); Y=np.array(Y); GT=np.array(GT); TT=np.array(TT)
    if len(C)<max(8,nr//2): return None
    out={'n_nonoptimal':nbad[0],'n_failed':nfail}
    nr=len(C); out['n_valid']=nr
    Faff=CSTAR*d*beta*rec['phi']; Ftr=CSTAR*d*rec['tau']; FH=CSTAR*d*rec['tauH']
    out['aff']=moments(Faff); out['tr']=moments(Ftr); out['H']=moments(FH)
    out['affG']=moments(CSTAR*d*beta*rec['phiG']); out['trG']=moments(CSTAR*d*rec['tauG'])
    g=(1/C-(1+q))**2-q*(1+q)
    # linear chaos (direct covariances, noise corrected) and Stein-form estimates
    out['lin_aff'],_=ncov(Faff,C); out['lin_aff']/=v2
    out['lin_tr'],_=ncov(Ftr,C); out['lin_tr']/=v2
    covS=q*CSTAR*d*(C**2*GT).mean(0); varS=(q*CSTAR*d*C**2*GT).var(0,ddof=1)/nr; out['linS_tr']=float((covS**2-varS).sum()/v2)
    out['linH'],_=ncov(FH,TT)
    # trace second-degree identities
    _,out['sumcov_g_aff']=ncov(Faff,g); out['id_aff']=float(CSTAR*d*beta*q*(rec['phi'].mean()-1))
    _,out['sumcov_g_tr']=ncov(Ftr,g); out['id_tr']=float(-q*CSTAR*d*(rec['kap']*(1-rec['tau'])).mean())
    out['lb2_aff']=out['id_aff']**2/(m*Vg); out['lb2_tr']=out['id_tr']**2/(m*Vg)
    _,out['sumcov_H']=ncov(FH,TT**2-1); out['id_H']=float(CSTAR*d*(rec['tauH'].mean()-1)); out['lb2_H']=out['id_H']**2/(2*m)
    out['d_y2']=float(d*(Y**2).sum(1).mean()); out['ymax']=float(np.abs(Y).max(1).mean())
    out['d_gt2']=float(d*(GT**2).sum(1).mean()); out['sum_grad_tr']=float(GT.sum(1).mean())
    return out
def decomp(res,key,nr):
    M=np.array([r[key]['m'] for r in res]); V=np.array([r[key]['v'] for r in res]); M4=np.array([r[key]['m4'] for r in res])
    n=len(M); NV=np.array([r['n_valid'] for r in res],float)
    def est(ix):
        rad=V[ix].mean(); ang=M[ix].var(ddof=1)-(V[ix]/NV[ix]).mean(); return rad,ang,rad+ang
    rad,ang,tot=est(np.arange(n))
    rng=np.random.default_rng(0); B=np.array([est(rng.integers(0,n,n)) for _ in range(2000)])
    lo=np.percentile(B,2.5,0); hi=np.percentile(B,97.5,0)
    # dispersion of conditional variance: Var_u(s^2(u)) estimate = Var(V)-E[Var(V|u)], Var(V|u)~(m4-v^2 (nr-3)/(nr-1))/nr
    noise=((M4-V**2*(NV-3)/(NV-1))/NV).mean()
    disp=(V.var(ddof=1)-noise)
    sk=np.mean([r[key].get('m3',np.nan)/r[key]['v']**1.5 for r in res]); ku=np.mean(M4/V**2-3)
    return dict(cond_skew_avg=float(sk),cond_exkurt_avg=float(ku),mean=float(M.mean()),mean_se=float(M.std(ddof=1)/np.sqrt(n)),radial=float(rad),radial_ci=[float(lo[0]),float(hi[0])],
                angular=float(ang),angular_ci=[float(lo[1]),float(hi[1])],total=float(tot),total_ci=[float(lo[2]),float(hi[2])],
                angular_share=float(ang/tot),condvar_dispersion_relsd=float(np.sqrt(max(disp,0))/rad),condvar_dispersion_raw=float(disp/rad**2))
if __name__=='__main__':
    d=int(sys.argv[1]); nu=int(sys.argv[2]); nr=int(sys.argv[3]); alpha=float(sys.argv[4]) if len(sys.argv)>4 else 0.0
    m=int(np.floor(d*(d+1)/4-alpha*d+0.5))
    master=20261208+1000*d+int(round(10*alpha))
    ss=np.random.SeedSequence(master); seeds=[int(s.generate_state(1)[0]) for s in ss.spawn(nu)]
    nu_=nu
    with Pool(8) as pool: res0=pool.map(one,[(d,m,nr,s) for s in seeds])
    res=[r for r in res0 if r is not None and all(np.isfinite(r[k]['v']) and np.isfinite(r[k]['m']) for k in ['aff','tr','H','affG','trG'])]
    n_skipped=len(res0)-len(res)
    import pickle; pickle.dump(res0,open('per_u_d%d_a%+.1f.pkl'%(d,alpha),'wb'))
    S={k:decomp(res,k,nr) for k in ['aff','tr','H','affG','trG']}
    avg=lambda k: (float(np.mean([r[k] for r in res])), float(np.std([r[k] for r in res],ddof=1)/np.sqrt(len(res))))
    extra={k:avg(k) for k in ['lin_aff','lin_tr','linS_tr','linH','sumcov_g_aff','id_aff','sumcov_g_tr','id_tr','lb2_aff','lb2_tr','sumcov_H','id_H','lb2_H','d_y2','ymax','d_gt2','sum_grad_tr','n_nonoptimal','n_failed']}
    out=dict(d=d,m=m,alpha=alpha,n_u=nu,n_u_used=len(res),n_u_skipped=n_skipped,n_r=nr,master_seed=master,rng='numpy PCG64 default_rng, SeedSequence(master).spawn(n_u)',
             solver='cvxpy 1.9.4 + Clarabel, tol 1e-10',rounding='m=floor(d(d+1)/4-alpha*d+1/2)',
             keys={'aff':'cstar*d*beta_d*phi_u(c), true radii','tr':'cstar*d*tau_tr, true radii','H':'cstar*d*tau_H Haar/Gaussian rows; radial<->trace channel t_i, angular<->traceless G_i^0',
                   'affG':'affine gauge with Gaussianized radii c=1+v_d*N(0,1)','trG':'trace gauge with Gaussianized radii'},
             decomposition=S,diagnostics_mean_se=extra,target_sigma2=4/np.pi**2-0.25,two_cstar2=2*CSTAR**2)
    json.dump(out,open('nested2_d%d_a%+.1f.json'%(d,alpha),'w'),indent=1)
    print(json.dumps(out,indent=1))
