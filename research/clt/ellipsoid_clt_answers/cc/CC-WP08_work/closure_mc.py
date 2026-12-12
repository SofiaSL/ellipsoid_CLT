import numpy as np, json, sys, os, time
from multiprocessing import Pool
from endpoint import Endpoint, KAPPA
def inst(args):
    d,m,seed=args
    rng=np.random.default_rng(seed); G=rng.standard_normal((m,d))
    E=Endpoint(G,d**2,d**-5.0,1.0); E.solve(maxit=400); F=E.fields()
    X=F['X']; gx=np.einsum('ia,ab,ib->i',G,X,G); zi=np.einsum('ia,ab,ib->i',G,X@X,G); y=F['y']
    Crad=(KAPPA*d)**2*np.sum(y**2*gx**2/np.sum(G**2,1))
    npart=(np.sum(y**2*zi))**2/np.sum((y**2*zi)**2)
    return dict(Crad=Crad,npart=npart,Z=F['Z'],A=F['A'],C=F['C'],ysq=F['ysq'],gn=E.gradnorm,it=E.iters,lmin=F['lmin'])
if __name__=='__main__':
    d=int(sys.argv[1]); alpha=float(sys.argv[2]); N=int(sys.argv[3])
    m=int(np.floor(d*(d+1)/4-alpha*d+0.5)); master=8080000+100*d+int(round(10*alpha))
    seeds=[int(s.generate_state(1)[0]) for s in np.random.SeedSequence(master).spawn(N)]
    t0=time.time()
    with Pool(4) as p: R=p.map(inst,[(d,m,s) for s in seeds])
    Z=np.array([r['Z'] for r in R]); A=np.array([r['A'] for r in R]); C=np.array([r['C'] for r in R])
    ysq=np.array([r['ysq'] for r in R]); gn=np.array([r['gn'] for r in R])
    ok=gn<1e-8
    Z,A,C,ysq=Z[ok],A[ok],C[ok],ysq[ok]; n=len(Z)
    vZ=Z.var(ddof=1); EC=C.mean(); covZA=np.cov(Z,A)[0,1]
    aeff=EC/vZ; proj2=2*KAPPA**2*d/m*(ysq.mean())**2
    resA=A+aeff*(Z-Z.mean())
    # best-L2 slope from regression (should equal aeff by stationarity)
    slope=-covZA/vZ
    def boot(fn,B=1000):
        rr=np.random.default_rng(0); v=[fn(rr.integers(0,n,n)) for _ in range(B)]; return [float(np.percentile(v,2.5)),float(np.percentile(v,97.5))]
    out=dict(d=d,m=m,alpha=alpha,N=N,n_converged=int(n),master_seed=master,secs=time.time()-t0,
      mean_Z=float(Z.mean()),se_Z=float(Z.std(ddof=1)/np.sqrt(n)),var_Z=float(vZ),
      mean_A=float(A.mean()),se_A=float(A.std(ddof=1)/np.sqrt(n)),
      mean_C=float(EC),minus_cov_ZA=float(-covZA),
      a_eff=float(aeff),a_eff_ci=boot(lambda ix: C[ix].mean()/Z[ix].var(ddof=1)),regression_slope=float(slope),
      proj2_mass=float(proj2),dirichlet_lb=float(2-proj2/vZ),
      corr_AZ=float(np.corrcoef(A,Z)[0,1]),
      eps_A=float(np.mean(np.abs(resA))/aeff),eps_A_rel=float(np.mean(np.abs(resA))/(aeff*np.mean(np.abs(Z-Z.mean())))),
      resid_A_var_share=float(resA.var()/(aeff**2*vZ)),
      eps_C=float(np.mean(np.abs(C-EC))/aeff),eps_C_rel=float(np.mean(np.abs(C-EC))/EC),
      P_V_nonneg=float(np.mean(Z>=0)),E_ysq=float(ysq.mean()),d2_E_ysq=float(d**2*ysq.mean()),
      lmin_mean=float(np.mean([r['lmin'] for r in R])))
    json.dump(dict(summary=out,per_instance=dict(seeds=seeds,Z=[r['Z'] for r in R],A=[r['A'] for r in R],C=[r['C'] for r in R],ysq=[r['ysq'] for r in R],Crad=[r['Crad'] for r in R],npart=[r['npart'] for r in R],gradnorm=[r['gn'] for r in R])),
              open('closure_d%d_a%+.1f.json'%(d,alpha),'w'))
    print(json.dumps(out))
