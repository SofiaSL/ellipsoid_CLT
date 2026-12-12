import numpy as np, json, sys
from endpoint import Endpoint, KAPPA
def check(d,m,seed,beta,mu,lam,h=2e-4):
    rng=np.random.default_rng(seed); G=rng.standard_normal((m,d))
    E=Endpoint(G,beta,mu,lam); E.solve(); F=E.fields(); V0=E.V
    def Vg(G2):
        E2=Endpoint(G2,beta,mu,lam); E2.solve(E.xc.copy(),E.z); return E2.V
    # gradient check (row 0) and full Laplacian / generator
    grad=np.zeros((m,d)); lap=0.0
    for i in range(m):
        for k in range(d):
            Gp=G.copy(); Gp[i,k]+=h; Gm=G.copy(); Gm[i,k]-=h
            vp,vm=Vg(Gp),Vg(Gm); grad[i,k]=(vp-vm)/(2*h); lap+=(vp-2*V0+vm)/h**2
    grad_pred=-np.sqrt(2)*F['y'][:,None]*(G@F['X'])
    LV_fd=0.5*lap-0.5*np.sum(G*grad)
    LV_formula=F['A']/(KAPPA*d)
    Gam_fd=0.5*np.sum(grad**2)            # carre du champ of OU/2: |grad|^2/2
    Gam_formula=F['C']/(KAPPA*d)**2
    # scaling identity sum_i <Q_i,D_iV> = -lam||y||^2 ; via g: sum g.grad = 2 sum<Q,DV>+sqrt2 sum Tr DV
    return dict(d=d,m=m,seed=seed,beta=beta,mu=mu,lam=lam,h=h,gradnorm_kkt=float(E.gradnorm),sum_y=float(F['sumy']),
        grad_rel_err=float(np.linalg.norm(grad-grad_pred)/np.linalg.norm(grad_pred)),
        LV_fd=float(LV_fd),LV_formula=float(LV_formula),LV_rel_err=float(abs(LV_fd-LV_formula)/max(1e-12,abs(LV_formula))),
        Gamma_fd=float(Gam_fd),Gamma_formula=float(Gam_formula),Gamma_rel_err=float(abs(Gam_fd-Gam_formula)/Gam_formula),
        drift_TD2_sum=float(F['TD2'].sum()),lam_ysq=float(lam*F['ysq']))
out=[]
for (d,m,seed,beta,mu,lam) in [(4,5,1,16,4**-5,1.0),(4,5,2,4.0,0.01,1.0),(5,7,3,25,5**-5,1.0),(5,8,4,5.0,0.05,0.5),(6,10,5,36,6**-5,1.0)]:
    r=check(d,m,seed,beta,mu,lam); out.append(r); print(json.dumps(r))
json.dump(out,open('fdcheck_results.json','w'),indent=1)
