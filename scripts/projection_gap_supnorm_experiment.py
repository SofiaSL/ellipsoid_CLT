import numpy as np
rng=np.random.default_rng(21)
def run(d,gamma=0.6,nu=6):
    m=int(gamma*d*d/2)
    v=rng.normal(size=(m,d))/np.sqrt(d)
    G=(v@v.T)**2
    b=np.sum(v**2,axis=1)
    Gi=np.linalg.inv(G)
    cM=Gi@b
    M=np.eye(d)-(v.T*cM)@v
    S=v.T@v
    Sop=np.linalg.eigvalsh(S)[-1]
    FM2=np.sum(M**2)
    out=[]
    ev,V=np.linalg.eigh(M)
    dirs=[V[:,-1],V[:,0]]+[ (lambda x:x/np.linalg.norm(x))(rng.normal(size=d)) for _ in range(nu)]
    # adversarial-ish: normalized sample vectors (uu^T in span) and mixtures
    r0=v[0]/np.linalg.norm(v[0]); x=rng.normal(size=d); x-=x@r0*r0; x/=np.linalg.norm(x)
    dirs+= [r0,(r0+x)/np.sqrt(2)]
    best=0; bestN=0
    for u in dirs:
        a=(v@u)**2
        cN=Gi@a
        N=np.outer(u,u)-(v.T*cN)@v
        FN2=np.sum(N**2)
        bound=8*Sop*(np.max(np.abs(cM))**2*FN2+np.max(np.abs(cN))**2*FM2)
        Lt=-2*(cM[:,None]*(v@N.T)+cN[:,None]*(v@M.T))
        best=max(best,bound*d); bestN=max(bestN,np.max(np.abs(cN))*d)
        out.append((np.sum(Lt**2)*d,bound*d))
    return dict(d=d,Sop_over_d=round(Sop/d,3),cM_inf_d=round(np.max(np.abs(cM))*d,2),cN_inf_d_max=round(bestN,2),FM2=round(FM2,2),
      trueL2d_max=round(max(o[0] for o in out),1),bound_d_max=round(best,1))
for d in [16,24,32,48,64]:
    print(run(d),flush=True)
