import numpy as np
rng=np.random.default_rng(3)
def run(d,gamma=0.6):
    m=int(gamma*d*d/2)
    v=rng.normal(size=(m,d))/np.sqrt(d)
    P=v@v.T
    G=P**2
    b=np.sum(v**2,axis=1)
    c=np.linalg.solve(G,b)
    c0=(d/m)*np.ones(m)
    r=G@c0-b
    # offdiag gram: G minus diagonal-gram Y Y^T
    Y=v**2
    Go=G-Y@Y.T
    evG=np.linalg.eigvalsh(G)
    evGo=np.linalg.eigvalsh(Go)
    S=v.T@v
    Delta=S-(m/d)*np.eye(d)
    q=np.einsum('ri,ij,rj->r',v,Delta,v)
    YtY=Y.T@Y
    ev=np.linalg.eigvalsh(YtY)
    return dict(d=d,m=m,normc=np.linalg.norm(c),normc0=np.linalg.norm(c0),normr=np.linalg.norm(r),
                Ginv=1/evG[0],Gtop=evG[-1],Gsecond=evG[-2],Go_min=evGo[0],Go_max=evGo[-1],
                DeltaF2_over_m=np.linalg.norm(Delta)**2/m, sumq2_over_m=np.sum(q**2)/m,
                YtY_top=ev[-1],YtY_second=ev[-2],md=m/d)
for d in [16,24,32,48,64]:
    o=run(d)
    print({k:(round(float(x),3) if not isinstance(x,int) else x) for k,x in o.items()},flush=True)
