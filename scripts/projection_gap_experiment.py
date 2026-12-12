import numpy as np, sys
rng=np.random.default_rng(1)
def trial(d,gamma):
    m=int(gamma*d*d/2)
    v=rng.normal(size=(m,d))/np.sqrt(d)
    # symmetric basis: vec of upper triangle with sqrt2 off-diag so Frobenius inner = Euclid
    iu=np.triu_indices(d)
    w=np.where(iu[0]==iu[1],1.0,np.sqrt(2.0))
    X=(v[:,iu[0]]*v[:,iu[1]])*w        # m x D rows = coords of v v^T
    b=np.eye(d)[iu]*w                  # coords of I
    # projection of b onto span of rows of X
    coef,res,rk,sv=np.linalg.lstsq(X.T,b,rcond=None)
    r=b-X.T@coef
    M=np.zeros((d,d)); M[iu]=r/w; M=M+M.T-np.diag(np.diag(M))
    ev=np.linalg.eigvalsh(M)
    return np.abs(ev).max(), np.linalg.norm(r)
for d in [8,12,16,24,32,40,56]:
    out=[trial(d,0.6) for _ in range(6)]
    op=np.mean([o[0] for o in out]); fr=np.mean([o[1] for o in out])
    print(d, "op",round(op,4),"frob",round(fr,4),"op*sqrt(d)",round(op*np.sqrt(d),3),"op*d",round(op*d,3),flush=True)
