import numpy as np
rng=np.random.default_rng(5)
def setup(d,gamma=0.6):
    m=int(gamma*d*d/2)
    v=rng.normal(size=(m,d))/np.sqrt(d)
    return v
def f_and_parts(v,u):
    m,d=v.shape
    P=v@v.T; G=P**2
    a=(v@u)**2; b=np.sum(v**2,axis=1)
    cM=np.linalg.solve(G,b); cN=np.linalg.solve(G,a)
    f=1.0-a@cM          # |u|^2=1
    # M and N matrices
    S_M=(v.T*cM)@v      # Pi I = sum cM_r v v^T
    S_N=(v.T*cN)@v
    M=np.eye(d)-S_M; N=np.outer(u,u)-S_N
    return f,cM,cN,M,N
for d in [16,24,32,40]:
    v=setup(d); m=v.shape[0]
    u=rng.normal(size=d); u/=np.linalg.norm(u)
    f,cM,cN,M,N=f_and_parts(v,u)
    # analytic gradient
    grad=-2*(cM[:,None]*(v@N.T)+cN[:,None]*(v@M.T))
    # finite difference check on a few coordinates
    err=0
    for _ in range(5):
        r=rng.integers(m); a=rng.integers(d); h=1e-6
        v2=v.copy(); v2[r,a]+=h
        f2=f_and_parts(v2,u)[0]
        err=max(err,abs((f2-f)/h-grad[r,a]))
    L2=np.sum(grad**2)
    t1=np.sum((cM**2)*np.sum((v@N.T)**2,axis=1))*4
    t2=np.sum((cN**2)*np.sum((v@M.T)**2,axis=1))*4
    print(f"d={d} fd_err={err:.2e} L2={L2:.4f} L2*d={L2*d:.3f} term_cM_N*d={t1*d:.3f} term_cN_M*d={t2*d:.3f} |cM|={np.linalg.norm(cM):.2f} |cN|={np.linalg.norm(cN):.2f} maxNv2*d={np.max(np.sum((v@N.T)**2,axis=1))*d:.2f} maxMv2*d={np.max(np.sum((v@M.T)**2,axis=1))*d:.2f} opN={np.abs(np.linalg.eigvalsh(N)).max():.3f}",flush=True)
