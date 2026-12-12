import numpy as np
rng=np.random.default_rng(11)
def build(d,gamma=0.6):
    m=int(gamma*d*d/2)
    v=rng.normal(size=(m,d))/np.sqrt(d)
    G=(v@v.T)**2
    b=np.sum(v**2,axis=1)
    cM=np.linalg.solve(G,b)
    M=np.eye(d)-(v.T*cM)@v
    return v,G,cM,M
def N_of(v,G,u):
    a=(v@u)**2
    cN=np.linalg.solve(G,a)
    return np.outer(u,u)-(v.T*cN)@v, cN
for d in [16,24,32,48,64]:
    v,G,cM,M=build(d)
    m=v.shape[0]
    ev,V=np.linalg.eigh(M)
    us={"rand":None,"e1":np.eye(d)[0],"topM":V[:,-1],"botM":V[:,0]}
    res=[]
    for name in ["rand","e1","topM","botM"]:
        u=us[name]
        if u is None:
            u=rng.normal(size=d); u/=np.linalg.norm(u)
        N,cN=N_of(v,G,u)
        c=u@N@u
        P=np.eye(d)-np.outer(u,u)
        B=P@N@P; w=P@N@u
        opB=np.abs(np.linalg.eigvalsh(B)).max()
        mx=np.max((v@u)**2)*d/np.log(d)
        Nv=np.sum((v@N.T)**2,axis=1)
        res.append((name,round(c,3),round(opB*np.sqrt(d),2),round(np.linalg.norm(w)*np.sqrt(d),2),round(mx,2),round(np.max(Nv)*d,2),round(np.linalg.norm(cN),2)))
    print(d,"opM*sqrtd",round(np.abs(ev).max()*np.sqrt(d),2),res,flush=True)
