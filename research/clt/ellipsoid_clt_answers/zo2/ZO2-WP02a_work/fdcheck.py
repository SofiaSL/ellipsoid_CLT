import numpy as np, ellcore as ec, qpath as q
rng=np.random.default_rng(5); out=[]
for d in [3,5]:
    cd=ec.Coords(d); A=rng.normal(size=(d,d)); X=(A+A.T)/20; x=cd.svec(X)
    for eta in [0.3,1.0]:
        E=rng.normal(size=cd.p); h=1e-6
        v,g,H,p=q.meta_parts(cd,x,eta)
        fd=(q.meta_parts(cd,x+h*E,eta)[1]-q.meta_parts(cd,x-h*E,eta)[1])/(2*h)
        fv=(q.meta_parts(cd,x+h*E,eta)[0]-q.meta_parts(cd,x-h*E,eta)[0])/(2*h)
        out.append(dict(d=d,eta=eta,hess_err=float(np.linalg.norm(H@E-fd)),grad_err=float(abs(g@E-fv)),active=int((p>0).sum())))
print(out)
