"""Finite-difference check of the resummed row Hessian identity
D_i^2 V[A,A] = -<w_i,A>^2/(lambda+q_i) + y_i^2 J_{-i}[A,A],
w_i = X - y_i (J_{-i} bhat_i)_X, q_i=<bhat_i,J_{-i} bhat_i>, bhat_i=(B_i,1),
for V=max_{TrX=d,z} smin_beta(X)-(mu/2)||X-I||^2-(1/2lam)sum_j(<B_j,X>+z)^2."""
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(3)
d, m, beta, mu, lam = 3, 4, 3.0, 0.3, 0.7
def onb0(d):
    Bs=[]
    for i in range(d):
        for j in range(i,d):
            E=np.zeros((d,d))
            if i==j: E[i,i]=1
            else: E[i,j]=E[j,i]=1/np.sqrt(2)
            Bs.append(E.reshape(-1))
    Bs=np.array(Bs); I=np.eye(d).reshape(-1)/np.sqrt(d)
    P=Bs-np.outer(Bs@I,I); _,_,Vt=np.linalg.svd(P,full_matrices=False)
    return Vt[:len(Bs)-1].reshape(-1,d,d)
E0=onb0(d); n=len(E0)
def smin(X):
    w,V=np.linalg.eigh(X); a=-beta*w; am=a.max(); e=np.exp(a-am); Z=e.sum()
    return -(am+np.log(Z))/beta, (V*(e/Z))@V.T
def negF(v, rows):
    y, z = v[:n], v[n]
    X=np.eye(d)+np.tensordot(y,E0,1)
    s,g=smin(X)
    r=np.array([np.sum(B*X) for B in rows])+z
    val=s-0.5*mu*np.sum((X-np.eye(d))**2)-np.sum(r**2)/(2*lam)
    G=g-mu*(X-np.eye(d))-sum(ri*B for ri,B in zip(r,rows))/lam
    gy=np.einsum('kab,ab->k',E0,G); gz=-np.sum(r)/lam
    return -val, -np.concatenate([gy,[gz]])
def solve(rows, v0=None):
    v0=np.zeros(n+1) if v0 is None else v0
    res=minimize(negF,v0,args=(rows,),jac=True,method='BFGS',options={'gtol':1e-13,'maxiter':50000})
    return -res.fun,res.x
rows=[(lambda Z:(Z+Z.T)/2)(rng.standard_normal((d,d))) for _ in range(m)]
V0,v=solve(rows)
X=np.eye(d)+np.tensordot(v[:n],E0,1); z=v[n]
i=0; B=rows[i]; y_i=(np.sum(B*X)+z)/lam
# Hessian of -F_{-i} at (X,z)
rest=rows[1:]
def grad_rest(vv): return negF(vv,rest)[1]
h=1e-6; H=np.zeros((n+1,n+1))
for k in range(n+1):
    e=np.zeros(n+1); e[k]=h; H[:,k]=(grad_rest(v+e)-grad_rest(v-e))/(2*h)
H=(H+H.T)/2; J=np.linalg.inv(H)
bhat=np.concatenate([np.einsum('kab,ab->k',E0,B),[1.0]])
q=bhat@J@bhat
Jb=J@bhat
wX=X - y_i*np.tensordot(Jb[:n],E0,1)   # traceless correction only (trace fixed)
out=[]
for t in range(3):
    A=(lambda Z:(Z+Z.T)/2)(rng.standard_normal((d,d)))
    eps=1e-3
    Vp,_=solve([B+eps*A]+rest,v); Vm,_=solve([B-eps*A]+rest,v)
    fd=(Vp-2*V0+Vm)/eps**2
    Aext=np.concatenate([np.einsum('kab,ab->k',E0,A),[0.0]])
    formula=-np.sum(wX*A)**2/(lam+q)+y_i**2*(Aext@J@Aext)
    out.append((fd,formula))
    print('finite-difference %.6f   formula %.6f'%(fd,formula))
