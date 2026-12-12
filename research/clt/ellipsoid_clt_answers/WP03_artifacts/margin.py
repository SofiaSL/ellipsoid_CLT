import numpy as np, cvxpy as cp
from solve_util import robust_solve
def sym_basis(d):
    idx=[(i,j) for i in range(d) for j in range(i,d)]
    return idx
class PolarMargin:
    """phi_u(c)=max{lambda_min X : u_i^T X u_i = c_i}; returns value and dual y (grad)."""
    def __init__(self,U):
        m,d=U.shape; self.d=d; self.m=m
        idx=sym_basis(d)
        # x = upper-tri coords; u^T X u = sum_{i<=j} w_ij x_ij u_i u_j, w=1 diag, 2 offdiag
        A=np.array([[ (1 if i==j else 2)*u[i]*u[j] for (i,j) in idx] for u in U])
        self.x=cp.Variable(len(idx)); self.t=cp.Variable()
        self.c=cp.Parameter(m)
        E=np.zeros((len(idx),d*d))
        for k,(i,j) in enumerate(idx):
            E[k,i*d+j]=1; E[k,j*d+i]=1
        Xvec=E.T@self.x
        X=cp.reshape(Xvec,(d,d),order='C')
        self.eq=A@self.x==self.c
        cons=[self.eq, X-self.t*np.eye(d)>>0]
        self.prob=cp.Problem(cp.Maximize(self.t),cons)
    def __call__(self,c):
        self.c.value=c
        self.status=robust_solve(self.prob)
        if self.status=='fail' or self.t.value is None or self.eq.dual_value is None: return None,None
        y=-np.asarray(self.eq.dual_value).ravel()
        if abs(y.sum()-1)>1e-3: y=-y
        return self.t.value, y
class TraceMargin:
    """tau_tr = max{lambda_min X: Tr X=d, U(X)=kappa*c for some kappa} (equal-measurement contrasts of v_i)."""
    def __init__(self,U):
        m,d=U.shape; idx=sym_basis(d)
        A=np.array([[ (1 if i==j else 2)*u[i]*u[j] for (i,j) in idx] for u in U])
        self.x=cp.Variable(len(idx)); self.t=cp.Variable(); self.k=cp.Variable()
        self.c=cp.Parameter(m)
        E=np.zeros((len(idx),d*d))
        for k,(i,j) in enumerate(idx):
            E[k,i*d+j]=1; E[k,j*d+i]=1
        X=cp.reshape(E.T@self.x,(d,d),order='C')
        tr=np.array([1.0 if i==j else 0 for (i,j) in idx])
        cons=[A@self.x==self.k*self.c, tr@self.x==d, X-self.t*np.eye(d)>>0]
        self.prob=cp.Problem(cp.Maximize(self.t),cons)
    def __call__(self,c):
        self.c.value=c
        self.status=robust_solve(self.prob)
        return self.t.value
def sample_u(rng,m,d):
    G=rng.standard_normal((m,d)); return G/np.linalg.norm(G,axis=1,keepdims=True)
def sample_c(rng,m,d):
    return (d-2)/rng.chisquare(d,size=m)
if __name__=='__main__':
    rng=np.random.default_rng(1); d=8; m=round(d*(d+1)/4)
    U=sample_u(rng,m,d); P=PolarMargin(U); c=sample_c(rng,m,d)
    t,y=P(c); print('phi',t,'sum y',y.sum(),'c.y',c@y)
    Z=sum(yi*np.outer(u,u) for yi,u in zip(y,U)); print('eig Z',np.linalg.eigvalsh(Z).round(4))
    h=1e-5; e=np.zeros(m); 
    for i in range(3):
        e[:]=0;e[i]=h; print('fd grad',(P(c+e)[0]-P(c-e)[0])/(2*h), y[i])
    T=TraceMargin(U); print('tau_tr',T(c),' phi*beta',t*d/(d-2))
    # gauge check: original v-points: v=r u with r^2=1/b=1/(beta c)
    import time; t0=time.time()
    for _ in range(20): P(sample_c(rng,m,d))
    print('time/solve',(time.time()-t0)/20)
