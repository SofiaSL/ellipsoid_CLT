import numpy as np, cvxpy as cp
from solve_util import robust_solve
from margin import sym_basis
class TraceMarginRows:
    """tau = max{lambda_min X : Tr X = d, <R_i,X> = kappa*c_i for all i} for general symmetric rows R_i.
       Returns tau, kappa, grad_c tau (via duals)."""
    def __init__(self,R):
        m,d,_=R.shape; idx=sym_basis(d); self.d=d
        A=np.array([[ (1 if i==j else 2)*Ri[i,j] for (i,j) in idx] for Ri in R])
        self.x=cp.Variable(len(idx)); self.t=cp.Variable(); self.k=cp.Variable()
        self.c=cp.Parameter(m)
        E=np.zeros((len(idx),d*d))
        for k,(i,j) in enumerate(idx):
            E[k,i*d+j]=1; E[k,j*d+i]=1
        X=cp.reshape(E.T@self.x,(d,d),order='C')
        tr=np.array([1.0 if i==j else 0 for (i,j) in idx])
        self.eq=A@self.x-self.k*self.c==0
        self.prob=cp.Problem(cp.Maximize(self.t),[self.eq, tr@self.x==d, X-self.t*np.eye(d)>>0])
    def __call__(self,c):
        self.c.value=c
        self.status=robust_solve(self.prob)
        if self.status=='fail' or self.t.value is None or self.eq.dual_value is None: return None,None,None
        lam=np.asarray(self.eq.dual_value).ravel()
        # Lagrangian t + lam.(A x - k c): d value/d c_i = -k*lam_i (sign fixed below by Euler/FD test)
        return self.t.value, self.k.value, -self.k.value*lam
if __name__=='__main__':
    from margin import sample_u, sample_c
    rng=np.random.default_rng(3); d=10; m=round(d*(d+1)/4)
    U=sample_u(rng,m,d); R=np.einsum('ia,ib->iab',U,U); T=TraceMarginRows(R); c=sample_c(rng,m,d)
    t,k,g=T(c); print('tau',t,'kappa',k,'c.grad (Euler deg0 ->0)',c@g,' sum grad',g.sum(),' kappa(1-tau)',k*(1-t))
    h=1e-5
    for i in range(3):
        e=np.zeros(m); e[i]=h; print('fd',(T(c+e)[0]-T(c-e)[0])/(2*h), g[i])
    # Haar rows
    Z=rng.standard_normal((m,d,d)); G=(Z+Z.transpose(0,2,1))/2
    TH=TraceMarginRows(G); t,k,g=TH(np.ones(m)); print('Haar tau',t,'kappa',k)
class HaarMargin:
    """Haar/Gaussian rows G_i = t_i I/sqrt(d) + G0_i. tau_H = max{lambda_min X: Tr X=d, <G_i,X>=kappa}.
       With Tr X=d: <G_i,X> = <G0_i,X> + sqrt(d) t_i, so t enters as a parameter."""
    def __init__(self,G0):
        m,d,_=G0.shape; idx=sym_basis(d); self.d=d
        A=np.array([[ (1 if i==j else 2)*Ri[i,j] for (i,j) in idx] for Ri in G0])
        self.x=cp.Variable(len(idx)); self.t=cp.Variable(); self.k=cp.Variable(); self.tp=cp.Parameter(m)
        E=np.zeros((len(idx),d*d))
        for k,(i,j) in enumerate(idx):
            E[k,i*d+j]=1; E[k,j*d+i]=1
        X=cp.reshape(E.T@self.x,(d,d),order='C')
        tr=np.array([1.0 if i==j else 0 for (i,j) in idx])
        self.prob=cp.Problem(cp.Maximize(self.t),[A@self.x+np.sqrt(d)*self.tp-self.k==0, tr@self.x==d, X-self.t*np.eye(d)>>0])
    def __call__(self,t):
        self.tp.value=t; self.status=robust_solve(self.prob); return None if self.status=='fail' else self.t.value
