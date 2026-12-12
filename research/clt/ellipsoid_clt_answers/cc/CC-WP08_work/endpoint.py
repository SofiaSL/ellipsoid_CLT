"""CC-WP08: regularized actual-endpoint value V and its exact Gaussian OU/Stein fields.
V = max_{Tr X=d, z} s_beta(X) - (mu/2)||X-I||_F^2 - (1/(2 lam)) sum_i (<Q_i,X>+z)^2,
Q_i=(g_i g_i^T - I)/sqrt(2), s_beta(X)=-(1/beta) log Tr exp(-beta X).
Fields (handoff analytic_core.endpoint_stein):
  y_i=r_i/lam, r_i=<Q_i,X>+z, sum y_i=0, D_iV=-y_i X,
  T_i:D_i^2V = -[(1-1/m)-ell_i] z_i/lam + (2 r_i/lam^2)<J bt_i, v_i> + (r_i^2/lam^2) Tr[J P0 T_i P0],
  A = kappa d [sum_i T_i:D_i^2 V + lam ||y||^2],  C = (kappa d)^2 sum_i y_i^2 g_i^T X^2 g_i.
"""
import numpy as np
KAPPA=16/(9*np.pi**2)

def h0_basis(d):
    """Frobenius-orthonormal basis of traceless symmetric matrices, shape (p-1,d,d)."""
    B=[]
    for i in range(d):
        for j in range(i+1,d):
            E=np.zeros((d,d)); E[i,j]=E[j,i]=1/np.sqrt(2); B.append(E)
    # traceless diagonal: Helmert
    for k in range(1,d):
        D=np.zeros(d); D[:k]=1; D[k]=-k; D/=np.linalg.norm(D); B.append(np.diag(D))
    return np.array(B)

class Endpoint:
    def __init__(self,G,beta,mu,lam):
        self.G=G; m,d=G.shape; self.m=m; self.d=d
        self.beta=beta; self.mu=mu; self.lam=lam
        self.Bas=h0_basis(d)                      # (p-1,d,d)
        self.Q=(np.einsum('ia,ib->iab',G,G)-np.eye(d))/np.sqrt(2)
        self.b=np.einsum('iab,kab->ik',self.Q,self.Bas)   # coords of P0 Q_i in H0 basis
        self.q0=np.einsum('iab,ab->i',self.Q,np.eye(d))    # <Q_i,I>
    def mat(self,xc): return np.eye(self.d)+np.einsum('k,kab->ab',xc,self.Bas)
    def spectral(self,X):
        lamv,U=np.linalg.eigh(X); bt=self.beta
        w=np.exp(-bt*(lamv-lamv.min())); Zs=w.sum(); rho=w/Zs
        s=lamv.min()-np.log(Zs)/bt
        return s,lamv,U,rho
    def negHess_s(self,lamv,U,rho):
        """matrix of -D^2 s_beta on H0 in the basis."""
        bt=self.beta; d=self.d
        f=rho  # f(l)/Z normalized
        L1=lamv[:,None]-lamv[None,:]
        with np.errstate(divide='ignore',invalid='ignore'):
            Wd=(f[:,None]-f[None,:])/L1
        dg=-bt*f
        Wd[np.abs(L1)<1e-12]=np.broadcast_to(dg[:,None],(d,d))[np.abs(L1)<1e-12]
        W=-Wd   # >=0
        Bt=np.einsum('ab,kbc,cd->kad',U.T,self.Bas,U)   # basis in eigen-coords
        dia=np.einsum('kaa->ka',Bt)
        K=np.einsum('kab,ab,lab->kl',Bt,W,Bt) - bt*np.outer(dia@rho,dia@rho)
        return K
    def objective(self,xc,z):
        X=self.mat(xc); s,_,_,_=self.spectral(X)
        r=self.q0+self.b@xc+z
        return s-0.5*self.mu*xc@xc-0.5*(r@r)/self.lam
    def solve(self,xc=None,z=None,tol=1e-14,maxit=200):
        n=self.Bas.shape[0]
        if xc is None: xc=np.zeros(n); z=-self.q0.mean()
        for it in range(maxit):
            X=self.mat(xc); s,lamv,U,rho=self.spectral(X)
            rhoM=(U*rho)@U.T
            r=self.q0+self.b@xc+z
            gx=np.einsum('kab,ab->k',self.Bas,rhoM)-self.mu*xc-self.b.T@r/self.lam
            gz=-r.sum()/self.lam
            K=self.negHess_s(lamv,U,rho)
            Hxx=K+self.mu*np.eye(n)+self.b.T@self.b/self.lam
            Hxz=self.b.sum(0)/self.lam; Hzz=self.m/self.lam
            H=np.block([[Hxx,Hxz[:,None]],[Hxz[None,:],np.array([[Hzz]])]])
            g=np.concatenate([gx,[gz]])
            step=np.linalg.solve(H,g)
            # damped Newton (maximization of concave objective)
            f0=self.objective(xc,z); t=1.0
            while t>1e-12:
                xn=xc+t*step[:-1]; zn=z+t*step[-1]
                if self.objective(xn,zn)>=f0-1e-15*abs(f0): break
                t*=0.5
            xc,z=xn,zn
            if np.linalg.norm(g)<tol and t==1.0: break
        self.xc=xc; self.z=z; self.V=self.objective(xc,z); self.gradnorm=np.linalg.norm(g); self.iters=it
        return self.V
    def fields(self):
        d,m,lam=self.d,self.m,self.lam
        xc,z=self.xc,self.z; X=self.mat(xc); s,lamv,U,rho=self.spectral(X)
        r=self.q0+self.b@xc+z; y=r/lam
        K=self.negHess_s(lamv,U,rho); n=K.shape[0]
        bt=self.b-self.b.mean(0)
        J=np.linalg.inv(K+self.mu*np.eye(n)+bt.T@bt/lam)
        zi=np.einsum('ia,ab,ib->i',self.G,X@X,self.G)
        Mv=np.einsum('ia,ib,bc->iac',self.G,self.G,X); Vm=(Mv+Mv.transpose(0,2,1))/2
        vi=np.einsum('iab,kab->ik',Vm,self.Bas)           # P0 v_i coords
        ell=np.einsum('ik,kl,il->i',bt,J,bt)/lam
        # Tr[J P0 T_i P0]: T_i as operator on Sym with <A,T_i C>=g^T(A o C)g ; matrix in H0 basis
        Gb=np.einsum('kab,ib->kia',self.Bas,self.G)        # (B_k g_i)
        Ti=np.einsum('kia,lia->ikl',Gb,Gb)                 # g^T B_k B_l g  (symmetrized automatically in trace with sym J)
        trJT=np.einsum('kl,ikl->i',J,Ti)
        cross=np.einsum('ik,kl,il->i',bt,J,vi)
        TD2=-((1-1/m)-ell)*zi/lam+2*r*cross/lam**2+r**2*trJT/lam**2
        Zv=KAPPA*d*self.V
        A=KAPPA*d*(TD2.sum()+lam*(y@y))
        C=(KAPPA*d)**2*np.sum(y**2*zi)
        tau_proxy=lamv.min()
        return dict(Z=Zv,A=A,C=C,y=y,X=X,ysq=y@y,TD2=TD2,ell=ell,sumy=y.sum(),lmin=tau_proxy,
                    Jop=np.linalg.norm(J,2))
def V_of_G(G,beta,mu,lam,warm=None):
    E=Endpoint(G,beta,mu,lam)
    if warm is not None: E.solve(warm.xc.copy(),warm.z)
    else: E.solve()
    return E
