"""Monte Carlo checks with batch standard errors (d=3): Delta kappa_4, Delta kappa_6 of eps(q_B+a0) vs eps(h+a0),
and ROOT_C07 R_cav, S_cav."""
import os
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
rng = np.random.default_rng(12345)
d = 3; s2 = np.sqrt(2)
B = np.array([[0.6,0.2,0.0],[0.2,-0.3,0.1],[0.0,0.1,0.4]]); a0 = 0.5
lam = np.linalg.eigvalsh(B); T = lambda r: (lam**r).sum(); h2 = T(2)
r2m = h2 + a0**2; r4 = 3*h2**2 + 6*a0**2*h2 + a0**4; r6 = 15*h2**3 + 45*h2**2*a0**2 + 15*h2*a0**4 + a0**6
k4r = r4 - 3*r2m**2; k6r = r6 - 15*r4*r2m + 30*r2m**3
nb, nper = 40, 2*10**6
k4s, k6s = [], []
for _ in range(nb):
    g = rng.standard_normal((nper, d))
    q = (np.einsum('ia,ab,ib->i', g, B, g) - np.trace(B))/s2
    x = rng.choice([-1.0, 1.0], size=nper)*(q + a0)
    m2, m4, m6 = (x**2).mean(), (x**4).mean(), (x**6).mean()
    k4s.append(m4 - 3*m2**2 - k4r); k6s.append(m6 - 15*m4*m2 + 30*m2**3 - k6r)
f4 = 12*T(4) + 8*s2*a0*T(3); f6 = 480*T(6) + 288*s2*a0*T(5) - 80*s2*a0**3*T(3) + 80*T(3)**2
se = lambda v: np.std(v, ddof=1)/np.sqrt(len(v))
print(f"Delta k4: MC {np.mean(k4s):.4f} +- {se(k4s):.4f}  formula {f4:.4f}")
print(f"Delta k6: MC {np.mean(k6s):.3f} +- {se(k6s):.3f}  formula {f6:.3f}")
# ROOT_C07
X = rng.standard_normal((d,d)); X = (X+X.T)/2 + np.eye(d)
basis = []
for i in range(d):
    for j in range(i, d):
        E = np.zeros((d,d))
        if i == j: E[i,i] = 1
        else: E[i,j] = E[j,i] = 1/s2
        basis.append(E)
basis = np.array(basis); Iv = np.eye(d)/np.sqrt(d)
B0 = basis - np.einsum('kab,ab->k', basis, Iv)[:,None,None]*Iv[None]
_, _, Vt = np.linalg.svd(B0.reshape(len(basis), -1), full_matrices=False)
Ej = Vt[:len(basis)-1].reshape(-1, d, d); nbas = Ej.shape[0]
A = rng.standard_normal((nbas, nbas)); Mm = A @ A.T/nbas + 0.3*np.eye(nbas)
bco = 0.3*rng.standard_normal(nbas); tt = 0.4
def batch(sampler, n):
    F = sampler(n); r = np.einsum('iab,ab->i', F, X) - tt
    u = np.einsum('iab,jab->ij', F, Ej) - bco[None]
    return (r**4).mean(), (r**2*np.einsum('ij,jk,ik->i', u, Mm, u)).mean()
def sQ(n):
    g = rng.standard_normal((n, d)); return (np.einsum('ia,ib->iab', g, g) - np.eye(d))/s2
def sG(n):
    Z = rng.standard_normal((n, d, d)); return (Z + np.swapaxes(Z,1,2))/2
Rs, Ss = [], []
for _ in range(nb):
    a = batch(sQ, nper//2); b = batch(sG, nper//2)
    Rs.append(a[0]-b[0]); Ss.append(a[1]-b[1])
Mb = np.einsum('jk,k,jab->ab', Mm, bco, Ej); X2 = X@X
t1 = sum(Mm[j,k]*(8*np.trace(X2@Ej[j]@Ej[k]) + 4*np.trace(X@Ej[j]@X@Ej[k])) for j in range(nbas) for k in range(nbas))
t3 = sum(Mm[j,k]*np.trace(X@Ej[j]@Ej[k]) for j in range(nbas) for k in range(nbas))
Rf = 12*np.trace(np.linalg.matrix_power(X,4)) - 8*s2*tt*np.trace(np.linalg.matrix_power(X,3))
Sf = t1 - 4*s2*np.trace(X2@Mb) - 4*s2*tt*t3
print(f"R_cav: MC {np.mean(Rs):.3f} +- {se(Rs):.3f}  formula {Rf:.3f}")
print(f"S_cav: MC {np.mean(Ss):.3f} +- {se(Ss):.3f}  formula {Sf:.3f}")
