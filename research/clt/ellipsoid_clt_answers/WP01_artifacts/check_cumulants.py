"""Exact (sympy series) and Monte Carlo checks of ROOT_C02, ROOT_C03 and the sixth-order formula
Delta kappa_6 = 480 TrB^6 + 288 sqrt2 a0 TrB^5 - 80 sqrt2 a0^3 TrB^3 + 80 (TrB^3)^2   (direction (B,a0)),
and of ROOT_C07 R_cav, S_cav by Monte Carlo."""
import os
for v in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS']: os.environ[v]='4'
import numpy as np, sympy as sp
def mom_from_cum(k, upto):
    # moments m_n from cumulants k[1..] via recursion m_n = sum_{j=1}^n C(n-1,j-1) k_j m_{n-j}
    m = [sp.Integer(1)]
    for n in range(1, upto+1):
        m.append(sp.expand(sum(sp.binomial(n-1, j-1)*k[j]*m[n-j] for j in range(1, n+1))))
    return m
def cum_from_mom(m, upto):
    k = [0]*(upto+1)
    for n in range(1, upto+1):
        k[n] = sp.expand(m[n] - sum(sp.binomial(n-1, j-1)*k[j]*m[n-j] for j in range(1, n)))
    return k
def exact_check(lams, a0, upto=8):
    """Independent route: cumulants of q -> moments of q+a0 -> moments of eps(q+a0) (odd vanish) -> cumulants."""
    lams = [sp.Rational(l) for l in lams]; a0 = sp.Rational(a0)
    T = lambda r: sum(l**r for l in lams)
    kq = [0] + [2**sp.Rational(r-2, 2)*sp.factorial(r-1)*T(r) for r in range(1, upto+1)]
    kq[1] = 0
    kh = [0, 0, T(2)] + [0]*(upto-2)
    def signed_cums(k):
        ks = list(k); ks[1] = a0          # q + a0
        m = mom_from_cum(ks, upto)
        ms = [m[n] if n % 2 == 0 else 0 for n in range(upto+1)]
        return cum_from_mom(ms, upto)
    ca, cr = signed_cums(kq), signed_cums(kh)
    diff = [sp.nsimplify(sp.simplify(ca[n]-cr[n])) for n in range(upto+1)]
    r2 = sp.sqrt(2)
    f4 = 12*T(4) + 8*r2*a0*T(3)
    f6 = 480*T(6) + 288*r2*a0*T(5) - 80*r2*a0**3*T(3) + 80*T(3)**2
    # log-cosh route (ROOT_C03) as a second check: series of K_even + logcosh(a0 t + K_odd) - logcosh(a0 t) - T2 t^2/2
    t = sp.symbols('t')
    Kq = sum(kq[r]*t**r/sp.factorial(r) for r in range(2, upto+1))
    Ke = sum(kq[r]*t**r/sp.factorial(r) for r in range(2, upto+1, 2)); Ko = sum(kq[r]*t**r/sp.factorial(r) for r in range(3, upto+1, 2))
    lc = lambda x: sp.series(sp.log(sp.cosh(x)), t, 0, upto+1).removeO()
    ser = sp.expand(Ke + lc(a0*t + Ko) - lc(a0*t) - T(2)*t**2/2)
    c4 = sp.simplify(ser.coeff(t, 4)*24); c6 = sp.simplify(ser.coeff(t, 6)*720)
    return dict(odd_or_low=[diff[n] for n in (1,2,3,5,7)], k4_err=sp.simplify(diff[4]-f4), k6_err=sp.simplify(diff[6]-f6),
                logcosh_k4_err=sp.simplify(c4-f4), logcosh_k6_err=sp.simplify(c6-f6), k8=sp.N(diff[8]))
for lams, a0 in [(['1/2','-1/3','1/5'], '0'), (['1/2','-1/3','1/5'], '3/7'), (['1','2','-1/2','1/3'], '-5/4')]:
    print('lams', lams, 'a0', a0, exact_check(lams, a0), flush=True)

# Monte Carlo: d=3, B fixed, row eps*(q_B + a0) vs eps*(h+a0)
rng = np.random.default_rng(11)
d = 3
B = np.array([[0.6,0.2,0.0],[0.2,-0.3,0.1],[0.0,0.1,0.4]])
a0 = 0.5
lam = np.linalg.eigvalsh(B); T = lambda r: (lam**r).sum()
N = 4*10**7
acc = np.zeros(7)
for _ in range(20):
    g = rng.standard_normal((N//20, d))
    q = (np.einsum('ia,ab,ib->i', g, B, g) - np.trace(B))/np.sqrt(2)
    eps = rng.choice([-1.0,1.0], size=q.size)
    x = eps*(q + a0)
    for k in range(1,7): acc[k] += (x**k).sum()
mom = acc/N
k4 = mom[4] - 3*mom[2]**2
k6 = mom[6] - 15*mom[4]*mom[2] + 30*mom[2]**3
h2 = T(2)
# Gaussian reference moments for eps*(h+a0): E(h+a)^4 = 3h2^2+6a^2h2+a^4, E(h+a)^6 = 15h2^3+45h2^2a^2+15h2a^4+a^6
r4 = 3*h2**2 + 6*a0**2*h2 + a0**4; r2m = h2 + a0**2
r6 = 15*h2**3 + 45*h2**2*a0**2 + 15*h2*a0**4 + a0**6
k4r = r4 - 3*r2m**2; k6r = r6 - 15*r4*r2m + 30*r2m**3
s2 = np.sqrt(2)
print('MC Delta k4', k4-k4r, 'formula', 12*T(4)+8*s2*a0*T(3))
print('MC Delta k6', k6-k6r, 'formula', 480*T(6)+288*s2*a0*T(5)-80*s2*a0**3*T(3)+80*T(3)**2)
print('MC E x^2', mom[2], 'expected', h2 + a0**2, ' E x^3 (should be 0)', mom[3])

# ROOT_C07: R_cav = Delta E r^4, r = <Q,X>-t ; S_cav = Delta E[r^2 <D0,M D0>], D0 = Q0 - b
X = rng.standard_normal((d,d)); X = (X+X.T)/2 + np.eye(d)
# traceless orthonormal basis E_j
basis = []
for i in range(d):
    for j in range(i, d):
        E = np.zeros((d,d))
        if i == j: E[i,i] = 1
        else: E[i,j] = E[j,i] = 1/np.sqrt(2)
        basis.append(E)
basis = np.array(basis)
Iv = np.eye(d)/np.sqrt(d)
coef = np.einsum('kab,ab->k', basis, Iv)
B0 = basis - coef[:,None,None]*Iv[None]
# Gram-Schmidt to get orthonormal traceless basis of dim p-1
Mat = B0.reshape(len(basis), -1)
U_, s_, Vt_ = np.linalg.svd(Mat, full_matrices=False)
Ej = Vt_[:len(basis)-1].reshape(-1, d, d)
nb = Ej.shape[0]
A = rng.standard_normal((nb, nb)); Mm = A @ A.T / nb + np.eye(nb)*0.3
bco = rng.standard_normal(nb)*0.3; bmat = np.einsum('j,jab->ab', bco, Ej)
tt = 0.4
def stats(sampler, n):
    tot4 = 0.0; totS = 0.0; cnt = 0
    for _ in range(20):
        F = sampler(n//20)
        r = (np.einsum('iab,ab->i', F, X)) - tt
        u = np.einsum('iab,jab->ij', F, Ej) - bco[None]
        quad = np.einsum('ij,jk,ik->i', u, Mm, u)
        tot4 += (r**4).sum(); totS += (r**2*quad).sum(); cnt += r.size
    return tot4/cnt, totS/cnt
def sampQ(n):
    g = rng.standard_normal((n, d)); return (np.einsum('ia,ib->iab', g, g) - np.eye(d))/np.sqrt(2)
def sampG(n):
    Z = rng.standard_normal((n, d, d)); return (Z + np.swapaxes(Z,1,2))/2
n = 2*10**7
q4, qS = stats(sampQ, n); g4, gS = stats(sampG, n)
Mb = np.einsum('jk,k,jab->ab', Mm, bco, Ej)
Rf = 12*np.trace(np.linalg.matrix_power(X,4)) - 8*s2*tt*np.trace(np.linalg.matrix_power(X,3))
X2 = X@X
term1 = sum(Mm[j,k]*(8*np.trace(X2@Ej[j]@Ej[k]) + 4*np.trace(X@Ej[j]@X@Ej[k])) for j in range(nb) for k in range(nb))
term3 = sum(Mm[j,k]*np.trace(X@Ej[j]@Ej[k]) for j in range(nb) for k in range(nb))
Sf = term1 - 4*s2*np.trace(X2@Mb) - 4*s2*tt*term3
print('R_cav MC', q4-g4, 'formula', Rf)
print('S_cav MC', qS-gS, 'formula', Sf)
