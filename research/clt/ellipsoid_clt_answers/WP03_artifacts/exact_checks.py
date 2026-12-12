# Exact symbolic checks for WP03 (radial inverse-gamma identities)
import sympy as sp
c,q,d=sp.symbols('c q d',positive=True)
f=sp.Function('f')
# generator L_k = q c^2 d^2 + (1-(1-2kq)c) d ; intertwining (L_k g)' = L_{k+1} g' - (1-2kq) g'
def L(k,g): return q*c**2*sp.diff(g,c,2)+(1-(1-2*k*q)*c)*sp.diff(g,c)
g=f(c)
for k in range(3):
    lhs=sp.diff(L(k,g),c); rhs=L(k+1,sp.diff(g,c))-(1-2*k*q)*sp.diff(g,c)
    print('intertwining k=%d:'%k, sp.simplify(lhs-rhs)==0)
# stationary densities rho_k ∝ c^(2k) c^(-1/q-2) exp(-1/(qc)) : zero flux (q c^2 rho)' = (1-(1-2kq)c) rho
for k in range(3):
    rho=c**(2*k)*c**(-1/q-2)*sp.exp(-1/(q*c))
    print('zero-flux k=%d:'%k, sp.simplify(sp.diff(q*c**2*rho,c)-(1-(1-2*k*q)*c)*rho)==0)
# exact moments of c=(d-2)/chi2_d : E c^k = (d-2)^k / prod (d-2j); check via density for several d
from fractions import Fraction as Fr
def mom(dd,k):
    r=Fr(1)
    for j in range(1,k+1): r*=Fr(dd-2,dd-2*j)
    return r
ok=True
for dd in [10,12,16,20,32]:
    qq=Fr(2,dd-2)
    # Stein: E[(c-1)c^k] = q E[c^2 k c^(k-1)]
    for k in range(0,(dd-1)//2-1):
        if dd>2*(k+2):
            ok&= (mom(dd,k+1)-mom(dd,k))==qq*k*mom(dd,k+1)
    # Var c = 2/(d-4); v^2 = q/(1-q)
    v2=mom(dd,2)-1; ok&= v2==Fr(2,dd-4); ok&= v2==qq/(1-qq)
print('Stein recurrence / variance identities:',ok)
# w=1/c ~ Gamma(d/2, 2/(d-2)); g(c)=(w-(1+q))^2-q(1+q); E g=0; Var g = 8d(d+6)/(d-2)^4
dd=sp.symbols('dd',positive=True)
k_=dd/2; th=2/(dd-2)
w=sp.symbols('w',positive=True)
dens=w**(k_-1)*sp.exp(-w/th)/(sp.gamma(k_)*th**k_)
qq=2/(dd-2)
for D in [10,14,20]:
    dn=dens.subs(dd,D); Q=qq.subs(dd,D)
    gg=(w-(1+Q))**2-Q*(1+Q)
    Eg=sp.integrate(gg*dn,(w,0,sp.oo)); Vg=sp.integrate(gg**2*dn,(w,0,sp.oo))
    print('d=%d Eg=%s Vg=%s formula=%s'%(D,sp.nsimplify(Eg),sp.nsimplify(Vg),sp.Rational(8*D*(D+6),(D-2)**4)))
# IBP identity: Cov(f(c),g(c)) = q E[(c-1) f'(c)] checked for f=c^j, polynomial in c (exact moments) at d=20
D=20; Q=Fr(2,D-2)
def Ec(k):  # E c^k for any integer k (negative allowed): c=(d-2)/chi2 ; E c^{-j} = E chi^{2j}/(d-2)^j
    if k>=0: return mom(D,k)
    j=-k; r=Fr(1)
    for i in range(j): r*=Fr(D+2*i)
    return r/Fr(D-2)**j
# g(c)=c^-2 -2(1+q)c^-1 +(1+q)
for j in range(1,5):
    Efg=Ec(j-2)-2*(1+Q)*Ec(j-1)+(1+Q)*Ec(j)
    rhs=Q*j*(Ec(j)-Ec(j-1))
    print('IBP f=c^%d:'%j, Efg==rhs)
# Smart-path kappa3 check: q E[c^2 (c-1)] *2 ... E[(qc^2-v^2)(c-1)] = kappa3/2 ; kappa3=16/((d-4)(d-6))
v2=Fr(2,D-4); lhs=Q*(mom(D,3)-mom(D,2))-v2*0
k3=mom(D,3)-3*mom(D,2)+2  # E(c-1)^3 with Ec=1
print('kappa3:',k3==Fr(16,(D-4)*(D-6)), ' E[(qc^2-v^2)(c-1)]=kappa3/2:', lhs==k3/2)
# linear/first-chaos: Cov(f,c)=q E[c^2 f']; tilted mean: E_mutilde[f']=E[c^2 f']/E[c^2]
