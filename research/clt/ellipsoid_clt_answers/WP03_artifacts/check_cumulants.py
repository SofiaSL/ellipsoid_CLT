import sympy as sp
from fractions import Fraction as Fr
d=sp.symbols('d')
def Ec(k):
    r=sp.Integer(1)
    for j in range(1,k+1): r*=(d-2)/(d-2*j)
    return r
t=sp.symbols('t')
N=8
mgf=sum(Ec(k)*t**k/sp.factorial(k) for k in range(N+1))
K=sp.series(sp.log(mgf),t,0,N+1).removeO()
kap=[sp.factor(sp.simplify(K.coeff(t,r)*sp.factorial(r))) for r in range(N+1)]
print('k2',kap[2]); print('k3',kap[3]); print('k4',kap[4])
print('k4 formula ok:',sp.simplify(kap[4]-48*(5*d-22)/((d-4)**2*(d-6)*(d-8)))==0)
q=2/(d-2)
ok=True
for r in range(2,N+1):
    rhs=q*(r-1)/(1-q*(r-1))*sum(sp.binomial(r-2,i)*kap[i+1]*kap[r-1-i] for i in range(r-1))
    ok&= sp.simplify(kap[r]-rhs)==0
print('RAD-C005 cumulant recursion r=2..8:',ok)
# leading order kappa_r ~ (2r-2)!/r! q^(r-1)
for r in range(2,7):
    lead=sp.limit(kap[r]/q**(r-1),d,sp.oo); print(r,lead, sp.factorial(2*r-2)/sp.factorial(r))
