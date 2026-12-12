import sympy as sp
d=sp.symbols('d',positive=True)
def Ec(k):
    r=sp.Integer(1)
    for j in range(1,k+1): r*= (d-2)/(d-2*j)
    return r
q=2/(d-2); v2=2/(d-4)
mu1=Ec(3)/Ec(2); var1=Ec(4)/Ec(2)-mu1**2
# f=c^2: Var f via tilted two-run formula: int_0^inf v2 e^{-t} E_mutilde[2c * Ptilde_t 2c] dt
lhs=4*v2*(mu1**2+var1/(2-2*q))
print('f=c^2 tilted overlap integral == Var(c^2):',sp.simplify(lhs-(Ec(4)-Ec(2)**2))==0)
print('mu_tilde mean == 1/(1-2q):',sp.simplify(mu1-1/(1-2*q))==0)
# f=c: v2*1 == Var c
print('f=c:',sp.simplify(v2-(Ec(2)-1))==0)
# first chaos of c^2: Cov(c^2,c)^2/v2 ; second-order upper bound (q^2/(2(1-q)(1-2q))) E[c^4 (f'')^2] with f''=2
lin=(Ec(3)-Ec(2))**2/v2
ub=lin+q**2/(2*(1-q)*(1-2*q))*4*Ec(4)
V=Ec(4)-Ec(2)**2
print('chaos bounds for c^2 at d=10,20,50:',[(float(lin.subs(d,D)),float(V.subs(d,D)),float(ub.subs(d,D))) for D in [10,20,50]])
# exact: Var(c^2)-lin should be the degree-2 eigencomponent; check the bound is tight up to O(1/d)
print('ratio (V-lin)/(ub-lin) at d=1000:',float(((V-lin)/(ub-lin)).subs(d,1000)))
