# Symbolic check of the Haar calibration constants (WP00).
# GOE W (diag var 2, offdiag var 1); mu = eigenvalues of W/sqrt(d) -> semicircle on [-2,2].
# Canonical Frobenius Gaussian G = W/sqrt(2): lambda(G) = sqrt(d/2) * mu.
# GOE (beta=1) linear-statistic variance: Var(sum f(mu_i)) -> (1/2) sum_k k a_k^2,
# where f(2cos th) = a_0 + sum_k a_k cos(k th).  (Checks: f=x gives 2, f=x^2 gives 4.)
import sympy as sp
th, x = sp.symbols('theta x', real=True)
# semicircle first absolute moment pieces
m1p = sp.integrate(x*sp.sqrt(4-x**2)/(2*sp.pi), (x, 0, 2))
print("int_0^2 x rho_sc =", sp.simplify(m1p))
TrGplus_coef = sp.simplify(m1p/sp.sqrt(2))   # E Tr G_+ / d^(3/2)
print("E Tr G_+/d^1.5 ->", TrGplus_coef, "=?", sp.simplify(2*sp.sqrt(2)/(3*sp.pi)))
cstar = sp.simplify(2*TrGplus_coef**2)       # -delta'(0)/d^2 = (2/d^3) E TrG+ TrG-
print("c_star =", cstar, float(cstar), "target 16/(9pi^2) =", float(sp.Rational(16,9)/sp.pi**2))
# Chebyshev coefficients of f(x)=x^2 1_{x>0}: f(2cos th)=4cos^2 th on [0,pi/2], 0 on [pi/2,pi]
def a(k):
    if k == 0:
        return sp.integrate(4*sp.cos(th)**2, (th, 0, sp.pi/2))/sp.pi
    return 2*sp.integrate(4*sp.cos(th)**2*sp.cos(k*th), (th, 0, sp.pi/2))/sp.pi
K = 400
s = 0
terms = []
for k in range(1, K+1):
    ak = sp.nsimplify(sp.simplify(a(k)))
    s += k*ak**2
    if k <= 6: terms.append((k, ak))
print("first Chebyshev coefficients:", terms)
varsum = sp.Rational(1,2)*s
VarT_over_d2 = float(varsum)/4   # Var(||G_+||^2) = (d/2)^2 Var(sum f(mu))
print("Var(||G_+||^2)/d^2 (truncated K=%d) ="%K, VarT_over_d2, " target 4/pi^2+1/4 =", float(4/sp.pi**2+sp.Rational(1,4)))
# exact series: odd part coefficients a_k for odd k: closed form check
k = sp.symbols('k', integer=True, positive=True)
print("Var(V_PSD)/d^2 =", VarT_over_d2-0.5, " target 4/pi^2-1/4 =", float(4/sp.pi**2-sp.Rational(1,4)))
# exact infinite sum for odd k: a_k = 2/pi * int_0^{pi/2} 4cos^2 cos(k th)
ak_odd = sp.simplify(2*sp.integrate(4*sp.cos(th)**2*sp.cos((2*k+1)*th), (th, 0, sp.pi/2))/sp.pi)
print("a_{2k+1} =", ak_odd)
S_odd = sp.summation(sp.simplify((2*k+1)*ak_odd**2), (k, 0, sp.oo))
print("sum over odd k of k a_k^2 =", sp.simplify(S_odd))
total = sp.Rational(1,2)*(S_odd + 2*1**2)/4   # even part: a_2=1 (from x^2/2 = 1+cos2th)
print("exact Var(T)/d^2 =", sp.simplify(total), "; Var(V)/d^2 =", sp.simplify(total-sp.Rational(1,2)))
# exact closed form: S_odd = (256/pi^2) * sum_{k>=0} 1/((2k-1)^2 (2k+1) (2k+3)^2); need sum = 1/8
j = sp.symbols('j', integer=True, nonnegative=True)
expr = 1/((2*j-1)**2*(2*j+1)*(2*j+3)**2)
pf = sp.apart(expr, j)
print("partial fractions:", pf)
Ssum = sp.summation(pf, (j, 0, sp.oo))
print("sum =", sp.nsimplify(sp.simplify(Ssum)), float(Ssum))
# sympy's closed-form summation returns nan above; check numerically with mpmath (hand proof: sum = 1/8)
import mpmath as mp
mp.mp.dps = 30
val = mp.nsum(lambda j: 1/((2*j-1)**2*(2*j+1)*(2*j+3)**2), [0, mp.inf])
print("mpmath sum =", val, " (1/8 =", mp.mpf(1)/8, ")")
print("=> S_odd = 256/pi^2 * 1/8 = 32/pi^2; Var(T)/d^2 -> (2+32/pi^2)/8 = 4/pi^2+1/4 exactly")
