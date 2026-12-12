"""ZO2-WP00-ledger exact/numeric checks. Run: OMP_NUM_THREADS=2 python3 -I ledger_checks.py"""
import json, math, itertools
import sympy as sp
import numpy as np
from math import comb

R = {}
d, n, p, m = sp.symbols('d n p m', positive=True)

# C02: Frobenius vs operator spread; rare spike
def c02(dd):
    dd = sp.Integer(dd); p1 = 1/sp.sqrt(dd); pj = (1-p1)/(dd-1)
    pur = sp.nsimplify(dd*(p1**2+(dd-1)*pj**2)); op = dd*p1
    spike = (1-1/dd)*0 + (1/dd)*(dd-1)**2   # E[(d||W||^2-1)^2]
    return float(pur), float(op), float(spike)
R['C02'] = {str(k): c02(k) for k in (16, 64, 256, 1024)}
R['C02_limit_dpurity'] = str(sp.limit(d*(1/d+(1-1/sp.sqrt(d))**2/(d-1)), d, sp.oo))
R['C02_spike_formula'] = '(d-1)^2/d'

# C04: E||W||^4 for W~N(0,I_p/(n-1)) = p(p+2)/(n-1)^2 (chi-square second moment)
k = sp.symbols('k', positive=True)
chi2_m2 = p*(p+2)   # E (chi^2_p)^2
R['C04_E_W4'] = str(sp.simplify(chi2_m2/(n-1)**2))

# C05: generic Hilbert-space Hoeffding gives constant exponent: colinear Rademacher example
def p_dev(mm):
    # P(|sum eps_i| > 2 sqrt(m)) exactly
    thr = 2*math.sqrt(mm); s = 0
    for j in range(mm+1):
        if abs(2*j-mm) > thr: s += comb(mm, j)
    return s / 2**mm
R['C05_colinear_rademacher_P(|S|>2sqrt m)'] = {mm: p_dev(mm) for mm in (100, 400, 1600)}
R['C05_gaussian_limit_P(|Z|>2)'] = math.erfc(2/math.sqrt(2))
R['C05_pinelis_bound_at_r=2sqrt(mN)'] = 2*math.exp(-2)
rng = np.random.default_rng(20261208)
viol = 0
for _ in range(200):
    mm, NN = 12, 30
    E = rng.standard_normal((mm, NN)) * rng.uniform(0.3, 3)
    M = E @ E.T; w = rng.uniform(2/3, 2, mm)
    D = w @ np.linalg.solve(M, w)
    viol += D < (w @ w) / np.linalg.eigvalsh(M).max() - 1e-12
R['C05_D_lower_bound_violations_of_200'] = int(viol)

# C07: resampling covariance counterexample, exact enumeration
vals = []
tot = 0; diag = 0; corr = 0; old = 0
for e1, e2, e1p, e2p in itertools.product((-1, 1), repeat=4):
    eta1 = e1*e2; eta2 = e1*e2
    eta2_1 = e1p*e2    # eta_2 with u_1 additionally resampled
    eta1_2 = e1*e2p
    tot += (eta1+eta2)**2; diag += eta1**2+eta2**2
    corr += eta1**2+eta2**2 + eta1*(eta2-eta2_1) + eta2*(eta1-eta1_2)
    # old (misindexed) formula: j-test resampled in i before own decoupling -> cross term
    # xi_j^{(i)} - xi_j^{(i)(i')} with both depending only on the copy: identical, so zero
    old += eta1**2+eta2**2 + 0
R['C07'] = dict(true_second_moment=tot/16, diagonal_sum=diag/16, corrected_identity=corr/16, old_formula=old/16)

# C10: m0=mu_d/2 -> constant 8C/(d+1)
C = sp.symbols('C', positive=True)
R['C10_bound_int_abs_s'] = str(sp.simplify(C*d/(d*(d+1)/8)))

# C11: tanh example
F = lambda dd, mm: math.tanh((dd*(dd+1)/4 - mm)/dd)
dd = 40; inc = max(abs(F(dd, mm-1)-F(dd, mm)) for mm in range(1, dd*(dd+1)//2))
R['C11_tanh_max_increment_times_d'] = inc*dd

# C12: regression slopes
a, l = sp.symbols('a l'); EbZ, EZ2, Eb, EZ, Eb2 = sp.symbols('EbZ EZ2 Eb EZ Eb2')
loss0 = Eb2 - 2*a*EbZ + a**2*EZ2
R['C12_through_origin'] = str(sp.solve(sp.diff(loss0, a), a))
loss1 = Eb2 + a**2*EZ2 + l**2 - 2*a*EbZ - 2*l*Eb + 2*a*l*EZ
sol = sp.solve([sp.diff(loss1, a), sp.diff(loss1, l)], [a, l])
R['C12_affine_slope'] = str(sp.simplify(sol[a]))

# C13: d=2 directional Hessian exact
R['C13_true'] = float(-sp.tanh(sp.Rational(1, 2))); R['C13_old'] = float(-sp.sqrt(2)*sp.tanh(sp.Rational(1, 2)))

# C15: analytic E max c^4 bound, c=(d-2)/chi^2_d. E c^k = prod_{j=1}^k (d-2)/(d-2j)
x = sp.symbols('x', positive=True)
def Eck_sym(kk, dd):
    dens = x**(sp.Rational(dd, 2)-1)*sp.exp(-x/2)/(2**sp.Rational(dd, 2)*sp.gamma(sp.Rational(dd, 2)))
    return sp.simplify(sp.integrate(((dd-2)/x)**kk*dens, (x, 0, sp.oo)))
R['C15_Eck_check'] = {f'd={dd},k={kk}': [str(Eck_sym(kk, dd)), str(sp.prod([sp.Rational(dd-2, dd-2*j) for j in range(1, kk+1)]))]
                      for dd, kk in ((20, 2), (20, 4), (30, 3))}
def Bd(dd, mm):
    best = math.inf
    for pp in range(1, dd//8 + 1):
        if 8*pp >= dd: break
        logE = sum(math.log((dd-2)/(dd-2*j)) for j in range(1, 4*pp+1))
        best = min(best, math.exp((math.log(mm)+logE)/pp))
    return best
R['C15_B(d)_m=d^2'] = {dd: Bd(dd, dd*dd) for dd in (80, 100, 200, 400, 1000, 4000, 10000)}

# C17: Rayleigh inequality and Lambda; Poincare normalization
xx, L_, a_ = sp.symbols('x L a', real=True)
f = (L_+a_)*(xx+a_) + a_**2 - xx**2
R['C17_rayleigh_endpoints'] = [str(sp.simplify(f.subs(xx, -a_))), str(sp.factor(f.subs(xx, L_)))]
R['C17_rayleigh_concave'] = str(sp.diff(f, xx, 2))
yinf, z, lam = sp.symbols('yinf z lam', nonnegative=True)
# g^T X^2 g <= (L+a)(g^TXg + a|g|^2) + a^2|g|^2 with g^TXg<=d+sqrt2(lam*yinf+z), |g|^2<=2d
rhs = (L_+a_)*(d+sp.sqrt(2)*(lam*yinf+z)+2*a_*d) + 2*a_**2*d
Lam = 2*(L_+a_)*(1+2*a_+sp.sqrt(2)*(lam*yinf+z)/d) + 4*a_**2
R['C17_rhs_equals_d_Lambda_over_2'] = str(sp.simplify(rhs - d*Lam/2))
# C <= (kappa d)^2 ||y||^2 (d/2) Lambda, ||y||^2 <= 2(P0^2+mu^2 H^2)/(c0^2 d^2)
kap, c0, P0, muH = sp.symbols('kappa c0 P0 muH', positive=True)
Cb = (kap*d)**2 * 2*(P0**2+muH**2)/(c0**2*d**2) * d/2 * Lam
R['C17_energy_constant'] = str(sp.simplify(Cb / (kap**2/c0**2*(d*P0**2+d*muH**2)*Lam)))
# even-function Poincare: f=x^2 under N(0,1): Var=2, E f'^2=4 -> Var = (1/2)E|f'|^2
R['C17_even_example'] = dict(Var=2, E_grad2=4)

# Sphere bracket variance (retained identity, C07 context)
T2, T4 = sp.symbols('T2 T4', positive=True)
Ea2 = (T2**2+2*T4)/(d*(d+2)); Eab = (2*T2**2+8*T4)/(d*(d+2)*(d+4)); Eb2_ = (12*T2**2+48*T4)/(d*(d+2)*(d+4)*(d+6))
Ea = T2/d; Eb_ = 2*T2/(d*(d+2))
mean = sp.simplify((d+2)*(Ea-Eb_) - T2)
var = sp.simplify((d+2)**2*(Ea2-2*Eab+Eb2_) - 2*(d+2)*T2*(Ea-Eb_) + T2**2)
target = 2*(d+2)**2*T4/((d+4)*(d+6)) - (2*d**2-24)*T2**2/(d*(d+4)*(d+6))
R['bracket_mean'] = str(mean); R['bracket_var_minus_formula'] = str(sp.simplify(var-target))

# Q00.2 radial scalars: exact moments. chi^2_d moments E chi^{-2k}=1/prod_{j=1}^k (d-2j)
def Einv(kk): return 1/sp.prod([(d-2*j) for j in range(1, kk+1)])
sq = sp.sqrt(d*(d+2))
Ew = sq*Einv(1); Ew2 = d*(d+2)*Einv(2)
Enu = sp.sqrt(d*(d+2)/2)*(1-d*Einv(1))
Enu2 = d*(d+2)/2*(1-2*d*Einv(1)+d**2*Einv(2))
Enuw = sp.sqrt(d*(d+2)/2)*sq*(Einv(1)-d*Einv(2))
r = Enu/Ew
Vxi = sp.simplify(Enu2 - 2*r*Enuw + r**2*Ew2)
Vw = sp.simplify(Ew2-Ew**2)
Cxw = sp.simplify(Enuw - r*Ew2 - (Enu - r*Ew)*Ew)
R['Q002_Var_xi'] = str(sp.factor(Vxi)); R['Q002_Var_xi_over_d_limit'] = str(sp.limit(Vxi/d, d, sp.oo))
R['Q002_Var_w'] = str(sp.factor(Vw)); R['Q002_d_Var_w_limit'] = str(sp.limit(d*Vw, d, sp.oo))
R['Q002_Cov_xi_w_limit'] = str(sp.limit(Cxw, d, sp.oo)); R['Q002_Ew_limit'] = str(sp.limit(Ew, d, sp.oo))
R['Q002_Enu_limit'] = str(sp.limit(Enu, d, sp.oo))
R['Q002_LM_c1'] = [str(sp.nsimplify(((sp.sqrt(2)-1)/2)**2)), float(((math.sqrt(2)-1)/2)**2)]

# Q00.2 exact anchor representation check (numeric, d=5,m=8, generic t)
def svec_basis(dd):
    B = []
    for i in range(dd):
        for j in range(i, dd):
            E = np.zeros((dd, dd))
            if i == j: E[i, i] = 1
            else: E[i, j] = E[j, i] = 1/np.sqrt(2)
            B.append(E)
    return B
dd, mm = 5, 8
Bs = svec_basis(dd); I = np.eye(dd); e = I/np.sqrt(dd)
P0 = lambda X: X - np.trace(X)/dd*I
# orthonormal basis of Sym0
V0 = np.array([P0(B).ravel() for B in Bs]).T
Uq, Sq, _ = np.linalg.svd(V0, full_matrices=False); basis0 = Uq[:, :len(Bs)-1]
errs = []
for t in (0.0, 0.37, 1.2):
    g = rng.standard_normal((mm, dd)); nrm2 = (g**2).sum(1)
    Q = [(np.outer(gi, gi)-I)/np.sqrt(2) for gi in g]
    T = np.array([np.sum(Qi*e) for Qi in Q]); s = nrm2/np.sqrt(dd*(dd+2))
    U = [P0(Qi)/si for Qi, si in zip(Q, s)]
    H0 = [(basis0 @ rng.standard_normal(basis0.shape[1])).reshape(dd, dd) for _ in range(mm)]
    G = [np.cos(t)*Ui+np.sin(t)*Hi for Ui, Hi in zip(U, H0)]
    Bt = [Ti*e+si*Gi for Ti, si, Gi in zip(T, s, G)]
    # direct: min Frobenius X, Tr X=d, <B_i-B_1,X>=0
    A = np.array([(Bi-Bt[0]).ravel() for Bi in Bt[1:]] + [I.ravel()])
    rhs = np.zeros(mm); rhs[-1] = dd
    Xd = (np.linalg.pinv(A) @ rhs).reshape(dd, dd)
    Emat = np.array([Gi.ravel() for Gi in G]); M = Emat @ Emat.T
    w = 1/s; nu = np.sqrt(dd)*T/s
    Minv = np.linalg.inv(M)
    Pperp = lambda v: v - (v @ Minv @ w)/(w @ Minv @ w)*w
    Yf = I - (Emat.T @ Minv @ Pperp(nu)).reshape(dd, dd)
    # Proj_L(I) formula
    Cr = np.array([(Bi-Bt[0]).ravel() for Bi in Bt[1:]]).T
    PI = I.ravel() - Cr @ np.linalg.lstsq(Cr, I.ravel(), rcond=None)[0]
    errs.append([float(np.abs(Xd-Yf).max()),
                 float(abs(np.sum((Yf-I)**2) - (dd**2/np.sum(PI**2) - dd)))])
R['Q002_anchor_identity_errors[t]'] = errs

# Q00.4 polar conversion: sum eta_i Q_i = sum (eta_i |g_i|^2/sqrt2) u_i u_i^T when sum eta = 0
eta = rng.standard_normal(mm); eta -= eta.mean()
g = rng.standard_normal((mm, dd)); nrm2 = (g**2).sum(1); u = g/np.sqrt(nrm2)[:, None]
lhs = sum(et*(np.outer(gi, gi)-I)/np.sqrt(2) for et, gi in zip(eta, g))
rhs2 = sum(et*n2/np.sqrt(2)*np.outer(ui, ui) for et, n2, ui in zip(eta, nrm2, u))
R['Q004_polar_conversion_err'] = float(np.abs(lhs-rhs2).max())
A_ = [np.outer(gi, gi)/dd for gi in g]; Qs = [(np.outer(gi, gi)-I)/np.sqrt(2) for gi in g]
R['Q004_vunits_err'] = float(max(np.abs((A_[i]-sum(A_)/mm) - np.sqrt(2)/dd*(Qs[i]-sum(Qs)/mm)).max() for i in range(mm)))

print(json.dumps(R, indent=1, default=str))
