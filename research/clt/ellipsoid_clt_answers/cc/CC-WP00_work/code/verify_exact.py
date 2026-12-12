"""CC-WP00 exact (sympy) and float checks. Deterministic; no seeds except where stated."""
import sympy as sp, numpy as np, json
out = {}
d, t = sp.symbols('d t', positive=True)
# Gaussian identities for C007
T = sp.symbols('T', real=True)
phi = sp.exp(-T**2/2)/sp.sqrt(2*sp.pi)
EcosT = sp.simplify(sp.integrate(sp.cos(T)*phi, (T, -sp.oo, sp.oo)))
ET2cos = sp.simplify(sp.integrate(T**2*sp.cos(T)*phi, (T, -sp.oo, sp.oo)))
Ef = sp.simplify(1 - sp.sqrt(sp.E)*EcosT); ET2f = sp.simplify(1 - sp.sqrt(sp.E)*ET2cos)
Ef2 = sp.simplify(sp.integrate((1 - sp.sqrt(sp.E)*sp.cos(T))**2*phi, (T, -sp.oo, sp.oo)))
out['C007'] = dict(E_cosT=str(EcosT), E_T2cosT=str(ET2cos), E_f=str(Ef), E_T2f=str(ET2f), E_f2=str(sp.simplify(Ef2)),
                   f_range=[float(1 - np.sqrt(np.e)), float(1 + np.sqrt(np.e))])
# chi-square inverse moments: E R^{-j} = Gamma(d/2-j)/(2^j Gamma(d/2))
def ERinv(j): return sp.gammasimp(sp.gamma(d/2 - j)/(2**j*sp.gamma(d/2)))
E1, E2, E3, E4 = [sp.factor(ERinv(j)) for j in (1, 2, 3, 4)]
a = sp.factor(d*(d+2)*E2)
b = sp.factor(d*(d+2)/sp.sqrt(2*d)*(E1 - d*E2))
c = sp.factor((d+2)/2*(1 - 2*d*E1 + d**2*E2))
r = sp.simplify(b/a); nu = sp.factor(sp.simplify(c - b**2/a))
# psi+nu = (d+2)/2 (1-(d-4)/R)^2 ; second moment
q = d - 4
m2 = sp.factor(sp.simplify(((d+2)/2)**2*(1 - 4*q*E1 + 6*q**2*E2 - 4*q**3*E3 + q**4*E4)))
m1 = sp.factor(sp.simplify((d+2)/2*(1 - 2*q*E1 + q**2*E2)))
varpsi = sp.factor(sp.simplify(m2 - m1**2))
claimed = 2*(d+2)**2*(d**2-16)/((d-2)**2*(d-6)*(d-8))
out['C012'] = dict(ER_inv=[str(E1), str(E2), str(E3), str(E4)], a=str(a), b=str(b), c=str(c), r=str(sp.simplify(r)), nu=str(nu),
                   mean_psi_plus_nu_equals_nu=bool(sp.simplify(m1 - nu) == 0), second_moment=str(m2),
                   second_moment_matches_claim=bool(sp.simplify(m2 - (d+2)**2*(3*d-8)/((d-2)*(d-6)*(d-8))) == 0),
                   var_psi=str(varpsi), var_psi_matches_claim=bool(sp.simplify(varpsi - claimed) == 0),
                   var_psi_series=str(sp.series(claimed.subs(d, 1/t), t, 0, 3)), nu_series=str(sp.series(nu.subs(d, 1/t), t, 0, 3)))
# weighted-variance exact identity (symbolic, m=4 random rationals)
rng = np.random.default_rng(7)
Ts = [sp.Rational(int(x), 7) for x in rng.integers(-20, 20, 5)]; ws = [sp.Rational(int(x), 5) for x in rng.integers(1, 20, 5)]
rr, nn = sp.Rational(-3, 11), sp.Rational(13, 10)
S = sum(w*x**2 for w, x in zip(ws, Ts)) - sum(w*x for w, x in zip(ws, Ts))**2/sum(ws)
rhs = len(Ts)*nn + sum(w*(x-rr)**2 - nn for w, x in zip(ws, Ts)) - sum(w*(x-rr) for w, x in zip(ws, Ts))**2/sum(ws)
out['weighted_identity_exact'] = bool(sp.simplify(S - rhs) == 0)
# constants
kappa = sp.Rational(16, 9)/sp.pi**2
xs = sp.symbols('x', positive=True)
pos1 = sp.integrate(xs/sp.pi*sp.sqrt(2 - xs**2), (xs, 0, sp.sqrt(2)))
out['semicircle'] = dict(positive_first_moment=str(sp.simplify(pos1)), minus2_times_square=str(sp.simplify(-2*pos1**2)), equals_minus_kappa=bool(sp.simplify(-2*pos1**2 + kappa) == 0))
sig2 = 4/sp.pi**2 - sp.Rational(1, 4)
out['width_positivity'] = dict(sigma2_over_kappa2_minus_2=float(sig2/kappa**2 - 2), sigma2_minus_2kappa2=float(sig2 - 2*kappa**2))
# GOE linear statistic variance of g(x)=x_+^2 (W/sqrt d -> semicircle on [-2,2], beta=1: Var -> (1/2) sum k a_k^2)
th = sp.symbols('theta')
g = 4*sp.cos(th)**2
ak = lambda k: sp.simplify(2/sp.pi*sp.integrate(g*sp.cos(k*th), (th, 0, sp.pi/2)))
terms = [sp.simplify(k*ak(k)**2) for k in range(1, 400)]
tot = float(sum(sp.N(x, 30) for x in terms))
# tail estimate: a_k ~ O(k^-3) so k a_k^2 ~ k^-5; tail beyond 400 negligible
varF_over_d2 = tot/2/4
out['PSD_energy_variance'] = dict(chebyshev_partial_sum=tot, VarF_over_d2=varF_over_d2, claimed=float(4/np.pi**2 + 0.25),
                                  VarV_over_d2=varF_over_d2 - 0.5, claimed_V=float(4/np.pi**2 - 0.25),
                                  a1_a2_a3=[str(ak(1)), str(ak(2)), str(ak(3))])
json.dump(out, open('verify_exact.json', 'w'), indent=1)
print(json.dumps(out, indent=1))
