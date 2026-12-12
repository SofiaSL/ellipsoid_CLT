"""ZO-WP04: (1) sympy checks for the radial (inverse-gamma) generator and inverse moments;
(2) float64 check of the boundary unit conversion y_i^pol = -||g_i||^2 (beta_i - mean beta)/sqrt2 at phi=tau=0."""
import sympy as sp, numpy as np, json
from ho_core import svec, tau_and_grad_rows
from radial_dual import margin
out = {}
c, d, q = sp.symbols('c d q', positive=True)
Lf = lambda f: (1 - c) * sp.diff(f, c) + q * c ** 2 * sp.diff(f, c, 2)
dens = c ** (-2 - 1 / q) * sp.exp(-1 / (q * c))           # inverse-gamma(shape 1+1/q, scale 1/q)
flux = sp.simplify(q * c ** 2 * sp.diff(dens, c) + (2 * q * c - (1 - c)) * dens)  # stationary FP: (q c^2 p)'-((1-c)p) = 0
out['generator'] = dict(L_of_c_minus_1=str(sp.simplify(Lf(c - 1))), L_of_second_eigfn=None,
                        stationary_flux_zero=bool(sp.simplify(sp.diff(q * c ** 2 * dens, c) - (1 - c) * dens) == 0),
                        shape_is_d_over_2_when_q_2_over_dminus2=str(sp.simplify((1 + 1 / q).subs(q, 2 / (d - 2)))))
# second eigenfunction: f2=c^2+a c+b with L f2 = -lambda2 f2
a, b, lam = sp.symbols('a b lam')
f2 = c ** 2 + a * c + b
sol = sp.solve(sp.Poly(sp.expand(Lf(f2) + lam * f2), c).coeffs(), [a, b, lam], dict=True)
out['generator']['second_polynomial_eigen'] = [str(s) for s in sol]
j = sp.symbols('j', integer=True, positive=True)
# E c^j for c=(d-2)/chi2_d : (d-2)^j Gamma(d/2-j)/(2^j Gamma(d/2))
for jj in (1, 2, 4):
    e = sp.gammasimp((d - 2) ** jj * sp.gamma(d / 2 - jj) / (2 ** jj * sp.gamma(d / 2)))
    out[f'E_c^{jj}'] = str(sp.factor(e))
# numeric: E max c^4 bound constant for several d
rows = {}
for dd in (80, 200, 1000):
    m = dd * dd // 4; p = int(np.ceil(np.log(m)))
    jj = 4 * p
    logE = sum(np.log((dd - 2) / (dd - 2 * l)) for l in range(1, jj + 1))
    rows[dd] = dict(p=p, bound=float(np.exp(np.log(m) / p + logE / p)))
out['E_max_c4_bound'] = rows
# (2) boundary unit conversion
rng = np.random.default_rng(424242); conv = []
for dd, mm in ((8, 18), (10, 27), (12, 39)):
    for rep in range(3):
        G = rng.standard_normal((mm, dd)); U = G / np.linalg.norm(G, axis=1, keepdims=True); cc = (dd - 2) / np.linalg.norm(G, axis=1) ** 2
        phi = margin(U, cc, dd)[0]; c0 = cc - phi                    # phi(c - phi 1) = 0 exactly
        if c0.min() <= 0: continue
        ph0, gap, y, W, _ = margin(U, c0, dd)
        g = U * np.sqrt((dd - 2) / c0)[:, None]
        R = np.array([svec((np.outer(x, x) - np.eye(dd)) / np.sqrt(2)) for x in g])
        t = tau_and_grad_rows(R, dd)
        ypred = -np.sum(g * g, axis=1) * t['cb'] / np.sqrt(2)
        conv.append(dict(d=dd, m=mm, phi_after_shift=float(ph0), tau=float(t['tau']), rel_err_y=float(np.linalg.norm(y - ypred) / np.linalg.norm(y)),
                         sum_cy_vs=float(np.sum(c0 ** 2 * y ** 2)), pred=float((dd - 2) ** 2 / 2 * np.sum(t['cb'] ** 2))))
out['boundary_unit_conversion'] = conv
json.dump(out, open('verify_exact_units.json', 'w'), indent=1); print(json.dumps(out, indent=1))
