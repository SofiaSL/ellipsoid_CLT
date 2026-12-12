"""ZO2-WP01b exact symbolic checks (sympy)."""
import sympy as sp

res = {}
# (a) For fixed density P: max_x <I+x,P> - mu/2|x|^2 - |Tx+b|^2/(2 lam)
#     = 1 + min_y [ -b.y + lam|y|^2/2 + |P0 - T^T y|^2/(2 mu) ]   (x in R^2, y in R^2, generic T)
mu, lam = sp.symbols('mu lam', positive=True)
x = sp.Matrix(sp.symbols('x1 x2')); y = sp.Matrix(sp.symbols('y1 y2'))
T = sp.Matrix(2, 2, sp.symbols('t11 t12 t21 t22')); b = sp.Matrix(sp.symbols('b1 b2'))
p0 = sp.Matrix(sp.symbols('p1 p2'))
primal = 1 + (p0.T * x)[0] - mu / 2 * (x.T * x)[0] - ((T * x + b).T * (T * x + b))[0] / (2 * lam)
xs = sp.solve([sp.diff(primal, v) for v in x], list(x), dict=True)[0]
pv = sp.simplify(primal.subs(xs))
dual = 1 - (b.T * y)[0] + lam / 2 * (y.T * y)[0] + ((p0 - T.T * y).T * (p0 - T.T * y))[0] / (2 * mu)
ys = sp.solve([sp.diff(dual, v) for v in y], list(y), dict=True)[0]
dv = sp.simplify(dual.subs(ys))
res['a_penalized_duality'] = sp.simplify(pv - dv) == 0
# and the primal-dual link y = (T x + b)/lam at the optimum
res['a_y_equals_r_over_lam'] = all(sp.simplify(ys[y[i]] - ((T * x + b) / lam).subs(xs)[i]) == 0 for i in range(2))

# (b) generator identity: g_i^T X g_i = d + sqrt2(lam y_i - z), sum y_i = 0
#     => sum_i sqrt2 y_i g_i^T X g_i = 2 lam |y|^2
d, z = sp.symbols('d z')
ys3 = sp.symbols('u1 u2'); yv = [ys3[0], ys3[1], -ys3[0] - ys3[1]]
expr = sum(sp.sqrt(2) * yi * (d + sp.sqrt(2) * (lam * yi - z)) for yi in yv) - 2 * lam * sum(yi ** 2 for yi in yv)
res['b_generator_identity'] = sp.simplify(expr) == 0

# (c) m_eta Hessian on a d=2 active-active region: X=diag(l1,l2)+s*H, both active:
#     p_j = t - l_j/eta, t=(1+(l1+l2)/eta)/2 ; m = sum l_j p_j + eta/2 sum p_j^2 ; check -D^2 m [H,H] = (|H|^2-(TrH)^2/2)/eta
eta, s = sp.symbols('eta s', positive=True)
l1, l2, h11, h12, h22 = sp.symbols('l1 l2 h11 h12 h22', real=True)
Xm = sp.Matrix([[l1 + s * h11, s * h12], [s * h12, l2 + s * h22]])
ev = list(Xm.eigenvals().keys())
tt = (1 + sum(ev) / eta) / 2
mm = sum(e * (tt - e / eta) for e in ev) + eta / 2 * sum((tt - e / eta) ** 2 for e in ev)
sec = sp.simplify(sp.diff(mm, s, 2).subs(s, 0))
target = -((h11 ** 2 + 2 * h12 ** 2 + h22 ** 2) - (h11 + h22) ** 2 / 2) / eta
res['c_active_block_curvature'] = sp.simplify(sec - target) == 0

# (d) active/inactive coefficient bound: 0 <= (t - li/eta)/(lj - li) <= 1/eta when lj >= eta t > li
li, lj, t = sp.symbols('li lj t', real=True)
coef = (t - li / eta) / (lj - li)
# with lj = eta t + w, w>=0 and li = eta t - v, v>0: coef = (v/eta)/(v+w)
v, w = sp.symbols('v w', positive=True)
cc = sp.simplify(coef.subs({li: eta * t - v, lj: eta * t + w}))
res['d_coef_form'] = str(cc)
res['d_coef_le_1_over_eta'] = sp.simplify(1 / eta - cc - (w / (eta * (v + w)))) == 0

# (e) flat-sector dimension: n0(n0+1)/2 - m + 1 > 0 at m = d(d+1)/4 - alpha d  <=> n0 > ~ d/sqrt2
n0, dd = sp.symbols('n0 dd', positive=True)
crit = sp.solve(sp.Eq(n0 ** 2 / 2, dd ** 2 / 4), n0)
res['e_leading_critical_n0'] = str(crit)
for k_, v_ in res.items():
    print(k_, v_)
