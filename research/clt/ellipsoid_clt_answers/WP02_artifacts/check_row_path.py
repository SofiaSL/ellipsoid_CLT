"""WP02 sanity checks (small d, exact arithmetic not claimed; double precision).

Checks, for the regularized value
  V(A,c) = max_{Tr X = d} [ s_beta(X) - ||P_c A(X)||^2/(2 lam) - (mu/2)||X - I||_F^2 ],
  s_beta(X) = -(1/beta) log Tr exp(-beta X),
(1) the one-row Schur identity  V(s) = max_X [F0(X) - w(s)/2 <D,X>^2],
    w(s) = s^2 C0 / (lam (C0 + s^2 c^2)),  D = B - c*barB_-,
(2) the exact second derivative along the zero-row path:  g''(0) = -r^2/lam, r = <D, X0>,
(3) the Markov-type lower bound  sup_[0,1] |f^(6)|/720 >= |f''(0)|/16 - osc(f)/2
    for f(s) = h(V(s)/a) (here using the exact one-row resolvent of a quadratic model,
    where V(s) is explicit), and the sign/size of the s^4 coefficient.
Run:  OMP_NUM_THREADS=4 python3 -I check_row_path.py
"""
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import eigh

rng = np.random.default_rng(20261208)
d = 3
p = d * (d + 1) // 2
m = 3
beta, lam, mu = 6.0, 0.05, 0.3


def sym_basis(d):
    E = []
    for i in range(d):
        M = np.zeros((d, d)); M[i, i] = 1.0; E.append(M)
    for i in range(d):
        for j in range(i + 1, d):
            M = np.zeros((d, d)); M[i, j] = M[j, i] = 1 / np.sqrt(2); E.append(M)
    return np.array(E)


Eb = sym_basis(d)
# traceless affine parametrization X = I + sum_k z_k F_k, F_k orthonormal basis of Sym_0
I = np.eye(d)
vecs = Eb.reshape(p, -1)
tr = np.array([np.trace(E) for E in Eb])
# orthonormal basis of Sym_0 inside Sym (coordinates wrt Eb)
Qm, _ = np.linalg.qr(np.column_stack([tr / np.linalg.norm(tr), rng.standard_normal((p, p - 1))]))
F = np.einsum('ik,ijl->kjl', Qm[:, 1:], Eb)  # (p-1) traceless orthonormal matrices


def smin(X):
    w = np.linalg.eigvalsh(X)
    w0 = w.min()
    return w0 - np.log(np.exp(-beta * (w - w0)).sum()) / beta


def objective_factory(Bs, cs):
    cs = np.asarray(cs, float)
    Pc = np.eye(len(cs)) - np.outer(cs, cs) / (cs @ cs)

    def obj(z):
        X = I + np.tensordot(z, F, 1)
        a = np.array([np.sum(B * X) for B in Bs])
        r = Pc @ a
        return -(smin(X) - r @ r / (2 * lam) - mu / 2 * np.sum((X - I) ** 2))
    return obj


def maximize(obj):
    best = None
    for trial in range(4):
        z0 = 0.1 * rng.standard_normal(p - 1) if trial else np.zeros(p - 1)
        res = minimize(obj, z0, method='BFGS', options={'gtol': 1e-11, 'maxiter': 10000})
        if best is None or res.fun < best.fun:
            best = res
    return -best.fun, I + np.tensordot(best.x, F, 1)


def Qfeat():
    g = rng.standard_normal(d)
    return (np.outer(g, g) - I) / np.sqrt(2)


eps = rng.choice([-1, 1], size=m)
Qs = [Qfeat() for _ in range(m)]
Bs = [eps[i] * Qs[i] for i in range(m)]
cs = list(eps.astype(float))

# cavity = rows 1..m-1, inserted row = row 0
Bc, cc = Bs[1:], cs[1:]
C0 = float(np.dot(cc, cc))
barB = sum(c * B for c, B in zip(cc, Bc)) / C0
B, c = Bs[0], cs[0]
D = B - c * barB

V0, X0 = maximize(objective_factory(Bc, cc))
r = np.sum(D * X0)

print('--- (1) Schur identity check ---')
for s in [0.3, 1.0]:
    Vfull, _ = maximize(objective_factory([s * B] + Bc, [s * c] + cc))
    w = s ** 2 * C0 / (lam * (C0 + s ** 2 * c ** 2))
    F0 = objective_factory(Bc, cc)

    def objS(z, w=w):
        X = I + np.tensordot(z, F, 1)
        return F0(z) + w / 2 * np.sum(D * X) ** 2
    Vs, _ = maximize(objS)
    print(f's={s}: V(full rows)={Vfull:.10f}  Schur form={Vs:.10f}  diff={Vfull - Vs:.2e}')

print('--- (2) g\'\'(0) = -r^2/lam ---')
hs = [0.02, 0.01, 0.005]
for h in hs:
    Vh, _ = maximize(objective_factory([h * B] + Bc, [h * c] + cc))
    print(f'h={h}: FD second derivative={2 * (Vh - V0) / h**2:.6f}   -r^2/lam={-r**2 / lam:.6f}')

print('--- (3) Markov lower bound on sixth derivative, quadratic one-row model ---')
# exact one-row resolvent of a quadratic cavity: V(s)=V0 - (r^2/2) w/(1+w N), w=s^2/lam
import sympy as sp
import warnings; warnings.filterwarnings('ignore')
S = sp.symbols('s', real=True)
for (rr, NN, ll, aa, eta) in [(1.0, 1.0, 1e-2, 0.05, 0.5), (2.0, 5.0, 1e-2, 0.05, 0.2), (1.0, 2.0, 0.05, 0.5, 0.3), (1.0, 0.01, 1.0, 1.0, 1.0)]:
    w = S ** 2 / ll
    Vs = -(rr ** 2 / 2) * w / (1 + w * NN)
    x = (Vs / aa) / eta  # h(x)=psi(x/eta) with psi a smooth logistic-type cutoff (bounded in [0,1])
    f = (1 + sp.tanh(2 * (x + 0.5))) / 2
    f2 = sp.diff(f, S, 2).subs(S, 0)
    f6 = sp.lambdify(S, sp.diff(f, S, 6), 'numpy')
    grid = np.linspace(0, 1, 20001)
    L = np.max(np.abs(f6(grid)))
    fv = sp.lambdify(S, f, 'numpy')(grid)
    osc = fv.max() - fv.min()
    print(f'r={rr} N={NN} lam={ll}: rho=N/lam={NN/ll:.3g}  sup|f6|/720={L/720:.4g}  '
          f'|f2(0)|/16-osc/2={abs(float(f2))/16 - osc/2:.4g}  holds={L/720 >= abs(float(f2))/16 - osc/2}')
