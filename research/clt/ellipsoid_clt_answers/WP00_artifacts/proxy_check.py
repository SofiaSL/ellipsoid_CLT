# WP00: numeric check of the regularized proxy sandwich (U-C011 / error_budgets):
# tau - log(d)/beta - (mu/2) d(d-1)(1-tau)^2 <= V <= tau + lambda*kappa^2/2.
import numpy as np, cvxpy as cp, json
from scipy.optimize import minimize
from scipy.special import logsumexp
rng = np.random.default_rng(11)
d = 5; p = d*(d+1)//2; m = 8
iu = np.triu_indices(d); w = np.where(iu[0] == iu[1], 1.0, np.sqrt(2.0))
def svec(X): return X[iu]*w
def smat(v):
    X = np.zeros((d, d)); X[iu] = v/w; return X + np.triu(X, 1).T
rows = []
for i in range(m):
    if i % 2: g = rng.standard_normal(d); B = (np.outer(g, g)-np.eye(d))/np.sqrt(2)
    else: Z = rng.standard_normal((d, d)); B = (Z+Z.T)/2
    rows.append(B)
c = rng.choice([-1.0, 1.0], m)
A = np.array([svec(B) for B in rows])                 # m x p
Pc = np.eye(m) - np.outer(c, c)/(c @ c)
Ivec = svec(np.eye(d))/np.sqrt(d)
N0 = np.linalg.svd(np.eye(p) - np.outer(Ivec, Ivec))[0][:, :p-1]   # basis of Sym_0
Tm = Pc @ A @ N0
kappa = 1/np.linalg.svd(Tm, compute_uv=False)[m-2]   # T maps onto c^perp: use the smallest of its m-1 nonzero singular values
X = cp.Variable((d, d), symmetric=True); t = cp.Variable()
cons = [cp.trace(X) == d, X - t*np.eye(d) >> 0] + [Pc[j] @ cp.hstack([cp.trace(B @ X) for B in rows]) == 0 for j in range(m)]
cp.Problem(cp.Maximize(t), cons).solve(solver=cp.CLARABEL)
tau = t.value
def negobj(z, beta, lam, mu):
    Xm = np.eye(d) + smat(N0 @ z)
    lamX = np.linalg.eigvalsh(Xm)
    s = -logsumexp(-beta*lamX)/beta
    r = Pc @ (A @ svec(Xm))
    return -(s - r @ r/(2*lam) - mu/2*np.sum((Xm-np.eye(d))**2))
out = {"d": d, "m": m, "tau": tau, "kappa": kappa, "cases": []}
for beta, lam, mu in [(10, 0.1, 0.01), (50, 0.01, 0.001), (200, 0.001, 1e-4), (5, 1.0, 0.1)]:
    best = None
    for trial in range(5):
        z0 = rng.standard_normal(p-1)*0.3
        res = minimize(negobj, z0, args=(beta, lam, mu), method="BFGS", options={"gtol": 1e-10, "maxiter": 20000})
        if best is None or res.fun < best.fun: best = res
    V = -best.fun
    lo = tau - np.log(d)/beta - mu/2*d*(d-1)*(1-tau)**2; hi = tau + lam*kappa**2/2
    out["cases"].append({"beta": beta, "lambda": lam, "mu": mu, "lower": lo, "V": V, "upper": hi, "ok": bool(lo - 1e-7 <= V <= hi + 1e-7)})
print(json.dumps(out, indent=1, default=float))
