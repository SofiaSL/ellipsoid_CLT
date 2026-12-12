# WP00: Monte Carlo of the Haar trace margin tau_H at small d (SDP via cvxpy/Clarabel).
# L = orthogonal complement of span{H_1..H_{m-1}}, H_j iid canonical Frobenius Gaussians (Haar codim m-1).
# tau_H = max{ t : X in L, Tr X = d, X - tI PSD }.  Reports c*d*tau_H statistics vs N(alpha_eff, sigma^2).
import numpy as np, cvxpy as cp, sys, json, math
cstar = 16/(9*np.pi**2); s2 = 4/np.pi**2-0.25
def tau_H(d, m, rng):
    H = []
    for _ in range(m-1):
        Z = rng.standard_normal((d, d)); H.append((Z+Z.T)/2)
    X = cp.Variable((d, d), symmetric=True); t = cp.Variable()
    cons = [cp.trace(X) == d, X - t*np.eye(d) >> 0] + [cp.trace(Hj @ X) == 0 for Hj in H]
    pr = cp.Problem(cp.Maximize(t), cons)
    try:
        pr.solve(solver=cp.CLARABEL)
    except cp.error.SolverError:
        try:
            pr.solve(solver=cp.SCS, eps=1e-7, max_iters=200000)
        except cp.error.SolverError:
            return None, "solver_error"
    return t.value, pr.status
if __name__ == "__main__":
    d = int(sys.argv[1]); N = int(sys.argv[2]); seed = int(sys.argv[3])
    alphas = [float(a) for a in sys.argv[4].split(',')]
    rng = np.random.default_rng(seed)
    p = d*(d+1)//2
    for a in alphas:
        m = int(round(p/2 - a*d)); aeff = (p/2 - m)/d
        vals = []; bad = 0
        for _ in range(N):
            v, st = tau_H(d, m, rng)
            if st not in ("optimal", "optimal_inaccurate") or v is None: bad += 1; continue
            vals.append(v)
        z = cstar*d*np.array(vals)
        res = {"d": d, "m": m, "alpha_eff": aeff, "N": len(vals), "non_optimal": bad,
               "mean_cdtau": z.mean(), "se_mean": z.std(ddof=1)/math.sqrt(len(z)),
               "var_cdtau": z.var(ddof=1), "P(tau>=0)": float(np.mean(z >= 0)),
               "Phi(alpha_eff/sigma)": 0.5*(1+math.erf(aeff/math.sqrt(2*s2))),
               "sigma2_target": s2}
        print(json.dumps(res), flush=True)
