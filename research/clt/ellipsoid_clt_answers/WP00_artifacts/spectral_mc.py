# WP00 Monte Carlo check of finite-d spectral inputs to the Haar calibration.
# G = canonical Frobenius Gaussian on Sym_d: G=(Z+Z^T)/2, diag var 1, offdiag var 1/2.
# Reports: Var(||G_+||^2)/d^2 (-> 4/pi^2+1/4), Var(V_PSD)/d^2=(Var T - p)/d^2 (-> 4/pi^2-1/4),
# kappa_d=(2/d^3)E[TrG_+ TrG_-] (-> c*=16/(9pi^2)), and the deformed cone K_{x/d}:
# delta(K_{x/d}) and Var(V_{K_{x/d}}) via the exact projection X=(G-cI)_+, c=(t/d)[Tr X + Tr Lambda/(1+t)].
import numpy as np, sys, json
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 12345)
cstar = 16/(9*np.pi**2); s2 = 4/np.pi**2 - 0.25
def proj_energy(lam, t, d):
    # lam: eigenvalues of G; returns ||Pi_{L_t K} G||^2 for L_t = Id + t P_I
    if t == 0:
        lp = np.maximum(lam, 0); return np.sum(lp**2)
    def h(c):
        return c - (t/d)*(np.sum(np.maximum(lam-c, 0)) + np.sum(np.maximum(c-lam, 0))/(1+t))
    lo, hi = -abs(lam).max()-1, abs(lam).max()+1
    for _ in range(80):
        mid = 0.5*(lo+hi)
        if h(mid) > 0: hi = mid
        else: lo = mid
    c = 0.5*(lo+hi)
    x = np.maximum(lam-c, 0)
    y = x + t*np.sum(x)/d          # eigenvalues of L_t X (X diagonal in G's eigenbasis)
    return np.sum(y**2)
out = {}
ds = [int(a) for a in sys.argv[1].split(',')] if len(sys.argv) > 1 else [25, 50, 100]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
for d in ds:
    p = d*(d+1)//2
    xs = [-2.0, 0.0, 2.0]
    T = {x: np.empty(N) for x in xs}; prod = np.empty(N)
    for n in range(N):
        Z = rng.standard_normal((d, d)); G = (Z+Z.T)/2
        lam = np.linalg.eigvalsh(G)
        prod[n] = np.sum(np.maximum(lam, 0))*np.sum(np.maximum(-lam, 0))
        for x in xs:
            s = x/d; t = s/(1-s)
            T[x][n] = proj_energy(lam, t, d)
    res = {"d": d, "p": p, "N": N,
           "kappa_d": 2*prod.mean()/d**3, "kappa_se": 2*prod.std()/np.sqrt(N)/d**3,
           "VarT_over_d2": T[0.0].var(ddof=1)/d**2,
           "VarV_over_d2": (T[0.0].var(ddof=1)-p)/d**2,
           "mean_T0_minus_p2": T[0.0].mean()-p/2}
    for x in xs:
        dl = T[x].mean()
        res["x=%g" % x] = {"(delta - p/2)/d": (dl-p/2)/d, "pred -c*x": -cstar*x,
                           "VarV/d2": (T[x].var(ddof=1)-2*dl)/d**2}
    # common-random-numbers slope estimate (the energy difference has O(1) variance)
    sl = (T[2.0]-T[-2.0])/(4*d)
    res["slope_(delta)/(x d) CRN"] = [sl.mean(), sl.std()/np.sqrt(N)]
    out[d] = res
    print(json.dumps(res), flush=True)
print("targets: c*=%.6f, sigma2=%.6f, VarT/d2 limit=%.6f" % (cstar, s2, s2+0.5))
