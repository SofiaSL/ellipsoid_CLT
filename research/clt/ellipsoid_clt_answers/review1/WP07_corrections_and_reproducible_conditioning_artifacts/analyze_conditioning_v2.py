"""Seed-clustered analysis of the admissible conditioning experiment (R07-02).
For scored queries (predictable rule) with z=(a-E_H[a])/sd_H[a] (Haar-predicted conditional moments):
  pooled mean, pooled second moment M2, pooled variance, all with seed-cluster standard errors;
  predictable conditional-mean model: OLS of z on predictable features with cluster-robust covariance
  and a cluster-robust Wald test;  M2 = mean(fitted^2) + mean(resid^2) decomposition.
Under the Haar null, z is a martingale-difference sequence with conditional mean 0 and conditional variance 1,
so E z=0, E z^2=1, and every predictable-regression coefficient is 0 (exactly, at every finite d)."""
import json, glob, numpy as np, sys
from math import erf, sqrt

def cluster_mean(vals, groups):
    vals = np.asarray(vals); ug = np.unique(groups); N = len(vals)
    mu = vals.mean()
    S = np.array([np.sum(vals[groups == g] - mu) for g in ug])
    return float(mu), float(np.sqrt(np.sum(S**2))/N)

def ols_cluster(X, y, groups):
    XtX_inv = np.linalg.inv(X.T @ X)
    beta = XtX_inv @ X.T @ y
    res = y - X @ beta
    meat = np.zeros((X.shape[1], X.shape[1]))
    for g in np.unique(groups):
        idx = groups == g
        sg = X[idx].T @ res[idx]
        meat += np.outer(sg, sg)
    G = len(np.unique(groups)); N, k = X.shape
    c = G/(G-1)*(N-1)/(N-k)
    V = c*XtX_inv @ meat @ XtX_inv
    return beta, V, res

def chi2_sf(x, k):
    # Wilson-Hilferty approximation (adequate for reporting)
    if x <= 0: return 1.0
    zz = ((x/k)**(1/3) - (1 - 2/(9*k)))/np.sqrt(2/(9*k))
    return 0.5*(1 - erf(zz/sqrt(2)))

recs = []
for f in sorted(glob.glob('cond2_d*_*.jsonl')):
    for l in open(f): recs.append(json.loads(l))
out = {}
feat_names = ['const', 'step', 'run', 'rel_xperp', 'f3', 'f4_minus_2', 'q_minus_half']
for d in sorted(set(r['d'] for r in recs)):
    for model in ['haar', 'rank1']:
        R = [r for r in recs if r['d'] == d and r['model'] == model and r['scored']]
        if not R: continue
        z = np.array([r['z'] for r in R]); g = np.array([r['seed'] for r in R])
        mz, se_mz = cluster_mean(z, g)
        m2, se_m2 = cluster_mean(z**2, g)
        X = np.array([[1, r['step'], r['run'], r['rel_xperp'], r['f3'], r['f4'] - 2.0, r['r']/r['n'] - 0.5] for r in R])
        beta, V, res = ols_cluster(X, z, g)
        W = float(beta @ np.linalg.solve(V, beta))
        fitted = X @ beta
        # by-step predictable means
        bystep = {}
        for st in sorted(set(r['step'] for r in R)):
            idx = np.array([r['step'] == st for r in R])
            mm, ss = cluster_mean(z[idx], g[idx]); m2s, s2s = cluster_mean(z[idx]**2, g[idx])
            bystep[int(st)] = dict(n=int(idx.sum()), mean=round(mm, 4), se=round(ss, 4), M2=round(m2s, 4), M2_se=round(s2s, 4))
        out[f'd{d}_{model}'] = dict(
            n_scored=int(len(z)), n_seeds=int(len(np.unique(g))),
            pooled_mean=round(mz, 4), pooled_mean_cluster_se=round(se_mz, 4),
            pooled_second_moment=round(m2, 4), pooled_second_moment_cluster_se=round(se_m2, 4),
            pooled_variance=round(float(z.var()), 4),
            regression_features=feat_names,
            regression_beta=[round(float(b), 4) for b in beta],
            regression_beta_cluster_se=[round(float(np.sqrt(V[i, i])), 4) for i in range(len(beta))],
            wald_all_zero=round(W, 2), wald_df=len(beta), wald_p_approx=float(chi2_sf(W, len(beta))),
            mean_fitted_sq=round(float(np.mean(fitted**2)), 4), mean_resid_sq=round(float(np.mean(res**2)), 4),
            by_step=bystep)
        print(f'd{d}_{model}', json.dumps({k: v for k, v in out[f'd{d}_{model}'].items() if k != 'by_step'}))
meta = []
for f in sorted(glob.glob('cond2_d*_meta.json')): meta += json.load(open(f))
out['_meta'] = dict(n_instances=len(meta), n_stopped_early=sum(1 for m in meta if m['stopped']),
                    max_invariance_error=max(m['invariance_error'] for m in meta))
print(out['_meta'])
json.dump(out, open('conditioning_v2_summary.json', 'w'), indent=1)
