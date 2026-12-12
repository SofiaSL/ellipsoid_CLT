"""Monte Carlo of zeta=c_star*d*tau_tr at m=round(d(d+1)/4-alpha*d) for ensembles
R (rank-one g g^T), H (canonical Gaussian: exact Haar codim m-1 benchmark),
S (naive covariance-only frame surrogate: Gaussian with covariance I-(d/m)P_I, U-C017),
P (uniform directions with symmetric truncated-Gaussian radial RHS, zero radial skewness), C (polar form of the actual model; same law as R).
Usage: python run_bias.py d n alphas kinds outfile master_seed"""
import os
for v in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']: os.environ[v]='1'
import sys, json, time, numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from margin_lib import *
CSTAR = 16/(9*np.pi**2)

def one(args):
    kind, d, m, seed = args
    rng = np.random.default_rng(seed)
    if kind == 'S':
        Fv = features('H', d, m, rng)
        iu, w = svec_idx(d)
        Iv = svec(np.eye(d), iu, w)
        tfac = np.sqrt(1 - d/m) - 1
        Fv = Fv + tfac * np.outer(Fv @ Iv, Iv) / d
    elif kind == 'P':
        from features_polar import features_polar
        Fv = features_polar(d, m, rng, 'sym')
    elif kind == 'C':
        from features_polar import features_polar
        Fv = features_polar(d, m, rng, 'chi')
    else:
        Fv = features(kind, d, m, rng)
    t0 = time.time()
    lam, t, st = tau_tr(Fv, d)
    return dict(kind=kind, d=d, m=m, seed=seed, tau=float(lam), t_solver=float(t), status=st, sec=time.time()-t0)

if __name__ == '__main__':
    d = int(sys.argv[1]); n = int(sys.argv[2]); alphas = [float(a) for a in sys.argv[3].split(',')]
    kinds = sys.argv[4]; out = sys.argv[5]; ms = int(sys.argv[6])
    mu = d*(d+1)/4
    jobs = []
    for a in alphas:
        m = int(round(mu - a*d))
        for k in kinds:
            for r in range(n):
                seed = (ms * 1000003 + d*10007 + int(round((a+10)*100))*101 + ord(k)) * 100000 + r
                jobs.append((k, d, m, seed))
    with Pool(8) as P, open(out, 'w') as f:
        for res in P.imap_unordered(one, jobs, chunksize=4):
            res['alpha_eff'] = (mu - res['m'])/d
            res['zeta'] = CSTAR*d*res['tau']
            f.write(json.dumps(res) + '\n')
