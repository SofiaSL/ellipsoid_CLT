"""Sequential transition index N = max{m : prefix g_1..g_m admits a PSD fit} (monotone in m),
computed exactly by bracketing the sign of tau_tr on nested prefixes.
For H: nested canonical Gaussian features (exact nested Haar kernels). E N - mu_d is the transition shift.
Usage: python run_seq.py d n kinds outfile master_seed"""
import os
for v in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']: os.environ[v]='1'
import sys, json, time, numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from margin_lib import *
CSTAR = 16/(9*np.pi**2)

def one(args):
    kind, d, seed = args
    rng = np.random.default_rng(seed)
    p = d*(d+1)//2; mu = d*(d+1)/4
    mmax = min(p, int(mu + 4*d) + 2)
    if kind in 'PC':
        from features_polar import features_polar
        Fall = features_polar(d, mmax, rng, 'sym' if kind == 'P' else 'chi')
    else:
        Fall = features(kind, d, mmax, rng)
    cache = {}
    def tau(m):
        if m not in cache:
            cache[m] = tau_tr(Fall[:m], d)[0]
        return cache[m]
    slope = 1.0/(CSTAR*d*d)       # approximate decrease of tau per added point
    lo, hi = None, None           # tau(lo)>=0, tau(hi)<0
    m = int(round(mu))
    t0 = time.time()
    while True:
        t = tau(m)
        if t >= 0: lo = m if lo is None else max(lo, m)
        else: hi = m if hi is None else min(hi, m)
        if lo is not None and hi is not None and hi == lo + 1: break
        if lo is not None and hi is not None:
            tl, th = tau(lo), tau(hi)
            g = lo + tl/(tl - th)*(hi - lo)
            m = int(np.clip(round(g), lo + 1, hi - 1))
            # safeguard: if interval large, move toward midpoint too
            if hi - lo > 4:
                m = int(np.clip(m, lo + 1 + (hi-lo)//8, hi - 1 - (hi-lo)//8))
        else:
            step = t/slope
            m_new = int(round(m + step))
            if t >= 0: m_new = max(m_new, m + 1)
            else: m_new = min(m_new, m - 1)
            if m_new > mmax:
                m_new = mmax
                if tau(mmax) >= 0: lo = mmax; hi = mmax + 1; break
            if m_new < 1: m_new = 1
            m = m_new
    N = lo
    return dict(kind=kind, d=d, seed=seed, N=int(N), shift_over_d=(N - mu)/d, solves=len(cache),
                tau_lo=float(cache.get(lo, np.nan)), tau_hi=float(cache.get(hi, np.nan)), sec=time.time()-t0)

if __name__ == '__main__':
    d = int(sys.argv[1]); n = int(sys.argv[2]); kinds = sys.argv[3]; out = sys.argv[4]; ms = int(sys.argv[5])
    jobs = [(k, d, (ms*1000003 + d*10007 + ord(k))*100000 + r) for r in range(n) for k in kinds]
    with Pool(8) as P, open(out, 'w') as f:
        for res in P.imap_unordered(one, jobs, chunksize=2):
            f.write(json.dumps(res) + '\n'); f.flush()
