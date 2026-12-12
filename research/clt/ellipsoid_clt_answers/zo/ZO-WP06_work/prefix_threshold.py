"""CC-WP01: certified threshold N = largest feasible prefix of ONE nested iid row stream,
for the actual rank-one ensemble R (rows svec(g g^T)) and the Haar control H (canonical
Gaussian rows).  Independent of WP01 code and of the handoff code; reuses only the WP06
oracle ellcore.fap_margin (nu=1 map with FISTA momentum, FND-C009/REV-L02 certificates).

Prefix geometry.  S_m = span{I, A_j - A_1 : 2<=j<=m} is nested in m, so ONE Householder QR
of Mfull = [svec I, A_2-A_1, ..., A_M-A_1] gives Pi_m for every prefix (first m columns).
For prefix m:  Y_m = d*Pi_L I/||Pi_L I||^2 is computed in S_m-coordinates as the unit
vector of R^m orthogonal to the coefficient columns of the contrasts.  Certificates are
evaluated against the data rows exactly as in ellcore (float64 a-posteriori level):
  primal: residuals r=(Tr X - d, <A_j-A_1,X>) repaired by ||r||/sigma_min(R_m);
  dual:   Z = c0 I + sum_j c_j (A_j - A_1) (+ s I), upper = d(c0+s)/Tr Z.
Feasibility is monotone in m along a nested stream, so N is found by bracketing + bisection
with SIGN-ONLY certified queries (stop once lower>=0 or upper<0).  A query that cannot
resolve the sign within its budget is recorded; N is then reported as an interval.

Seeds: SeedSequence(entropy=MASTER, spawn_key=(ens_code, d, rep)), PCG64; ens_code R=1, H=2.
Usage: python3 prefix_threshold.py OUT.jsonl d n [ens] [workers] [rep0]
"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import scipy.linalg as sla
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ellcore as ec
from multiprocessing import Pool

MASTER = 0x20AE0603   # ZO-WP06 Q03 master (new, independent of CC-WP01)
EPS = np.finfo(float).eps


class PrefixInstance:
    """Duck-types the parts of ellcore.TraceInstance used by fap_margin."""

    def __init__(self, cd, Frows, Qf, Rf, m):
        self.cd = cd
        d, p = cd.d, cd.p
        self.m = m
        self.F = Frows[:m]
        self.Qm = Qf[:, :m]
        self.R = Rf[:m, :m]
        self.use_N = False
        sv = sla.svdvals(self.R)
        self.sigma_min_M = sv[-1]
        # Y: X = Qm c with contrast constraints R[:,1:]^T c = 0 and trace d
        C = self.R[:, 1:]                         # m x (m-1)
        if m > 1:
            Qc, _ = sla.qr(C, mode='full')
            n = Qc[:, -1]
        else:
            n = np.ones(1)
        yv = self.Qm @ n
        tr = cd.trace_of_svec(yv)
        self.y = d * yv / tr
        self.Y = cd.smat(self.y)
        self.defect = abs(tr) / np.sqrt(d)
        self.normsq_v = self.F[:, cd.diag_pos].sum(1)

    def Pi(self, x):
        return self.Qm @ (self.Qm.T @ x)

    def Qp(self, x):
        return x - self.Qm @ (self.Qm.T @ x)

    def _resid(self, x):
        cd = self.cd
        meas = self.F @ x
        r = np.concatenate([[cd.trace_of_svec(x) - cd.d], meas[1:] - meas[0]])
        return np.linalg.norm(r) + cd.p * EPS * np.linalg.norm(self.F) * np.linalg.norm(x) * 2

    def certify_primal(self, X):
        cd = self.cd
        x = cd.svec(X)
        res = self._resid(x)
        rep = res / (self.sigma_min_M * (1 - 1e-12))
        lam = np.linalg.eigvalsh(X)
        eigerr = 10 * cd.d * EPS * max(abs(lam[0]), abs(lam[-1]))
        return dict(lower=float(lam[0] - eigerr - rep), lam_min_raw=float(lam[0]),
                    repair_bound=float(rep), eig_err=float(eigerr), constraint_residual=float(res))

    def certify_dual(self, Pmat):
        cd = self.cd
        x = cd.svec(Pmat)
        coef = sla.solve_triangular(self.R, self.Qm.T @ x)
        c0, cj = coef[0], coef[1:]
        Zvec = self.F[1:].T @ cj - (cj.sum()) * self.F[0]
        Z = cd.smat(Zvec) + c0 * np.eye(cd.d)
        lam = np.linalg.eigvalsh(Z)
        eigerr = 10 * cd.d * EPS * max(abs(lam[0]), abs(lam[-1])) \
            + cd.p * EPS * np.linalg.norm(self.F) * (np.abs(cj).sum() + abs(cj.sum()))
        s = max(0.0, -(lam[0] - eigerr))
        trZ = float(cj @ (self.normsq_v[1:] - self.normsq_v[0])) + cd.d * (c0 + s)
        if not trZ > 0:
            return dict(upper=1.0, fallback=True)
        ub = cd.d * (c0 + s) / trZ
        ub += 8 * EPS * (abs(ub) + cd.d * (abs(c0) + s) / trZ)
        return dict(upper=float(ub), fallback=False, shift=float(s / trZ))


def sign_query(cd, Frows, Qf, Rf, m, d, budget_s):
    inst = PrefixInstance(cd, Frows, Qf, Rf, m)
    # sign-only: target width tiny, stop once the bracket excludes 0
    h = 1e-3 / (ec.C_STAR * d * d)
    t0 = time.time()
    o = ec.fap_margin(inst, h, time_limit=budget_s, sign_only=True)
    lab = 1 if o['lower'] >= 0 else (0 if o['upper'] < 0 else None)
    return lab, o['lower'], o['upper'], o['iterations'], time.time() - t0


def run_one(task):
    ens, d, rep, budget_s = task
    code = {'R': 1, 'H': 2}[ens]
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(code, d, rep))))
    cd = ec.Coords(d)
    mu = d * (d + 1) / 4
    Mmax = min(cd.p - 1, int(np.ceil(mu + 5 * d)))
    if ens == 'R':
        g = rng.standard_normal((Mmax, d))
        Frows = cd.rank_one_rows(g)
    else:
        Frows = rng.standard_normal((Mmax, cd.p))
    t0 = time.time()
    Mfull = np.column_stack([cd.vecI, (Frows[1:] - Frows[0]).T])
    Qf, Rf = sla.qr(Mfull, mode='economic')
    tqr = time.time() - t0
    cache = {}

    def lab(m):
        if m not in cache:
            cache[m] = sign_query(cd, Frows, Qf, Rf, m, d, budget_s)
        return cache[m][0]
    # bracket: feasible at lo, infeasible at hi
    m0 = int(round(mu))
    step = max(2, d // 4)
    lo, hi = None, None
    l0 = lab(m0)
    if l0 is None:
        lo_u = hi_u = m0
    if l0 == 1:
        lo = m0; m = m0
        while True:
            m = min(m + step, Mmax)
            L = lab(m)
            if L == 0: hi = m; break
            if L == 1: lo = m
            if m >= Mmax: break
            step *= 2
    elif l0 == 0:
        hi = m0; m = m0
        while True:
            m = max(m - step, 1)
            L = lab(m)
            if L == 1: lo = m; break
            if L == 0: hi = m
            if m <= 1: break
            step *= 2
    unresolved_m = []
    if lo is not None and hi is not None:
        while hi - lo > 1:
            mid = (lo + hi) // 2
            L = lab(mid)
            if L == 1: lo = mid
            elif L == 0: hi = mid
            else:
                unresolved_m.append(mid)
                # try neighbours to keep a valid bracket; N then lies in an interval
                Ll = lab(mid - 1) if mid - 1 > lo else 1
                Lh = lab(mid + 1) if mid + 1 < hi else 0
                if Ll == 1: lo = mid - 1
                if Lh == 0: hi = mid + 1
                break
    N_lo = lo
    N_hi = (hi - 1) if hi is not None else None
    return dict(ensemble=ens, d=d, rep=rep, seed=dict(master=MASTER, spawn_key=[code, d, rep]),
                N_lower=N_lo, N_upper=N_hi, threshold_bracket_collapsed=bool(N_lo is not None and N_hi is not None and N_lo == N_hi),
                certification='float64 numerical sign certificates (FAP + a-posteriori FND-C009 bounds); NOT exact arithmetic',
                mu_d=mu, Mmax=Mmax, queries={str(k): [v[0], v[1], v[2], v[3], round(v[4], 3)] for k, v in sorted(cache.items())},
                unresolved_queries=unresolved_m, qr_seconds=tqr, elapsed=time.time() - t0)


if __name__ == '__main__':
    out, d, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    ens = sys.argv[4] if len(sys.argv) > 4 else 'R'
    workers = int(sys.argv[5]) if len(sys.argv) > 5 else 12
    rep0 = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    tasks = [(ens, d, r, 1800.0) for r in range(rep0, rep0 + n)]
    t0 = time.time()
    with Pool(workers) as pool, open(out, 'a') as fh:
        for k, r in enumerate(pool.imap_unordered(run_one, tasks)):
            fh.write(json.dumps(r) + '\n'); fh.flush()
            print(k, r['d'], r['ensemble'], r['N_lower'], r['N_upper'], round(r['elapsed'], 1), flush=True)
    print('done', time.time() - t0)
