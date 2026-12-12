"""R02-05: direct Monte Carlo of the signed cavity hazards h_G, h_Q of REV-L05 with an exact SDP oracle.

Rows (agenda normalization): G = canonical Frobenius Gaussian in Sym_d; Q = (g g^T - I)/sqrt2.
Common-level feasibility of rows B_1..B_n  <=>  tau_tr(B_1..B_n) >= 0, where
   tau_tr = max{lambda_min(X): Tr X = d, <B_j - barB, X> = 0}     (trace margin; base agenda TARGET_MARGIN).
A cavity of n-1 rows, each independently G with prob 1-theta and Q with prob theta, is drawn;
if it is feasible (tau_cav >= 0), K fresh G rows and K fresh Q rows are inserted one at a time and
the kill indicators 1{tau_full < 0} are recorded (same cavity for both: cavity-clustered design).
Screen (WP02 Q02.3(b), deterministic): tau_full >= tau_cav - |<D,X*>| ||P D||_op / ||P D||_F^2, D = B - barB_cav,
P = projector onto the cavity slice directions; if the right side is >= 0 the row cannot kill
and no SDP is solved for it.  The screen is exact (a sufficient condition for non-killing).

Usage: python3 -I hazard_sdp.py d alpha theta ncav K seed  > out.jsonl
Interpreter: needs clarabel (pip install clarabel numpy scipy).
"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import scipy.sparse as sp
import clarabel


class Coords:
    def __init__(self, d):
        self.d = d
        self.iu = np.triu_indices(d)
        self.w = np.where(self.iu[0] == self.iu[1], 1.0, np.sqrt(2.0))
        rows, cols = [], []
        for j in range(d):
            for i in range(j + 1):
                rows.append(i); cols.append(j)
        pos = {(a, b): t for t, (a, b) in enumerate(zip(self.iu[0], self.iu[1]))}
        self.perm = np.array([pos[(a, b)] for a, b in zip(rows, cols)])
        self.Ivec = self.svec(np.eye(d))

    def svec(self, X):
        return X[..., self.iu[0], self.iu[1]] * self.w

    def smat(self, v):
        d = self.d
        X = np.zeros(v.shape[:-1] + (d, d))
        X[..., self.iu[0], self.iu[1]] = v / self.w
        X = X + np.swapaxes(X, -1, -2)
        X[..., np.arange(d), np.arange(d)] /= 2
        return X


def row(kind, d, rng):
    if kind == 'G':
        A = rng.standard_normal((d, d))
        return (A + A.T) / 2.0
    g = rng.standard_normal(d)
    return (np.outer(g, g) - np.eye(d)) / np.sqrt(2.0)


def tau_tr(cd, Fv, tol=1e-9, want_X=False):
    d = cd.d
    C = Fv - Fv.mean(0)
    M = np.vstack([C, cd.Ivec[None, :]])
    U, s, Vt = np.linalg.svd(M, full_matrices=True)
    r = int((s > s[0] * 1e-10).sum())
    N = Vt[r:].T
    Ut, st, Vtt = np.linalg.svd(C, full_matrices=False)
    rt = int((st > st[0] * 1e-10).sum())
    VT = Vtt[:rt]
    e = cd.Ivec - VT.T @ (VT @ cd.Ivec)
    Yv = d * e / (e @ cd.Ivec)
    k = N.shape[1]
    A = np.hstack([-N[cd.perm], cd.Ivec[cd.perm][:, None]])
    P = sp.csc_matrix((k + 1, k + 1))
    q = np.zeros(k + 1); q[-1] = -1.0
    st_ = clarabel.DefaultSettings()
    st_.verbose = False
    st_.tol_gap_abs = tol; st_.tol_gap_rel = tol; st_.tol_feas = tol
    st_.max_iter = 400
    solver = clarabel.DefaultSolver(P, q, sp.csc_matrix(A), Yv[cd.perm], [clarabel.PSDTriangleConeT(d)], st_)
    sol = solver.solve()
    x = np.array(sol.x)
    Xv = Yv + N @ x[:k]
    lam = np.linalg.eigvalsh(cd.smat(Xv))[0]
    if want_X:
        return lam, str(sol.status), Xv, N
    return lam, str(sol.status)


def main():
    d = int(sys.argv[1]); alpha = float(sys.argv[2]); theta = float(sys.argv[3])
    ncav = int(sys.argv[4]); K = int(sys.argv[5]); seed = int(sys.argv[6])
    cd = Coords(d)
    n = int(np.floor(d * (d + 1) / 4.0 - alpha * d + 0.5))     # inserted row is the n-th row
    rng = np.random.default_rng(np.random.SeedSequence([5020605, d, int(round(1000 * theta)), int(round(1000 * alpha)), seed]))
    for c in range(ncav):
        t0 = time.time()
        kinds = np.where(rng.random(n - 1) < theta, 'Q', 'G')
        Fv = np.array([cd.svec(row(k, d, rng)) for k in kinds])
        tau_c, stat, Xv, N = tau_tr(cd, Fv, want_X=True)
        rec = dict(d=d, n=n, alpha=alpha, theta=theta, seed=seed, cav=c, nQ_cav=int((kinds == 'Q').sum()),
                   tau_cav=tau_c, status_cav=stat)
        if tau_c >= 0:
            bbar = Fv.mean(0)
            kills = {'G': [], 'Q': []}; nsdp = 0; taus = {'G': [], 'Q': []}
            for kind in ('G', 'Q'):
                for j in range(K):
                    B = cd.svec(row(kind, d, rng))
                    D = B - bbar
                    r = D @ Xv
                    PD = N @ (N.T @ D)
                    nPD2 = PD @ PD
                    op = np.abs(np.linalg.eigvalsh(cd.smat(PD))).max()
                    lb = tau_c - abs(r) * op / nPD2
                    if lb >= 0:
                        kills[kind].append(0); taus[kind].append(None)
                        continue
                    t_full, st2 = tau_tr(cd, np.vstack([Fv, B[None, :]]))
                    nsdp += 1
                    kills[kind].append(int(t_full < 0)); taus[kind].append(t_full)
            rec.update(kill_G=kills['G'], kill_Q=kills['Q'], nsdp=nsdp)
        rec['sec'] = time.time() - t0
        print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
