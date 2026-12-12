"""CC-Q01.5: exact-rational primal and dual certificates for the trace margin of selected
rank-one instances (independent of the handoff's rational_certificates.py).

Instance: g_i are dyadic rationals (float64 normals rounded to multiples of 2^-24), so the
rows A_i = g_i g_i^T are exact rationals and the instance is exactly specified by the
integers round(2^24 g).  Float FAP/IPM output is only a hint:
  primal: X0 float -> rational; exact correction X = X0 + D with D in S chosen so that
          Tr X = d and <A_j - A_1, X> = 0 exactly (solve the exact (m x m) Gram system in
          the basis {I, A_j-A_1}); then t = rational just below lambda_min(X) and an exact
          LDL^T of X - tI with all pivots > 0 proves X >= tI, so tau >= t.
  dual:   Z = c0 I + sum_j c_j (A_j - A_1) with rational c (exactly in S); if c0 shift makes
          Z PSD (exact LDL pivots >= 0 after adding s I), weak duality gives
          tau <= d (c0+s) / Tr Z exactly.
The label is RIGOROUS (exact arithmetic) when lower>0 or upper<0.
Usage: python3 rational_cert.py OUT.json d n_instances"""
import sys, os, json, time
from fractions import Fraction as Fr
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
import scipy.linalg as sla
sys.path.insert(0, str(_CLT / 'ellipsoid_clt_answers/WP06_artifacts'))
import ellcore as ec

SCALE = 2 ** 24


def ldl_pd(M):
    """Exact symmetric Gaussian elimination; returns min pivot (Fraction) or None if a
    zero pivot appears with nonzero remainder (then not PD)."""
    n = len(M)
    A = [row[:] for row in M]
    minpiv = None
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return piv
        minpiv = piv if minpiv is None or piv < minpiv else minpiv
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / piv
                for j in range(k + 1, n):
                    A[i][j] -= f * A[k][j]
    return minpiv


def solve_exact(G, b):
    n = len(G)
    A = [G[i][:] + [b[i]] for i in range(n)]
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(A[i][k]))
        A[k], A[p] = A[p], A[k]
        piv = A[k][k]
        for i in range(k + 1, n):
            f = A[i][k] / piv
            if f:
                for j in range(k, n + 1):
                    A[i][j] -= f * A[k][j]
    x = [Fr(0)] * n
    for i in range(n - 1, -1, -1):
        s = A[i][n] - sum(A[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / A[i][i]
    return x


def mat_from(fn, d):
    return [[fn(i, j) for j in range(d)] for i in range(d)]


def certify(d, rep, seed_master=0xCC01_5):
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(seed_master, spawn_key=(d, rep))))
    m = ec.m_rule(d, 0.0)
    gi = np.round(rng.standard_normal((m, d)) * SCALE).astype(np.int64)
    g = gi / SCALE
    cd = ec.Coords(d)
    F = cd.rank_one_rows(g)
    inst = ec.TraceInstance(cd, F)
    ip = ec.ipm_trace_margin(inst)
    t0 = time.time()
    G = [[Fr(int(x), SCALE) for x in row] for row in gi]
    # basis of S: B_0 = I, B_j = A_j - A_1 (j=1..m-1); inner products exact
    def inner_A(a, b):            # <g_a g_a^T, g_b g_b^T> = (g_a . g_b)^2
        s = sum(G[a][k] * G[b][k] for k in range(d)); return s * s
    def inner_AX(a, X):           # g_a^T X g_a
        return sum(G[a][i] * sum(X[i][j] * G[a][j] for j in range(d)) for i in range(d))
    nrm = [sum(x * x for x in G[a]) for a in range(m)]      # Tr A_a
    # Gram of basis {I, A_j - A_0}
    n = m
    Gram = [[Fr(0)] * n for _ in range(n)]
    Gram[0][0] = Fr(d)
    for j in range(1, m):
        Gram[0][j] = Gram[j][0] = nrm[j] - nrm[0]
    AA = [[None] * m for _ in range(m)]
    for a in range(m):
        for b in range(a, m):
            AA[a][b] = AA[b][a] = inner_A(a, b)
    for i in range(1, m):
        for j in range(i, m):
            Gram[i][j] = Gram[j][i] = AA[i][j] - AA[i][0] - AA[0][j] + AA[0][0]
    # ---- primal
    X0 = ip['X']
    X = mat_from(lambda i, j: Fr(X0[min(i, j)][max(i, j)]).limit_denominator(2 ** 40), d)
    # residuals: r_0 = Tr X - d, r_j = <A_j - A_0, X>
    ax = [inner_AX(a, X) for a in range(m)]
    r = [sum(X[i][i] for i in range(d)) - d] + [ax[j] - ax[0] for j in range(1, m)]
    c = solve_exact(Gram, [-x for x in r])       # D = c_0 I + sum c_j (A_j - A_0)
    def D(i, j):
        v = c[0] if i == j else Fr(0)
        for k in range(1, m):
            v += c[k] * (G[k][i] * G[k][j] - G[0][i] * G[0][j])
        return v
    Xc = mat_from(lambda i, j: X[i][j] + D(i, j), d)
    lam = np.linalg.eigvalsh(np.array([[float(x) for x in row] for row in Xc]))
    t = Fr(lam[0] - 1e-9 * max(1, abs(lam[0]))).limit_denominator(2 ** 40)
    piv = ldl_pd(mat_from(lambda i, j: Xc[i][j] - (t if i == j else 0), d))
    primal_ok = piv is not None and piv > 0
    # ---- dual
    Zc = ip['dual_rec']['Z']
    # coefficients in basis {I, A_j - A_0} by float least squares, then rationalize
    Mb = np.column_stack([cd.vecI] + [F[j] - F[0] for j in range(1, m)])
    cf = np.linalg.lstsq(Mb, cd.svec(Zc), rcond=None)[0]
    cq = [Fr(x).limit_denominator(2 ** 40) for x in cf]
    def Z(i, j):
        v = cq[0] if i == j else Fr(0)
        for k in range(1, m):
            v += cq[k] * (G[k][i] * G[k][j] - G[0][i] * G[0][j])
        return v
    Zm = mat_from(Z, d)
    lz = np.linalg.eigvalsh(np.array([[float(x) for x in row] for row in Zm]))
    s = Fr(max(0.0, -lz[0]) + 1e-12 * max(1, abs(lz[-1]))).limit_denominator(2 ** 50)
    pz = ldl_pd(mat_from(lambda i, j: Zm[i][j] + (s if i == j else 0), d))
    dual_ok = pz is not None and pz > 0
    trZ = d * (cq[0] + s) + sum(cq[k] * (nrm[k] - nrm[0]) for k in range(1, m))
    upper = d * (cq[0] + s) / trZ if trZ > 0 else None
    lower = t if primal_ok else None
    lab = None
    if lower is not None and lower > 0:
        lab = 'feasible_strict_exact'
    elif upper is not None and upper < 0:
        lab = 'infeasible_exact'
    return dict(d=d, m=m, rep=rep, seed=[seed_master, d, rep], scale=SCALE,
                g_integers_sha256=__import__('hashlib').sha256(gi.tobytes()).hexdigest(),
                float_ipm=[ip['lower'], ip['upper']],
                exact_lower=str(lower) if lower is not None else None, exact_lower_float=float(lower) if lower is not None else None,
                exact_upper=str(upper) if upper is not None else None, exact_upper_float=float(upper) if upper is not None else None,
                primal_LDL_min_pivot_positive=bool(primal_ok), dual_LDL_min_pivot_positive=bool(dual_ok),
                exact_label=lab, seconds=time.time() - t0)


if __name__ == '__main__':
    out, d, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    res = []
    for rep in range(n):
        r = certify(d, rep); res.append(r)
        print(json.dumps({k: r[k] for k in ['d', 'rep', 'exact_lower_float', 'exact_upper_float', 'exact_label', 'seconds']}), flush=True)
    json.dump(res, open(out, 'w'), indent=1)
