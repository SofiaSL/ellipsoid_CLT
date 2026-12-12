"""ZO-WP06-Q02: regularized actual-endpoint value and its fully weighted energy.
V = max_{Tr X=d, z} smin_beta(X) - (mu/2)||X-I||_F^2 - (1/(2 lam)) sum_i (<Q_i,X>+z)^2,
smin_beta(X) = -log Tr exp(-beta X)/beta, with ONE regularization for all d:
beta=d^2, lam=1, mu=d^-4 (ZO model_and_units.regularized_endpoint).
Rows Q_i=(g_i g_i^T-I)/sqrt2 with g_i = r_i u_i (r_i ~ chi_d, u_i uniform), m=floor(mu_d-alpha d+1/2).
Fields: r_i=<Q_i,X>+z, y_i=r_i/lam (sum y_i=0), Z=kappa d V,
        C = (kappa d)^2 sum_i y_i^2 ||X g_i||^2   (the endpoint energy, >=0).
Solver: damped Newton with exact Hessian (Daleckii-Krein form of the soft-min Hessian), trace
constraint by a Lagrange multiplier; stops at Newton decrement^2 < 1e-20 (float64).
Nested design for the radial/angular decomposition: angle index a fixes all u_i; radial index
k redraws all r_i.  Seeds: SeedSequence(0x20AE0602, spawn_key=(d, alpha_index, a)) for angles
and (d, alpha_index, a, k) for radii.
Usage: python3 endpoint.py OUT.jsonl d alpha_index n_angles n_radial [workers]"""
import os, sys, json, time, math
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import scipy.linalg as sla
import ellcore as ec
from multiprocessing import Pool
MASTER = 0x20AE0602
ALPHAS = [-1.0, 0.0, 1.0]
KAP = 16 / (9 * math.pi ** 2)


def congruence_matrix(cd, V):
    """P with svec(V^T E V) = P svec(E)."""
    p = cd.p
    B = cd.smat(np.eye(p))                       # p x d x d basis
    return cd.svec(V.T @ B @ V).T                # column k = svec(V^T B_k V)


def smin_parts(cd, x, beta):
    X = cd.smat(x)
    lam, V = np.linalg.eigh(X)
    s = lam - lam[0]
    g = np.exp(-beta * s); T = g.sum(); w = g / T
    val = lam[0] - math.log(T) / beta
    G = (V * w) @ V.T
    # divided differences of g/T
    li, lj = np.meshgrid(lam, lam, indexing='ij')
    gi, gj = np.meshgrid(g, g, indexing='ij')
    with np.errstate(divide='ignore', invalid='ignore'):
        dd = (gi - gj) / (li - lj)
    close = np.abs(li - lj) < 1e-12 * max(1.0, abs(lam).max())
    dd[close] = (-beta * 0.5 * (gi + gj))[close]
    Dm = dd / T
    a = cd.svec(np.diag(w))
    P = congruence_matrix(cd, V)
    Hs = P.T @ ((cd.svec(Dm))[:, None] * P + beta * np.outer(a, a @ P))
    Hs = 0.5 * (Hs + Hs.T)
    return val, cd.svec(G), Hs, X


def solve_endpoint(cd, Fq, beta, lam_, mu, max_newton=400, X0=None):
    p = cd.p
    m = Fq.shape[0]
    Fc = Fq - Fq.mean(0)                         # centering = optimal z eliminated
    Pen = Fc.T @ Fc / lam_
    e = cd.vecI / math.sqrt(cd.d)
    xI = cd.vecI.copy()
    x = xI.copy() if X0 is None else cd.svec(X0) * (cd.d / np.trace(X0))

    def F(x):
        v, _, _, _ = smin_parts(cd, x, beta)
        r = Fc @ x
        return v - 0.5 * mu * np.sum((x - xI) ** 2) - 0.5 * (r @ r) / lam_
    Fx = F(x)
    for it in range(max_newton):
        v, gs, Hs, X = smin_parts(cd, x, beta)
        r = Fc @ x
        grad = gs - mu * (x - xI) - Fc.T @ r / lam_
        H = Hs - mu * np.eye(p) - Pen                 # negative definite on e-perp
        K = np.zeros((p + 1, p + 1)); K[:p, :p] = H; K[:p, p] = e; K[p, :p] = e
        sol = np.linalg.solve(K, np.concatenate([-grad, [0.0]]))
        dx = sol[:p]
        dec = float(grad @ dx)
        if dec < 1e-15 * max(1.0, abs(Fx)):
            break
        t = 1.0
        while True:
            xn = x + t * dx
            Fn = F(xn)
            if Fn >= Fx + 1e-4 * t * (grad @ dx) or t < 1e-12:
                break
            t *= 0.5
        x, Fx = xn, Fn
    X = cd.smat(x)
    r = Fc @ x
    z = -float(np.mean(Fq @ x))
    return dict(V=float(Fx), X=X, r=r, z=z, newton=it + 1, decrement=float(dec))


def one(task):
    d, ai, a, k = task
    alpha = ALPHAS[ai]
    cd = ec.Coords(d)
    m = ec.m_rule(d, alpha)
    ru = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(d, ai, a))))
    U = ru.standard_normal((m, d)); U /= np.linalg.norm(U, axis=1, keepdims=True)
    rr = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(d, ai, a, k))))
    rad = np.sqrt(rr.chisquare(d, m))
    G = U * rad[:, None]
    Fq = (cd.rank_one_rows(G) - cd.vecI[None, :]) / math.sqrt(2)
    t0 = time.time()
    beta, lam_, mu = d ** 2, 1.0, d ** -4.0
    inst = ec.TraceInstance(cd, Fq, need_complement=False)
    o = ec.fap_margin(inst, 1e-3 / (ec.C_STAR * d), time_limit=600)
    sol = solve_endpoint(cd, Fq, beta, lam_, mu, X0=o['X_best'])   # warm start at the certified hard-margin primal
    y = sol['r'] / lam_
    XG = G @ sol['X']                              # rows = (X g_i)^T
    C = (KAP * d) ** 2 * float(np.sum(y ** 2 * np.sum(XG ** 2, 1)))
    return dict(d=d, alpha=alpha, m=m, angle=a, radial=k, seed_angle=[MASTER, d, ai, a], seed_radial=[MASTER, d, ai, a, k],
                regularization=dict(beta=beta, lam=lam_, mu=mu), V=sol['V'], Z=KAP * d * sol['V'], C=C,
                y_l2sq=float(y @ y), sum_y=float(y.sum()), X_frob_dev=float(np.linalg.norm(sol['X'] - np.eye(d))),
                lam_min_X=float(np.linalg.eigvalsh(sol['X'])[0]), newton=sol['newton'], newton_decrement=sol['decrement'], converged=bool(sol["decrement"] < 1e-12),
                tau_bracket=[o['lower'], o['upper']], d_times_V_minus_tau=float(d * (sol['V'] - 0.5 * (o['lower'] + o['upper']))),
                seconds=time.time() - t0, certification='float64 numerical (Newton optimum; FAP bracket a-posteriori); not exact')


if __name__ == '__main__':
    out, d, ai, nA, nR = sys.argv[1], *map(int, sys.argv[2:6])
    w = int(sys.argv[6]) if len(sys.argv) > 6 else 12
    tasks = [(d, ai, a, k) for a in range(nA) for k in range(nR)]
    with Pool(w) as pool, open(out, 'a') as fh:
        for r in pool.imap_unordered(one, tasks, chunksize=2):
            fh.write(json.dumps(r) + '\n'); fh.flush()
    print('done', out)
