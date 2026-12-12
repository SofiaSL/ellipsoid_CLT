"""ZO2-WP00-num (ZO2-Q00.3): re-solve representative saved ZO-WP06 endpoint seeds with the
original solver (comparable quasi-Newton metric) and with the C13-corrected Hessian, from the
same warm start, and certify each final iterate by the strong-concavity bound
    F* - F(x) <= ||P_e grad F(x)||^2 / (2 mu_ridge),     ||x - x*||_F <= ||P_e grad F(x)|| / mu_ridge,
where P_e projects onto the trace-zero plane (svec coordinates are Frobenius-orthonormal) and
F is mu_ridge-strongly concave (smin_beta concave, residual penalty concave, ridge -(mu/2)||X-I||^2).
Float64 evaluation of the gradient: floating-point certificate, not exact.
Predeclared selection: every (d, alpha) file, angles {0,1} x radials {0,1}; plus the single saved
record that hit max_newton (d=12, alpha=-1, angle 3, radial 14) flagged by a pre-scan of the logs.
Usage: python3 rerun.py OUT.jsonl workers"""
import os, sys, json, time, math
os.environ['OMP_NUM_THREADS'] = '1'; os.environ['OPENBLAS_NUM_THREADS'] = '1'; os.environ['MKL_NUM_THREADS'] = '1'
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import ellcore as ec
import endpoint_orig as EO
import endpoint_fixed as EF
from multiprocessing import Pool

MASTER = EO.MASTER; KAP = EO.KAP; ALPHAS = EO.ALPHAS


def build(d, ai, a, k):
    cd = ec.Coords(d)
    m = ec.m_rule(d, ALPHAS[ai])
    ru = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(d, ai, a))))
    U = ru.standard_normal((m, d)); U /= np.linalg.norm(U, axis=1, keepdims=True)
    rr = np.random.Generator(np.random.PCG64(np.random.SeedSequence(MASTER, spawn_key=(d, ai, a, k))))
    rad = np.sqrt(rr.chisquare(d, m))
    G = U * rad[:, None]
    Fq = (cd.rank_one_rows(G) - cd.vecI[None, :]) / math.sqrt(2)
    return cd, m, G, Fq


def grad_F(mod, cd, Fc, x, beta, lam_, mu):
    v, gs, Hs, X = mod.smin_parts(cd, x, beta)
    r = Fc @ x
    F = v - 0.5 * mu * np.sum((x - cd.vecI) ** 2) - 0.5 * (r @ r) / lam_
    g = gs - mu * (x - cd.vecI) - Fc.T @ r / lam_
    return F, g, Hs, r


def certify(cd, Fq, G, x, beta, lam_, mu):
    Fc = Fq - Fq.mean(0)
    e = cd.vecI / math.sqrt(cd.d)
    F, g, _, r = grad_F(EF, cd, Fc, x, beta, lam_, mu)
    pg = g - (g @ e) * e
    npg = float(np.linalg.norm(pg))
    eps = npg ** 2 / (2 * mu)                       # objective-error bound
    rad = npg / mu                                  # Frobenius distance bound to optimizer
    X = cd.smat(x)
    y = r / lam_
    XG = G @ X
    a = np.linalg.norm(XG, axis=1)
    C = (KAP * cd.d) ** 2 * float(np.sum(y ** 2 * a ** 2))
    # worst-case perturbation of C over ||X'-X||_F <= rad (y_i is linear in x with row norm ||Fc_i||)
    dy = np.linalg.norm(Fc, axis=1) * rad; da = np.linalg.norm(G, axis=1) * rad
    dC = (KAP * cd.d) ** 2 * float(np.sum((np.abs(y) + dy) ** 2 * (a + da) ** 2 - y ** 2 * a ** 2))
    trace_err = float(abs(np.trace(X) - cd.d))
    return dict(V=float(F), Z=KAP * cd.d * float(F), C=C, lam_min_X=float(np.linalg.eigvalsh(X)[0]),
                y_l2sq=float(y @ y), proj_grad_norm=npg,
                proj_grad_rel=npg / max(1.0, float(np.linalg.norm(g))),
                obj_err_bound=eps, d_obj_err_bound=cd.d * eps, Z_err_bound=KAP * cd.d * eps,
                X_frob_err_bound=rad, C_err_bound=dC, trace_residual=trace_err)


def polish(cd, Fq, x, beta, lam_, mu, iters=30):
    """Extra corrected-Newton steps accepted only if the projected-gradient norm decreases
    (does not change the optimizer; only sharpens the certificate)."""
    Fc = Fq - Fq.mean(0); p = cd.p
    e = cd.vecI / math.sqrt(cd.d)
    Pen = Fc.T @ Fc / lam_
    def pgn(x):
        _, g, Hs, _ = grad_F(EF, cd, Fc, x, beta, lam_, mu)
        return np.linalg.norm(g - (g @ e) * e), g, Hs
    n0, g, Hs = pgn(x); acc = 0
    for _ in range(iters):
        H = Hs - mu * np.eye(p) - Pen
        K = np.zeros((p + 1, p + 1)); K[:p, :p] = H; K[:p, p] = e; K[p, :p] = e
        dx = np.linalg.solve(K, np.concatenate([-g, [0.0]]))[:p]
        xn = x + dx
        xn = xn + (cd.d - xn[cd.diag_pos].sum()) / cd.d * cd.vecI   # re-impose Tr X = d exactly-ish
        n1, g1, H1 = pgn(xn)
        if n1 < n0:
            x, n0, g, Hs = xn, n1, g1, H1; acc += 1
        else:
            break
    return x, acc


def one(task):
    d, ai, a, k = task
    cd, m, G, Fq = build(d, ai, a, k)
    beta, lam_, mu = d ** 2, 1.0, d ** -4.0
    t0 = time.time()
    inst = ec.TraceInstance(cd, Fq, need_complement=False)
    o = ec.fap_margin(inst, 1e-3 / (ec.C_STAR * d), time_limit=600)
    out = dict(d=d, alpha=ALPHAS[ai], m=m, angle=a, radial=k, seed_angle=[MASTER, d, ai, a],
               seed_radial=[MASTER, d, ai, a, k], regularization=dict(beta=beta, lam=lam_, mu_ridge=mu),
               tau_bracket=[o['lower'], o['upper']])
    xs = {}
    for name, mod in (('orig', EO), ('fixed', EF)):
        s = mod.solve_endpoint(cd, Fq, beta, lam_, mu, X0=o['X_best'])
        x = cd.svec(s['X']); xs[name] = x
        c = certify(cd, Fq, G, x, beta, lam_, mu)
        c.update(newton=s['newton'], newton_decrement=s['decrement'],
                 stop_rule_met=bool(s['decrement'] < 1e-15 * max(1.0, abs(s['V']))))
        c['d_times_V_minus_tau'] = float(d * (c['V'] - 0.5 * (o['lower'] + o['upper'])))
        out[name] = c
        if name == 'fixed':
            xp, acc = polish(cd, Fq, x, beta, lam_, mu)
            cp = certify(cd, Fq, G, xp, beta, lam_, mu); cp['accepted_steps'] = acc
            cp['d_times_V_minus_tau'] = float(d * (cp['V'] - 0.5 * (o['lower'] + o['upper'])))
            out['fixed_polished'] = cp
    # certified distance of the ORIGINAL-run iterate to the optimizer, via the polished reference:
    # ||x_orig - x*|| <= ||x_orig - x_ref|| + ||P grad(x_ref)||/mu_ridge
    dist = float(np.linalg.norm(xs['orig'] - xp))
    r_old = dist + out['fixed_polished']['X_frob_err_bound']
    Fc = Fq - Fq.mean(0); y = Fc @ xs['orig']; Xo = cd.smat(xs['orig']); A_ = np.linalg.norm(G @ Xo, axis=1)
    dy = np.linalg.norm(Fc, axis=1) * r_old; da = np.linalg.norm(G, axis=1) * r_old
    out['orig']['X_frob_dist_to_reference'] = dist
    out['orig']['X_frob_err_bound_via_reference'] = r_old
    out['orig']['C_err_bound_via_reference'] = (KAP * d) ** 2 * float(np.sum((np.abs(y) + dy) ** 2 * (A_ + da) ** 2 - y ** 2 * A_ ** 2))
    out['seconds'] = time.time() - t0
    out['certification'] = 'float64; strong-concavity bound ||P grad||^2/(2 mu_ridge) evaluated in floating point; not exact'
    return out


if __name__ == '__main__':
    outf, w = sys.argv[1], int(sys.argv[2])
    tasks = []
    for d, ais in ((12, (0, 1, 2)), (16, (0, 1, 2)), (24, (0, 1, 2)), (32, (0, 1, 2)), (48, (1,))):
        for ai in ais:
            for a in (0, 1):
                for k in (0, 1):
                    tasks.append((d, ai, a, k))
    tasks.append((12, 0, 3, 14))
    if len(sys.argv) > 3:                       # optional explicit task list (sign-sensitivity supplement)
        tasks = [tuple(t) for t in json.load(open(sys.argv[3]))]
    tasks.sort(key=lambda t: -t[0])
    with Pool(w) as pool, open(outf, 'w') as fh:
        for r in pool.imap_unordered(one, tasks, chunksize=1):
            fh.write(json.dumps(r) + '\n'); fh.flush()
    print('done', outf, len(tasks))
