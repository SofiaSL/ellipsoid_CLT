"""Deterministic regression suite for WP06 (numerical_protocol.deterministic_regression_cases
and foundation validation checks FND-V001..V007).  Writes tests_report.json."""
import json, sys, time
import numpy as np
import scipy.linalg as sla
from scipy.optimize import linprog
from ellcore import *

rng = np.random.default_rng(20261208)
report = []


def rec(name, ok, **info):
    report.append(dict(test=name, passed=bool(ok), **info))
    print(('PASS ' if ok else 'FAIL ') + name, {k: v for k, v in info.items() if not isinstance(v, (list, dict))})


# ---------------------------------------------------------------- coordinates
for d in [2, 3, 5, 8]:
    cd = Coords(d)
    A = rng.standard_normal((d, d)); A = A + A.T
    B = rng.standard_normal((d, d)); B = B + B.T
    err = abs(cd.svec(A) @ cd.svec(B) - np.trace(A @ B))
    err2 = np.abs(cd.smat(cd.svec(A)) - A).max()
    rec(f'svec_isometry_d{d}', err < 1e-12 and err2 < 1e-14, abs_err_inner=float(err), roundtrip=float(err2))
d = 4; cd = Coords(d); n = 200000
Z = rng.standard_normal((n, d, d)); G = 0.5 * (Z + np.transpose(Z, (0, 2, 1)))
gv = cd.svec(G)
cov = gv.T @ gv / n
mean_err = np.abs(gv.mean(0)).max(); cov_err = np.abs(cov - np.eye(cd.p)).max()
rec('frobenius_gaussian_coords_iid_N01_d4', mean_err < 0.02 and cov_err < 0.03,
    max_abs_mean=float(mean_err), max_abs_cov_minus_I=float(cov_err), n=n,
    note='Monte Carlo check; tolerance ~5 standard errors')

# ---------------------------------------------------------------- projector identities
for ens in ['rank_one', 'haar']:
    for d in [4, 8, 16, 32]:
        cd = Coords(d)
        m = m_rule(d, 0.0)
        F = sample_rank_one(cd, m, rng) if ens == 'rank_one' else sample_haar(cd, m, rng)
        inst = TraceInstance(cd, F)
        x1, x2 = rng.standard_normal(cd.p), rng.standard_normal(cd.p)
        checks = dict(
            trY_minus_d=abs(np.trace(inst.Y) - d),
            contrasts_dot_Y=float(np.abs(inst.H.T @ (F @ inst.y)).max() / np.abs(F).max()),
            PiY_minus_Y=float(np.abs(inst.Pi(inst.y) - inst.y).max()),
            PiI_minus_I=float(np.abs(inst.Pi(cd.vecI) - cd.vecI).max()),
            QI=float(np.abs(inst.Qp(cd.vecI)).max()),
            selfadjoint=float(abs(x1 @ inst.Pi(x2) - inst.Pi(x1) @ x2)),
            idempotent=float(np.abs(inst.Pi(inst.Pi(x1)) - inst.Pi(x1)).max()),
            orthonormality=float(np.abs(inst.Qm.T @ inst.Qm - np.eye(m)).max()),
            dimS=int(np.sum(inst.svals_M > 1e-10 * inst.svals_M[0])),
        )
        ok = all(v < 1e-9 for k, v in checks.items() if k != 'dimS') and checks['dimS'] == m
        rec(f'projector_identities_{ens}_d{d}_m{m}', ok, sigma_min_M=float(inst.sigma_min_M),
            cond_M=float(inst.cond_M), defect_norm_PiL_I=float(inst.defect), **checks)

# ---------------------------------------------------------------- residual identities (FND-V004/V005)
for d in [3, 6, 10]:
    cd = Coords(d); m = m_rule(d, 0.0)
    inst = TraceInstance(cd, sample_rank_one(cd, m, rng))
    for trial in range(3):
        W = rng.standard_normal((d, d)); W = W + W.T
        s = rng.uniform(-1, 1)
        TW, lam, V = inst.dr_step(W, s)
        r = W - TW
        Wp = (V * np.clip(lam, 0, None)) @ V.T
        e1 = np.abs(inst.Pi(cd.svec(r)) - 0.5 * (inst.Pi(cd.svec(W)) - cd.svec(s * np.eye(d) - inst.Y))).max()
        e2 = np.abs(inst.Qp(cd.svec(r)) - inst.Qp(cd.svec(Wp))).max()
        Xlo = inst.Y - cd.smat(inst.Qp(cd.svec(W)))
        e3 = np.abs(inst.Pi(cd.svec(Xlo)) - inst.y).max()
        QP = cd.smat(inst.Qp(cd.svec(Wp))); rr = np.abs(np.linalg.eigvalsh(QP)).max()
        Zhi = Wp - QP + rr * np.eye(d)
        e4 = np.linalg.eigvalsh(Zhi)[0]
        e5 = abs(np.trace(Zhi) - (np.trace(Wp) + d * rr))
        rec(f'residual_identities_d{d}_t{trial}', e1 < 1e-11 and e2 < 1e-11 and e3 < 1e-11 and e4 > -1e-11 and e5 < 1e-11,
            Pi_identity=float(e1), Q_identity=float(e2), Pi_Xlo_minus_Y=float(e3),
            lam_min_Zhi=float(e4), trace_Zhi=float(e5))

# ---------------------------------------------------------------- FND-V001: S=span(I)
for d in [3, 7]:
    cd = Coords(d)
    F = rng.standard_normal((1, cd.p))  # m=1: no contrasts, S = R I
    inst = TraceInstance(cd, F)
    okY = np.abs(inst.Y - np.eye(d)).max() < 1e-12
    o = dr_margin(inst, 1e-12, time_limit=10)
    errs = []
    for s in [0.5, 1.0, 1.7, 3.0]:
        W = np.zeros((d, d))
        for k in range(200):
            W, lam, V = inst.dr_step(W, s)
        lam, V = np.linalg.eigh(W)
        Up = (V * np.clip(lam, 0, None)) @ V.T
        errs.append(float(np.abs(Up - max(s - 1, 0) * np.eye(d)).max()))
    rec(f'FND-V001_span_I_d{d}', okY and abs(o['lower'] - 1) < 1e-10 and abs(o['upper'] - 1) < 1e-10 and max(errs) < 1e-10,
        tau_bracket=[o['lower'], o['upper']], U_theta_errors=errs, termination=o['termination_reason'])

# ---------------------------------------------------------------- FND-V002: S=Sym_d
for d in [3, 6]:
    cd = Coords(d)
    Y0 = rng.standard_normal((d, d)); Y0 = Y0 + Y0.T
    Y0 = Y0 - (np.trace(Y0) - d) / d * np.eye(d)       # Tr Y0 = d
    y0 = cd.svec(Y0)
    Qf, _ = sla.qr(y0[:, None], mode='full')
    Bperp = Qf[:, 1:].T                                 # basis of Y0^perp (p-1 rows)
    F = np.vstack([Bperp, np.zeros(cd.p)])              # contrasts span Y0^perp
    inst = TraceInstance(cd, F)
    okY = np.abs(inst.Y - Y0).max() < 1e-10
    o = dr_margin(inst, 1e-9, time_limit=20)
    lm = np.linalg.eigvalsh(Y0)[0]
    errs = []
    for s in [lm - 0.3, lm + 0.2, lm + 1.0]:
        W = np.zeros((d, d))
        for k in range(80):
            W, lam, V = inst.dr_step(W, s)
        lam, V = np.linalg.eigh(W)
        Up = (V * np.clip(lam, 0, None)) @ V.T
        ev, EV = np.linalg.eigh(s * np.eye(d) - Y0)
        errs.append(float(np.abs(Up - (EV * np.clip(ev, 0, None)) @ EV.T).max()))
    rec(f'FND-V002_full_space_d{d}', okY and o['lower'] <= lm + 1e-9 and o['upper'] >= lm - 1e-9 and o['upper'] - o['lower'] < 1e-8 and max(errs) < 1e-9,
        lam_min_Y=float(lm), tau_bracket=[o['lower'], o['upper']], U_theta_errors=errs)


# ---------------------------------------------------------------- general synthetic S: three independent methods
def lp_cutting_plane(inst, iters=600, tol=1e-8):
    """Kelley cutting planes with HiGHS LP: maximize t s.t. u^T (Y + N z) u >= t
    for accumulated unit vectors u, |z|_inf <= Rbox.  Upper bound = LP value
    (valid only if the box is inactive, checked), lower = lambda_min(Y+Nz)."""
    cd = inst.cd; d = cd.d
    N = inst.N; nn = N.shape[1]
    cuts = [np.eye(d)[i] for i in range(d)]
    Rbox = 50.0
    best_lo, ub = -np.inf, np.inf
    for k in range(iters):
        U = np.array(cuts)
        Fu = cd.rank_one_rows(U)                  # svec(u u^T)
        Arow = -(Fu @ N)                           # -(u^T N z u)
        A = np.column_stack([Arow, np.ones(len(cuts))])
        bvec = Fu @ inst.y
        c = np.zeros(nn + 1); c[-1] = -1
        res = linprog(c, A_ub=A, b_ub=bvec, bounds=[(-Rbox, Rbox)] * nn + [(None, None)], method='highs')
        z, t = res.x[:-1], res.x[-1]
        ub = t
        X = inst.Y + cd.smat(N @ z)
        lam, V = np.linalg.eigh(X)
        best_lo = max(best_lo, lam[0])
        if ub - best_lo < tol:
            break
        cuts.append(V[:, 0])
    box_active = bool(np.abs(z).max() > 0.99 * Rbox)
    return best_lo, ub, k + 1, box_active


for d in [3, 4, 5]:
    for ens in ['rank_one', 'haar']:
        for alpha in [-0.5, 0.5]:
            cd = Coords(d)
            m = max(2, m_rule(d, alpha))
            F = sample_rank_one(cd, m, rng) if ens == 'rank_one' else sample_haar(cd, m, rng)
            inst = TraceInstance(cd, F)
            o = dr_margin(inst, 1e-6, time_limit=30)
            fa = fap_margin(inst, 1e-7, time_limit=30)
            ip = ipm_trace_margin(inst)
            lo_lp, ub_lp, kk, box = lp_cutting_plane(inst)
            lo = max(o['lower'], ip['lower']); hi = min(o['upper'], ip['upper'])
            consistent = (o['lower'] <= ip['upper'] + 1e-12 and ip['lower'] <= o['upper'] + 1e-12
                          and fa['lower'] <= ip['upper'] + 1e-12 and ip['lower'] <= fa['upper'] + 1e-12
                          and fa['lower'] <= o['upper'] + 1e-12 and o['lower'] <= fa['upper'] + 1e-12
                          and lo_lp <= min(o['upper'], ip['upper']) + 1e-9 and ub_lp >= max(o['lower'], ip['lower']) - 1e-9)
            rec(f'synthetic_SDP_{ens}_d{d}_m{m}', consistent and not box,
                dr=[o['lower'], o['upper']], fap=[fa['lower'], fa['upper']], fap_iterations=fa['iterations'], ipm=[ip['lower'], ip['upper']], lp_cutting_plane=[float(lo_lp), float(ub_lp)],
                lp_iterations=kk, dr_iterations=o['iterations'])

# ---------------------------------------------------------------- FND-V003: boundary tau=0, query s=0
d = 4; cd = Coords(d); m = m_rule(d, 0.0)
F = sample_rank_one(cd, m, rng)
inst = TraceInstance(cd, F)
ip = ipm_trace_margin(inst)
X = ip['X']
lamX, VX = np.linalg.eigh(X)
# shift the instance so that tau = 0 exactly: replace Y by Y - tau*I... keep S, change Y within S cap L:
# Y' = (Y - t I) * d/(d - t d) has the same slice up to affine scaling; tau' = 0 when t = tau.
tau0 = 0.5 * (ip['lower'] + ip['upper'])
inst.Y = (inst.Y - tau0 * np.eye(d)) / (1 - tau0); inst.y = cd.svec(inst.Y)
W = np.zeros((d, d))
B0 = -inst.Y
D0 = np.linalg.norm(B0) + np.sqrt(np.linalg.norm(B0) ** 2 + (np.sqrt(d) * np.linalg.norm(B0) - np.trace(B0)) ** 2)
normsP, bounds = [], []
for k in range(1, 20001):
    W, lam, V = inst.dr_step(W, 0.0)
    if k in (100, 1000, 10000, 20000):
        lam, V = np.linalg.eigh(W)
        normsP.append(float(np.sqrt(np.sum(np.clip(lam, 0, None) ** 2))))
        bounds.append(float(3 * D0 * (k + 1) ** -0.25))
lo, hi, _, Pm = inst.fp_certs(W)
ok = all(a <= b for a, b in zip(normsP, bounds)) and all(normsP[i + 1] < normsP[i] for i in range(len(normsP) - 1)) \
    and lo <= 1e-7 and hi >= -1e-7
rec('FND-V003_boundary_tau0_query0', ok, normP_at_k_100_1e3_1e4_2e4=normsP, FND_C008_bound=bounds,
    fp_lower=float(lo), fp_upper=float(hi), tau_shift_ipm=float(tau0),
    note='At the breakpoint U_0=0 exactly; ||W_+|| decays sublinearly (no linear rate at the breakpoint) within the FND-C008 bound; '
         'certificates bracket 0. Y re-centred so that tau=0 up to IPM accuracy ~1e-8.')

# ---------------------------------------------------------------- FND-V006/V007 and congruence regression
for d in [5, 8]:
    cd = Coords(d); m = m_rule(d, 0.0)
    Fv, v = sample_rank_one(cd, m, rng, return_points=True)
    g = v * np.sqrt(d)
    Fg = cd.rank_one_rows(g)
    tv = ipm_trace_margin(TraceInstance(cd, Fv)); tg = ipm_trace_margin(TraceInstance(cd, Fg))
    av = AffineInstance(cd, Fv).margin(); ag = AffineInstance(cd, Fg).margin()
    # scalar covariance: A_i -> A_i / a   => affine margin scales by a
    a = 1.7
    aa = AffineInstance(cd, Fv / a).margin()
    ok = (abs(tv['lower'] - tg['lower']) < 1e-6 and abs(av['lower'] / d - ag['lower']) < 1e-6
          and abs(aa['lower'] - a * av['lower']) < 1e-6)
    rec(f'FND-V006_V007_scaling_d{d}', ok, trace_v=tv['lower'], trace_g=tg['lower'], aff_v=av['lower'],
        aff_g_times_d=ag['lower'] * d, aff_scaled_over_a=aa['lower'] / a)

# ---------------------------------------------------------------- whitening: whitened trace margin == whitened affine margin
for d in [5, 8]:
    cd = Coords(d); m = m_rule(d, 0.0)
    Fv, v = sample_rank_one(cd, m, rng, return_points=True)
    C = (d / m) * v.T @ v
    ev, EV = np.linalg.eigh(C); Cmh = (EV / np.sqrt(ev)) @ EV.T
    u = v @ Cmh
    Fu = cd.rank_one_rows(u)
    tw = ipm_trace_margin(TraceInstance(cd, Fu)); aw = AffineInstance(cd, Fu).margin()
    av = AffineInstance(cd, Fv).margin()
    eps = float(np.abs(ev - 1).max())
    ok = abs(tw['lower'] - aw['lower']) < 1e-6 and abs(aw['lower'] - av['lower']) <= eps * abs(av['lower']) + 1e-6
    rec(f'whitening_identities_d{d}', ok, trace_whitened=tw['lower'], affine_whitened=aw['lower'],
        affine_unwhitened=av['lower'], eps_opnorm_C_minus_I=eps)

# ---------------------------------------------------------------- frame C4=C22=-3/2 at m=d=2
th = np.linspace(0, 2 * np.pi, 200001)[:-1]
X1 = np.sqrt(2) * np.cos(2 * th)
EX2, EX4 = X1.var(), (X1 ** 4).mean()
C4_num = EX4 - 3 * EX2 ** 2
m_ = 2
Bm = np.diag([1, -1]) / np.sqrt(2)
P = np.trace(Bm @ Bm) ** 2; Qv = 2 * np.trace(Bm @ Bm) ** 2
U = 2 * np.trace(np.linalg.matrix_power(Bm, 4)); Vv = np.trace(np.linalg.matrix_power(Bm, 4))
Dm = (m_ - 1) * (m_ + 1) * (m_ + 4) * (m_ + 6)
C4_f = 4 * m_ * (m_ + 2) / ((m_ + 4) * (m_ + 6)) * (U + Vv) - 8 * (m_ + 3) / ((m_ + 4) * (m_ + 6)) * (P + Qv)
C22_f = 8 * (m_ ** 2 + 5 * m_ + 3) / Dm * P + 2 * (m_ ** 3 - 4 * m_ ** 2 - 20 * m_ - 12) / ((m_ - 1) * Dm) * Qv \
    - 4 * m_ * (m_ + 2) * (m_ + 3) / Dm * U + 12 * m_ * (m_ + 2) / Dm * Vv
# X2 = -X1 for the second column of a 2x2 orthogonal matrix
C22_num = (X1 ** 2 * X1 ** 2).mean() - EX2 * EX2 - 2 * (X1 * -X1).mean() ** 2
rec('frame_C4_C22_m2_d2', abs(C4_num + 1.5) < 1e-9 and abs(C4_f + 1.5) < 1e-12 and abs(C22_f + 1.5) < 1e-12 and abs(C22_num + 1.5) < 1e-9,
    C4_quadrature=float(C4_num), C22_quadrature=float(C22_num), C4_formula=float(C4_f), C22_formula=float(C22_f))

npass = sum(r['passed'] for r in report)
out = dict(schema='WP06_tests_v1', generated=time.strftime('%Y-%m-%dT%H:%M:%S'), seed=20261208,
           n_tests=len(report), n_passed=npass, tests=report)
json.dump(out, open('tests_report.json', 'w'), indent=1, default=float)
print(f'{npass}/{len(report)} passed')
sys.exit(0 if npass == len(report) else 1)
