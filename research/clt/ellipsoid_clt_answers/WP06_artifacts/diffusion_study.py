"""Q06.4: exact inverse-gamma radial diffusion (RAD-C007) and the two-replica
covariance identity (RAD-C008), with separate error ledgers for
  (i) SDE time discretization (step-size refinement on coupled Brownian paths),
  (ii) time-integral quadrature, (iii) truncation tail after time T, and
  (iv) Monte Carlo error.
Part A validates on f(c)=c and f(c)=c^2 against exact moments (sympy).
Part B applies the identity to the actual polar margin f(c)=d*phi_u(c)
for fixed directions u (pilot) and compares with the direct conditional variance.
Writes diffusion_report.json."""
import json, os, sys, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import sympy as sp
from multiprocessing import Pool
import ellcore as ec

OUT = {}
SEED = 777_2026


# ------------------------------------------------------------------ exact facts
def exact_moments(d, kmax=4):
    return [sp.Rational(1)] + [sp.prod([sp.Rational(d - 2)] * k) / sp.prod([sp.Rational(d - 2 * j) for j in range(1, k + 1)])
                               for k in range(1, kmax + 1)]


def symbolic_checks():
    dd, t, q = sp.symbols('d t q', positive=True)
    res = {}
    for d in [10, 16, 32, 64]:
        M = exact_moments(d)
        qd = sp.Rational(2, d - 2)
        var_c = M[2] - 1
        # f=c: integral q E[c^2] int e^{-t} = q E c^2
        lin = qd * M[2]
        # f=c^2: integrand 4q (E c^4 e^{(-2+2q)t} + E c^3 e^{(-2+2q)t}(e^{(1-2q)t}-1)/(1-2q))
        integrand = 4 * qd * (M[4] * sp.exp((-2 + 2 * qd) * t)
                              + M[3] * sp.exp((-2 + 2 * qd) * t) * (sp.exp((1 - 2 * qd) * t) - 1) / (1 - 2 * qd))
        quad = sp.integrate(integrand, (t, 0, sp.oo))
        var_c2 = M[4] - M[2] ** 2
        res[d] = dict(var_c=str(var_c), var_c_closed_2_over_dminus4=bool(sp.simplify(var_c - sp.Rational(2, d - 4)) == 0),
                      linear_identity_holds=bool(sp.simplify(lin - var_c) == 0),
                      quadratic_identity_holds=bool(sp.simplify(quad - var_c2) == 0),
                      var_c2=float(var_c2))
    return res


def exact_quadratic_integrand(d, tgrid):
    M = [float(x) for x in exact_moments(d)]
    q = 2 / (d - 2)
    e = np.exp((-2 + 2 * q) * tgrid)
    return 4 * q * (M[4] * e + M[3] * e * (np.exp((1 - 2 * q) * tgrid) - 1) / (1 - 2 * q))


def exact_cov_c2(d, T):
    """Cov(c_0^2, c_T^2) from the polynomial eigenfunctions of L_d."""
    M = [float(x) for x in exact_moments(d)]
    q = 2 / (d - 2)
    lam2 = 2 * q - 2
    beta = 2 / (2 * q - 1)
    gam = beta / lam2
    # phi2 = c^2 + beta c + gam, P_T phi2 = e^{lam2 T} phi2 ; E[c_T|c_0]=1+(c_0-1)e^{-T}
    cov_c2_phi2 = (M[4] - M[2] ** 2) + beta * (M[3] - M[2] * M[1])
    cov_c2_c = M[3] - M[2]
    return np.exp(lam2 * T) * cov_c2_phi2 - beta * np.exp(-T) * cov_c2_c


# ------------------------------------------------------------------ simulation
def simulate_paths(d, n, T, dt_fine, rng, C0=None):
    """Exact-in-law J on the grid; C_t = J_t (C_0 + int_0^t J_s^{-1} ds) with the
    integral by the trapezoid rule on the grid.  Returns grid, J, C (n x K+1)."""
    q = 2 / (d - 2)
    K = int(round(T / dt_fine))
    dB = rng.standard_normal((n, K)) * np.sqrt(dt_fine)
    B = np.concatenate([np.zeros((n, 1)), np.cumsum(dB, 1)], 1)
    tg = np.arange(K + 1) * dt_fine
    J = np.exp(-(1 + q) * tg + np.sqrt(2 * q) * B)
    if C0 is None:
        C0 = (d - 2) / rng.chisquare(d, n)
    Ji = 1 / J
    integ = np.concatenate([np.zeros((n, 1)), np.cumsum(0.5 * (Ji[:, 1:] + Ji[:, :-1]) * dt_fine, 1)], 1)
    C = J * (C0[:, None] + integ)
    return tg, J, C, B


def coarsen(tg, B, d, C0, step):
    """Re-simulate on a coarser grid using the SAME Brownian path (subsampled)."""
    q = 2 / (d - 2)
    tc, Bc = tg[::step], B[:, ::step]
    J = np.exp(-(1 + q) * tc + np.sqrt(2 * q) * Bc)
    Ji = 1 / J
    dt = tc[1] - tc[0]
    integ = np.concatenate([np.zeros((B.shape[0], 1)), np.cumsum(0.5 * (Ji[:, 1:] + Ji[:, :-1]) * dt, 1)], 1)
    return tc, J, J * (C0[:, None] + integ)


def part_A():
    rng = np.random.default_rng(SEED)
    out = dict(symbolic=symbolic_checks(), numeric={})
    for d in [10, 16, 32, 64]:
        q = 2 / (d - 2)
        n = 30000
        T = 8.0
        dtf = 0.005
        C0 = (d - 2) / rng.chisquare(d, n)
        tg, J, C, B = simulate_paths(d, n, T, dtf, rng, C0)
        rows = {}
        M = [float(x) for x in exact_moments(d)]
        for step in [1, 2, 4, 8, 16]:
            tc, Jc, Cc = coarsen(tg, B, d, C0, step)
            dt = tc[1] - tc[0]
            # stationarity at t=T and t=1
            iT, i1 = len(tc) - 1, int(round(1 / dt))
            stat = dict(mean_C1=float(Cc[:, i1].mean()), meansq_C1=float((Cc[:, i1] ** 2).mean()),
                        mean_CT=float(Cc[:, iT].mean()), meansq_CT=float((Cc[:, iT] ** 2).mean()))
            # linear: integrand q C0^2 J_t ; quadratic: 4 q C0^3 J_t C_t
            lin_int = q * (C0[:, None] ** 2 * Jc).mean(0)
            quad_samples = 4 * q * C0[:, None] ** 3 * Jc * Cc
            quad_int = quad_samples.mean(0)
            trap = lambda y: float(np.sum(0.5 * (y[1:] + y[:-1])) * dt)
            exact_quad_curve = exact_quadratic_integrand(d, tc)
            # MC standard error of the time integral (per-path integrals are iid)
            per_path_quad = np.sum(0.5 * (quad_samples[:, 1:] + quad_samples[:, :-1]), 1) * dt
            per_path_lin = q * C0 ** 2 * np.sum(0.5 * (Jc[:, 1:] + Jc[:, :-1]), 1) * dt
            tail_lin = (2 / (d - 4)) * np.exp(-T)
            tail_quad = exact_cov_c2(d, T)
            rows[f'dt={dt:g}'] = dict(
                stationarity=stat,
                linear_integral_0_T=trap(lin_int), linear_mc_se=float(per_path_lin.std() / np.sqrt(n)),
                linear_plus_exact_tail=trap(lin_int) + tail_lin,
                quadratic_integral_0_T=trap(quad_int), quadratic_mc_se=float(per_path_quad.std() / np.sqrt(n)),
                quadratic_plus_exact_tail=trap(quad_int) + tail_quad,
                quadratic_exact_curve_quadrature_0_T=trap(exact_quad_curve),
                max_rel_dev_quad_integrand_curve=float(np.max(np.abs(quad_int - exact_quad_curve) / exact_quad_curve)),
                EJ_at_1_vs_exact=[float(Jc[:, i1].mean()), float(np.exp(-1.0))],
                EJ2_at_1_vs_exact=[float((Jc[:, i1] ** 2).mean()), float(np.exp(-2 * (1 - q)))],
            )
        # step extrapolation (Richardson, assuming first-order weak error in dt)
        keys = sorted(rows, key=lambda k: float(k.split('=')[1]))
        q_vals = [rows[k]['quadratic_plus_exact_tail'] for k in keys]
        dts = [float(k.split('=')[1]) for k in keys]
        rich = 2 * q_vals[0] - q_vals[1]
        out['numeric'][d] = dict(
            n_paths=n, T=T, exact=dict(mean=1.0, meansq=M[2], var_c=2 / (d - 4), var_c2=M[4] - M[2] ** 2,
                                       cov_tail_linear_at_T=(2 / (d - 4)) * np.exp(-T),
                                       cov_tail_quadratic_at_T=exact_cov_c2(d, T)),
            by_step=rows,
            richardson_quadratic_first_order=float(rich),
            ledger_quadratic=dict(
                mc_se=rows[keys[0]]['quadratic_mc_se'],
                discretization_estimate=float(abs(q_vals[0] - q_vals[1])),
                quadrature_in_t_estimate=float(abs(rows[keys[0]]['quadratic_exact_curve_quadrature_0_T'] -
                                                  (M[4] - M[2] ** 2 - exact_cov_c2(d, T)))),
                tail_exact=float(exact_cov_c2(d, T)),
                total_error_vs_exact=float(rows[keys[0]]['quadratic_plus_exact_tail'] - (M[4] - M[2] ** 2))),
            note='Same Brownian paths at every step size (fine path subsampled); errors are therefore strongly coupled.',
            domain_note=('The per-path quadratic estimator 4q C0^3 J C_t ~ c^4 has finite variance only if E c^8 < inf, i.e. d > 16. '
                         'For d <= 16 the Monte Carlo SE is not a valid error bar (infinite-variance regime); use the integrand-curve check instead.'))
    return out


# ------------------------------------------------------------------ Part B: actual margin
_G = {}


def _init(d, u):
    cd = ec.Coords(d)
    F = cd.rank_one_rows(u)
    _G['cd'], _G['aff'] = cd, ec.AffineInstance(cd, F)


def _solve(c):
    aff = _G['aff']
    aff.set_rhs(c)
    r = aff.margin()
    return r['lower'], r['upper'], r['y']


def part_B(d=10, n_paths=240, n_direct=3000, T=3.0, dt_sde=0.005, t_eval_step=0.1, workers=16):
    rng = np.random.default_rng(SEED + d)
    m = ec.m_rule(d, 0.0)
    g = rng.standard_normal((m, d))
    u = g / np.linalg.norm(g, axis=1, keepdims=True)
    q = 2 / (d - 2)
    out = dict(d=d, m=m, alpha_eff=ec.alpha_eff(d, m), n_paths=n_paths, n_direct=n_direct, T=T,
               gauge='polar affine margin phi_u(c)=max{lambda_min X: u_i^T X u_i = c_i}; f=d*phi_u(c); grad f = d*y(c), y in D_u')
    with Pool(workers, initializer=_init, initargs=(d, u)) as pool:
        # direct conditional variance
        Cd = (d - 2) / rng.chisquare(d, (n_direct, m))
        R = pool.map(_solve, list(Cd), chunksize=8)
        fdir = d * np.array([0.5 * (a + b) for a, b, _ in R])
        wdir = d * np.max([b - a for a, b, _ in R])
        out['direct'] = dict(mean=float(fdir.mean()), var=float(fdir.var(ddof=1)),
                             var_ci95=[float(fdir.var(ddof=1) * (n_direct - 1) / x) for x in
                                       (__import__('scipy').stats.chi2.ppf(0.975, n_direct - 1),
                                        __import__('scipy').stats.chi2.ppf(0.025, n_direct - 1))],
                             max_normalized_bracket_width=float(wdir),
                             mean_y_l2sq=float(np.mean([np.sum(y ** 2) for _, _, y in R])))
        # diffusion paths for all m coordinates
        n = n_paths
        C0 = (d - 2) / rng.chisquare(d, (n, m))
        K = int(round(T / dt_sde))
        tg = np.arange(K + 1) * dt_sde
        dB = rng.standard_normal((n, m, K)) * np.sqrt(dt_sde)
        B = np.concatenate([np.zeros((n, m, 1)), np.cumsum(dB, 2)], 2)
        J = np.exp(-(1 + q) * tg + np.sqrt(2 * q) * B)
        Ji = 1 / J
        integ = np.concatenate([np.zeros((n, m, 1)), np.cumsum(0.5 * (Ji[..., 1:] + Ji[..., :-1]) * dt_sde, 2)], 2)
        C = J * (C0[..., None] + integ)
        ev = np.arange(0, K + 1, int(round(t_eval_step / dt_sde)))
        te = tg[ev]
        jobs = [C[i, :, k] for i in range(n) for k in ev]
        R = pool.map(_solve, jobs, chunksize=8)
    Y = np.array([y for _, _, y in R]).reshape(n, len(ev), m)
    Fv = d * np.array([0.5 * (a + b) for a, b, _ in R]).reshape(n, len(ev))
    y0 = Y[:, 0, :]
    integrand = d * d * q * np.sum(C0[:, None, :] ** 2 * J[:, :, ev].transpose(0, 2, 1) * y0[:, None, :] * Y, 2)
    curve = integrand.mean(0)
    dt = te[1] - te[0]
    per_path = np.sum(0.5 * (integrand[:, 1:] + integrand[:, :-1]), 1) * dt
    I0T = float(per_path.mean())
    se = float(per_path.std(ddof=1) / np.sqrt(n))
    # quadrature sensitivity: half-resolution trapezoid
    per_path_half = np.sum(0.5 * (integrand[:, 2::2] + integrand[:, :-2:2]), 1) * (2 * dt) if len(te) % 2 == 1 else per_path
    # tail: Cov(f(C_0), f(C_T)) estimated from the same paths (stationary pair)
    fT, f0 = Fv[:, -1], Fv[:, 0]
    tail = float(np.cov(f0, fT)[0, 1])
    tail_se = float(np.std((f0 - f0.mean()) * (fT - fT.mean()), ddof=1) / np.sqrt(n))
    Lf_obs = float(d * np.max(np.linalg.norm(Y, axis=2)))
    coarse_tail = Lf_obs ** 2 * m * (2 / (d - 4)) * np.exp(-(1 - q) * T)
    out['overlap'] = dict(t_grid=te.tolist(), mean_integrand=curve.tolist(),
                          integral_0_T=I0T, integral_mc_se=se,
                          quadrature_half_resolution_difference=float(per_path_half.mean() - I0T),
                          tail_cov_estimate=tail, tail_cov_mc_se=tail_se,
                          coarse_tail_bound_with_observed_lipschitz=float(coarse_tail),
                          coarse_tail_bound_note='uses the observed max d*||y||_2 as L_f; not a proof-level Lipschitz constant',
                          variance_estimate=I0T + tail, variance_estimate_se=float(np.hypot(se, tail_se)),
                          stationarity_check_f0_vs_fT_means=[float(f0.mean()), float(fT.mean())],
                          sde_step=dt_sde)
    # SDE step sensitivity: recompute C with step 4*dt_sde on the same Brownian path at the eval times
    st = 4
    tg4, B4 = tg[::st], B[..., ::st]
    J4 = np.exp(-(1 + q) * tg4 + np.sqrt(2 * q) * B4)
    Ji4 = 1 / J4
    int4 = np.concatenate([np.zeros((n, m, 1)), np.cumsum(0.5 * (Ji4[..., 1:] + Ji4[..., :-1]) * dt_sde * st, 2)], 2)
    C4 = J4 * (C0[..., None] + int4)
    ev4 = ev // st
    dev = np.abs(C4[:, :, ev4] - C[:, :, ev]).max()
    out['overlap']['sde_step_sensitivity_max_abs_C_difference_dt_x4'] = float(dev)
    out['comparison'] = dict(direct_var=out['direct']['var'], overlap_var=I0T + tail,
                             ratio=float((I0T + tail) / out['direct']['var']))
    return out


if __name__ == '__main__':
    t0 = time.time()
    OUT['part_A'] = part_A()
    print('A done', time.time() - t0, flush=True)
    OUT['part_B'] = [part_B(d=10), part_B(d=14, n_paths=160, n_direct=2000)]
    print('B done', time.time() - t0, flush=True)
    OUT['elapsed_s'] = time.time() - t0
    OUT['seed'] = SEED
    json.dump(OUT, open('diffusion_report.json', 'w'), indent=1, default=float)
