"""Q06.5: coupled-sample comparison of margins in several gauges for the rank-one
ensemble (independent IPM oracle, certified fp_aposteriori brackets):
  tau_tr   trace-d equal-measurement margin of v_i (DEF_MARGIN)
  tau_aff  affine margin, <v_i v_i^T, X> = 1
  tau_pol  polar form: unit directions u_i, RHS b_i = 1/|v_i|^2 (must equal tau_aff exactly)
  tau_wh   affine margin of whitened points C^{-1/2} v_i (equals its own trace margin)
and checks the deterministic relations FND-C019 and U-C009 on every sample.
Writes whitening_instances.jsonl and whitening_report.json."""
import json, os, sys, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from multiprocessing import Pool
import ellcore as ec

MASTER = 0xC0FFEE_06_05


def one(task):
    d, alpha, rep = task
    ss = np.random.SeedSequence(entropy=MASTER, spawn_key=(d, int(round(10 * alpha)) + 100, rep))
    rng = np.random.Generator(np.random.PCG64(ss))
    cd = ec.Coords(d)
    m = ec.m_rule(d, alpha)
    F, v = ec.sample_rank_one(cd, m, rng, return_points=True)
    C = (d / m) * v.T @ v
    ev, EV = np.linalg.eigh(C)
    eps = float(max(abs(ev[0] - 1), abs(ev[-1] - 1)))
    t_tr = ec.ipm_trace_margin(ec.TraceInstance(cd, F))
    t_aff = ec.AffineInstance(cd, F).margin()
    r2 = np.sum(v ** 2, 1)
    u = v / np.sqrt(r2)[:, None]
    t_pol = ec.AffineInstance(cd, cd.rank_one_rows(u), b=1 / r2).margin()
    w = v @ ((EV / np.sqrt(ev)) @ EV.T)
    t_wh = ec.AffineInstance(cd, cd.rank_one_rows(w)).margin()
    mid = lambda r: 0.5 * (r['lower'] + r['upper'])
    rec = dict(d=d, m=m, alpha_grid=alpha, alpha_eff=ec.alpha_eff(d, m), rep=rep,
               seed=dict(master=MASTER, spawn_key=[d, int(round(10 * alpha)) + 100, rep]),
               eps_opnorm_C_minus_I=eps,
               tau_tr=[t_tr['lower'], t_tr['upper']], tau_aff=[t_aff['lower'], t_aff['upper']],
               tau_pol=[t_pol['lower'], t_pol['upper']], tau_wh=[t_wh['lower'], t_wh['upper']],
               dual_ok=[bool(t_aff['ok']), bool(t_pol['ok']), bool(t_wh['ok'])])
    a, b = mid(t_tr), mid(t_aff)
    rec['affine_dual_y_l2sq'] = float(np.sum(t_pol['y'] ** 2)) if t_pol['ok'] else None
    # FND-C019 (requires eps<=1/4, |tau_tr|<=1/4)
    rec['FND_C019_assumptions_met'] = bool(eps <= 0.25 and abs(a) <= 0.25)
    rec['FND_C019_diff_bound_holds'] = bool(abs(b - a) <= 3 * eps * abs(a) + 1e-6)
    if a >= 0:
        rec['FND_C019_positive_sharpening_holds'] = bool(a / (1 + eps) - 1e-6 <= b <= a / (1 - eps) + 1e-6) if eps < 1 else None
    # U-C009 (requires (1-eps)I<=C<=(1+eps)I, eps<1)
    c = mid(t_wh)
    rec['U_C009_assumptions_met'] = bool(eps < 1)
    rec['U_C009_bound_holds'] = bool(abs(c - b) <= eps * abs(b) + 1e-6)
    rec['polar_equals_affine'] = bool(abs(mid(t_pol) - b) < 1e-6)
    signs = [np.sign(x) for x in (a, b, c)]
    rec['signs_agree'] = bool(len(set(signs)) == 1)
    return rec


def main():
    dlist = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [8, 12, 16, 24, 32]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    tasks = [(d, al, r) for d in dlist for al in (-0.5, 0.0, 0.5) for r in range(n)]
    tasks.sort(key=lambda t: -t[0])
    t0 = time.time()
    with Pool(16) as pool:
        recs = pool.map(one, tasks, chunksize=1)
    with open('whitening_instances.jsonl', 'w') as fh:
        for r in recs:
            fh.write(json.dumps(r) + '\n')
    rep = dict(elapsed_s=time.time() - t0, master_seed=MASTER, by_d=[])
    cs, d_ = ec.C_STAR, None
    for d in dlist:
        R = [r for r in recs if r['d'] == d]
        mid = lambda iv: 0.5 * (iv[0] + iv[1])
        ztr = np.array([cs * d * mid(r['tau_tr']) for r in R])
        zaf = np.array([cs * d * mid(r['tau_aff']) for r in R])
        zwh = np.array([cs * d * mid(r['tau_wh']) for r in R])
        eps = np.array([r['eps_opnorm_C_minus_I'] for r in R])
        dd = zaf - ztr
        dw = zwh - zaf
        rep['by_d'].append(dict(
            d=d, n=len(R), eps_median=float(np.median(eps)), eps_max=float(eps.max()),
            eps_times_sqrt_d_median=float(np.median(eps) * np.sqrt(d)),
            FND_C019_assumptions_met_fraction=float(np.mean([r['FND_C019_assumptions_met'] for r in R])),
            FND_C019_bound_violations=int(sum(not r['FND_C019_diff_bound_holds'] for r in R if r['FND_C019_assumptions_met'])),
            FND_C019_bound_holds_even_outside_assumptions_fraction=float(np.mean([r['FND_C019_diff_bound_holds'] for r in R])),
            positive_sharpening_violations=int(sum(r.get('FND_C019_positive_sharpening_holds') is False for r in R)),
            U_C009_bound_violations=int(sum(not r['U_C009_bound_holds'] for r in R if r['U_C009_assumptions_met'])),
            U_C009_assumptions_met_fraction=float(np.mean([r['U_C009_assumptions_met'] for r in R])),
            polar_equals_affine_all=bool(all(r['polar_equals_affine'] for r in R)),
            sign_disagreements=int(sum(not r['signs_agree'] for r in R)),
            zeta_aff_minus_zeta_tr=dict(mean=float(dd.mean()), se=float(dd.std(ddof=1) / np.sqrt(len(dd))),
                                        mean_abs=float(np.abs(dd).mean()), max_abs=float(np.abs(dd).max())),
            zeta_wh_minus_zeta_aff=dict(mean=float(dw.mean()), se=float(dw.std(ddof=1) / np.sqrt(len(dw))),
                                        mean_abs=float(np.abs(dw).mean()), max_abs=float(np.abs(dw).max())),
            zeta_tr_mean_minus_alpha_eff=float(np.mean(ztr - np.array([r['alpha_eff'] for r in R]))),
            zeta_aff_mean_minus_alpha_eff=float(np.mean(zaf - np.array([r['alpha_eff'] for r in R]))),
            zeta_wh_mean_minus_alpha_eff=float(np.mean(zwh - np.array([r['alpha_eff'] for r in R]))),
            var_zeta_tr=float(ztr.var(ddof=1)), var_zeta_aff=float(zaf.var(ddof=1)), var_zeta_wh=float(zwh.var(ddof=1)),
            dual_failures=int(sum(not all(r['dual_ok']) for r in R)),
        ))
    json.dump(rep, open('whitening_report.json', 'w'), indent=1)
    for b in rep['by_d']:
        print(b['d'], b['eps_median'], b['sign_disagreements'], b['FND_C019_bound_violations'], b['U_C009_bound_violations'],
              b['zeta_aff_minus_zeta_tr'], b['zeta_wh_minus_zeta_aff'])


if __name__ == '__main__':
    main()
