"""Summaries of hist_d*.json, ov_*.json, laws_*.json -> summary.json (cluster-by-instance uncertainty)."""
import json, glob, numpy as np
from scipy.stats import kstest, ks_2samp
out = {}
for f in sorted(glob.glob('hist_d*.json')):
    D = json.load(open(f)); I = D['instances']; d = D['params']['d']
    pits = [s['pit'] for x in I for s in x['steps'] if not s['degenerate']]
    z = [(s['a'] - s['a_mean']) / s['a_sd'] for x in I for s in x['steps'] if not s['degenerate']]
    inv = max([s.get('invariance_err', 0) for x in I for s in x['steps']] + [0])
    ratio = [x['sum_xperp2'] / x['two_Nstar2'] for x in I if x['two_Nstar2'] > 0]
    mono = all(all(x['steps'][i + 1]['step'] <= x['steps'][i]['step'] * (1 + 1e-9) + 1e-14 for i in range(len(x['steps']) - 1)) for x in I)
    xps = all(s['xperp'] <= s['step'] * (1 + 1e-9) + 1e-12 for x in I for s in x['steps'])
    prof = {}
    for x in I:
        v0 = x['profile'][0]['var']
        for P in x['profile']:
            q = prof.setdefault(P['depth'], dict(var=[], rel=[], poinc=[], ok=[], varL=[], bL=[], okL=[], n=[], exh=[]))
            q['var'].append(P['var']); q['n'].append(P['n']); q['exh'].append(P['exhausted'])
            if v0 > 0: q['rel'].append(P['var'] / v0)
            if P.get('poinc') is not None: q['poinc'].append(P['poinc']); q['ok'].append(P['var'] <= P['poinc'])
            if P.get('traj_bound') is not None:
                q['varL'].append(P['var_L']); q['bL'].append(P['traj_bound']); q['okL'].append(P['var_L'] <= P['traj_bound'] + 1e-15)
    cl = lambda a: [float(np.mean(a)), float(np.std(a, ddof=1) / np.sqrt(len(a)))] if len(a) > 1 else [float(np.mean(a)) if a else None, None]
    profs = {str(j): dict(n_instances=len(q['var']), mean_var=cl(q['var']), d2_mean_var=[c * d * d if c is not None else None for c in cl(q['var'])],
                          mean_rel_to_depth0=cl(q['rel']), median_rel=float(np.median(q['rel'])) if q['rel'] else None,
                          mean_poincare_bound=cl(q['poinc']), frac_var_below_poincare=float(np.mean(q['ok'])) if q['ok'] else None,
                          median_poincare_over_var=float(np.median(np.array(q['poinc']) / np.maximum(np.array(q['var'])[:len(q['poinc'])], 1e-300))) if q['poinc'] else None,
                          mean_var_L=cl(q['varL']), mean_traj_bound=cl(q['bL']), frac_varL_below_bound=float(np.mean(q['okL'])) if q['okL'] else None,
                          frac_exhausted=float(np.mean(q['exh'])), mean_n=float(np.mean(q['n'])))
             for j, q in sorted(prof.items())}
    xperp_by_j = {}
    for x in I:
        for s in x['steps']:
            if not s['degenerate']: xperp_by_j.setdefault(s['j'], []).append(s['xperp'])
    out[f] = dict(d=d, m=D['params']['m'], p=I[0]['p'], n_instances=len(I), params=D['params'],
                  n_nondeg_reveals=len(pits), pit_ks_pvalue=float(kstest(pits, 'uniform').pvalue) if pits else None,
                  z_mean=float(np.mean(z)), z_var=float(np.var(z, ddof=1)), max_invariance_err=float(inv),
                  max_sum_xperp2_over_2Nstar2=float(max(ratio)) if ratio else None, steps_monotone=bool(mono), xperp_le_step=bool(xps),
                  instances_with_no_reveal=int(sum(x['nondegenerate_reveals'] == 0 for x in I)),
                  reveals_per_instance=[x['nondegenerate_reveals'] for x in I], p_minus_m=I[0]['p'] - D['params']['m'],
                  tau=cl([x['tau'] for x in I]), max_tau_gap=float(max(x['tau_gap'] for x in I)),
                  median_xperp_by_query={str(j): float(np.median(v)) for j, v in sorted(xperp_by_j.items()) if j <= 12},
                  profile=profs)
for f in sorted(glob.glob('ov_*.json')):
    D = json.load(open(f)); P = D['params']; B = D['batches']
    nodes = P['rho_nodes'] + [1.0]
    om = {}
    for b in B:
        if b['rho'] == 0.0 and b['seed'] >= P['seed'] + 99000: continue
        om.setdefault(b['rho'], []).extend(b['omega'])
    tau0 = [t for b in B if b['seed'] >= P['seed'] + 99000 for t in b['tau']]
    allt = [t for b in B for t in b['tau']]
    es = [e for b in B for e in b['es']]
    rows = []
    for r in nodes:
        v = np.array(om[r]); rows.append(dict(rho=r, omega=float(v.mean()), se=float(v.std(ddof=1) / np.sqrt(len(v))), n=len(v)))
    w = P['weights']; integ = sum(wi * rr['omega'] for wi, rr in zip(w, rows[:-1])); ise = np.sqrt(sum((wi * rr['se']) ** 2 for wi, rr in zip(w, rows[:-1])))
    t0 = np.array(tau0); vt = t0.var(ddof=1); vse = np.sqrt(max(np.mean((t0 - t0.mean()) ** 4) - vt ** 2, 0) / len(t0))
    ta = np.array(allt); va = ta.var(ddof=1)
    esb = P['m'] / 2 * np.mean(es); esse = P['m'] / 2 * np.std(es, ddof=1) / np.sqrt(len(es))
    out[f] = dict(params=P, fd_check=D['fd'], omega_curve=rows, integral=[float(integ), float(ise)], var_tau_indep=[float(vt), float(vse)], n_var=len(t0),
                  var_tau_all_samples=float(va), n_all=len(ta), efron_stein_bound=[float(esb), float(esse)], max_solver_gap=float(max(b['maxgap'] for b in B)))
for f in sorted(glob.glob('laws_*.json')):
    D = json.load(open(f)); P = D['params']; res = {}
    for b in D['batches']:
        key = f"{b['kind']}_{b['par']}"; q = res.setdefault(key, dict(ones=[], gen=[], red=[], tr=[], fro=[], cyc=[]))
        for r in b['rec']:
            q['ones'].append(r['ones']); q['gen'].append(r['gen']); q['red'].append(r['red']); q['tr'].append(r['trQQ']); q['fro'].append(r['fro'])
            if r['cyc'] is not None: q['cyc'].append(r['cyc'])
    s = {}
    for key, q in res.items():
        G = np.array(q['gen']); R = np.array(q['red'])
        s[key] = dict(n=len(G), common_dims=sorted(set(q['ones'])), cyclic_dims=sorted(set(q['cyc'])),
                      mean_sum_cos2=[float(G.sum(1).mean()), float(R.sum(1).mean())],
                      ks_pvalue_max_cos2=float(ks_2samp(G.max(1), R.max(1)).pvalue), ks_pvalue_min_cos2=float(ks_2samp(G.min(1), R.min(1)).pvalue),
                      ks_pvalue_sum_cos2=float(ks_2samp(G.sum(1), R.sum(1)).pvalue),
                      mean_trQQprime=float(np.mean(q['tr'])), mean_fro2_Q_minus_Qprime=float(np.mean(q['fro'])),
                      check_trQQ_identity_max_err=None)
    out[f] = dict(params=P, laws=s)
json.dump(out, open('summary.json', 'w'), indent=1)
print(json.dumps(out, indent=1)[:6000])
