import json, glob, numpy as np
out = {'radial_dual': {}, 'increments': {}}
q = lambda a: [float(x) for x in np.quantile(a, [0.1, 0.5, 0.9])]
for f in sorted(glob.glob('rd_d*_a*.json'), key=lambda s: (int(s.split('_d')[1].split('_')[0]), s)):
    D = json.load(open(f)); I = D['instances']; d = D['params']['d']
    per_u_dS = [np.mean([r['dS'] for r in x['recs']]) for x in I]          # d E_r[sum c^2 y^2|u] estimate
    all_dS = [r['dS'] for x in I for r in x['recs']]
    dW2 = [r['dW2'] for x in I for r in x['recs']]
    lG = [x['lmin_G0'] for x in I]
    F = [r['F'] for x in I for r in x['recs']]
    ratio = [x['varF_r'] / x['poincare_rhs'] for x in I if x['varF_r'] is not None]
    es = [x['recs'][0]['dF_angle1_sq'] for x in I]
    m = I[0]['m']
    bound_chk = [r['sum_y2'] * x['lmin_G0'] <= r['W2'] - 1 / d + 1e-9 for x in I for r in x['recs']]
    out['radial_dual'][f] = dict(d=d, alpha=D['params']['alpha'], m=m, n_u=len(I), R=D['params']['R'],
        per_u_dE_S_quantiles=q(per_u_dS), per_u_dE_S_mean=float(np.mean(per_u_dS)), pooled_dS_max=float(max(all_dS)),
        dW2_quantiles=q(dW2), lmin_G0_quantiles=q(lG), rankW_median=float(np.median([r['rankW'] for x in I for r in x['recs']])),
        F_mean=float(np.mean(F)), F_sd=float(np.std(F)),
        varr_over_poincare_quantiles=q(ratio), frac_varr_le_poincare=float(np.mean(np.array(ratio) <= 1)),
        efron_stein_m_over4_EdF2=[float(m / 4 * np.mean(es)), float(m / 4 * np.std(es) / np.sqrt(len(es)))],
        gram_dual_inequality_holds=bool(all(bound_chk)), max_solver_gap=float(max(r['gap'] for x in I for r in x['recs'])),
        max_abs_sum_y_minus_1=float(max(abs(r['sum_y'] - 1) for x in I for r in x['recs'])))
for f in sorted(glob.glob('inc_d*.json'), key=lambda s: int(s.split('_d')[1].split('.')[0])):
    D = json.load(open(f)); I = D['instances']; d = D['params']['d']; m = I[0]['m']
    de = np.array([x['delta'] for x in I]); F = np.array([x['F'] for x in I])
    out['increments'][f] = dict(d=d, m=m, n=len(I), min_delta=float(de.min()), d_mean_delta=[float(d * de.mean()), float(d * de.std() / np.sqrt(len(de)))],
        m_E_delta2=[float(m * np.mean(de ** 2)), float(m * np.std(de ** 2) / np.sqrt(len(de)))], var_F=float(F.var(ddof=1)),
        ES_bound_2mEdelta2=float(2 * m * np.mean(de ** 2)), d2_delta_quantiles=q(d * d * de ** 2))
json.dump(out, open('summary.json', 'w'), indent=1)
for k, v in out['radial_dual'].items(): print(k, v['m'], 'dES', [round(x, 2) for x in v['per_u_dE_S_quantiles']], 'dW2', [round(x, 2) for x in v['dW2_quantiles']], 'lG0', [round(x, 3) for x in v['lmin_G0_quantiles']], 'rk', v['rankW_median'], 'F', round(v['F_mean'], 2), round(v['F_sd'], 2), 'VP', [round(x, 2) for x in v['varr_over_poincare_quantiles']], 'ES', [round(x, 2) for x in v['efron_stein_m_over4_EdF2']], v['gram_dual_inequality_holds'])
for k, v in out['increments'].items(): print(k, v)
