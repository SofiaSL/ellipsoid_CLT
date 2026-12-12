"""Summaries of the WP04 numerical runs (prints JSON to stdout)."""
import json, numpy as np, os
here = os.path.dirname(os.path.abspath(__file__))
L = lambda f: json.load(open(os.path.join(here, f)))
out = {}
R = L('stats_alpha0.json')
tab = []
for d in sorted(set(r['d'] for r in R)):
    S = [r for r in R if r['d'] == d and 'error' not in r]
    med = lambda k: float(np.median([r[k] for r in S]))
    q90 = lambda k: float(np.quantile([r[k] for r in S], 0.9))
    row = dict(d=d, m=S[0]['m'], N=len(S),
               frac_strict_complementarity=float(np.mean([r['strict_compl'] for r in S])),
               rankZ_mean=float(np.mean([r['rankZ'] for r in S])), rankW_mean=float(np.mean([r['rankW'] for r in S])),
               d_lambda_max_Z_median=med('d_lmaxZ'), d_froZ2_median=med('d_froZ2'),
               X_op_median=med('Xop'), X_op_q90=q90('Xop'), X_fro2_over_d_median=med('Xfro2_over_d'),
               Y_minus_I_fro2_over_d_median=med('YmI_fro2_over_d'),
               d_y2_median=med('d_y2'), d_y2_q90=q90('d_y2'),
               sqrt_m_ymax_over_y2_median=med('deloc_y'), m_ymax_median=med('m_ymax'),
               lambda_min_K_median=med('lamminK'), lambda_min_K_min=float(min(r['lamminK'] for r in S)),
               C_minus_I_op_median=med('CmI'),
               gammaQ_median=med('gammaQ'), gammaQ_min=float(min(r['gammaQ'] for r in S)),
               gammaP_median=med('gammaP'), gammaP_min=float(min(r['gammaP'] for r in S)),
               P_d_wmin_lt_0p5=float(np.mean([r['d_wmin'] < 0.5 for r in S])),
               P_d_wmin_lt_0p1=float(np.mean([r['d_wmin'] < 0.1 for r in S])),
               d_zmin_median=med('d_zmin'), d_wmin_median=med('d_wmin'),
               F_mean=float(np.mean([r['F'] for r in S])), F_var=float(np.var([r['F'] for r in S])),
               max_certificate_gap=float(max(abs(r['cert_gap']) for r in S)))
    Sq = [r for r in S if 'qp_minus_d2tau' in r]
    if Sq:
        rel = [abs(r['qp_minus_d2tau'] - r['fd_minus_d2tau']) / abs(r['qp_minus_d2tau']) for r in Sq]
        row.update(qp_vs_fd_relerr_max=float(max(rel)),
                   d_times_minus_d2tau_median=float(np.median([d * r['qp_minus_d2tau'] for r in Sq])),
                   d_times_minus_d2tau_max=float(max(d * r['qp_minus_d2tau'] for r in Sq)),
                   crude_bound_over_true_median=float(np.median([r['crude_bound'] / r['qp_minus_d2tau'] for r in Sq])),
                   schur_lammin_median=float(np.median([r['schur_lammin'] for r in Sq])))
    tab.append(row)
out['witness_table'] = tab
Rq = [r for r in R if 'qp_minus_d2tau' in r]
c = np.log([r['d'] * r['qp_minus_d2tau'] for r in Rq])
out['corr_log_curvature_vs_log_d_wmin'] = float(np.corrcoef(c, np.log([r['d_wmin'] for r in Rq]))[0, 1])
out['corr_log_curvature_vs_log_gammaQ'] = float(np.corrcoef(c, np.log([r['gammaQ'] for r in Rq]))[0, 1])
G = L('gradhess.json')
idt = G['identity']
out['identity_checks'] = dict(
    n=len(idt),
    max_rel_err_envelope_gradient=float(max(abs(o['grad_fd'] - o['grad_formula']) / abs(o['grad_fd']) for o in idt)),
    max_abs_err_matrix_identity=float(max(o['identity_err'] for o in idt)),
    max_abs_err_common_direction=float(max(abs(o['common_dir_fd'] - o['common_dir_formula']) for o in idt)),
    max_abs_err_hat_gradient=float(max(abs(o['hat_grad_fd'] - o['hat_grad_formula']) for o in idt)),
    max_hat_identity_residual=float(max(o['hat_identity_norm'] for o in idt)),
    max_abs_hat_invariance_fd=float(max(abs(o['hat_invariance_fd']) for o in idt)),
    common_sector_share_of_grad_norm2_median=float(np.median([o['grad_common_share2_g'] / o['grad_norm2_g'] for o in idt])),
    grad_norm2_g_median=float(np.median([o['grad_norm2_g'] for o in idt])))
H = G['hessian']
ht = []
for d in sorted(set(h['d'] for h in H)):
    S = [h for h in H if h['d'] == d]
    k1 = np.mean([h['grad_norm'] ** 4 for h in S]) ** 0.25
    k2 = np.mean([h['hess_op'] ** 4 for h in S]) ** 0.25
    ht.append(dict(d=d, N=len(S), grad_norm_median=float(np.median([h['grad_norm'] for h in S])),
                   hess_op_median=float(np.median([h['hess_op'] for h in S])),
                   hess_op_max=float(max(h['hess_op'] for h in S)),
                   direct_term_median=float(np.median([h['direct_term_op_bound'] for h in S])),
                   top_eigvec_single_sample_mass_median=float(np.median([h['top_vec_max_sample_mass'] for h in S])),
                   kappa1=float(k1), kappa2=float(k2),
                   chatterjee_bound_with_sigma2_limit=float(2 * np.sqrt(5) * k1 * k2 / (4 / np.pi ** 2 - 0.25)),
                   max_rel_asymmetry=float(max(h['hess_asym_rel'] for h in S))))
out['hessian_table'] = ht
E = L('entropy.json')
out['entropy_checks'] = [dict(d=e['d'], unreg_minus_d2tau=e['unreg_qp_minus_d2tau'],
                              rows=[dict(eps=r['eps'], fd=r['fd_minus_d2phi'], formula=r['formula_minus_d2phi'],
                                         crude_RADC012=r['crude_RADC012']) for r in e['rows']]) for e in E]
if os.path.exists(os.path.join(here, 'influence.json')):
    I = L('influence.json')
    it = []
    for d in sorted(set(r['d'] for r in I)):
        S = [r for r in I if r['d'] == d]
        f = lambda k: [r[k] for r in S]
        it.append(dict(d=d, N=len(S), mean_abs_influence=float(np.mean(f('infl_abs_mean'))),
                       d_times_mean_abs_influence=float(d * np.mean(f('infl_abs_mean'))),
                       max_abs_influence_mean=float(np.mean(f('infl_abs_max'))),
                       sum_sq_influence_mean=float(np.mean(f('infl_sum_sq'))),
                       sum_cube_influence_mean=float(np.mean(f('infl_sum_cube'))),
                       r2_min_mean=float(np.mean(f('r2_min'))), r2_at_max_influence_mean=float(np.mean(f('r2_at_max_infl'))),
                       corr_absinfl_r2_mean=float(np.mean(f('corr_absinfl_r2'))),
                       row_block_op_max_median=float(np.median(f('row_block_op_max'))),
                       row_block_op_max_each=[float(x) for x in f('row_block_op_max')],
                       direct_term_top_sample=[float(max(b['direct'] for b in r['blocks'])) for r in S],
                       top_y_times_m=[float(r['blocks'][0]['y_times_m']) for r in S],
                       top_y_r2=[float(r['blocks'][0]['r2']) for r in S]))
    out['influence_table'] = it
print(json.dumps(out, indent=1))
