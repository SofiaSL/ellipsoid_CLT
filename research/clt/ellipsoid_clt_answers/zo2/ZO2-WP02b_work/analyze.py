import json, glob, math
import numpy as np
rows = []
for f in sorted(glob.glob('drift_d*_A0.0_th1.0.json'), key=lambda s: int(s.split('_d')[1].split('_')[0])):
    D = json.load(open(f)); R = D['records']; N = len(R)
    g = lambda k: np.array([r[k] for r in R])
    se = lambda x: float(np.std(x, ddof=1) / math.sqrt(len(x)))
    b = g('b'); mu = g('sum_mu'); muq = g('sum_muq'); e12 = g('sum_eta1') * g('sum_eta2'); diag = g('diag_eta')
    rows.append(dict(d=D['d'], m=D['m'], n_inst=N, K=D['K'],
                     mean_b=float(b.mean()), se_b=se(b), sd_b=float(b.std(ddof=1)),
                     mean_sum_mu=float(mu.mean()), se_sum_mu=se(mu), sd_sum_mu=float(mu.std(ddof=1)),
                     mean_sum_mu_LOOquad=float(muq.mean()), se_sum_mu_LOOquad=se(muq),
                     E_sum_eta_sq=float(e12.mean()), se_E_sum_eta_sq=se(e12),
                     diag_sum_E_eta_sq=float(diag.mean()), se_diag=se(diag),
                     cross_sum_estimate=float(e12.mean() - diag.mean()),
                     q_median=float(np.median(g('q_med'))), q_loo_median=float(np.median(g('qloo_med'))),
                     beta_dX_op_median=float(np.median(g('beta_dX_op_med'))), dX_F_median=float(np.median(g('dX_F_med'))),
                     y_rms_median=float(np.median(g('y_rms'))), d_purity_median=float(np.median(g('d_purity'))),
                     Xop_median=float(np.median(g('Xop'))), mean_Z=float(g('Z').mean()),
                     max_grad=float(g('grad').max())))
print(json.dumps(rows, indent=1))
json.dump(rows, open('drift_summary.json', 'w'), indent=1)
