"""Aggregate ZO2-WP03 deletion diagnostics (float64; diagnostics only)."""
import json, glob, numpy as np
kappa = 16/(9*np.pi**2)
rows = []
for f in sorted(glob.glob('del_d*_a*.json'), key=lambda s: (int(s.split('_d')[1].split('_')[0]), s)):
    R = json.load(open(f)); I = R['instances']; d = R['params']['d']; a = R['params']['alpha']; beta = d/(d-2)
    g = lambda k: np.array([x[k] for x in I])
    delta, ym, r, dil, sub = g('delta'), g('ym'), g('r'), g('delta_dil'), g('subgrad')
    maxgap = max(max(x['gaps']) for x in I); tol = 2*maxgap
    s = kappa*d*beta  # phi -> F units
    T1 = np.max(np.abs(g('T1_err')))
    T2 = int(np.sum((delta < -tol) | (delta > sub + tol)))
    T3 = int(np.sum(np.abs(ym*r) > dil + tol))
    Nsec = -r/ym  # secant susceptibility, phi units (y_m and r have opposite sign)
    rec = dict(file=f, d=d, alpha=a, n=len(I), max_solver_gap=maxgap, T1_maxerr=T1, T2_violations=T2, T3_violations=T3,
               dE_deltaF=float(d*np.mean(s*delta)), d2E_deltaF2=float(d**2*np.mean((s*delta)**2)),
               d2E_subgradF2=float(d**2*np.mean((s*sub)**2)), d2E_dilF2=float(d**2*np.mean((s*dil)**2)),
               med_Nsec_over_d=float(np.median(Nsec/d)), q10_Nsec_over_d=float(np.quantile(Nsec/d, .1)),
               E_d_fresh2=float(d*np.mean(g('fresh')**2)), E_d_cav2=float(d*np.mean(g('cavpart')**2)),
               E_d2_r4=float(d**2*np.mean(r**4)),
               med_X0F2_over_d=float(np.median(g('X0F2_over_d'))), mean_X0F2_over_d=float(np.mean(g('X0F2_over_d'))),
               med_lmaxXcav=float(np.median(g('lmaxXcav'))), med_trX_over_d=float(np.median(g('trX_over_d'))),
               med_dy2=float(np.median(g('dy2'))), mean_dy2=float(np.mean(g('dy2'))),
               d4_E_ym4_times_m=float(d**6*np.mean(ym**4)), corr_ym2_r2=float(np.corrcoef(ym**2, r**2)[0,1]),
               ratio_joint_over_product=float(np.mean(ym**2*r**2)/(np.mean(ym**2)*np.mean(r**2))))
    rows.append(rec)
for r_ in rows: print(json.dumps({k:(round(v,4) if isinstance(v,float) else v) for k,v in r_.items()}))
json.dump(rows, open('summary.json','w'), indent=1)
