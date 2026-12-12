import json,glob,sys
saved={}
for f in glob.glob('orig/endpoint_*.jsonl'):
    for l in open(f):
        r=json.loads(l); saved[(r['d'],r['alpha'],r['angle'],r['radial'])]=r
R=[json.loads(l) for l in open('rerun_results.jsonl')]
R.sort(key=lambda r:(r['d'],r['alpha'],r['angle'],r['radial']))
rows=[]
for r in R:
    s=saved[(r['d'],r['alpha'],r['angle'],r['radial'])]
    o,f,p=r['orig'],r['fixed'],r['fixed_polished']
    row=dict(d=r['d'],alpha=r['alpha'],angle=r['angle'],radial=r['radial'],
      saved_V=s['V'],saved_C=s['C'],saved_newton=s['newton'],
      orig_rerun_minus_saved_V=o['V']-s['V'], orig_rerun_minus_saved_C=o['C']-s['C'],
      tau_bracket_equal=(r['tau_bracket']==s['tau_bracket']),
      orig_newton=o['newton'],orig_stop_rule_met=o['stop_rule_met'],orig_proj_grad=o['proj_grad_norm'],orig_d_obj_err_bound=o['d_obj_err_bound'],
      orig_X_err_bound_strongconc=o['X_frob_err_bound'],orig_X_err_bound_via_ref=o['X_frob_err_bound_via_reference'],orig_C_err_bound_via_ref=o['C_err_bound_via_reference'],
      fixed_newton=f['newton'],fixed_stop_rule_met=f['stop_rule_met'],fixed_proj_grad=f['proj_grad_norm'],fixed_d_obj_err_bound=f['d_obj_err_bound'],fixed_C_err_bound=f['C_err_bound'],
      pol_proj_grad=p['proj_grad_norm'],pol_d_obj_err_bound=p['d_obj_err_bound'],pol_X_err_bound=p['X_frob_err_bound'],pol_C_err_bound=p['C_err_bound'],
      d_dV_saved_vs_polished=r['d']*(p['V']-s['V']), dC_saved_vs_polished=p['C']-s['C'], dZ_saved_vs_polished=p['Z']-s['Z'],
      dlam_min=p['lam_min_X']-s['lam_min_X'],
      sign_V_tau_saved=[s['V']>0, sum(s['tau_bracket'])>0], sign_V_polished=p['V']>0,
      sign_dVt_saved=s['d_times_V_minus_tau']>0, sign_dVt_polished=p['d_times_V_minus_tau']>0)
    rows.append(row)
json.dump(rows,open('rerun_comparison.json','w'),indent=1)
def mx(k,ab=True): return max(abs(x[k]) if ab else x[k] for x in rows)
summ=dict(n=len(rows),
  orig_rerun_reproduces_saved_max_absdiff_V=mx('orig_rerun_minus_saved_V'), orig_rerun_reproduces_saved_max_absdiff_C=mx('orig_rerun_minus_saved_C'),
  tau_brackets_reproduced=all(x['tau_bracket_equal'] for x in rows),
  orig_stop_rule_met=sum(x['orig_stop_rule_met'] for x in rows), fixed_stop_rule_met=sum(x['fixed_stop_rule_met'] for x in rows),
  max_orig_proj_grad=mx('orig_proj_grad'), max_orig_d_obj_err_bound=mx('orig_d_obj_err_bound'),
  max_orig_X_err_bound_strongconc=mx('orig_X_err_bound_strongconc'), max_orig_X_err_bound_via_ref=mx('orig_X_err_bound_via_ref'), max_orig_C_err_bound_via_ref=mx('orig_C_err_bound_via_ref'),
  max_fixed_proj_grad=mx('fixed_proj_grad'), max_fixed_d_obj_err_bound=mx('fixed_d_obj_err_bound'), max_fixed_C_err_bound=mx('fixed_C_err_bound'),
  max_pol_proj_grad=mx('pol_proj_grad'), max_pol_d_obj_err_bound=mx('pol_d_obj_err_bound'), max_pol_X_err_bound=mx('pol_X_err_bound'), max_pol_C_err_bound=mx('pol_C_err_bound'),
  max_abs_d_dV_saved_vs_polished=mx('d_dV_saved_vs_polished'), max_abs_dC_saved_vs_polished=mx('dC_saved_vs_polished'), max_abs_dZ=mx('dZ_saved_vs_polished'),
  max_rel_dC=max(abs(x['dC_saved_vs_polished'])/x['saved_C'] for x in rows), max_abs_dlam_min=mx('dlam_min'),
  sign_V_changes=sum((x['saved_V']>0)!=x['sign_V_polished'] for x in rows), sign_dVt_changes=sum(x['sign_dVt_saved']!=x['sign_dVt_polished'] for x in rows),
  newton_orig_mean=sum(x['orig_newton'] for x in rows)/len(rows), newton_fixed_mean=sum(x['fixed_newton'] for x in rows)/len(rows))
json.dump(summ,open('rerun_summary.json','w'),indent=1); print(json.dumps(summ,indent=1))
for x in rows: print(x['d'],x['alpha'],x['angle'],x['radial'],x['orig_newton'],x['fixed_newton'],'%.1e %.1e %.1e | dV %.1e dC %.1e Cb %.1e Cbo %.1e'%(x['orig_proj_grad'],x['fixed_proj_grad'],x['pol_proj_grad'],x['d_dV_saved_vs_polished'],x['dC_saved_vs_polished'],x['pol_C_err_bound'],x['orig_C_err_bound_via_ref']))
