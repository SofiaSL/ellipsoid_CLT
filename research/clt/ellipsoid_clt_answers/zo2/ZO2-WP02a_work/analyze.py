import json,glob,numpy as np,collections
allr=[json.loads(l) for f in sorted(glob.glob('runs_d*.jsonl')) for l in open(f)]
KKT_TOL=1e-6
recs=[r for r in allr if r['kkt']<=KKT_TOL]
excl=collections.Counter((r['d'],r['alpha'],r['theta']) for r in allr if r['kkt']>KKT_TOL)
G=collections.defaultdict(list)
for r in recs: G[(r['d'],r['alpha'],r['theta'])].append(r)
rows=[]
for (d,a,t),L in sorted(G.items()):
    c=np.array([r['c'] for r in L]); f=lambda k: float(np.mean([r[k] for r in L]))
    se=lambda x: float(np.std(x,ddof=1)/np.sqrt(len(x))) if len(x)>1 else None
    rows.append(dict(d=d,alpha=a,theta=t,n=len(L),n_excluded_unconverged=excl[(d,a,t)],kkt_tol=KKT_TOL,E_c=float(c.mean()),se_E_c=se(c),E_abs_c=float(np.abs(c).mean()),sd_c=float(c.std(ddof=1)) if len(c)>1 else None,
      E_cS=f('cS'),E_cG=f('cG'),E_FP=f('FP'),E_Hop=f('Hop'),E_HF2_over_d=f('HF2_over_d'),E_d3y2=f('d3y2'),E_Ctilde=f('Ctilde'),
      min_smin_over_d=float(min(r['smin_over_d'] for r in L)),max_kkt=float(max(r['kkt'] for r in L)),max_obj_err_bound=float(max(r['obj_err_bound'] for r in L)),
      E_Z=f('Z'),bridge_checks=sum(1 for r in L if 'bridge_lower_ok' in r),bridge_all_ok=all(r.get('bridge_lower_ok',True) and r.get('bridge_upper_ok',True) for r in L),
      max_abs_dV_minus_tau=max([abs(r['dV_minus_tau']) for r in L if 'dV_minus_tau' in r],default=None)))
json.dump(rows,open('summary.json','w'),indent=1)
for r in rows: print({k:(round(v,3) if isinstance(v,float) else v) for k,v in r.items() if k in('d','alpha','theta','n','E_c','se_E_c','E_abs_c','sd_c','E_FP','E_Hop','E_d3y2','E_Ctilde','min_smin_over_d','max_kkt','bridge_all_ok','max_abs_dV_minus_tau')})
