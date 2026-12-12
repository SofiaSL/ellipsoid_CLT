import json,glob,numpy as np
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
H=json.load(open(str(_CLT / 'ellipsoid_zero_one_round2_handoff.json')))
ref={e['d']:e for e in H['empirical_reanalysis']['endpoint_alpha_zero']}
out=[]
for f in sorted(glob.glob('orig/endpoint_*.jsonl')):
    R=[json.loads(l) for l in open(f)]
    C=np.array([r['C'] for r in R]); Z=np.array([r['Z'] for r in R]); V=np.array([r['V'] for r in R])
    tau=np.array([0.5*sum(r['tau_bracket']) for r in R]); lo=np.array([r['tau_bracket'][0] for r in R]); hi=np.array([r['tau_bracket'][1] for r in R])
    d=R[0]['d']; al=R[0]['alpha']
    e=dict(d=d,alpha=al,n=len(R),mean_C=C.mean(),var_Z=Z.var(ddof=1),mean_Z=Z.mean(),energy_cv=C.std(ddof=1)/C.mean(),
           poincare_even_VarZ_le_EC=bool(Z.var(ddof=1)<=C.mean()), poincare_generic_VarZ_le_2EC=bool(Z.var(ddof=1)<=2*C.mean()),
           ratio_VarZ_over_EC=Z.var(ddof=1)/C.mean(),
           min_abs_V=float(np.abs(V).min()), min_abs_dV_minus_tau=float(np.abs(d*(V-tau)).min()),
           sign_V_eq_sign_tau_frac=float(np.mean(np.sign(V)==np.sign(tau))),
           tau_bracket_straddles_zero=int(np.sum((lo<0)&(hi>0))))
    if al==0.0 and d in ref:
        rr=ref[d]; e['handoff_reanalysis_match']={k:[rr[k],e[kk]] for k,kk in [('mean_energy','mean_C'),('variance_Z','var_Z'),('mean_Z','mean_Z'),('energy_cv','energy_cv')]}
    out.append(e)
json.dump(out,open('cell_checks.json','w'),indent=1,default=float)
for e in out: print({k:(round(v,6) if isinstance(v,float) else v) for k,v in e.items()})
