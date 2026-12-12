import json, glob, numpy as np
from math import erf, sqrt
Phi=lambda x: 0.5*(1+erf(x/sqrt(2)))
rows=[]
for fn in sorted(glob.glob('closure_d*_a*.json')):
    J=json.load(open(fn)); s=J['summary']; P=J['per_instance']
    Z=np.array(P['Z']); A=np.array(P['A']); C=np.array(P['C']); ok=np.array(P['gradnorm'])<1e-8; Z,A,C=Z[ok],A[ok],C[ok]
    q=np.quantile(Z,[0,.2,.4,.6,.8,1]); bins=[]
    for k in range(5):
        ix=(Z>=q[k])&(Z<=q[k+1]); bins.append(dict(Z_mid=float(np.median(Z[ix])),E_C_given_Z_over_EC=float(C[ix].mean()/C.mean()),E_A_given_Z=float(A[ix].mean())))
    zs=(Z-Z.mean())/Z.std()
    r=dict(s); r.update(skew_Z=float(np.mean(zs**3)),exkurt_Z=float(np.mean(zs**4)-3),gauss_pred_P=Phi(Z.mean()/Z.std()),
           binned=bins,cv_C=float(C.std()/C.mean()))
    if 'Crad' in P:
        Cr=np.array(P['Crad'])[ok]; r['radial_share_of_EC']=float(Cr.mean()/C.mean()); r['median_row_participation']=float(np.median(np.array(P['npart'])[ok]))
    rows.append(r)
json.dump(rows,open('closure_summary.json','w'),indent=1)
for r in rows:
    print({k:(round(v,4) if isinstance(v,float) else v) for k,v in r.items() if k not in ('binned','a_eff_ci','master_seed','secs','N')})
    print('   binned:',[(round(b['Z_mid'],3),round(b['E_C_given_Z_over_EC'],3),round(b['E_A_given_Z'],3)) for b in r['binned']], 'a_eff_ci',[round(x,2) for x in r['a_eff_ci']])
