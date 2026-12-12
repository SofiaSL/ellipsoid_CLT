"""Recover analysis-compatible JSONL from the compact evidence, without re-solving.

Usage: python reconstruct_compact.py compact_observations.json raw_reconstructed.jsonl
This preserves every queried margin and numerical enclosure. Detailed fields not
present in the compact schema are not invented. Raw file hashes will differ.
"""
from pathlib import Path
import sys,json,math
C=16/(9*math.pi**2)

def reconstruct(r):
    d,kind,rep=r['index']
    if 'error' in r:return {'d':d,'ensemble':kind,'replicate':rep,'error':r['error']}
    out={'d':d,'ensemble':kind,'replicate':rep,'seed':r['seed'],'mu_d':d*(d+1)/4,
         'fixed_m':r['fixed_m'],'N':r['N'],'N_interval':r['N_interval'],
         'nested_prefix_coupling':r['nested_prefix_coupling'],'solves':{},'crosschecks':[],
         'rigorous_interval_certificate':False,'reconstructed_from_compact_evidence':True}
    for a in r['solves']:
        m,tau,lo,hi,sign,status,backend,alpha,elapsed,it,eqres,relres,penalty=a
        s={'d':d,'m':m,'tau_solver':tau,'lower':lo,'upper':hi,'gap':hi-lo,
           'sign_from_numerical_bounds':sign,'status':status,'backend':backend,'alpha_eff':alpha,
           'elapsed_seconds':elapsed,'zeta':C*d*tau,'zeta_lower':C*d*lo,'zeta_upper':C*d*hi,
           'rigorous_interval_certificate':False}
        for name,value in [('iterations',it),('original_equality_residual_l2',eqres),
                           ('relative_contrast_residual',relres),('primal_residual_penalty',penalty)]:
            if value is not None:s[name]=value
        out['solves'][str(m)]=s
    for a in r['profile_data']:
        m,Sg,S,capacity,factor,eta,Sclosed=a
        s=out['solves'][str(m)];s.update(S_G=Sg,S_profile=S,capacity=capacity,factor=factor)
        if eta is not None:s['eta']=eta
        if Sclosed is not None:s['S_B_closed']=Sclosed
    for m,difference,overlap,tau,lo,hi in r['crosschecks']:
        out['crosschecks'].append({'m':m,'objective_difference':difference,'checked_intervals_overlap':overlap,
                                  'clarabel':{'tau_solver':tau,'lower':lo,'upper':hi}})
    return out

def main():
    records=json.loads(Path(sys.argv[1]).read_text())
    dest=Path(sys.argv[2])
    if dest.exists():raise FileExistsError('Choose a new output path')
    with dest.open('w') as stream:
        for row in records:stream.write(json.dumps(reconstruct(row),separators=(',',':'))+'\n')
    print(json.dumps({'records':len(records),'output':str(dest)}))

if __name__=='__main__':main()
