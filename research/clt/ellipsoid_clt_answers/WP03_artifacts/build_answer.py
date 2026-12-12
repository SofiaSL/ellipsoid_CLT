import json, glob, hashlib, os
ART = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.dirname(ART)

# ---------- numerics table ----------
rows=[]
def key(fn):
    s=json.load(open(fn)); return (s['d'],s['alpha'])
for fn in sorted(glob.glob(ART+'/nested2_d*.json'),key=key):
    s=json.load(open(fn)); D=s['decomposition']; X=s['diagnostics_mean_se']
    def pick(k):
        x=D[k]; r=dict(mean=round(x['mean'],4),mean_se=round(x['mean_se'],4),radial=round(x['radial'],4),radial_ci95=[round(v,4) for v in x['radial_ci']],
                       angular=round(x['angular'],4),angular_ci95=[round(v,4) for v in x['angular_ci']],total=round(x['total'],4),
                       angular_share=round(x['angular_share'],4),condvar_rel_sd_across_directions=round(x['condvar_dispersion_relsd'],3))
        if 'cond_exkurt_avg' in x: r.update(cond_skew_avg=round(x['cond_skew_avg'],3),cond_exkurt_avg_raw_sample=round(x['cond_exkurt_avg'],3))
        return r
    rows.append(dict(d=s['d'],m=s['m'],alpha=s['alpha'],n_u=s['n_u'],n_r=s['n_r'],master_seed=s['master_seed'],
        true_radial_affine=pick('aff'),true_radial_trace=pick('tr'),gaussianized_radial_affine=pick('affG'),gaussianized_radial_trace=pick('trG'),
        haar_trace_channel_vs_traceless=pick('H'),
        diagnostics_mean_and_se={k:[round(v[0],4),round(v[1],4)] for k,v in X.items()}))
json.dump(rows,open(ART+'/nested_decomposition_table.json','w'),indent=1)
def sha(p): return hashlib.sha256(open(p,'rb').read()).hexdigest()

import subprocess
files=sorted(f for f in os.listdir(ART) if os.path.isfile(os.path.join(ART, f)) and f not in ('WP03_bundle.tar.gz','SHA256SUMS.txt'))
open(ART+'/SHA256SUMS.txt','w').write(''.join('%s  %s\n'%(sha(ART+'/'+f),f) for f in files))
subprocess.run(['tar','czf','WP03_bundle.tar.gz','SHA256SUMS.txt']+files,cwd=ART,check=True)
GRID='alpha=0 at d='+','.join(str(r['d']) for r in rows if r['alpha']==0)+' (m=floor(d(d+1)/4-alpha d+1/2)); alpha=+-1 at d='+','.join(sorted(set(str(r['d']) for r in rows if r['alpha']!=0)))
exec(open(ART+'/answer_text.py').read())   # defines ANSWER (dict) using rows

json.dump(ANSWER,open(OUT+'/ellipsoid_clt_answer_WP03_radial_stein.json','w'),indent=1,ensure_ascii=True)
print('written')
