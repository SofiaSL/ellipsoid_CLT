import json,glob,sys
for fn in sorted(glob.glob('nested2_d*.json'),key=lambda s:(int(s.split('_d')[1].split('_')[0]),s)):
    s=json.load(open(fn)); print('== d=%d m=%d alpha=%+.1f n_u=%d n_r=%d'%(s['d'],s['m'],s['alpha'],s['n_u'],s['n_r']))
    for k,x in s['decomposition'].items():
        print('  %-5s mean %+.3f(%.3f) rad %.4f [%.4f,%.4f] ang %.4f [%.4f,%.4f] tot %.4f share_ang %.3f condvar_relsd %.2f'%(k,x['mean'],x['mean_se'],x['radial'],*x['radial_ci'],x['angular'],*x['angular_ci'],x['total'],x['angular_share'],x['condvar_dispersion_relsd']))
    print('  '+' '.join('%s=%.4f(%.4f)'%(k,*v) for k,v in s['diagnostics_mean_se'].items()))
