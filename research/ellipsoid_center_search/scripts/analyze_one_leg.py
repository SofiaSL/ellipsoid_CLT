"""Apply the paired center analysis to each named one-leg model contrast."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from collections import defaultdict
import numpy as np
from threadpoolctl import threadpool_limits

from paired_center_analysis import analyze_dimension, STATUSES


def analyze_contrast(job):
    rows, contrasts, draws, seed = job
    lhs,rhs = contrasts
    tables=defaultdict(dict)
    for (d,n,rep),row in sorted(rows.items()):
        grid=tables[d].setdefault(n,np.zeros((3,3),dtype=int))
        i,j=(STATUSES.index(row['status_'+name]) for name in (lhs,rhs))
        grid[i,j]+=1
    rng=np.random.default_rng(seed)
    with threadpool_limits(limits=1):
        dims=[analyze_dimension(d,cells,draws,rng) for d,cells in tables.items()]
    avg=None
    if all('_draws' in dim for dim in dims):
        samples=np.array([dim.pop('_draws') for dim in dims])
        ok=np.all(np.isfinite(samples),axis=0)
        if ok.sum()>=max(20,0.9*draws):
            avg=dict(gap_over_d=np.mean([dim['gap_over_d'] for dim in dims]),
                     interval_95=np.quantile(samples[:,ok].mean(axis=0),[0.025,0.975]).tolist(),
                     successful=int(ok.sum()))
    for dim in dims:
        dim.pop('_draws',None)
        dim['fits']={lhs:dim['fits']['actual'],rhs:dim['fits']['radial']}
    return dict(contrast=f'{lhs} minus {rhs}', pairs=len(rows), dimensions=dims,
                equal_weight_average=avg,bootstrap_seed=seed,bootstrap_replicates=draws,
                joint_counts_order=dict(rows=lhs,columns=rhs,categories=STATUSES))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('triples', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--bootstrap',type=int,default=5000)
    args=parser.parse_args()
    rows={}
    for row in map(json.loads,args.triples.read_text().splitlines()):
        key=tuple(row[k] for k in ('d','n','rep'))
        if key in rows:
            for name in ('actual','radial','one_leg'):
                k='status_'+name
                if rows[key][k]!='unknown' and rows[key][k]!=row[k]:
                    raise ValueError(f'Inconsistent retry {key}')
        rows[key]=row
    with ProcessPoolExecutor(2) as pool:
        reports=list(pool.map(analyze_contrast,[(rows,contrast,args.bootstrap,371945+i)
                            for i,contrast in enumerate([('actual','one_leg'),('one_leg','radial')])]))
    args.output.write_text(json.dumps(reports,indent=2,allow_nan=False)+'\n')

if __name__=='__main__':
    main()
