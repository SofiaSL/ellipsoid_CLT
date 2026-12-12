"""Regenerate a recorded actual cloud and draw its independent conditional radial proxy."""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import json

import numpy as np
from threadpoolctl import threadpool_limits

from ellipsoid_search.experiment import Checkpoint, read_records, trial_rng
from ellipsoid_search.paired_radial import solve_radial

DIMS = (96, 128, 160)
OFFSETS = (-0.5, -0.25, 0.0, 0.25, 0.5)
REPS = 30
ACTUAL_SEEDS = {96: 20261210, 128: 20261210, 160: 70163413}
PROXY_SEED = 71204631


def run_job(job):
    row, iterations = job
    d, n, rep = (row[name] for name in ('d', 'n', 'rep'))
    with threadpool_limits(limits=1):
        X = trial_rng(ACTUAL_SEEDS[d], d, n, rep).standard_normal((n,d))
        radii = np.einsum('ij,ij->i', X, X)
        seed = [PROXY_SEED, d, n, rep]
        radial = solve_radial(radii, d, seed, max_iter=iterations)
    return dict(d=d, n=n, rep=rep, actual_id=row['trial_id'], status_actual=row['status'],
                status_radial=radial['status'], radial=radial, radial_seed=seed, max_iter=iterations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('actual', type=Path, nargs='+')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--workers', type=int, default=5)
    parser.add_argument('--iterations', type=int, default=400)
    args=parser.parse_args()
    rows=read_records(args.actual)
    with Checkpoint(args.output) as output:
        completed={}
        for line in args.output.read_text().splitlines():
            r=json.loads(line)
            if r.get('type') != 'metadata':
                completed[r['d'],r['n'],r['rep']]=r
        jobs=[]
        for row in rows:
            if row['type']!='trial' or row['d'] not in DIMS or row['seed']!=ACTUAL_SEEDS[row['d']] or row['rep']>=REPS:
                continue
            if row['offset'] not in OFFSETS:
                continue
            key=(row['d'],row['n'],row['rep'])
            old=completed.get(key)
            if old is None or (old['status_radial']=='unknown' and old['max_iter']<args.iterations):
                jobs.append((row,args.iterations))
        jobs.sort(key=lambda x:(x[0]['rep'],x[0]['d'],x[0]['n']))
        print('pending',len(jobs),flush=True)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            futures=[pool.submit(run_job,j) for j in jobs]
            for idx,f in enumerate(as_completed(futures),1):
                result=f.result()
                output.append(result)
                if idx%10==0 or result['status_radial']=='unknown':
                    print(idx,result['d'],result['n'],result['rep'],result['radial'],flush=True)


if __name__ == '__main__':
    main()
