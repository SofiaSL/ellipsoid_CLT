"""Reproduce the one-independent-radius model on the recorded paired grid."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from ellipsoid_search.experiment import Checkpoint, trial_id, trial_rng
from ellipsoid_search.paired_radial import solve_trace_load

GHOST_SEED = 52194031
ANGLE_SEED = 87639217


def run_job(job):
    row, max_iter = job
    d, n, rep = (row[k] for k in ('d', 'n', 'rep'))
    seed = int(row['actual_id'].split(':')[1])
    if row['actual_id'] != trial_id(seed, d, n, rep):
        raise ValueError('Reference cloud ID is inconsistent')
    with threadpool_limits(limits=1):
        X = trial_rng(seed, d, n, rep).standard_normal((n, d))
        R = np.einsum('ij,ij->i', X, X)
        inv = 1/R
        original_load = (d+2)/2*np.sum((1 - (inv.sum()/(inv@inv))*inv)**2)
        if not np.isclose(original_load, row['radial']['S'], rtol=1e-12, atol=1e-12):
            raise ValueError(f"Radii disagree with archive for {row['actual_id']}")
        ghost_rng = np.random.default_rng([GHOST_SEED, d, n, rep])
        Rprime = ghost_rng.chisquare(d, n)
        T = (R-d)/np.sqrt(2*d)
        w = d**2/(R*Rprime)
        center = (w @ T)/w.sum()
        S = w @ ((T-center)**2)
        result = solve_trace_load(S, n, d, [ANGLE_SEED, d, n, rep], max_iter)
    return dict(d=d, n=n, rep=rep, actual_id=row['actual_id'],
                status_actual=row['status_actual'], status_radial=row['status_radial'],
                status_one_leg=result['status'], one_leg=result, max_iter=max_iter,
                ghost_seed=[GHOST_SEED, d, n, rep], angular_seed=[ANGLE_SEED, d, n, rep])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('reference', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--workers', type=int, default=5)
    parser.add_argument('--iterations', type=int, default=800)
    args=parser.parse_args()
    args.output.parent.mkdir(exist_ok=True, parents=True)
    rows=[json.loads(line) for line in args.reference.read_text().splitlines()]
    with Checkpoint(args.output) as out:
        done = {r['actual_id']:r for r in map(json.loads,args.output.read_text().splitlines())}
        jobs=[(r,args.iterations) for r in rows if r['actual_id'] not in done or
              (done[r['actual_id']]['status_one_leg']=='unknown' and
               args.iterations>done[r['actual_id']]['max_iter'])]
        with ProcessPoolExecutor(args.workers) as pool:
            for i,row in enumerate(pool.map(run_job,jobs),1):
                out.append(row)
                if i%50==0 or row['status_one_leg']=='unknown':
                    print(i, len(jobs),row['status_one_leg'],flush=True)

if __name__=='__main__':
    main()
