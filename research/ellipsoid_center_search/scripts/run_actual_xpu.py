"""Run the fresh actual endpoint for the fixed 160-dimensional paired grid."""
from pathlib import Path
import argparse
import time
from threadpoolctl import threadpool_limits
from ellipsoid_search.experiment import Checkpoint, grid_jobs, read_records, trial_rng
from ellipsoid_search.paired_actual_xpu import solve_actual

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--prior', type=Path, nargs='*', default=[])
    parser.add_argument('--iterations', type=int, default=600)
    args=parser.parse_args()
    seed=70163413
    with Checkpoint(args.output) as out, threadpool_limits(limits=2):
        existing=read_records([*args.prior, args.output])
        jobs=grid_jobs([160],[-.5,-.25,0,.25,.5],30,seed,existing,retry_unknown=True)
        for job in jobs:
            d,n,rep=(job[k] for k in ('d','n','rep'))
            X=trial_rng(seed,d,n,rep).standard_normal((n,d))
            t=time.monotonic()
            result=solve_actual(X,max_iter=args.iterations)
            out.append({**job,**result,'wall_seconds':time.monotonic()-t})
            print(d,n,rep,result['status'],result['iterations'],round(time.monotonic()-t,2),flush=True)

if __name__=='__main__':
    main()
