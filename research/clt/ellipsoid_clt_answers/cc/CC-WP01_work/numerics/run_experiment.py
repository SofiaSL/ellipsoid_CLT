"""Reproducible nested-prefix experiments, at most three worker processes."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"
import argparse
import concurrent.futures as cf
from pathlib import Path
import json
import time
import traceback
import math
import datetime
import hashlib
from margin_oracle import generate_features, solve_margin

MASTER=202612080200
ROOT=Path(__file__).resolve().parent

def ensemble_seed_code(kind):
    return (2000+int(kind[1:])) if kind.startswith("K") else ord(kind)


def experiment(job):
    d,kind,rep,compute_threshold,crosscheck,backend,targets=job
    seed=[MASTER,d,ensemble_seed_code(kind),rep]
    p=d*(d+1)//2
    mu=d*(d+1)/4
    m_mu=round(mu)
    m_square=round(d*d/4)
    f=generate_features(d,p if compute_threshold else m_mu,kind,seed)
    cache={}
    checks=[]
    def get(m):
        if m in cache:return cache[m]
        ans=solve_margin(f[:m],d,backend=backend,tol=1e-9)
        ans["alpha_eff"]=(mu-m)/d
        if ans["sign_from_numerical_bounds"]==0 or ans["gap"]<0 or ans["gap"]>1e-4/d:
            ans["initial_scs"]=dict(ans)
            alt=solve_margin(f[:m],d,backend="clarabel",tol=1e-10)
            alt["initial_scs"]=ans
            alt["alpha_eff"]=(mu-m)/d
            ans=alt
        cache[m]=ans
        return ans
    target_m={"square":m_square,"haar":m_mu}
    for target in targets:get(target_m[target])
    extra_fixed={}
    if kind=="B":
        m_proxy=round(mu-(32/(9*math.pi**2))*d)
        get(m_proxy)
        extra_fixed["proxy_shift"]=m_proxy
    if crosscheck:
        m=m_mu
        alt=solve_margin(f[:m],d,backend="clarabel",tol=1e-10)
        main=cache[m]
        checks.append({"m":m,"clarabel":alt,"primary_backend":main["backend"],
                       "objective_difference":main["tau_solver"]-alt["tau_solver"],
                       "checked_intervals_overlap":max(main["lower"],alt["lower"])<=min(main["upper"],alt["upper"])})
    N=None
    interval=None
    if compute_threshold:
        lo=d if kind=="R" else 1
        hi=p+1
        for m,a in cache.items():
            if a["sign_from_numerical_bounds"]>0:lo=max(lo,m)
            elif a["sign_from_numerical_bounds"]<0:hi=min(hi,m)
        # Cheap critical-window brackets; global almost-sure bounds stay available.
        if hi-lo>d:
            for m in (max(lo, m_square-d),min(hi,m_mu+d)):
                if lo<m<hi:
                    a=get(m)
                    if a["sign_from_numerical_bounds"]>0:lo=m
                    elif a["sign_from_numerical_bounds"]<0:hi=m
        while hi-lo>1:
            m=(lo+hi)//2
            a=get(m)
            if a["sign_from_numerical_bounds"]>0:lo=m
            elif a["sign_from_numerical_bounds"]<0:hi=m
            else:break
        interval=[lo,hi-1]
        if hi-lo==1:N=lo
    return {"d":d,"ensemble":kind,"replicate":rep,"seed":seed,"mu_d":mu,
            "fixed_m":{**{target:target_m[target] for target in targets},**extra_fixed},
            "N":N,"N_interval":interval,"solves":{str(m):a for m,a in cache.items()},
            "crosschecks":checks,"rigorous_interval_certificate":False}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--plan",required=True)
    parser.add_argument("--output",required=True)
    parser.add_argument("--workers",type=int,default=3)
    parser.add_argument("--backend",default="scs",choices=["scs","scs_fast","scs_indirect"])
    args=parser.parse_args()
    if not 1<=args.workers<=3:raise ValueError("At most three workers")
    plan=json.loads(Path(args.plan).read_text())
    jobs=[]
    for row in plan:
        for kind in row.get("ensembles",["R","H"]):
            for rep in range(row["n"]):
                jobs.append((row["d"],kind,rep,rep<row.get("n_seq",0),rep<row.get("n_crosscheck",2),args.backend,row.get("targets",["square","haar"])))
    dest=Path(args.output)
    done=set()
    if dest.exists():
        for line in dest.read_text().splitlines():
            if line.strip():
                a=json.loads(line)
                if "error" not in a:done.add((a["d"],a["ensemble"],a["replicate"]))
    jobs=[j for j in jobs if j[:3] not in done]
    start=time.perf_counter()
    run_id=datetime.datetime.now(datetime.timezone.utc).isoformat()
    runlog=dest.with_suffix(dest.suffix+".runs.jsonl")
    with runlog.open("a") as log:
        log.write(json.dumps({"event":"start","run_id":run_id,"plan":str(args.plan),
                              "plan_sha256":hashlib.sha256(Path(args.plan).read_bytes()).hexdigest(),
                              "new_jobs":len(jobs),"already_done":len(done),"workers":args.workers,
                              "backend":args.backend,
                              "source_sha256":{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                                               for name in ["run_experiment.py","margin_oracle.py"]}})+"\n")
    print(json.dumps({"new_jobs":len(jobs),"already_done":len(done),"workers":args.workers}),flush=True)
    with dest.open("a",buffering=1) as stream, cf.ProcessPoolExecutor(max_workers=args.workers) as pool:
        pending={pool.submit(experiment,j):j for j in jobs}
        for ix,fut in enumerate(cf.as_completed(pending),1):
            job=pending[fut]
            try:rec=fut.result()
            except Exception as err:
                rec={"d":job[0],"ensemble":job[1],"replicate":job[2],"error":repr(err),"traceback":traceback.format_exc()}
            stream.write(json.dumps(rec,separators=(",",":"))+"\n")
            if ix%25==0 or ix==len(jobs):
                print(json.dumps({"completed":ix,"of":len(jobs),"elapsed_seconds":time.perf_counter()-start,"last_job":job[:3]}),flush=True)
    with runlog.open("a") as log:
        log.write(json.dumps({"event":"finish","run_id":run_id,"finished_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
                              "elapsed_seconds":time.perf_counter()-start})+"\n")


if __name__=="__main__":main()
