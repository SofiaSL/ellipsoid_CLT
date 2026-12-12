"""Timing pilots excluded from all Monte Carlo probability summaries."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"
import json
import time
from pathlib import Path
from margin_oracle import generate_features,solve_margin

ROOT=Path(__file__).resolve().parent

def main():
    out=[]
    winning_backend="scs_fast"
    dimensions=[64,96]
    for d in dimensions:
        seed=[202612080999,d,ord("R"),0]
        m_mu=d*(d+1)//4
        f=generate_features(d,m_mu,"R",seed)
        queries=[("haar",m_mu)]
        for target,m in queries:
            for backend in (["scs_fast","scs_indirect"] if d==64 else [winning_backend]):
                a=solve_margin(f[:m],d,backend=backend,tol=1e-9,max_time_seconds=30 if backend=="scs_indirect" else None)
                a.update({"seed":seed,"target":target,"excluded_timing_pilot":True})
                out.append(a)
                (ROOT/"large_benchmark.json").write_text(json.dumps(out,indent=2)+"\n")
                print(json.dumps({k:a[k] for k in ["d","m","target","backend","elapsed_seconds","iterations","gap","status"]}),flush=True)
        if d==64:
            admissible=[a for a in out if a["status"]=="solved" and 0<=a["gap"]<1e-4/d]
            winning_backend=min(admissible,key=lambda a:a["elapsed_seconds"])["backend"]
        if d==96 and max(a["elapsed_seconds"] for a in out if a["d"]==96)>20:
            print("Benchmarking d80 instead of d128: d96 timing exceeds 20 seconds per SDP.",flush=True)
            dimensions.append(80)

if __name__=="__main__":main()
