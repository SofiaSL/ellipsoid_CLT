"""Independent analytic and second-solver sanity checks; writes all outcomes."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"
import json
import math
from pathlib import Path
import numpy as np
import scipy.linalg as la
from margin_oracle import SymmetricCoordinates, generate_features, solve_margin

ROOT = Path(__file__).resolve().parent


def main():
    out = {"coordinate_checks": [], "one_row_checks": [], "cross_solver_checks": [],
           "d2_instance_checks": {}, "exact_probabilities": {
               "R_d2_m2": 1.0,
               "R_d2_m3": 1-12/math.pi*math.atan(3-2*math.sqrt(2)),
               "H_d2_m2": 1/math.sqrt(2),
               "H_d2_m3": 1-1/math.sqrt(2),
           }, "rigorous_interval_certification": False}
    rng = np.random.default_rng(202612080101)
    for d in (2, 4, 8, 16):
        co = SymmetricCoordinates(d)
        a = rng.standard_normal((d,d)); a = (a+a.T)/2
        b = rng.standard_normal((d,d)); b = (b+b.T)/2
        out["coordinate_checks"].append({"d": d,
            "roundtrip_error": float(la.norm(co.mat(co.vec(a))-a)),
            "inner_product_error": float(abs(co.vec(a)@co.vec(b)-np.trace(a@b)))})
        for kind in ("R", "H"):
            f = generate_features(d, 1, kind, [202612080102, d, ord(kind)])
            a = solve_margin(f, d)
            out["one_row_checks"].append({"ensemble": kind, **a})
    for d in (2, 4, 8, 16, 24, 32):
        for kind in ("R", "H"):
            m = min(d*(d+1)//2,max(2,round(d*(d+1)/4)))
            f = generate_features(d,m,kind,[202612080103,d,ord(kind)])
            a=solve_margin(f,d,backend="clarabel",tol=1e-10)
            b=solve_margin(f,d,backend="scs",tol=1e-10)
            out["cross_solver_checks"].append({"ensemble":kind,"d":d,"m":m,
                "clarabel":a,"scs":b,"objective_difference":a["tau_solver"]-b["tau_solver"],
                "checked_intervals_overlap":max(a["lower"],b["lower"])<=min(a["upper"],b["upper"])})
    n=2000
    for kind in ("R", "H"):
        for m in (2, 3):
            successes=mismatches=ambiguous=0
            max_gap=max_resid=0.0
            records=[]
            for rep in range(n):
                seed=[202612080104,ord(kind),m,rep]
                rr=np.random.default_rng(seed)
                co=SymmetricCoordinates(2)
                if kind=="R":
                    g=rr.standard_normal((m,2))
                    f=(g[:,co.i]*g[:,co.j]*co.scale-co.eye)/math.sqrt(2)
                    if m==2:
                        exact=True
                    else:
                        _,_,vh=la.svd(g.T,full_matrices=True)
                        w=np.abs(vh[-1,:])
                        exact=bool(2*np.max(w)<np.sum(w))
                else:
                    f=rr.standard_normal((m,3))
                    if m==2:
                        eig=la.eigvalsh(co.mat(f[1]-f[0]))
                        exact=bool(eig[0]<0<eig[-1])
                    else:
                        _,_,vh=la.svd(f[1:]-f[0],full_matrices=True)
                        eig=la.eigvalsh(co.mat(vh[-1,:]))
                        exact=bool(eig[0]*eig[-1]>0)
                ans=solve_margin(f,2,tol=1e-10)
                classified=ans["sign_from_numerical_bounds"]
                successes+=int(exact)
                ambiguous+=int(classified==0)
                mismatches+=int(classified!=0 and (classified>0)!=exact)
                max_gap=max(max_gap,ans["gap"])
                max_resid=max(max_resid,ans["original_equality_residual_l2"])
                if classified==0 or ((classified>0)!=exact):
                    records.append({"seed":seed,"exact":exact,"oracle":ans})
            out["d2_instance_checks"][f"{kind}_m{m}"]={"n":n,"successes":successes,
                "frequency":successes/n,"mismatches":mismatches,"ambiguous":ambiguous,
                "max_numerical_gap":max_gap,"max_original_equality_residual":max_resid,
                "exception_records":records}
    (ROOT/"validation.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps({"d2":out["d2_instance_checks"],"cross_solver_max_diff":max(abs(r["objective_difference"]) for r in out["cross_solver_checks"]),
                      "cross_solver_all_intervals_overlap":all(r["checked_intervals_overlap"] for r in out["cross_solver_checks"])}),flush=True)


if __name__=="__main__":main()
