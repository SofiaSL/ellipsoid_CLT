#!/usr/bin/env python3
"""Exploratory optimizer scales for the EXACT unregularized margin SDP.

These are not observations of the regularized V_theta derivatives, and do not
prove their response closure. The solver may select different optimal points.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "1"
import sys
from pathlib import Path
BASE = Path(__file__).parent
for candidate in (BASE/"independent_numerics", BASE.parent/"independent_numerics",
                  BASE.parent/"numerics"):
    if (candidate/"margin_oracle.py").exists():
        sys.path.insert(0, str(candidate))
        break
import json, math, time
import numpy as np
import scipy.linalg as la
from margin_oracle import SymmetricCoordinates, solve_margin, C_STAR

def main():
    master = 624913879
    plan = [(16,25),(32,25),(48,25)]
    theta_values = [0.,.5,1.]
    outpath=BASE/"optimizer_scale_records.jsonl"
    outpath.write_text("")
    started=time.time()
    records=[]
    for d,n in plan:
        co=SymmetricCoordinates(d)
        e=co.eye/math.sqrt(d)
        m=round(d*(d+1)/4)
        helmert=la.helmert(m,full=False)
        for rep in range(n):
            rng=np.random.default_rng(np.random.SeedSequence([master,d,rep]))
            g=rng.standard_normal((m,d))
            radius=np.sum(g*g,axis=1)
            u=g/np.sqrt(radius)[:,None]
            trace=(radius-d)/math.sqrt(2*d)
            scale=radius/math.sqrt(d*(d+2))
            q=(g[:,co.i]*g[:,co.j]*co.scale-co.eye)/math.sqrt(2)
            q0=q-trace[:,None]*e
            h=rng.standard_normal((m,co.p))
            h-=((h@co.eye)/d)[:,None]*co.eye
            for theta in theta_values:
                f=trace[:,None]*e+math.sqrt(theta)*q0+math.sqrt(1-theta)*scale[:,None]*h
                sol=solve_margin(f,d,backend="scs_fast",tol=2e-8,keep_vectors=True)
                x=sol.pop("X_primal")
                dual=sol.pop("Z_repaired")
                coeff=sol.pop("dual_coefficients")
                y=helmert.T@coeff[1:]
                ex=la.eigvalsh(x)
                ez=la.eigvalsh(dual)
                ux=u@x
                uxu=np.sum(ux*u,axis=1)
                ux2u=np.sum(ux*ux,axis=1)
                defect=(d+2)*(ux2u-uxu*uxu)-(np.sum(x*x)-d)
                weights=scale*scale*y*y
                total=weights.sum()
                weights/=total
                rec=dict(d=d,m=m,replicate=rep,theta=theta,
                    seed=[master,d,rep],status=sol["status"],
                    tau=sol["tau_solver"],zeta=sol["zeta"],
                    numerical_gap=sol["gap"],
                    primal_operator_norm=float(np.max(np.abs(ex))),
                    primal_second_moment=float(np.sum(x*x)/d),
                    dual_d_frob_squared=float(d*np.sum(dual*dual)),
                    dual_d_operator_norm=float(d*ez[-1]),
                    dual_participation_fraction=float(1/(d*np.sum(dual*dual))),
                    d3_weighted_dual_multiplier_norm=float(d**3*total),
                    weighted_angular_defect_over_d=float(weights@defect/d),
                    unregularized_width_field_analogue=float(C_STAR**2*d*d*total*(weights@defect)),
                    max_abs_defect_over_d=float(np.max(np.abs(defect))/d),
                    exact_regularized_response=False,
                    rigorous_interval_certificate=False,
                    cavity_observations=[])
                if rep<5:
                    inds=rng.choice(m,size=2,p=weights)
                    cache={}
                    for idx in inds:
                        idx=int(idx)
                        if idx not in cache:
                            cav=solve_margin(np.delete(f,idx,axis=0),d,
                                backend="scs_fast",tol=2e-8,keep_vectors=True)
                            xc=cav["X_primal"]
                            delta=x-xc
                            ui=u[idx]
                            cav_defect=(d+2)*(float(ui@(xc@xc)@ui)-float(ui@xc@ui)**2)-(float(np.sum(xc*xc))-d)
                            cache[idx]=dict(index=idx,
                                selection="sampled with replacement using adaptive squared dual weights",
                                selected_weight=float(weights[idx]),
                                operator_norm_difference=float(la.norm(delta,2)),
                                frobenius_difference_over_sqrt_d=float(la.norm(delta,"fro")/math.sqrt(d)),
                                directional_difference=float(la.norm(delta@ui)),
                                defect_difference_over_d=float(abs(defect[idx]-cav_defect)/d),
                                actual_defect_over_d=float(defect[idx]/d),
                                cavity_defect_over_d=float(cav_defect/d),
                                cavity_operator_norm=float(la.norm(xc,2)),
                                scaled_tau_increase=float(d*d*(cav["tau_solver"]-sol["tau_solver"])),
                                cavity_gap=cav["gap"])
                        rec["cavity_observations"].append(cache[idx])
                records.append(rec)
                with outpath.open("a") as out:
                    out.write(json.dumps(rec,allow_nan=False)+"\n")
        print(json.dumps(dict(completed_dimension=d,records=len(records),
                             elapsed_seconds=time.time()-started)),flush=True)
    summary=[]
    for d,n in plan:
        for theta in theta_values:
            rs=[r for r in records if r["d"]==d and r["theta"]==theta]
            stats={}
            for key in ("primal_operator_norm","primal_second_moment","dual_d_frob_squared",
                        "dual_d_operator_norm","d3_weighted_dual_multiplier_norm",
                        "weighted_angular_defect_over_d","unregularized_width_field_analogue"):
                a=np.array([r[key] for r in rs])
                stats[key]=dict(mean=float(a.mean()),se=float(a.std(ddof=1)/math.sqrt(len(a))),
                                minimum=float(a.min()),maximum=float(a.max()))
            cs=[c["operator_norm_difference"] for r in rs for c in r["cavity_observations"]]
            all_cav=[c for r in rs for c in r["cavity_observations"]]
            summary.append(dict(d=d,theta=theta,n=len(rs),statistics=stats,
                cavity_observations=len(cs),mean_cavity_operator_difference=float(np.mean(cs)),
                mean_cavity_directional_difference=float(np.mean([c["directional_difference"] for c in all_cav])),
                mean_cavity_Frobenius_difference_over_sqrt_d=float(np.mean([c["frobenius_difference_over_sqrt_d"] for c in all_cav])),
                mean_cavity_defect_difference_over_d=float(np.mean([c["defect_difference_over_d"] for c in all_cav]))))
    result=dict(status="complete",plan=plan,theta_values=theta_values,master_seed=master,
        interpretation="Exploratory unregularized-margin optimizer scales. Not the regularized V_theta response; no asymptotic claim.",
        elapsed_seconds=time.time()-started,summary=summary)
    (BASE/"optimizer_scale_summary.json").write_text(json.dumps(result,indent=2,allow_nan=False)+"\n")

if __name__=="__main__":
    main()
