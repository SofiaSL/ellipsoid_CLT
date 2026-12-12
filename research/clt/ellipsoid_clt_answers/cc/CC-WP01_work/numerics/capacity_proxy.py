"""Derive exact-law Gaussian-angular proxy samples from existing Haar capacities.

No capacity is reused for more than one independent radial draw at a fixed m.
The cross-m coupling is NOT claimed to be nested prefixes of one proxy stream.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"
import json
import math
import time
from pathlib import Path
import numpy as np
from margin_oracle import SymmetricCoordinates,generate_features,solve_margin,C_STAR

ROOT=Path(__file__).resolve().parent


def profile_parameters(T,s):
    w=1/s;u=T/s
    uc=u-w*(np.dot(w,u)/np.dot(w,w))
    return w,u,uc,float(np.dot(uc,uc))


def radial_parameters(g):
    d=g.shape[1]
    radius=np.sum(g*g,axis=1)
    T=(radius-d)/math.sqrt(2*d)
    s=radius/math.sqrt(d*(d+2))
    w,u,uc,S=profile_parameters(T,s)
    v=1/radius
    S_closed=(d+2)/2*(len(radius)-np.sum(v)**2/np.dot(v,v))
    return T,s,w,u,uc,S,float(S_closed)


def reflect(X,v):
    denominator=float(np.dot(v,v))
    return X if denominator<1e-28 else X-2*np.outer(v,v@X)/denominator


def construct_coupled_profile(F,T,s,d):
    co=SymmetricCoordinates(d);e=co.eye/math.sqrt(d)
    h=F@e;hc=h-h.mean();Sg=float(np.dot(hc,hc))
    K=F-np.outer(h,e)
    w,u,uc,S=profile_parameters(T,s)
    e0=np.ones(len(h))/math.sqrt(len(h));w0=w/np.linalg.norm(w)
    v1=e0-w0
    K1=reflect(K,v1)
    h1=reflect((hc/math.sqrt(Sg))[:,None],v1)[:,0]
    v2=h1-uc/math.sqrt(S)
    K2=reflect(K1,v2)
    B=s[:,None]*K2+np.outer(T,e)
    return B,{"S_G":Sg,"S_profile":S,"factor":math.sqrt(S/Sg)}


def construct_coupled_proxy(F,g,d):
    T,s,*_=radial_parameters(g)
    return construct_coupled_profile(F,T,s,d)


def main():
    raw=ROOT/"raw_records.jsonl"
    rows=[];existing=set()
    with raw.open() as stream:
        for line in stream:
            r=json.loads(line)
            if "error" in r:continue
            existing.add((r["d"],r["ensemble"],r["replicate"]))
            if r["ensemble"]=="H":rows.append(r)
    derived=[];validation=[];tic=time.perf_counter()
    with raw.open("a",buffering=1) as output:
        for r in rows:
            d=r["d"];rep=r["replicate"]
            kinds=[kind for kind in ["B","Eminus","Eplus"] if (d,kind,rep) not in existing]
            if not kinds:continue
            co=SymmetricCoordinates(d)
            mmax=max(r["fixed_m"].values())
            F=generate_features(d,mmax,"H",r["seed"])
            h_full=(F@co.eye)/math.sqrt(d)
            radial_seed=[r["seed"][0],d,ord("R"),rep]
            g=np.random.default_rng(radial_seed).standard_normal((mmax,d))
            for kind in kinds:
                rec={"d":d,"ensemble":kind,"replicate":rep,
                     "seed":{"H":r["seed"],"R_radius":radial_seed if kind=="B" else None},
                     "mu_d":r["mu_d"],"fixed_m":dict(r["fixed_m"]),"N":None,"N_interval":None,
                     "solves":{},"crosschecks":[],"rigorous_interval_certificate":False,
                     "generation_method":"one capacity from each independent H replicate; exact conditional-Gaussian capacity identity",
                     "nested_prefix_coupling":False}
                for target,m in r["fixed_m"].items():
                    hs=r["solves"][str(m)]
                    h=h_full[:m];hc=h-h.mean();Sg=float(np.dot(hc,hc))
                    if kind=="B":
                        T,s,w,u,uc,S,S_closed=radial_parameters(g[:m])
                        extra={"S_B_closed":S_closed}
                    else:
                        eta=-1 if kind=="Eminus" else 1
                        T=h
                        f=1-math.sqrt(math.e)*np.cos(T)
                        s=np.sqrt(1+(2*eta/d)*f)
                        w,u,uc,S=profile_parameters(T,s)
                        extra={"eta":eta,"predicted_asymptotic_shift":C_STAR*eta}
                    factor=math.sqrt(S/Sg)
                    tau=1-factor*(1-hs["tau_solver"])
                    guard=1e-12*max(1.,factor)
                    lo=1-factor*(1-hs["lower"])-guard
                    hi=1-factor*(1-hs["upper"])+guard
                    sign=1 if lo>0 else (-1 if hi<0 else 0)
                    sol={"d":d,"m":m,"backend":"capacity_identity","status":"derived_from_checked_H_margin",
                         "tau_solver":tau,"lower":lo,"upper":hi,"gap":hi-lo,
                         "sign_from_numerical_bounds":sign,"zeta":C_STAR*d*tau,
                         "zeta_lower":C_STAR*d*lo,"zeta_upper":C_STAR*d*hi,
                         "alpha_eff":(r["mu_d"]-m)/d,"S_G":Sg,"S_profile":S,
                         "capacity":Sg/(1-hs["tau_solver"])**2,"factor":factor,
                         "elapsed_seconds":0.,"rigorous_interval_certificate":False,
                         "bound_status":"floating-point propagation through an exact mathematical identity",**extra}
                    rec["solves"][str(m)]=sol
                    check_this=(kind=="B" and d in (16,32,48,64)) or (kind!="B" and d==16)
                    if check_this and rep==0 and target=="haar":
                        B,info=construct_coupled_profile(F[:m],T,s,d)
                        check=solve_margin(B,d,backend="scs_fast",tol=1e-10)
                        validation.append({"d":d,"m":m,"ensemble":kind,"H_seed":r["seed"],
                            "derived":sol,"direct_coupled_sdp":check,"capacity_construction":info,
                            "objective_difference":check["tau_solver"]-tau,
                            "checked_intervals_overlap":max(lo,check["lower"])<=min(hi,check["upper"])})
                output.write(json.dumps(rec,separators=(",",":"))+"\n")
                derived.append((d,kind,rep))
    report={"derived_record_count":len(derived),"elapsed_seconds":time.perf_counter()-tic,
            "direct_sdp_validations":validation,
            "independence":"Different replicates use independent H capacities. For B, one independent radius vector per capacity at fixed m. For E profiles, Zcap is independent of the full Gaussian trace vector.",
            "cross_m_warning":"The same replicate index across m is a coupling with correct marginals, not a nested profile stream.",
            "shared_randomness":"B/R share radii; all derived profiles and H share capacity; use paired errors for these comparisons."}
    (ROOT/"capacity_proxy_validation.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({"derived_record_count":len(derived),"elapsed_seconds":report["elapsed_seconds"],
                      "direct_differences":[a["objective_difference"] for a in validation],
                      "all_checked_intervals_overlap":all(a["checked_intervals_overlap"] for a in validation)}),flush=True)


if __name__=="__main__":main()
