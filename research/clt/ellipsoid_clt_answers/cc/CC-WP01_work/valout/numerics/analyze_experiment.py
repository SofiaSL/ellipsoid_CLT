"""Summarize independent replicates; account for pairing across nested prefixes."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"
import json
import math
import hashlib
import argparse
from pathlib import Path
from collections import defaultdict, Counter
from statistics import NormalDist
import numpy as np
from scipy.special import ndtri

ROOT=Path(__file__).resolve().parent
SIGMA=math.sqrt(4/math.pi**2-.25)


def describe(values):
    x=np.asarray(values,dtype=float)
    n=len(x)
    if not n:return None
    sd=float(np.std(x,ddof=1)) if n>1 else None
    return {"n":n,"mean":float(np.mean(x)),"sd":sd,"se":sd/math.sqrt(n) if sd is not None else None,
            "min":float(np.min(x)),"max":float(np.max(x))}


def binomial(values):
    vals=np.asarray(values,dtype=int)
    n=len(vals)
    if not n:return None
    p=float(np.mean(vals));z=NormalDist().inv_cdf(.975)
    den=1+z*z/n;center=(p+z*z/(2*n))/den
    half=z*math.sqrt(p*(1-p)/n+z*z/(4*n*n))/den
    return {"n":n,"successes":int(np.sum(vals)),"estimate":p,
            "se":math.sqrt(p*(1-p)/n),"wilson95":[center-half,center+half]}


def two_probability_profile(pairs,d,kind,n_bootstrap=10000):
    """Fit the two finite-d event probabilities, retaining their observed pairing."""
    x=np.asarray(pairs,dtype=int)
    n=len(x)
    if n<2:return None
    q=np.mean(x,axis=0)
    if np.any(q<=0) or np.any(q>=1) or q[1]<=q[0]:
        return {"n":n,"identified":False,"q_mu_q_square":q.tolist()}
    z=ndtri(q);h=z[1]-z[0];width=.25/h;shift=width*z[0]
    phi=np.exp(-z*z/2)/math.sqrt(2*math.pi)
    # Rows are derivatives of (b,s) with respect to (q_mu,q_square).
    jac=np.array([[.25*z[1]/(h*h*phi[0]),-.25*z[0]/(h*h*phi[1])],
                  [.25/(h*h*phi[0]),-.25/(h*h*phi[1])]])
    covariance_q=np.cov(x,rowvar=False,ddof=1)/n
    covariance_parameters=jac@covariance_q@jac.T
    categories=x[:,0]*2+x[:,1]
    counts=np.bincount(categories,minlength=4)
    rng=np.random.default_rng([202612081552,d,sum((i+1)*ord(c) for i,c in enumerate(kind))])
    draws=rng.multinomial(n,counts/n,size=n_bootstrap)
    qb=np.column_stack(((draws[:,2]+draws[:,3])/n,(draws[:,1]+draws[:,3])/n))
    valid=np.all((qb>0)&(qb<1),axis=1)&(qb[:,1]>qb[:,0])
    zb=ndtri(qb[valid]);sb=.25/(zb[:,1]-zb[:,0]);bb=sb*zb[:,0]
    return {"n":n,"identified":True,"alpha_values":[0.,.25],"q_mu_q_square":q.tolist(),
            "joint_event_counts_00_01_10_11":counts.tolist(),"fitted_b":float(shift),"fitted_width":float(width),
            "delta_method_covariance_b_width":covariance_parameters.tolist(),
            "delta_method_se_b":math.sqrt(covariance_parameters[0,0]),
            "delta_method_se_width":math.sqrt(covariance_parameters[1,1]),
            "paired_multinomial_bootstrap_replicates":n_bootstrap,
            "bootstrap_invalid_count":int(np.sum(~valid)),
            "bootstrap_percentile95_b":np.quantile(bb,[.025,.975]).tolist(),
            "bootstrap_percentile95_width":np.quantile(sb,[.025,.975]).tolist(),
            "interpretation":"Exactly two finite-d probabilities fitted to Phi((alpha+b)/s); not a test or proof of an asymptotic Gaussian profile."}


def summarize(path):
    groups=defaultdict(list)
    errors=[]
    diagnostics={"solve_count":0,"derived_margin_count":0,"statuses":Counter(),"backends":Counter(),
                 "max_original_equality_residual_l2":0.,"max_relative_contrast_residual":0.,
                 "max_primal_residual_penalty":0.,"max_checked_zeta_gap":0.,
                 "ambiguous_sign_count":0,"negative_checked_gap_count":0,
                 "crosscheck_count":0,"crosscheck_nonoverlap_count":0,
                 "crosscheck_max_objective_difference":0.,"sum_solve_seconds":0.}
    seen=set();duplicates=[]
    with path.open() as stream:
        for line in stream:
            try:r=json.loads(line)
            except json.JSONDecodeError:continue # a concurrent last partial line is not a completed record
            key=(r["d"],r["ensemble"],r["replicate"])
            if key in seen:duplicates.append(key)
            seen.add(key)
            if "error" in r:errors.append(r);continue
            groups[(r["d"],r["ensemble"])].append(r)
            for sol in r["solves"].values():
                diagnostics["solve_count"]+=1
                diagnostics["derived_margin_count"]+=int(sol["backend"]=="capacity_identity")
                diagnostics["statuses"][sol["status"]]+=1
                diagnostics["backends"][sol["backend"]]+=1
                for key in ["original_equality_residual_l2","relative_contrast_residual","primal_residual_penalty"]:
                    if key in sol:diagnostics["max_"+key]=max(diagnostics["max_"+key],sol[key])
                diagnostics["max_checked_zeta_gap"]=max(diagnostics["max_checked_zeta_gap"],sol["zeta_upper"]-sol["zeta_lower"])
                diagnostics["ambiguous_sign_count"]+=int(sol["sign_from_numerical_bounds"]==0)
                diagnostics["negative_checked_gap_count"]+=int(sol["gap"]<0)
                diagnostics["sum_solve_seconds"]+=sol["elapsed_seconds"]
            for chk in r["crosschecks"]:
                diagnostics["crosscheck_count"]+=1
                diagnostics["crosscheck_nonoverlap_count"]+=int(not chk["checked_intervals_overlap"])
                diagnostics["crosscheck_max_objective_difference"]=max(diagnostics["crosscheck_max_objective_difference"],abs(chk["objective_difference"]))
    tables=[]
    for (d,kind),records in sorted(groups.items()):
        entry={"d":d,"ensemble":kind,"n":len(records),"fixed":{}}
        for target in records[0]["fixed_m"]:
            sols=[r["solves"][str(r["fixed_m"][target])] for r in records]
            signs=[s["sign_from_numerical_bounds"] for s in sols]
            entry["fixed"][target]={"m":sols[0]["m"],"alpha_eff":sols[0]["alpha_eff"],
                "zeta":describe([s["zeta"] for s in sols]),
                "fitting_probability_among_resolved":binomial([int(s>0) for s in signs if s!=0]),
                "unresolved_count":sum(s==0 for s in signs)}
        margins=[];sign_differences=[];event_pairs=[];monotonicity_violations=0
        for r in records:
            if not all(target in r["fixed_m"] for target in ["square","haar"]):continue
            ss=r["solves"][str(r["fixed_m"]["square"])]
            hh=r["solves"][str(r["fixed_m"]["haar"])]
            margins.append(ss["zeta"]-hh["zeta"])
            if ss["sign_from_numerical_bounds"] and hh["sign_from_numerical_bounds"]:
                diff=int(ss["sign_from_numerical_bounds"]>0)-int(hh["sign_from_numerical_bounds"]>0)
                monotonicity_violations+=int(diff<0)
                sign_differences.append(diff)
                event_pairs.append((int(hh["sign_from_numerical_bounds"]>0),int(ss["sign_from_numerical_bounds"]>0)))
        entry["paired_zeta_change_square_minus_haar"]=describe(margins)
        entry["paired_fitting_probability_change_square_minus_haar"]=describe(sign_differences)
        entry["paired_query_count"]=len(margins)
        entry["nested_prefix_coupling"]=all(r.get("nested_prefix_coupling",True) for r in records)
        entry["observed_prefix_monotonicity_violations"]=monotonicity_violations if entry["nested_prefix_coupling"] and margins else None
        entry["paired_event_order_reversals"]=monotonicity_violations if event_pairs else None
        entry["two_probability_finite_d_profile"]=two_probability_profile(event_pairs,d,kind)
        N=[r["N"] for r in records if r["N"] is not None]
        entry["threshold_N"]=describe(N)
        entry["threshold_unresolved_count"]=sum(r["N_interval"] is not None and r["N"] is None for r in records)
        if N:
            v=np.asarray(N,dtype=float)
            mu=d*(d+1)/4
            entry["threshold_shift_against_exact_Haar_mean"]=describe((v-mu-.5)/d)
            entry["threshold_quantiles"]={str(q):float(np.quantile(v,q,method="inverted_cdf")) for q in [.1,.25,.5,.75,.9]}
            entry["threshold_quantile_method"]="inverted_cdf"
            tq=entry["threshold_quantiles"]
            entry["threshold_quantile_diagnostics"]={
                "normalized_quantiles_against_exact_Haar_mean":{q:(a-mu-.5)/d for q,a in tq.items()},
                "median_shift_against_exact_Haar_mean":(tq["0.5"]-mu-.5)/d,
                "normal_width_from_interquartile_range":(tq["0.75"]-tq["0.25"])/(2*NormalDist().inv_cdf(.75)*d),
                "normal_width_from_10_90_range":(tq["0.9"]-tq["0.1"])/(2*NormalDist().inv_cdf(.9)*d),
                "discreteness_scale":1/d,
                "warning":"Finite-d descriptive quantiles; the mean baseline is exact for Haar but is not an exact discrete quantile identity."}
        tables.append(entry)
    comparisons=[]
    index={(r["d"],r["ensemble"]):r for r in tables}
    for d in sorted({r["d"] for r in tables}):
        if (d,"R") not in index or (d,"H") not in index:continue
        rr,hh=index[(d,"R")],index[(d,"H")]
        record={"d":d}
        for target in ["haar","square"]:
            a,b=rr["fixed"][target],hh["fixed"][target]
            za,zb=a["zeta"],b["zeta"]
            pa,pb=a["fitting_probability_among_resolved"],b["fitting_probability_among_resolved"]
            record[target]={"margin_mean_difference":za["mean"]-zb["mean"],
                "margin_mean_difference_se":math.hypot(za["se"],zb["se"]),
                "fitting_probability_difference":pa["estimate"]-pb["estimate"],
                "fitting_probability_difference_se":math.hypot(pa["se"],pb["se"])}
        comparisons.append(record)
    paired_radial=[]
    angular_scaling=[]
    record_index={(r["d"],r["ensemble"],r["replicate"]):r for records in groups.values() for r in records}
    for d in sorted({r["d"] for r in tables}):
        for left,right in [("R","B"),("K2","B"),("K4","B"),("J","B"),("J","R"),("B","H"),("Eminus","H"),("Eplus","H")]:
            ls={r["replicate"]:r for r in groups.get((d,left),[])}
            rs={r["replicate"]:r for r in groups.get((d,right),[])}
            common=sorted(set(ls)&set(rs))
            if not common:continue
            pair={"d":d,"left":left,"right":right,"n_paired":len(common),"fixed":{}}
            for target in ["haar","square"]:
                dz=[];dp=[]
                for rep in common:
                    aa=ls[rep]["solves"][str(ls[rep]["fixed_m"][target])]
                    bb=rs[rep]["solves"][str(rs[rep]["fixed_m"][target])]
                    dz.append(aa["zeta"]-bb["zeta"])
                    if aa["sign_from_numerical_bounds"] and bb["sign_from_numerical_bounds"]:
                        dp.append(int(aa["sign_from_numerical_bounds"]>0)-int(bb["sign_from_numerical_bounds"]>0))
                pair["fixed"][target]={"paired_margin_mean_difference":describe(dz),"paired_event_probability_difference":describe(dp)}
            paired_radial.append(pair)
        models=["R","K2","K4","B"]
        if groups.get((d,"J")):models.append("J")
        rep_sets=[{r["replicate"] for r in groups.get((d,k),[])} for k in models]
        common=sorted(set.intersection(*rep_sets))
        if len(common)>1:
            values=[];root_values=[];model_values=[];model_events=[]
            for rep in common:
                zz=[];ee=[]
                for model in models:
                    rr=record_index[(d,model,rep)];ss=rr["solves"][str(rr["fixed_m"]["haar"])];zz.append(ss["zeta"])
                    ee.append(int(ss["sign_from_numerical_bounds"]>0))
                model_values.append(zz);model_events.append(ee)
                values.append([zz[0]-zz[3],2*(zz[1]-zz[3]),4*(zz[2]-zz[3])])
                root_values.append([zz[0]-zz[3],math.sqrt(2)*(zz[1]-zz[3]),2*(zz[2]-zz[3])])
            vv=np.asarray(values)
            rv=np.asarray(root_values)
            mv=np.asarray(model_values);ev=np.asarray(model_events)
            angular_scaling.append({"d":d,"n_paired":len(common),"k_values":[1,2,4],
                "common_model_order":models,"common_model_margin_means":np.mean(mv,axis=0).tolist(),
                "common_model_margin_covariance_of_means":(np.cov(mv,rowvar=False)/len(common)).tolist(),
                "common_model_event_probabilities":[binomial(ev[:,i]) for i in range(len(models))],
                "observable":"k*(zeta_Kk-zeta_B) at m=mu; R is k=1",
                "means":np.mean(vv,axis=0).tolist(),"covariance_of_means":(np.cov(vv,rowvar=False)/len(common)).tolist(),
                "sqrt_k_scaled_means":np.mean(rv,axis=0).tolist(),
                "sqrt_k_covariance_of_means":(np.cov(rv,rowvar=False)/len(common)).tolist(),
                "inference_warning":"Exploratory finite-d diagnostic; mixed triangle terms permit 1/sqrt(k) as well as 1/k. Neither an expansion nor margin-to-transition calibration is proved."})
    diagnostics["statuses"]=dict(diagnostics["statuses"])
    diagnostics["backends"]=dict(diagnostics["backends"])
    diagnostics["actual_sdp_solve_count"]=diagnostics["solve_count"]-diagnostics["derived_margin_count"]
    return {"model":"Independent implementation; not the original WP01 data", "raw_record_count":len(seen),
            "raw_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
            "diagnostics":diagnostics,"tables":tables,"R_minus_H":comparisons,
            "shared_radial_comparisons":paired_radial,"angular_inverse_rank_diagnostic":angular_scaling,
            "errors":errors,"duplicate_keys":duplicates,
            "rigorous_interval_certificate":False,
            "inference_warning":"Finite-dimensional Monte Carlo; no asymptotic center or variance is proved.",
            "reference_sigma":SIGMA,"reference_q_at_mu_if_b_minus_quarter":NormalDist().cdf(-.25/SIGMA)}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--input",default=str(ROOT/"raw_records.jsonl"))
    parser.add_argument("--output",default=str(ROOT/"summary.json"))
    args=parser.parse_args()
    out=summarize(Path(args.input))
    Path(args.output).write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps({"raw_record_count":out["raw_record_count"],"diagnostics":out["diagnostics"],
                      "groups":[{"d":r["d"],"ensemble":r["ensemble"],"n":r["n"],
                                 "q_square":r["fixed"].get("square",{}).get("fitting_probability_among_resolved",{}).get("estimate"),
                                 "q_haar":r["fixed"]["haar"]["fitting_probability_among_resolved"]["estimate"],
                                 "threshold_shift":r.get("threshold_shift_against_exact_Haar_mean")} for r in out["tables"]]},indent=2))
