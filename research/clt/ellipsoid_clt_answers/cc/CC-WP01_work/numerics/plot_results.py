"""Publication-style static plots; original WP01 and independent data stay separate."""
import os
os.environ["MPLBACKEND"]="Agg"
import json
import math
from pathlib import Path
from statistics import NormalDist
import numpy as np
import matplotlib.pyplot as plt

ROOT=Path(__file__).resolve().parent
OUT=ROOT/"figures"
OUT.mkdir(exist_ok=True)
SIGMA=math.sqrt(4/math.pi**2-.25)
BLUE="#1769a4"
GREY="#5e6873"
ORANGE="#bd5c16"
PURPLE="#8a668c"
plt.rcParams.update({"font.size":10,"axes.spines.top":False,"axes.spines.right":False,
                     "axes.labelcolor":"#202a33","text.color":"#202a33",
                     "axes.edgecolor":"#8a949e","grid.alpha":.2,
                     "savefig.dpi":200,"font.family":"DejaVu Sans"})


def save(fig,name):
    fig.savefig(OUT/(name+".png"),bbox_inches="tight")
    fig.savefig(OUT/(name+".pdf"),bbox_inches="tight")
    plt.close(fig)


def main():
    data=json.loads((ROOT/"summary.json").read_text())
    local_old=ROOT/"wp01_plot_summary.json"
    if local_old.exists():
        old={"answers":[{"numerical_evidence":json.loads(local_old.read_text())}]}
    else:
        old=json.loads((ROOT.parents[2]/"upload/ellipsoid_clt_answer_WP01_centering_calculation.json").read_text())
    oldgrid=old["answers"][0]["numerical_evidence"]["table_alpha_grid"]
    fig,axs=plt.subplots(1,2,figsize=(10.3,3.8),sharey=True,sharex=True)
    for ax,target,title in zip(axs,["haar","square"],[r"At $m=d(d+1)/4$",r"At $m=d^2/4$"]):
        for kind,color,label in [("R",BLUE,"Actual Gaussian points: independent"),("H",GREY,"Haar contrast benchmark: independent")]:
            rows=sorted([r for r in data["tables"] if r["ensemble"]==kind and target in r["fixed"]],key=lambda r:r["d"])
            ds=np.array([r["d"] for r in rows]); pp=[r["fixed"][target]["fitting_probability_among_resolved"] for r in rows]
            ps=np.array([r["estimate"] for r in pp]);low=np.array([r["wilson95"][0] for r in pp]);hi=np.array([r["wilson95"][1] for r in pp])
            ax.errorbar(ds,ps,yerr=[ps-low,hi-ps],marker="o",markersize=4,color=color,capsize=2,linewidth=1.3,label=label)
        alpha=0 if target=="haar" else .25
        ax.axhline(NormalDist().cdf(alpha/SIGMA),color="#202a33",ls="--",lw=1,label=r"Unshifted-center limit, $b=0$")
        ax.axhline(NormalDist().cdf((alpha-.25)/SIGMA),color="#202a33",ls=":",lw=1.2,label=r"Candidate limit, $b=-1/4$")
        ax.set(title=title,xlabel="Dimension d",ylim=(.1,.9))
        ax.grid(axis="y")
    old0=[r for r in oldgrid if r["alpha_eff"]==0]
    axs[0].scatter([r["d"] for r in old0],[r["R"]["p_fit"] for r in old0],marker="^",s=30,facecolors="none",edgecolors=PURPLE,label="Supplied WP01 actual-point summaries",zorder=4)
    axs[0].set_ylabel("Probability of a PSD fit / cone intersection")
    handles,labels=axs[0].get_legend_handles_labels()
    fig.legend(handles,labels,loc="lower center",bbox_to_anchor=(.5,-.16),ncol=2,frameon=False,fontsize=8.5)
    fig.suptitle("Independent finite-dimensional evidence",fontweight="bold",y=1.02)
    fig.text(.5,-.24,"Error bars: Wilson 95% intervals. Horizontal lines are asymptotic hypotheses with Haar variance, not finite-d predictions.",ha="center",fontsize=8)
    fig.tight_layout()
    save(fig,"probabilities_main")

    fig,axs=plt.subplots(1,2,figsize=(10.3,3.8))
    comp=data["R_minus_H"]
    axs[0].errorbar([r["d"] for r in comp],[r["haar"]["margin_mean_difference"] for r in comp],
                   yerr=[1.96*r["haar"]["margin_mean_difference_se"] for r in comp],fmt="o-",color=BLUE,capsize=2,label="Independent")
    axs[0].errorbar([r["d"] for r in old0],[r["R_minus_H"][0] for r in old0],
                   yerr=[1.96*r["R_minus_H"][1] for r in old0],fmt="^",mfc="white",color=PURPLE,capsize=2,label="Supplied WP01")
    seq=[r for r in data["tables"] if r["ensemble"]=="R" and r.get("threshold_shift_against_exact_Haar_mean")]
    axs[1].errorbar([r["d"] for r in seq],[r["threshold_shift_against_exact_Haar_mean"]["mean"] for r in seq],
                   yerr=[1.96*r["threshold_shift_against_exact_Haar_mean"]["se"] for r in seq],fmt="o-",color=BLUE,capsize=2,label="Independent")
    oldseq=old["answers"][0]["numerical_evidence"]["sequential_transition_index"]["results"]
    ds=[int(d) for d in oldseq]
    axs[1].errorbar(ds,[oldseq[str(d)]["R"]["mean_shift_over_d"]-.5/d for d in ds],
                   yerr=[1.96*oldseq[str(d)]["R"]["se"] for d in ds],fmt="^",mfc="white",color=PURPLE,capsize=2,label="Supplied WP01; exact Haar baseline")
    axs[0].set_title(r"Mean-margin difference: $E\zeta_R-E\zeta_H$")
    axs[1].set_title(r"Threshold mean: $(E N_R-\mu_d-1/2)/d$")
    for ax in axs:
        ax.axhline(0,color=GREY,ls="--",lw=.8)
        ax.axhline(-.25,color=GREY,ls=":",lw=1)
        ax.set(xlabel="Dimension d",ylabel="Dimensionless displacement")
        ax.grid(axis="y");ax.legend(frameon=False,fontsize=8)
    fig.suptitle("Two different centering diagnostics",fontweight="bold",y=1.02)
    fig.text(.5,-.035,"Bars are 1.96 reported standard errors. Equality of these diagnostics in the limit has not been proved for the actual model.",ha="center",fontsize=8)
    fig.tight_layout();save(fig,"centering_observables")

    fig,axs=plt.subplots(1,2,figsize=(10.3,3.8))
    for kind,color,label in [("R",BLUE,"Actual Gaussian points"),("H",GREY,"Haar contrast benchmark")]:
        rows=[r for r in data["tables"] if r["ensemble"]==kind and (r["two_probability_finite_d_profile"] or {}).get("identified")]
        for ax,key,ci in zip(axs,["fitted_b","fitted_width"],["bootstrap_percentile95_b","bootstrap_percentile95_width"]):
            ds=np.array([r["d"] for r in rows]);vv=np.array([r["two_probability_finite_d_profile"][key] for r in rows])
            lo=np.array([r["two_probability_finite_d_profile"][ci][0] for r in rows]);hi=np.array([r["two_probability_finite_d_profile"][ci][1] for r in rows])
            ax.errorbar(ds,vv,yerr=[vv-lo,hi-vv],fmt="o-",color=color,capsize=2,markersize=4,label=label)
            ax.set_xlabel("Dimension d");ax.grid(axis="y")
    axs[0].axhline(0,color=GREY,ls="--",lw=.8,label=r"Reference $b=0$")
    axs[0].axhline(-.25,color=GREY,ls=":",lw=1,label=r"Candidate $b=-1/4$")
    axs[0].set(title="Fitted finite-d displacement",ylabel="b")
    axs[1].axhline(SIGMA,color=GREY,ls="--",lw=.8,label="Haar limiting width")
    axs[1].set(title="Fitted finite-d width",ylabel="s")
    for ax in axs:ax.legend(frameon=False,fontsize=8)
    fig.suptitle(r"Two-probability diagnostic: $q(\alpha)=\Phi((\alpha+b)/s)$",fontweight="bold",y=1.02)
    fig.text(.5,-.035,"Uses only alpha=0 and 1/4. Bars: paired bootstrap 95% intervals. This is a finite-d descriptive fit, not an asymptotic theorem.",ha="center",fontsize=8)
    fig.tight_layout();save(fig,"finite_profile_parameters")

    if any(r["ensemble"]=="B" for r in data["tables"]):
        fig,axs=plt.subplots(1,2,figsize=(10.3,3.8))
        proxy=[r for r in data["tables"] if r["ensemble"]=="B"]
        radial_shift=32/(9*math.pi**2)
        for ax,target,title in zip(axs,["haar","square"],[r"Proxy at $m=\mu_d$",r"Proxy at $m=d^2/4$"]):
            ds=np.array([r["d"] for r in proxy]);ps=[];los=[];his=[]
            for r in proxy:
                pp=r["fixed"][target]["fitting_probability_among_resolved"]
                ps.append(pp["estimate"]);los.append(pp["wilson95"][0]);his.append(pp["wilson95"][1])
            ps=np.array(ps);los=np.array(los);his=np.array(his)
            ax.errorbar(ds,ps,yerr=[ps-los,his-ps],fmt="o-",color=ORANGE,capsize=2,label="Radial-preserving Gaussian-angular proxy")
            limit=NormalDist().cdf(-radial_shift/SIGMA) if target=="haar" else NormalDist().cdf((.25-radial_shift)/SIGMA)
            ax.axhline(limit,color=ORANGE,ls=":",label="Analytic proxy limiting profile")
            ax.set(title=title,xlabel="Dimension d",ylabel="Probability of cone intersection",ylim=(0,.75));ax.grid(axis="y")
        fig.suptitle(r"Radial-preserving proxy: critical shift $b=-2\kappa$",fontweight="bold",y=1.02)
        handles,labels=axs[0].get_legend_handles_labels();fig.legend(handles,labels,loc="lower center",bbox_to_anchor=(.5,-.1),frameon=False,ncol=2,fontsize=8.5)
        fig.text(.5,-.17,"The proxy is a separate ensemble. Capacity-derived samples have correct marginals; finite-size corrections remain.",ha="center",fontsize=8)
        fig.tight_layout();save(fig,"proxy_probabilities")

    angular=data.get("angular_inverse_rank_diagnostic",[])
    if angular:
        for row in angular:
            fig,axs=plt.subplots(1,2,figsize=(9.5,3.5))
            order=[0,4,1,2,3] if "J" in row["common_model_order"] else [0,1,2,3]
            xs=np.arange(len(order));labels=["Actual (k=1)","Angular sign J","k=2","k=4","Gaussian angle"] if len(order)==5 else ["Actual (k=1)","k=2","k=4","Gaussian angle"]
            mm=np.asarray(row["common_model_margin_means"])[order];se=np.sqrt(np.diag(row["common_model_margin_covariance_of_means"]))[order]
            axs[0].errorbar(xs,mm,yerr=1.96*se,fmt="o",color=BLUE,capsize=3)
            pp=[row["common_model_event_probabilities"][i] for i in order];est=np.array([a["estimate"] for a in pp]);lo=np.array([a["wilson95"][0] for a in pp]);hi=np.array([a["wilson95"][1] for a in pp])
            axs[1].errorbar(xs,est,yerr=[est-lo,hi-est],fmt="o",color=ORANGE,capsize=3)
            axs[0].set(title="Mean scaled trace margin",ylabel=r"Mean $\zeta$ at $m=\mu_d$")
            axs[1].set(title="Cone intersection probability",ylabel="Probability")
            for ax in axs:ax.set_xticks(xs,labels,fontsize=8);ax.grid(axis="y")
            fig.suptitle(f"Controlled angular-rank comparison: d={row['d']}, n={row['n_paired']} paired radii",fontweight="bold",y=1.03)
            fig.text(.5,-.04,"All models preserve the same radial law. Left bars: 1.96 SE; right bars: Wilson 95% intervals.",ha="center",fontsize=8)
            fig.text(.5,-.105,"These are distinct auxiliary ensembles; no 1/k center law is assumed, and covariance is retained in paired comparisons.",ha="center",fontsize=8)
            fig.tight_layout();save(fig,"angular_profile_comparison")

    if any(r["ensemble"]=="Eplus" for r in data["tables"]):
        fig,ax=plt.subplots(figsize=(7.2,3.9))
        for kind,eta,color in [("Eminus",-1,PURPLE),("H",0,GREY),("Eplus",1,BLUE)]:
            rows=[r for r in data["tables"] if r["ensemble"]==kind]
            ds=np.array([r["d"] for r in rows]);pp=[r["fixed"]["haar"]["fitting_probability_among_resolved"] for r in rows]
            ps=np.array([p["estimate"] for p in pp]);lo=np.array([p["wilson95"][0] for p in pp]);hi=np.array([p["wilson95"][1] for p in pp])
            ax.errorbar(ds,ps,yerr=[ps-lo,hi-ps],fmt="o-",color=color,capsize=2,label=f"eta={eta}")
            ax.axhline(NormalDist().cdf((16/(9*math.pi**2))*eta/SIGMA),color=color,ls=":",lw=.9)
        ax.set(xlabel="Dimension d",ylabel=r"Probability at $m=\mu_d$",title="Equal first three moments, different limiting profiles")
        ax.grid(axis="y");ax.legend(frameon=False,ncol=3)
        fig.text(.5,-.04,"Bounded-even conditional Gaussian profiles. Dotted lines are their analytic limits; samples share Haar capacities.",ha="center",fontsize=8)
        fig.tight_layout();save(fig,"bounded_even_profiles")


if __name__=="__main__":main()
