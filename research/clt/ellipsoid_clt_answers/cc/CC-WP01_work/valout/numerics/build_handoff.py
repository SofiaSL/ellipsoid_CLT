"""Bundle this numerical audit into one self-contained JSON fragment.

Run only after the declared Monte Carlo batches have finished and summary.json
has been rebuilt. No raw observations are rounded in the compact evidence blob.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"
from pathlib import Path
import json,gzip,base64,hashlib,datetime

ROOT=Path(__file__).resolve().parent

def read_json(name,default=None):
    p=ROOT/name
    return json.loads(p.read_text()) if p.exists() else default


def binary_asset(path,relative_path):
    data=path.read_bytes()
    return {"path":relative_path,"encoding":"base64","sha256":hashlib.sha256(data).hexdigest(),
            "byte_length":len(data),"data":base64.b64encode(data).decode()}


def compact_evidence():
    packed=[]
    with (ROOT/"raw_records.jsonl").open() as stream:
        for line in stream:
            r=json.loads(line)
            if "error" in r:
                packed.append({"index":[r["d"],r["ensemble"],r["replicate"]],"error":r["error"]})
                continue
            solves=[];profiles=[]
            for ms,a in r["solves"].items():
                solves.append([int(ms),a["tau_solver"],a["lower"],a["upper"],a["sign_from_numerical_bounds"],
                               a["status"],a["backend"],a["alpha_eff"],a["elapsed_seconds"],a.get("iterations"),
                               a.get("original_equality_residual_l2"),a.get("relative_contrast_residual"),
                               a.get("primal_residual_penalty")])
                if "capacity" in a:
                    profiles.append([int(ms),a["S_G"],a["S_profile"],a["capacity"],a["factor"],a.get("eta"),a.get("S_B_closed")])
            cross=[]
            for x in r["crosschecks"]:
                a=x["clarabel"]
                cross.append([x["m"],x["objective_difference"],x["checked_intervals_overlap"],
                              a["tau_solver"],a["lower"],a["upper"]])
            packed.append({"index":[r["d"],r["ensemble"],r["replicate"]],"seed":r["seed"],
                           "fixed_m":r["fixed_m"],"N":r["N"],"N_interval":r["N_interval"],
                           "nested_prefix_coupling":r.get("nested_prefix_coupling",True),
                           "solves":solves,"profile_data":profiles,"crosschecks":cross})
    plain=json.dumps(packed,separators=(",",":"),allow_nan=False).encode()
    compressed=gzip.compress(plain,compresslevel=9,mtime=0)
    return {"encoding":"gzip+base64","record_count":len(packed),
            "uncompressed_sha256":hashlib.sha256(plain).hexdigest(),"uncompressed_bytes":len(plain),
            "compressed_bytes":len(compressed),"data":base64.b64encode(compressed).decode(),
            "solve_column_order":["m","tau_solver","lower","upper","numerical_sign","solver_status","backend",
                                  "alpha_effective","elapsed_seconds","iterations","original_equality_residual_l2",
                                  "relative_contrast_residual","primal_residual_penalty"],
            "profile_column_order":["m","S_G","S_profile","Z_capacity","sqrt_S_profile_over_S_G","eta","S_B_closed"],
            "crosscheck_column_order":["m","objective_difference","numerical_intervals_overlap","secondary_tau",
                                       "secondary_lower","secondary_upper"],
            "decode_python":"observations=json.loads(gzip.decompress(base64.b64decode(fragment['compact_observations']['data'])))",
            "scope":"Every completed replicate and every queried margin, with checked bounds; original solver log detail is summarized separately. No observed numeric value in this blob is rounded."}


def main():
    summary=read_json("summary.json")
    if not summary:raise RuntimeError("Build summary.json first")
    sources={}
    for path in sorted(ROOT.glob("*.py")):
        sources[path.name]={"language":"python","sha256":hashlib.sha256(path.read_bytes()).hexdigest(),"source":path.read_text()}
    plans={path.name:json.loads(path.read_text()) for path in sorted(ROOT.glob("*plan.json"))}
    exact=read_json("exact_certificate_summary.json",[])
    assets=[binary_asset(ROOT/r["witness_file"],r["witness_file"]) for r in exact]
    runs=[]
    runlog=ROOT/"raw_records.jsonl.runs.jsonl"
    if runlog.exists():runs=[json.loads(line) for line in runlog.read_text().splitlines() if line.strip()]
    fragment={
        "schema":"ellipsoid-clt-independent-numerical-audit/v1",
        "generated_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "title":"Independent finite-dimensional audit of ellipsoid-fitting centering",
        "provenance":{"implementation":"New direct conic implementation; none of the unavailable WP01 source code was reused.",
                      "supplied_report":"ellipsoid_clt_answer_WP01_centering_calculation.json",
                      "unavailable_original_artifacts":"The supplied report listed 40 external source/data/artifact paths. Their contents were not attached in this workspace.",
                      "master_seed":202612080200,
                      "seed_rule":{"R":[202612080200,"d",82,"replicate"],"H":[202612080200,"d",72,"replicate"],
                                   "Kk":[202612080200,"d","2000+k","replicate"],
                                   "J":[202612080200,"d",74,"replicate"],
                                   "B":"Derived from H capacity with the independent corresponding R radii.",
                                   "Eminus_Eplus":"Derived from H capacity and its Gaussian trace column; that capacity is independent of the full trace column."},
                      "baseline_source":"margin_oracle_baseline.py", "final_source":"margin_oracle.py",
                      "environment":read_json("environment.json"),"run_events":runs},
        "normalization":{"p":"d(d+1)/2","mu_d":"d(d+1)/4","c_star":"16/(9*pi^2)",
                         "sigma_squared":"4/pi^2-1/4",
                         "margin":"tau=max{lambda_min(X): Tr X=d, <F_i-Fbar,X>=0 for all i}",
                         "zeta":"c_star*d*tau",
                         "center_sign_convention":"If m_star=mu_d+b*d and m=mu_d-alpha*d, a translated Gaussian profile is Phi((alpha+b)/width). Negative b means less feasibility at mu_d.",
                         "R":"F_i=(g_i g_i^T-I)/sqrt(2), g_i iid N(0,I_d)",
                         "H":"Independent canonical Frobenius Gaussian symmetric rows; contrast kernel has codimension m-1.",
                         "B":"T_i E+s_i H_i^0, E=I/sqrt(d), R_i~chi_square(d), T_i=(R_i-d)/sqrt(2d), s_i=R_i/sqrt(d(d+2)).",
                         "Kk":"Replace H_i^0 in B by W_k=sqrt(d(kd+2)/2)*(GG^T/||G||_F^2-I/d), G in R^(d by k).",
                         "J":"T_i E+s_i epsilon_i W_1, independent angular sign only; trace coordinate and retained intercept unchanged. Distinct from WP01 Z.",
                         "E_eta":"T_i~N(0,1), s_i^2=1+(2*eta/d)*(1-sqrt(e)*cos T_i), row=T_i E+s_i H_i^0, eta in {-1,+1}."},
        "results":summary,
        "executed_and_superseded_plans":plans,
        "angular_plan_declaration":read_json("angular_plan_declaration.json"),
        "large_plan_declaration":read_json("large_plan_declaration.json"),
        "baseline_completion":read_json("baseline_completion.json"),
        "small_json_files":{"wp01_plot_summary.json":read_json("wp01_plot_summary.json"),
                            "environment.json":read_json("environment.json"),
                            "angular_plan_declaration.json":read_json("angular_plan_declaration.json"),
                            "large_plan_declaration.json":read_json("large_plan_declaration.json"),
                            "baseline_completion.json":read_json("baseline_completion.json")},
        "extraction_python_source":(ROOT/"extract_fragment.py").read_text(),
        "plan_status_note":"experiment_plan.json is the predeclared baseline. angular_rank_plan.json is the predeclared angular diagnostic. proxy_plan.json is superseded by exact capacity recycling and was not run as a direct Monte Carlo batch. Timing pilots are excluded from probability estimates; optional larger-d plan counts are chosen from timing, not outcomes.",
        "validation":{"analytic_and_cross_solver":read_json("validation.json"),
                      "capacity_identity":read_json("capacity_proxy_validation.json"),
                      "large_timing_pilots":read_json("large_benchmark.json"),
                      "selected_exact_certificates":exact,
                      "exact_certificate_status":"Only witnesses whose exact verification result has verified=true are rigorous certificates for the represented dyadic point sets. Main Monte Carlo margins and repaired enclosures are float64 checks, not interval certificates.",
                      "exact_certificate_binary_assets":assets},
        "compact_observations":compact_evidence(),
        "source_files":sources,
        "readme_markdown":(ROOT/"README.md").read_text(),
        "figure_files":[{"pdf":p.name,"png":p.with_suffix('.png').name,"pdf_sha256":hashlib.sha256(p.read_bytes()).hexdigest()}
                        for p in sorted((ROOT/"figures").glob("*.pdf"))],
        "analytically_verified_calibrations":[
            {"id":"NUM-C001","claim":"E N_H=mu_d+1/2 and Var N_H=Var V_PSD-1/4. More generally, for a proper non-subspace cone and a Haar contrast flag, V has the law N-B with B an independent Bernoulli(1/2).",
             "proof":"Crofton gives q(m)=2 sum_{j>=m,j=m mod2} v_j. Thus v_j=[q(j)-q(j+2)]/2=[P(N=j)+P(N=j+1)]/2, including endpoints with N in {1,...,p}. This is exactly the mass function of N-B with B independent Bernoulli(1/2). Hence E N=delta+1/2 and Var N=Var V-1/4. PSD self-duality gives delta=p/2. A CLT for V transfers immediately to N after a bounded perturbation.",
             "status":"Analytically verified; not formally verified in a proof assistant."},
            {"id":"NUM-C002","claim":"q_H(m)+q_H(p+2-m)=1, so for even p the exact finite-d midpoint is m=mu_d+1.",
             "proof":"Use intrinsic-volume symmetry v_j=v_(p-j), Crofton, and even/odd total mass 1/2.",
             "status":"Analytically verified; not formally verified."},
            {"id":"NUM-C003","claim":"q_R(d=2,m=3)=1-(12/pi)*atan(3-2*sqrt(2)).",
             "proof":"The Haar nullvector of the 3 by 2 Gaussian point matrix must be balanced: 2 max|n_i|<=sum|n_i|. In the positive spherical octant, the three disjoint forbidden triangles each have solid angle 2 atan(3-2 sqrt(2)). Divide their total area by pi/2.",
             "attribution":"The balanced-vector criterion is classical: Saunderson et al. (2012), Theorem 3.4, crediting Ledermann and Delorme-Poljak. The solid-angle evaluation is an explicit calculation here.",
             "status":"Analytically verified and independently checked by direct numerical solves."},
            {"id":"NUM-C004","claim":"For Gaussian angular rows, Zcap=S_G/(1-tau_H)^2 is independent of the full Gaussian trace vector; tau_profile=1-sqrt(S_profile/Zcap).",
             "proof":"Condition on the trace vector. Orthogonal row rotations fixing the constant vector send its centered direction to a fixed direction while leaving the independent Gaussian angular bulk unchanged in law. For a new profile, divide each equation by s_i, project away w=(1/s_i), and rotate the orthonormal pair (constant direction, centered Gaussian trace direction) to (w direction, centered T/s direction). The feasible traceless slice scales by sqrt(S_profile/S_G). Since max lambda_min of a traceless slice is homogeneous, the stated affine margin relation follows.",
             "status":"Exact mathematical identity; numerical evaluations inherit float64 H-margin uncertainty. Selected direct SDP validations are included."},
            {"id":"NUM-C005","claim":"For traceless A, kappa3(W_k;A)=2 sqrt(2)*sqrt(d(kd+2))/(kd+4)*Tr A^3 and kappa4(W_k;A)=12d(kd+2)/((kd+4)(kd+6))*Tr A^4-24(kd+3)/((kd+4)(kd+6))*(Tr A^2)^2.",
             "proof":"Write vec(G)/||G|| as a uniform sphere vector in R^(kd), and use the second, third, and fourth moments of its quadratic form with k repeated blocks A. The normalization makes its covariance the identity on Sym_0.",
             "caution":"Full-row fourth cumulants also have mixed terms proportional to angular third moments. A pure 1/k center correction is not established."}
            ,{"id":"NUM-C006","claim":"For M=aE+A, Tr A=0, J and B match full-row moments through order three. Their common third moment is (2 sqrt(2)/sqrt(d))*(a^3+3a Tr A^2); their fourth-cumulant difference is 12 Tr A^4-24(d+3)/(d(d+2))*(Tr A^2)^2. R-minus-J has third difference 2 sqrt(2) Tr A^3 and fourth difference 48a/sqrt(d) Tr A^3.",
              "proof":"Expand conditional moments in T,s and the independent angular feature. E T^3=E[T s^2]=2 sqrt(2)/sqrt(d). J removes odd angular moments while keeping even angular moments. Multiply the W_1 fourth cumulant by E s^4=(d+4)(d+6)/(d(d+2)).",
              "caution":"For a signed augmented test with intercept c, the R-minus-J fourth difference also contains 8 sqrt(2)c Tr A^3. Angular signing and full-row signing are distinct."}
        ],
        "interpretive_limits":[
            "Finite-dimensional samples can refute a stated finite-d identity, but cannot by themselves refute an unspecified asymptotic limit.",
            "A negative finite-d rank-one displacement is reproducible. Its limiting constant and limiting width remain open.",
            "The candidate b=-1/4 means center d^2/4, but current finite-d estimates must not be treated as a proof of that value or of a different exact value.",
            "Mean-margin difference, two-probability fitted displacement, mean threshold displacement, and median displacement are distinct observables. Their limiting equivalence for actual rank-one data needs proof.",
            "The exact Haar mean supplies a noise-free reference for threshold means; a separately simulated H mean adds avoidable uncertainty.",
            "Haar variance sigma^2 need not transfer automatically to actual data. The two-probability diagnostic estimates both finite-d displacement and width.",
            "Auxiliary B/K/E profiles are separate ensembles. Their numerically or analytically derived shifts are not automatically the actual rank-one shift.",
            "Capacity-derived records have correct fixed-m marginals, but their cross-m coupling is not a nested feature stream. No threshold N is inferred for those records.",
            "Paired radial or capacity comparisons use covariance-aware errors. One radius vector per independent capacity is used; there is no pseudoreplication.",
            "The initial baseline and each optional batch have fixed counts. Timing pilots are excluded, and no sample count is selected from estimated fitting probabilities."
        ],
        "followup_questions":[
            {"id":"NUM-Q001","question":"Can an independent implementation reproduce the completed d64 and d96 fixed-target probabilities with predeclared counts and obtain selected larger-d exact certificates?","return":"Full seeds, every actually sampled event outcome, numerical residuals, completed count, and any new selected rational witnesses. Existing exact certificates in this package cover d8,16,24,32 only. d64 samples alpha=0 and 1/4 on the same stream; d96 samples ONLY alpha=0. The d96 alpha=1/4 target is absent, and no two-point width/location is identified there."},
            {"id":"NUM-Q002","question":"Does the actual sequential threshold N have an O(d) centering limit after subtracting the exact Haar mean mu_d+1/2?","return":"A theorem or a quantitatively justified extrapolation; distinguish mean, median and distributional centers."},
            {"id":"NUM-Q003","question":"Can a quantitative CLT transfer show that replacing the true angular W_1 by Gaussian H^0 changes the center by a calculable constant and controls the width?","return":"Explicit surviving tensor contractions, remainder scale o(1) at the normalized critical window, and a proof of any third-cumulant cancellation."},
            {"id":"NUM-Q004","question":"Can full-instance directed-interval or rational certification be made cheap enough to certify every Monte Carlo classification?","return":"A verifier with explicit error bounds and run-time/memory costs; retain Monte Carlo uncertainty separately."}
            ,{"id":"NUM-Q005","question":"Can exact rank-one Gram formulas accelerate the large-d oracle without weakening residual control?","equations":"For Q_i=(g_i g_i^T-I)/sqrt(2), <Q_i,Q_j>=((g_i^T g_j)^2-R_i-R_j+d)/2. For traceless Q_i^0, <Q_i^0,Q_j^0>=((g_i^T g_j)^2-R_i R_j/d)/2. Helmert multiplication on either axis can be done by cumulative sums. These may permit structured Cholesky orthogonalization instead of a tall QR.","return":"A mathematically equivalent faster implementation, explicit treatment of floating Gram/orthogonality errors, cross-solver comparisons, and timing-only predeclared higher-d counts. This optimization was not used in the reported samples."}
            ,{"id":"NUM-Q006","question":"Can a biased angular-sign family separate odd and even dependence of the full response?","definition":"W_(k,rho)=epsilon W_k with P(epsilon=1)=(1+rho)/2, independent radius and angle. The third raw angular moment is multiplied by rho; every even RAW moment tensor is unchanged. Even cumulants need not be unchanged: a scalar sixth cumulant contains -10 rho^2*(third raw moment)^2.","return":"A predeclared rho=-1,0,1 comparison with paired radii and a theorem identifying which response terms survive. These three points separate odd/even response parts, not uniquely linear/quadratic coefficients without a remainder theorem. No additional biased-sign simulations were run in this session."}
        ],
        "primary_sources":[
            {"url":"https://willsky.lids.mit.edu/publ_pdfs/219_pub_SIAM.pdf","use":"Classical balanced-nullvector criterion; Theorem 3.4."},
            {"url":"https://clarabel.org/stable/api_cone_types/","use":"Clarabel PSD cone packing and cone definitions."},
            {"url":"https://clarabel.org/stable/examples/example_sdp/","use":"Clarabel direct SDP API."},
            {"url":"https://www.cvxgrp.org/scs/api/cones.html","use":"SCS symmetric cone vectorization."},
            {"url":"https://www.cvxgrp.org/scs/api/python.html","use":"SCS 3.3.2 settings and CPU_INDIRECT backend."}
        ],
        "reproduction_commands":{
            "extract":"Save extraction_python_source as extract_fragment.py, then run: python extract_fragment.py full_research_handoff.json extracted_numerics",
            "working_directory":"Run the following commands from extracted_numerics.",
            "analyse_saved_observations_without_resolving":[
                "python -m pip install numpy==2.3.5 scipy==1.17.0 matplotlib==3.10.8",
                "python reconstruct_compact.py compact_observations.json raw_reconstructed.jsonl",
                "python analyze_experiment.py --input raw_reconstructed.jsonl --output summary.json",
                "python plot_results.py"
            ],
            "rerun_full_experiments":[
                "python -m pip install numpy==2.3.5 scipy==1.17.0 matplotlib==3.10.8",
                "python -m pip install --target vendor --no-deps clarabel==0.11.1 scs==3.3.2",
                "python validate_oracle.py",
                "python run_experiment.py --plan experiment_plan.json --output raw_records.jsonl --workers 3",
                "python run_experiment.py --plan angular_rank_plan.json --output raw_records.jsonl --workers 3",
                "python run_experiment.py --plan large_plan.json --output raw_records.jsonl --workers 3 --backend scs_fast",
                "python capacity_proxy.py",
                "python rational_certificates.py",
                "python analyze_experiment.py",
                "python plot_results.py",
                "python build_handoff.py"
            ],
            "reverify_selected_exact_witnesses":[
                "python -m pip install numpy==2.3.5",
                "python verify_saved_witnesses.py"
            ],
            "exact_verification_dependencies":"Saved exact witnesses require only Python's standard library and NumPy. SciPy, Clarabel, SCS and the numerical oracle are imported only when constructing new witnesses, never while rechecking saved ones.",
            "cost_warning":"Reconstructing saved observations and replotting are cheap. Rerunning all SDPs reproduces a substantial computation; optional larger-d run metadata states its actual backend and plan."
        }
    }
    path=ROOT/"handoff_fragment.json"
    path.write_text(json.dumps(fragment,indent=2,allow_nan=False)+"\n")
    print(json.dumps({"path":str(path),"bytes":path.stat().st_size,"records":fragment["compact_observations"]["record_count"],
                      "source_count":len(sources),"exact_certificates_verified":sum(x.get("verified",False) for x in exact)}))

if __name__=="__main__":main()
