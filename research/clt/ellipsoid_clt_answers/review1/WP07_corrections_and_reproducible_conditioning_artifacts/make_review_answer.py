"""Build the review-1 WP07 corrections answer, the reproducibility bundle, and the file hash list."""
import json, os, hashlib, tarfile, glob, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
R1 = os.path.normpath(os.path.join(HERE, '..', '..', 'WP07_artifacts'))
TASK = 'WP07_corrections_and_reproducible_conditioning'
OUTJ = os.path.normpath(os.path.join(HERE, '..', f'ellipsoid_clt_review1_answer_{TASK}.json'))
BUNDLE = os.path.normpath(os.path.join(HERE, '..', f'{TASK}_bundle.tar.gz'))

def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
cond = json.load(open(os.path.join(HERE, 'conditioning_v2_summary.json')))
ver = json.load(open(os.path.join(HERE, 'verify_counterexamples.json')))
inex = json.load(open(os.path.join(HERE, 'check_inexact_fap.json')))

def row(d, m):
    c = cond[f'd{d}_{m}']
    return dict(n_scored=c['n_scored'], n_seeds=c['n_seeds'], mean=c['pooled_mean'], mean_se=c['pooled_mean_cluster_se'],
                M2=c['pooled_second_moment'], M2_se=c['pooled_second_moment_cluster_se'], pooled_var=c['pooled_variance'],
                wald=c['wald_all_zero'], wald_p=round(c['wald_p_approx'], 4), mean_fitted_sq=c['mean_fitted_sq'], mean_resid_sq=c['mean_resid_sq'],
                step0_mean=c['by_step']['0']['mean'], step0_se=c['by_step']['0']['se'], step0_M2=c['by_step']['0']['M2'])
table = {f'd{d}': dict(haar=row(d, 'haar'), rank1=row(d, 'rank1')) for d in [12, 16, 24, 32, 40]}

# ------------------------------------------------------------------------------------------------
patches = [
 dict(claim_id="Q07.1 (result_summary, theorem.conclusion (1),(2), error_bounds 'R_0(s)')", assessment="corrected",
      original="R_0(s) <= d(1-min(s,tau)) <= d rho_Y stated as deterministic for every s; conclusion (2) quoted the energy upper bracket tau <= s-sqrt(2E_lo/d) without its hypothesis.",
      corrected_statement=("R_0(s) <= Tr U_s+d(1-s) <= d(1-min(s,tau)) for every s. The further bound R_0(s) <= d rho_Y holds when s >= lambda_min(Y), and every bisection query satisfies this. "
                           "Single-query bracket: s-sqrt(2 phi_s(N)) <= tau for every N>=0; and IF E_lo=<B,Z>-||Z||_F^2/2>0 for some Z in K, THEN tau <= s-sqrt(2E_lo/d). When E_lo <= 0 the energy upper bracket is not available."),
      counterexample="Y=I (so rho_Y=0), S=span(I), s=0: U_0=P_K(-I)=0, the minimizers are the N>=0 with Tr N=d, and the minimum norm is ||I||_F=sqrt(d)>0=d rho_Y. Here s<lambda_min(Y)=1 (verify_counterexamples.json).",
      reason="The radius bound uses tau >= lambda_min(Y) and s >= lambda_min(Y); the latter was not stated."),
 dict(claim_id="WP07-L2_dual_energy_problem (iv)", assessment="confirmed",
      corrected_statement="R_0(s) <= Tr U_s+d(1-s) <= d(1-s)+d(s-tau)_+ = d(1-min(s,tau)) for every s, as stated. Adding the remark: d(1-min(s,tau)) <= d rho_Y iff min(s,tau) >= lambda_min(Y), which holds whenever s >= lambda_min(Y).",
      reason="Statement correct; only the downstream use in Q07.1 dropped the query range."),
 dict(claim_id="WP07-L3_DR_nonergodic_rates", assessment="confirmed",
      corrected_statement="Unchanged. Limitation added: it applies to the canonical initialization W_0=B (equivalently tilde N_0=0, or W_0 in B+S^perp with tilde N_0=B-W_0); for arbitrary W_0 the DR map need not coincide with this projected-gradient sequence from step zero.",
      reason="Accepted in REV-L01."),
 dict(claim_id="WP07-L5_value_test_bisection_explicit_depth", assessment="corrected",
      corrected_statement=("If rho_Y=0 then Y=I and tau=1; return immediately. Otherwise, for delta in (0,rho_Y], everything is as stated, keeping the floor in K and the additive term: total FAP steps < (128/3) d rho_Y/delta + Nq and total DR steps < (4096/39) d^2 rho_Y^2/delta^2 + Nq, with Nq <= ceil(log(rho_Y/delta)/log(8/5)). "
                           "These are ITERATION counts in exact arithmetic. Arithmetic cost: building an orthonormal basis of S (Householder QR of a p x m matrix) costs about 2pm^2 = O(d^6) flops once. "
                           "Each step applies Q (about 4p*min(m,p-m) = O(d^4) flops with a stored basis) and one symmetric eigendecomposition (O(d^3)). Floating-point certification requires the separate budget of WP07-R09."),
      reason="REV-L02 qualification (rho_Y=0 branch, additive terms, iteration versus arithmetic complexity)."),
 dict(claim_id="WP07-L6_dual_spread_and_conditional_d_log_d_depth", assessment="needs_more_assumptions",
      corrected_statement="The implication is unchanged. Qualification: the measurement ||U_s||_F/((s-tau)sqrt d) about 0.59 at s=tau+1/d is a property of U_s at a positive displacement. It does not prove that a delocalized optimizer Z_opt with ||Z_opt||_F <= 1/(c sqrt d) exists at the breakpoint, and it does not prove R_0 <= nu sqrt d. Both hypotheses remain open (R07-04).",
      reason="REV wp07_status_review."),
 dict(claim_id="WP07-L7_quadratic_growth_linear_rate_and_feasible_side_constant", assessment="corrected",
      original="Certified 'tau >= s-eps' after k <= 1+2(1+R/gamma)^2 log(R/eps) steps (i.e. a factor 2/kappa).",
      corrected_statement=("(a) unchanged: dist_k^2 <= (1+kappa)^{-k} R^2 and phi_s(tilde N_k)-E <= (1+kappa)^{-(k-1)} R^2/2, with R=dist(tilde N_0,M_s) <= ||X_opt-sI||_F on the feasible side. "
                           "Budget: if eps >= R then k=1 suffices, because phi(tilde N_1) <= R^2/2 <= eps^2/2. If 0<eps<R, k >= 1+ceil(2 log(R/eps)/log(1+kappa)) suffices. For 0<kappa<=1, log(1+kappa) >= kappa log 2 >= kappa/2, so k >= 1+ceil(4 kappa^{-1} log(R/eps)) is safe. "
                           "(b) Feasible side: kappa >= (1+R/gamma)^{-2} (which is <= 1) with gamma=tau-s, so k >= 1+ceil(4(1+R/gamma)^2 log(R/eps)) suffices. Under the heuristic scalings R ~ sqrt d and gamma ~ 1/d this UPPER budget is of order d^3 log d. That shows only that this route does not improve on WP07-L5; it is not a lower bound."),
      counterexample="With the old factor 2/kappa and kappa in {1e-4,1e-2,0.5,1}, the displayed contraction (1+kappa)^{-(k-1)/2} R fails to reach eps in every tested case (verify_counterexamples.json, 'L7_budget'), whereas the log(1+kappa) and 4/kappa budgets succeed.",
      reason="Unsupported inequality log(1+kappa) >= kappa used implicitly."),
 dict(claim_id="WP07-L8_linearization_equals_KKT_resolvent_Neumann_series", assessment="corrected",
      original="Neumann tail <= rho_loc^k/(1-rho_loc) ||J deltaB||.",
      corrected_statement=("Fixed geometry: (Id-JQ) deltaN=-J deltaB, deltaU=deltaB+Pi deltaN. Changing geometry (data perturbations move Q and Y): (Id-JQ) deltaN=J[(deltaQ)N-deltaB], deltaU=deltaB+Pi deltaN-(deltaQ)N, where B=sI-Y also varies. "
                           "With C=J^{1/2}QJ^{1/2}, (JQ)^k J=J^{1/2}C^k J^{1/2}. On the nonneutral space, if rho<1 bounds the spectrum of C, the k-term tail is at most rho^k/(1-rho) ||J^{1/2} deltaB|| <= rho^k/(1-rho) ||deltaB||. The ||J deltaB|| version is false. "
                           "The Krylov/Chebyshev statement applies to the symmetric system (Id-C)h=J^{1/2}(...). The observed 1-rho_loc about 0.033/d (d <= 40) is numerical, not a theorem. No uniform basin, no uniform response bound and no higher-derivative bound is claimed."),
      counterexample=("J=diag(1,1/100,1/25), q=(1,5,8)/sqrt(90), Q=qq^T, deltaB=(0,8,-5) in ker Q, rho=127/3000. For every k>=1 the actual tail divided by rho^k||J deltaB||/(1-rho) equals 10 sqrt(11049)/(127 sqrt 29)=%.4f>1; divided by the corrected rho^k||J^{1/2}deltaB||/(1-rho) it is %.4f. "
                      "Trace-gauge embedding in Sym_4 (E12,E13,E14; N=diag(1,200,0,0), U=diag(0,0,99,24), s=-18.5, Tr Y=4, QI=QN=QY=0, strict complementarity) reproduces the ratio %.4f." % (ver['nonnormal']['ratio_exact'], ver['nonnormal']['ratio_corrected_bound'][0], ver['embedding']['ratio_report_bound'][0])),
      reason="Similarity does not control nonnormal powers in norm; the symmetric sandwich does."),
 dict(claim_id="WP07-L9_exact_Haar_projector_conditioning_multi_run", assessment="corrected",
      corrected_statement=("As in REV-L09. (1) Queries must be measurable with respect to I, Y, all previous query-response pairs and auxiliary randomness independent of T. Every projector query from every run or pilot is retained in V_j. A full-data tau is NOT admissible. "
                           "(2) Initial inversion: P_T I=I-dY/||Y||_F^2. (3) Degenerate branches: x_perp=0 reveals nothing; if r_j=0 the residual action is zero; if r_j=n_j it is the identity; if n_j=0 nothing is unexplored. "
                           "(4) n=p-2-2j', r=p-m-j' only before exhaustion, with j' the actual number of nondegenerate reveals. (5) w is conditionally uniform on the unit sphere of the history-dependent subspace V_j^perp cap u^perp. It is not an ambient vector independent of that subspace, although it can be generated from independent canonical seeds through a history-measurable orthonormal frame. "
                           "(6) The round-1 tau-centered numerics (s=tau+-1/d) are withdrawn as validation (REV-L10) and replaced by R07-02."),
      reason="Filtration and degeneracy repairs."),
 dict(claim_id="WP07-L10_fresh_noise_ansatz_is_false", assessment="corrected",
      corrected_statement=("Restricted statement: assume s<1 (or more generally a nonzero limiting multiplier, lim Tr tilde N_j=Tr U_s+d(1-s)>0). Then the specific FULL-INPUT ansatz y_{j+1}=q x_{j+1}+sqrt(q(1-q))||x_{j+1}|| w_{j+1}, with w_{j+1} mean-zero, unit-norm and independent of the past, "
                           "gives E||y_{j+1}-y_j||^2 >= q(1-q)E||x_{j+1}||^2, bounded away from 0, which contradicts the proved convergence of the canonical iteration. "
                           "It does NOT rule out residual-input innovations of size proportional to ||x_perp|| (the exact Haar law, which is compatible with convergence), memory-dependent models, or other fixed-depth asymptotic limits."),
      reason="REV wp07_status_review / fresh_noise_language."),
 dict(claim_id="WP07-L11_single_query_a_posteriori_margin_bracket", assessment="confirmed",
      corrected_statement="Unchanged, and the hypothesis E_lo>0 for the upper bracket is now repeated wherever the bracket is quoted (Q07.1 summary and conclusion (2)).",
      reason="REV-L02 limitation."),
 dict(claim_id="Q07.2 (result_summary, theorem.conclusion, unproved_dependencies) and remaining_obstruction", assessment="corrected",
      original="'No fixed-depth or polylog-depth statistic of these iterations attains critical precision'; 'total degree is at least J^K'.",
      corrected_statement=("Depth: the proved oracle uses growing polynomial depth (O(d^2/eta_d) accelerated steps if rho_Y=O(1)), and no manageable graph expansion at that depth has been supplied. "
                           "Observed per-query depth growth for d <= 32 and the observed rho_loc are numerical observations; they are not a necessary-depth theorem. A lower bound would require a theorem on slow-mode excitation, observable sensitivity and transient/basin control (see R07-06). "
                           "Degree: naive composition of degree-J approximations over K steps may generate degree up to J^K, with further projector-approximation costs. This is a construction bound, not an at-least-J^K theorem for every equivalent representation or approximating statistic."),
      reason="REV executive decision 3; fixed_depth_language and degree_language."),
 dict(claim_id="FND-C008", assessment="strengthened",
      corrected_statement="FND-C008 is valid. For the canonical initialization W_0=B it is strengthened to ||(W_k)_+-U||_F <= 3R_0/sqrt(k+1) (k>=3) with R_0 <= D0 (WP07-L3).",
      reason="Round-1 label 'corrected' replaced by 'strengthened': the earlier inequality was valid but weaker."),
 dict(claim_id="FND-C011", assessment="strengthened",
      corrected_statement="FND-C011 is valid. It is strengthened by WP07-L5: total iteration count < (4096/39)d^2 rho_Y^2/delta^2+Nq (DR) or < (128/3) d rho_Y/delta+Nq (FAP).",
      reason="Same as above."),
 dict(claim_id="FND-R003", assessment="strengthened",
      corrected_statement="The required depth can be reduced to O(d^2/eta_d) accelerated steps (rho_Y=O(1)). Whether fixed or polylog depth can suffice is open; WP07 makes no impossibility claim.",
      reason="The round-1 wording cited the observed rho_loc as indicating impossibility."),
 dict(claim_id="FND-Q005", assessment="needs_more_assumptions",
      corrected_statement="As in round 1, minus the inference from the observed local gap. The feasible-side QG budget uses log(1+kappa) (WP07-L7 patch).",
      reason="Consistency with the L7 and depth-language patches."),
 dict(claim_id="ROOT_C06", assessment="needs_more_assumptions",
      corrected_statement="Valid for the nonexpansive canonical DR map. For FAP use WP07-R09 (inexact accelerated budget with A_k=sum t_i eps_i, i.e. quadratic-in-k accumulation), not the DR accumulation k*sqrt(d)*eps_abs/2.",
      reason="Unchanged assessment; replacement lemma supplied."),
 dict(claim_id="Q07.3 numerical_evidence (round-1 tau-centered conditioning experiment)", assessment="withdrawn_as_validation",
      corrected_statement="Labelled exploratory. The anticipatory choice s=tau(Q,Y)+-1/d lies outside the REV-L09 filtration (REV-L10), so the experiment validates nothing and identifies no conditional variance defect. Replaced by R07-02.",
      reason="REV-L10."),
]

units = dict(table=[
  dict(quantity="T_space, S, Pi, Q, Y, tau, U_s, E, phi_s, R_0, rho_Y", round1="rows A_i=v_iv_i^T, v_i=g_i/sqrt d", review="rows Q_i=(g_ig_i^T-I)/sqrt2",
       conversion="Q_i-bar(Q)=(d/sqrt2)(A_i-bar(A)), so T_space, S, Q, Y, tau and all WP07 quantities are identical; no rescaling."),
  dict(quantity="lambda, kappa (penalty, pseudoinverse norm), gamma_d", round1="not used", review="Q-feature units", conversion="none needed"),
  dict(quantity="eta_d", round1="target margin width delta=eta_d/d", review="same", conversion="identical")])

answers = []
answers.append(dict(
  question_id="R07-01", status="proved",
  result_summary=("Patch-style corrected report keyed by the round-1 claim IDs (see claim_updates). It covers: the R_0 query range, with counterexample; the E_lo>0 hypothesis of the energy upper bracket; "
                  "the log(1+kappa) budget in L7 (the old factor 2/kappa fails, checked numerically); the L8 nonnormal tail, corrected to ||J^{1/2}deltaB||, with the 1.537 counterexample checked in 3D and in the Sym_4 trace-gauge embedding; "
                  "the changing-geometry response; the fixed-depth and degree wording; the restricted L10; the L9 filtration and degeneracy repairs; and 'strengthened' for FND-C008, FND-C011 and FND-R003. "
                  "The valid oracle (L1-L5, L11) is preserved unchanged in exact arithmetic."),
  theorem_statement="See claim_updates[*].corrected_statement; each item is a corrected theorem statement for the named round-1 claim.",
  assumptions=["Exact arithmetic for the oracle statements; floating-point use requires WP07-R09."],
  proof_steps=[
    "Radius: R_0 <= ||N||_F <= Tr N=Tr U_s+d(1-s) for any minimizer, with Tr U_s <= d(s-tau)_+, giving d(1-min(s,tau)). This is <= d rho_Y iff min(s,tau) >= lambda_min(Y); tau >= lambda_min(Y) always holds; s >= lambda_min(Y) is the extra condition.",
    "L11: if E_lo>0 then E>0, U_s != 0 and FND-C010 applies; if E_lo <= 0 nothing follows.",
    "L7: from (1+kappa)^{-(k-1)/2}R <= eps iff k-1 >= 2 log(R/eps)/log(1+kappa); and log(1+kappa) >= kappa log 2 on (0,1] by concavity.",
    "L8: (JQ)^kJ=J^{1/2}(J^{1/2}QJ^{1/2})^kJ^{1/2}; take norms with ||J^{1/2}|| <= 1 and the spectral bound for the symmetric C on the nonneutral subspace. Changing geometry: differentiate N=(QN-B)_+ including deltaQ and deltaB=deltas I-deltaY.",
    "Counterexamples evaluated in float64 by verify_counterexamples.py; the 3D ratio also has the closed form 10 sqrt(11049)/(127 sqrt 29)."],
  unproved_dependencies=[], error_bounds=[],
  source_references=[dict(source_id_or_url="ellipsoid_clt_WP02_WP07_review_and_followups.json", locator="specific_corrections_for_WP07, REV-L01, REV-L02, REV-L08, REV-L09, REV-L10", use="corrections adopted after independent checking")],
  counterexample=dict(radius=ver['radius'], nonnormal=ver['nonnormal'], embedding=ver['embedding'], L7_budget=ver['L7_budget']),
  numerical_evidence=dict(file="verify_counterexamples.json", precision="float64"),
  next_questions=["R07-04 (dual spread at the breakpoint) is needed before WP07-L6 can be used."]))

answers.append(dict(
  question_id="R07-02", status="numerical_evidence_only",
  result_summary=("Rerun under an admissible policy, identical for Haar and rank-one data: deterministic queries s=x/d with x=+1 and x=-1, two interleaved shared-data canonical DR runs, at most 8 steps each. Every projector query is recorded and retained in the history. "
                  "Scoring and stopping rules are predictable: score iff ||x_perp|| > 1e-3||x||; stop the instance before any query with ||x_perp|| <= 1e-9||x||. "
                  "There are 200 instances per (d, model), d in {12,16,24,32,40}, 2000 instances in total; 43 stopped early and the maximal invariance error is %.1e. "
                  "Haar: the conditional-Haar predictions pass. The seed-clustered pooled mean of z is 0 within 1.6 SE, the pooled second moment is 0.94-1.02 (SE about 0.03), and a cluster-robust Wald test of a 7-feature predictable conditional-mean model is non-significant at every d (p >= 0.16). "
                  "Rank-one: there is a large, highly significant predictable conditional-mean defect. Pooled mean z = %.2f, %.2f, %.2f, %.2f, %.2f (SE about 0.035) for d=12..40; the step-0 mean is about -1.1 at every d; Wald statistics are 537-891. "
                  "The pooled second moment is about 2.1-2.2 at every d. The residual mean square after the predictable regression (1.21 -> 1.59) is only an UPPER bound for E Var(z|H) plus unexplained mean heterogeneity, so no conditional variance defect is identified. "
                  "No asymptotic power or persistent defect is inferred from d <= 40.") % (cond['_meta']['max_invariance_error'], table['d12']['rank1']['mean'], table['d16']['rank1']['mean'], table['d24']['rank1']['mean'], table['d32']['rank1']['mean'], table['d40']['rank1']['mean']),
  theorem_statement="No theorem. Numerical test of REV-L09 (Haar, exact theorem) and a diagnostic of its failure for rank-one data at finite d.",
  assumptions=["float64; orthonormalization with double Gram-Schmidt; invariance error <= 1.2e-14."],
  proof_steps=[
    "Filtration: queries are x_1=(Y-sI)_+ and x_{j+1}=(Qx_j-B)_+=(y_j-B)_+, computed from the recorded outputs only; s=x/d is deterministic; no oracle solve is performed at any time.",
    "Statistic: a=<u,Qu> for the new direction u=x_perp/||x_perp||; Haar-predicted E[a|H]=r/n, Var(a|H)=2q(1-q)/(n+2); z=(a-r/n)/sd. Under Haar, z is a martingale-difference sequence with conditional variance 1, so the per-instance sums have exactly computable null moments and instances are iid clusters.",
    "Decomposition reported: pooled mean; pooled second moment M2=E z^2=E Var(z|H)+E[(E[z|H])^2]; pooled variance; predictable-mean model by OLS on (1, step, run, ||x_perp||/||x||, sqrt d Tr u^3, d Tr u^4-2, q-1/2) with cluster-robust covariance; mean(fitted^2) (a lower estimate of the explained part of E[(E[z|H])^2], up to O(k/N) overfit); mean(resid^2), an upper bound for E Var(z|H) plus unexplained mean heterogeneity.",
    "Seed-cluster standard errors throughout (cluster = instance)."],
  unproved_dependencies=["Any asymptotic statement about the rank-one defect (rate, persistence, effect on the margin)."],
  error_bounds=[],
  source_references=[dict(source_id_or_url="REV-L09, REV-L10", locator="review JSON", use="theorem being tested; admissibility rules")],
  counterexample=None,
  numerical_evidence=dict(policy=dict(queries="s=x/d, x in {+1,-1}, deterministic", runs="two canonical DR runs from N_0=0 sharing Q, interleaved run0,run1 per step", J=8,
                                      scoring="||x_perp||>1e-3||x|| (predictable)", stopping="instance stops before any query with ||x_perp||<=1e-9||x|| (predictable); no executed query is dropped",
                                      seeds="instance seed = 7000000+1000d+(500000 for Haar)+k, k=0..199; numpy default_rng", models="rank-one v_i=g_i/sqrt d and Haar contrast space, m=round(p/2)"),
                          results_by_d=table, meta=cond['_meta'], per_query_records="cond2_d*_*.jsonl (every query: seed, run, step, s, dim V, n, r, ||x||, ||x_perp||, a, Beta mean/var, z, features, scored flag)",
                          queries="cond2_d*_*_queries.npz (all inputs x and outputs Qx in svec coordinates)", summary_file="conditioning_v2_summary.json",
                          reproduction="python3 exp_conditioning_v2.py <d> <model> <seed_lo> <seed_hi> 8; python3 analyze_conditioning_v2.py"),
  next_questions=["Explain the rank-one step-0 mean defect: compare E[<u,Qu> | Y] for u a spectral function of Y with the Haar value r/n, using the fourth-cumulant term 12 Tr B^4 of ROOT_C02; decide whether it scales like 1/d^2 in a (z constant) as the data suggest.",
                  "Test a conditional variance defect directly: pick history-measurable strata fine enough that the within-stratum mean is constant, or use a second independent reveal within one history (not available for rank-one without a conditional sampler)."]))

answers.append(dict(
  question_id="R07-06", status="blocked_with_explicit_gap",
  result_summary=("No necessary-depth theorem is available. The universal fixed/polylog-depth impossibility claim of round 1 (Q07.2 summary and unproved dependencies, remaining_obstruction, FND-R003 update) is EXPLICITLY RETRACTED. "
                  "What remains true: the proved oracles use polynomially growing depth (upper bounds); per-query certified depth was observed to grow for d <= 32; the observed local gap 1-rho_loc is about 0.033/d for d <= 40. None of these is a lower bound."),
  theorem_statement="Retraction: WP07 does not claim that any fixed-depth or polylog-depth statistic (of DR, FAP, or any other procedure) fails to approximate tau to o(1/d).",
  assumptions=[],
  proof_steps=["A worst-case upper rate and an observed local rate do not bound the depth needed by every algorithm, initialization or statistic.",
               "Gap for a genuine theorem, specified: for canonical DR (or FAP) from N_0=0, at a query s=tau+x/d, accuracy eps of order 1/d in sqrt(2phi), one would need (i) a lower bound on the excitation <N_1-N_inf, h> of slow nonneutral modes h of C with 1-lambda(h) <= c/d, uniformly with probability bounded away from 0; "
               "(ii) a lower bound on the sensitivity of the certificate/energy observable to those modes; and (iii) control of transients and of the basin, so that the linearization governs the decay from step 1 rather than asymptotically. None of (i)-(iii) is proved."],
  unproved_dependencies=["Slow-mode excitation lower bound", "Observable-sensitivity lower bound", "Uniform basin/transient control"],
  error_bounds=[], source_references=[], counterexample=None, numerical_evidence=None,
  next_questions=["Is a necessary-depth bound useful for the CLT at all? REV recommends a contracted KKT response route (R07-05) instead of unrolling the solver."]))

answers.append(dict(
  question_id="R07-09", status="proved",
  result_summary=("Inexact accelerated projected-gradient (FAP) bound, proved from scratch; the DR accumulation bound is not reused. Errors are allowed in applying Q (sigma), in eigenvalue thresholding (tau, measured against the exact projection of the stored input), in extrapolation (omega) and in energy evaluation (zeta). "
                  "Result: phi_s(x_k)-E <= 2(R+2A_k)^2/(k+1)^2 for the exact PSD shadow x_k=P_PSD(Zhat_k), with A_k=sum t_i eps_i and eps_i=sigma_i+2tau_{i-1}+tau_{i-2}+omega_{i-1}. Errors accumulate quadratically in k, not linearly. "
                  "A modified certified test (threshold eps-theta with theta=sqrt(2zeta)+tau) and K=floor(128 Rbar/(3w))+1 steps per query keep the bisection valid. Total < (1024/9) d rho_Y/delta + Nq steps, provided every local error is at most theta_step <= Rbar/(5K(K+1)), tau_K <= eps/16 and zeta_K <= eps^2/512. "
                  "For delta=eta_d/d this means absolute Frobenius errors of about 1.1e-4 eta_d^2/(d^3 rho_Y) per step. Under standard worst-case backward-error constants, float64 meets this only for small d (about d <= 40 at eta=0.1); larger d needs extended precision, or a posteriori interval certificates (WP07-L11), which do not accumulate."),
  theorem_statement=("Let phi_s, B, Pi, Q be as in REV-L01, C=PSD_d, t_1=1, t_{k+1}=(1+sqrt(1+4t_k^2))/2, beta_k=(t_k-1)/t_{k+1}. Computed sequence: Nhat_0=0, Vhat_1=0, and for k>=1, "
                     "Zhat_k=Q Vhat_k-B+h_k (||h_k||_F <= sigma_k); Nhat_k=P_C(Zhat_k)+f_k (||f_k||_F <= tau_k); Vhat_{k+1}=Nhat_k+beta_k(Nhat_k-Nhat_{k-1})+o_k (||o_k||_F <= omega_k); phi_hat_k with |phi_hat_k-phi_s(Nhat_k)| <= zeta_k. "
                     "Let x_k=P_C(Zhat_k) (an exact PSD matrix, never formed), eps_k=sigma_k+2tau_{k-1}+tau_{k-2}+omega_{k-1} (with tau_0=tau_{-1}=omega_0=0), A_k=sum_{i<=k} t_i eps_i <= sum_{i<=k} i eps_i, and R=||N_*||_F for any minimizer N_*. "
                     "Then for every k>=1: (a) 0 <= phi_s(x_k)-E(s) <= 2(R+2A_k)^2/(k+1)^2; (b) |sqrt(2phi_s(x_k))-sqrt(2phi_s(Nhat_k))| <= tau_k and sqrt(2phi_s(Nhat_k)) lies in [sqrt(2(phi_hat_k-zeta_k)_+), sqrt(2(phi_hat_k+zeta_k))]. "
                     "(c) Certified bisection: with w, eps=w/8 and s as in WP07-L5, Rbar=d rho_Y, K=floor(128Rbar/(3w))+1, theta=sqrt(2zeta_K)+tau_K <= eps/8, and A_K <= Rbar/2 (implied by max_{i<=K} eps_i <= Rbar/(K(K+1)), e.g. sigma,tau,omega <= Rbar/(5K(K+1))): "
                     "if sqrt(2phi_hat_K)+theta <= eps set a=max(a,s-eps), otherwise b=s. The interval always contains tau, the width contracts by 5/8, and the total number of steps is < (1024/9)Rbar/delta+Nq."),
  assumptions=["Local error bounds sigma_k, tau_k, omega_k, zeta_k are certified, e.g. by interval arithmetic or proven backward-error bounds (the translation to float64 below uses standard worst-case constants and is not itself a proof).",
               "s >= lambda_min(Y) for the radius bound Rbar (all bisection queries)."],
  proof_steps=[
    "Error transfer. Write y~_{k+1}=x_k+beta_k(x_k-x_{k-1}) (exact extrapolation of the exact shadows). Then Vhat_{k+1}=y~_{k+1}+g_{k+1} with g_{k+1}=f_k+beta_k(f_k-f_{k-1})+o_k, ||g_{k+1}|| <= 2tau_k+tau_{k-1}+omega_k since 0 <= beta_k < 1. "
    "Because grad phi_s(V)=Pi V+B is affine, Zhat_{k+1}=Q y~_{k+1}-B+Qg_{k+1}+h_{k+1}=y~_{k+1}-grad phi_s(y~_{k+1})-e_{k+1} with e_{k+1}=-(Qg_{k+1}+h_{k+1}), ||e_{k+1}|| <= eps_{k+1}. "
    "So (x_k) is exact-projection FISTA on the exact extrapolations with gradient errors e_k, and x_0=0, y~_1=0.",
    "One-step inequality with gradient error: for p=P_C(y-grad phi(y)-e) and any x in C, phi(x)-phi(p) >= ||x-p||^2/2-||x-y||^2/2-<e,x-p>. Proof: phi(p) <= phi(y)+<grad phi(y),p-y>+||p-y||^2/2 (L=1); phi(x) >= phi(y)+<grad phi(y),x-y>; the projection inequality gives <grad phi(y)+e,x-p> >= <y-p,x-p>; and 2<y-p,x-p>=||y-p||^2+||x-p||^2-||x-y||^2.",
    "Lyapunov step: apply it at y=y~_{k+1}, p=x_{k+1}, with x=x_k (weight t_{k+1}-1) and x=N_* (weight 1), and multiply by t_{k+1}. Using t_{k+1}^2-t_{k+1}=t_k^2 and t_{k+1}y~_{k+1}-(t_{k+1}-1)x_k-N_*=u_k:=t_kx_k-(t_k-1)x_{k-1}-N_*, "
    "one gets a_{k+1} <= a_k+t_{k+1}||e_{k+1}|| ||u_{k+1}||, where a_k=t_k^2 v_k+||u_k||^2/2 and v_k=phi(x_k)-E >= 0 (x_k in C). Base: a_1 <= R^2/2+||e_1|| ||u_1||.",
    "Hence ||u_k||^2 <= R^2+sum_{i<=k} 2t_i eps_i ||u_i||. The standard lemma (if b_k^2 <= S+sum_{i<=k} lambda_i b_i for all k, then b_k <= Lambda_k/2+sqrt(S+Lambda_k^2/4); apply at the index of max_{i<=k} b_i) gives ||u_k|| <= A_k+sqrt(R^2+A_k^2) <= R+2A_k. "
    "Then a_k <= R^2/2+A_k(R+2A_k) <= (R+2A_k)^2/2 and v_k <= (R+2A_k)^2/(2t_k^2) <= 2(R+2A_k)^2/(k+1)^2, using t_k >= (k+1)/2 and t_k <= k.",
    "(b): sqrt(2phi_s(N))=||Pi N+B||_F is 1-Lipschitz in N, and sqrt(a+b) <= sqrt a+sqrt b.",
    "(c) Branch 1: sqrt(2phi(x_K)) <= sqrt(2phi_hat_K)+theta <= eps, so E <= eps^2/2 and tau >= s-eps (FND-C010). Branch 2: sqrt(2phi(x_K)) > eps-2theta >= 3eps/4, so E >= (9/32)eps^2-2(2Rbar)^2/(K+1)^2 > 0 because K+1 > 16Rbar/(3eps)=128Rbar/(3w); hence tau<s. "
    "Widths and the geometric sum are as in WP07-L5: sum_j 128Rbar/(3w_j) <= (128/3)(8/3)Rbar/delta.",
    "Tolerance translation (delta=eta_d/d, last-round w >= delta): K <= 128 d^2 rho_Y/(3 eta_d)+1, so per-step absolute errors of about Rbar/(5K^2), roughly 1.1e-4 eta_d^2/(d^3 rho_Y), suffice. "
    "A perturbed projector Qhat=Q+DeltaQ contributes sigma_k <= ||DeltaQ||_op ||Vhat_k||_F, where ||Vhat_k|| <= 3max_{i<=k}||Nhat_i||+omega_k and ||x_i||_F <= Tr x_i <= sqrt(d) sqrt(2phi(x_i))+d(1-s).",
    "Cost: Q basis about 2pm^2 = O(d^6) flops once; per step about 4p min(m,p-m) = O(d^4) (Q) plus O(d^3) (eigendecomposition); total about d^6/24 + (1024/9)(d rho_Y/delta)(d^4/2) flops, i.e. O(d^6 rho_Y/eta_d) at delta=eta_d/d, times the precision overhead (double-double roughly 10-20x).",
    "Numerical consistency check (check_inexact_fap.py, random error directions, sigma,tau in {0,1e-4,1e-3}, d=10,12, 2000 steps): max(gap/bound) <= %.3f, 0 violations. This is not a worst-case test." % max(r['max_gap_over_bound'] for r in inex)],
  unproved_dependencies=[],
  error_bounds=[dict(quantity="phi_s(x_k)-E(s) (inexact FAP)", bound="<= 2(R+2 sum_{i<=k} t_i eps_i)^2/(k+1)^2", conditions="local error model (E1)-(E4)", critical_scale_consequence="errors are amplified by up to k^2; per-step tolerance must scale like 1/K^2."),
                dict(quantity="per-step tolerance for width eta_d/d", bound="sigma,tau,omega <= Rbar/(5K(K+1)), about 1.1e-4 eta_d^2/(d^3 rho_Y); tau_K <= eps/16; zeta_K <= eps^2/512", conditions="K=floor(128 d^2 rho_Y/(3eta_d))+1 in the last round", critical_scale_consequence="float64 adequate only for small d; otherwise use extended precision or a posteriori interval certificates.")],
  source_references=[dict(source_id_or_url="https://doi.org/10.1137/080716542", locator="Beck-Teboulle 2009, Lemma 4.1 / Theorem 4.4 (exact FISTA)", use="structure of the Lyapunov argument; the error terms are derived here"),
                     dict(source_id_or_url="Schmidt, Le Roux, Bach, Convergence rates of inexact proximal-gradient methods (NIPS 2011), Lemma 1 and Proposition 2", locator="recalled, not re-fetched", use="the scalar recursion lemma (re-proved above) and the analogous result for a different momentum sequence; not relied upon")],
  counterexample=None,
  numerical_evidence=dict(file="check_inexact_fap.json", results=inex),
  next_questions=["Use a posteriori interval certificates (WP07-L11 with verified eigenvalue enclosures) to avoid the k^2 accumulation."]))

new_lemmas = [dict(id="WP07-R09_inexact_FAP", status="proved", theorem=answers[3]['theorem_statement'], proof_steps=answers[3]['proof_steps'], dependencies=["REV-L01", "REV-L02", "FND-C010"])]

# ---------------------------------------------------------------- bundle
files = []
for f in sorted(os.listdir(HERE)):
    p = os.path.join(HERE, f)
    if os.path.isfile(p) and not f.endswith('.pyc'): files.append(('review1/' + f, p))
for f in sorted(os.listdir(R1)):
    p = os.path.join(R1, f)
    if os.path.isfile(p) and not f.endswith('.pyc'): files.append(('round1_WP07_artifacts/' + f, p))
r1json = os.path.normpath(os.path.join(R1, '..', 'ellipsoid_clt_answer_WP07_iteration_depth.json'))
files.append(('round1_answer/ellipsoid_clt_answer_WP07_iteration_depth.json', r1json))
readme = os.path.join(HERE, 'BUNDLE_README.txt')
with open(readme, 'w') as fh:
    fh.write("WP07 review-1 bundle.\nreview1/: R07-02 conditioning rerun (exp_conditioning_v2.py, analyze_conditioning_v2.py, per-seed jsonl, query npz),\n"
             "counterexample checks (verify_counterexamples.py), inexact FAP check (check_inexact_fap.py), generator make_review_answer.py.\n"
             "round1_WP07_artifacts/: all round-1 scripts and outputs (the 12 listed artifacts plus logs).\n"
             "Requirements: python3, numpy (tested 2.4.6), scipy not required. Run scripts from inside their directory, e.g.\n"
             "  cd review1 && python3 exp_conditioning_v2.py 16 haar 0 200 8 && python3 analyze_conditioning_v2.py\n"
             "All numerics are float64 numerical evidence, not exact-arithmetic certificates.\n")
files.insert(0, ('review1/BUNDLE_README.txt', readme))
seen = set(); files = [(a, p) for a, p in files if not (a in seen or seen.add(a))]
with tarfile.open(BUNDLE, 'w:gz') as tar:
    for arc, p in files: tar.add(p, arcname=arc)
artifacts = [dict(name=os.path.basename(BUNDLE), purpose="complete reproducibility bundle (review-1 and round-1 artifacts)", location=BUNDLE, sha256=sha(BUNDLE))]
artifacts += [dict(name=arc, purpose="bundle member", location=p, sha256=sha(p)) for arc, p in files]

resp = dict(review_format_version="1.0", agent_id="iteration_depth", task_id=TASK,
            assigned_question_ids=["R07-01", "R07-02", "R07-06", "R07-09"],
            answers=answers, claim_updates=patches, new_lemmas=new_lemmas, artifacts=artifacts,
            unit_conversion=units,
            remaining_obstructions=[
              "Rank-one conditional law: a large predictable conditional-mean defect in the history-conditioned self-overlap at d<=40 (step-0 mean about -1.1 conditional SD). Its asymptotics and its effect on the margin are unknown; no conditional variance defect is identified.",
              "No necessary-depth theorem; the impossibility claim is retracted (R07-06).",
              "Floating-point certification of FAP at large d needs extended precision or interval a posteriori certificates (R07-09).",
              "Open hypotheses: rho_Y=O(1) (R07-03), dual spread and multiplier norm (R07-04), changing-geometry KKT response (R07-05)."])
json.dump(resp, open(OUTJ, 'w'), indent=1)
req = ["review_format_version", "agent_id", "assigned_question_ids", "answers", "claim_updates", "new_lemmas", "artifacts", "remaining_obstructions"]
af = ["question_id", "status", "result_summary", "theorem_statement", "assumptions", "proof_steps", "unproved_dependencies", "error_bounds", "source_references", "counterexample", "numerical_evidence", "next_questions"]
ok = ["proved", "disproved_with_counterexample", "conditional_result", "blocked_with_explicit_gap", "numerical_evidence_only", "requires_missing_report"]
assert all(k in resp for k in req)
for a in answers: assert all(k in a for k in af) and a['status'] in ok, a['question_id']
print('wrote', OUTJ, 'bundle', BUNDLE, len(files), 'files')
