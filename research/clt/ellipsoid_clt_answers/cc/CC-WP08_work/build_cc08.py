import json, glob, gzip, base64, hashlib, os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
W=os.path.dirname(os.path.abspath(__file__))
OUT=str(_CLT / 'ellipsoid_clt_answers/cc/ellipsoid_clt_agent_response_CC-WP08.json')
def sha(b): return hashlib.sha256(b).hexdigest()
def txt(fn): return open(os.path.join(W,fn)).read()
summ=json.load(open(os.path.join(W,'closure_summary.json')))
fdc=json.load(open(os.path.join(W,'fdcheck_results.json')))
# compact per-instance bundle
bundle={}
for fn in sorted(glob.glob(os.path.join(W,'closure_d*_a*.json'))): bundle[os.path.basename(fn)]=json.load(open(fn))
raw=json.dumps(bundle).encode(); B64=base64.b64encode(gzip.compress(raw)).decode()
def S(d,a):
    for r in summ:
        if r['d']==d and r['alpha']==a: return r
def fmt(r,keys): return {k:(round(r[k],4) if isinstance(r[k],float) else r[k]) for k in keys if k in r}
KEYS=['d','m','alpha','n_converged','mean_Z','se_Z','var_Z','mean_A','se_A','mean_C','minus_cov_ZA','a_eff','a_eff_ci','corr_AZ','resid_A_var_share','eps_A_rel','eps_C_rel','cv_C','skew_Z','exkurt_Z','P_V_nonneg','gauss_pred_P','d2_E_ysq','radial_share_of_EC','median_row_participation','proj2_mass','dirichlet_lb']
table=[dict(fmt(r,KEYS),binned_E_C_given_Z_over_EC=[[round(b['Z_mid'],3),round(b['E_C_given_Z_over_EC'],3)] for b in r['binned']],binned_E_A_given_Z=[[round(b['Z_mid'],3),round(b['E_A_given_Z'],3)] for b in r['binned']]) for r in summ]
NUMPROT=dict(model='Actual endpoint: g_i ~ N(0,I_d) iid, Q_i=(g_ig_i^T-I)/sqrt2; regularized trace-gauge value V with handoff parameters beta=d^2, mu=d^-5, lambda=1; Z=kappa d V.',
  solver='Damped Newton on the smooth strictly concave program in (traceless X coordinates, z); exact Daleckii-Krein Hessian; convergence criterion ||KKT gradient||<1e-8 (instances failing it are excluded and counted: n_converged). float64, not certified.',
  seeds='master=8080000+100d+round(10 alpha); per-instance seeds numpy SeedSequence(master).spawn(N); PCG64.',
  grid='m=floor(d(d+1)/4-alpha d+1/2).',
  uncertainty='a_eff_ci: 95% bootstrap (1000) over instances. Other ratios: plug-in estimates; se given for means.',
  data_embedding='artifacts[closure_per_instance_data]: gzip+base64 JSON of all per-instance Z,A,C,||y||^2, KKT residuals and seeds.')

ANS=[]
ANS.append(dict(question_id='CC-Q08.1',status='proved',
 result_summary=('Yes. The full-row endpoint fields reduce to the stated stable KKT/resolvent contractions, and I verified every ingredient independently. The OU/2 generator acts on F(Q) as L F = sum_i T_i:D_i^2F - sum_i <Q_i,D_iF> with T_i(A,C)=g_i^T(A o C)g_i and no extra 1/2, and Gamma(F)=sum_i T_i(D_iF,D_iF) >= 0. '
   'The other ingredients are D_iV=-y_iX with y_i=r_i/lambda and sum y_i=0; the scaling identity sum_i<Q_i,D_iV>=-lambda||y||^2, which is exact and algebraic; and the J-contraction T_i:D_i^2V = -[(1-1/m)-ell_i]z_i/lambda + (2r_i/lambda^2)<J btilde_i,v_i> + (r_i^2/lambda^2)Tr[J P0T_iP0], with the retained intercept entering through btilde_i=b_i-bbar and the coefficient 1-1/m. '
   'Independent finite differences in the raw Gaussian coordinates g (Laplacian and gradient of V over all m*d coordinates, 5 instances, d=4..6, two parameter regimes including the handoff beta=d^2, mu=d^-5, lambda=1) reproduce L V within relative error 2e-9..4e-6, Gamma within 2e-8..3e-7, and the gradient -sqrt2 y_i X g_i within 5e-8..3e-7.'),
 theorem=dict(model='Regularized actual-endpoint value V(Q_1..Q_m), Q_i=(g_ig_i^T-I)/sqrt2, any beta,mu,lambda>0 (handoff analytic_core.regularized_value).',
   quantifiers='Every d>=2, m>=2, every point g where the (always unique) optimizer is computed; fields are exact identities at fixed d.',
   assumptions=[],
   conclusion='A_field = L(kappa d V) = kappa d[sum_i T_i:D_i^2V + lambda||y||^2], C_field = Gamma(kappa d V) = (kappa d)^2 sum_i y_i^2 g_i^TX^2g_i >= 0, with T_i:D_i^2V given by the three-term J-contraction above; E[h\'(Z)A_field+h\'\'(Z)C_field]=0 for Z=kappa d V and admissible h (integrability from handoff Section 27).',
   normalization='Handoff: zeta=kappa d tau, kappa=16/(9pi^2); generator OU/2 on all point coordinates; full symmetric row derivatives.'),
 proof_steps=[
  'Chain rule for F(Q(g)), Q=(gg^T-I)/sqrt2: dQ=(dg g^T+g dg^T)/sqrt2, so grad_g F = sqrt2 DF g and g.grad_gF = 2<DF,Q>+sqrt2 Tr DF.',
  'Second order: d^2Q = sqrt2 dg dg^T, so Delta_g F = sum_k D^2F[E_k,E_k] + sqrt2 Tr DF with E_k=(e_kg^T+ge_k^T)/sqrt2. Hence (Delta_g - g.grad_g)F/2 = (1/2)sum_k D^2F[E_k,E_k] - <DF,Q> (the trace terms cancel).',
  '(1/2)sum_k <E_k,A><E_k,C> = (1/2) sum_k 2(Ag)_k(Cg)_k = g^TACg = g^T(A o C)g =: T(A,C). So L F = sum_i T_i:D_i^2F - sum_i<Q_i,D_iF>, with no factor 1/2 left over, and Gamma(F) = |grad_g F|^2/2 = g^T(DF)^2g = T(DF,DF) >= 0.',
  'Envelope: the optimizer (X,z) is unique and smooth (strong concavity, handoff Section 15), so D_iV = d/dQ_i of -(<Q_i,X>+z)^2/(2lambda) = -(r_i/lambda)X = -y_iX; z-stationarity gives sum r_i=0.',
  'sum_i<Q_i,D_iV> = -sum_i y_i(r_i - z) = -lambda||y||^2 + z sum_i y_i = -lambda||y||^2 (exact). Thus A_field = kappa d[sum_i T_i:D_i^2V + lambda||y||^2].',
  'Hessian: D_i^2V = -(1-1/m)X(x)X/lambda + lambda^-2 M_i^* J M_i with M_i(A)=r_iP0A+<A,X>btilde_i and J=[-D^2s_beta|H0+mu+lambda^-1 sum btilde btilde^T]^-1 (block elimination of the common level z; handoff Section 15).',
  'Contraction with T_i using (1/2)sum_k: (1/2)sum_k<E_k,X>^2 = g^TX^2g = z_i; (1/2)sum_k <E_k,X>P0E_k = P0(gg^TX+Xgg^T)/2 = v_i; (1/2)sum_k <P0E_k,J P0E_k> = Tr[J P0T_iP0]. This gives the three-term formula; ell_i=lambda^-1<btilde_i,J btilde_i> in [0,1-1/m].',
  'Independent check (embedded code fdcheck.py): V is solved by Newton to KKT residual <1.1e-14; finite differences with h=2e-4 in all m d coordinates of g. Results are in numerical_evidence.',
  'The traceless angular Hessian was NOT substituted: all derivatives are with respect to full symmetric rows, and the retained intercept z with btilde_i centering and 1-1/m is used; replacing btilde by b or 1-1/m by 1 changes the contraction (handoff Section 15 warning).'],
 unproved_dependencies=[],
 error_bounds=[dict(quantity='finite-difference agreement',bound='rel. err LV <= 4.0e-6, Gamma <= 2.9e-7, gradient <= 2.6e-7',conditions='d=4..6, m=5..10, h=2e-4, float64',critical_scale_consequence='verification of exact identities only; no asymptotic content')],
 source_references=[dict(source_id_or_url='handoff analytic_core.endpoint_stein; response_notes.md Sections 15, 30',locator='CC-C040',use='statements re-derived and verified here')],
 counterexample=None,
 numerical_evidence=dict(code='embedded artifacts endpoint.py, fdcheck.py',results=fdc,status='empirical verification of proved identities')))

r8,r12=S(8,0.0),S(12,0.0)
ANS.append(dict(question_id='CC-Q08.2',status='conditional',
 result_summary=('Endpoint affine-regression closure is NOT supported at accessible d, and I identify the persistent random component. Proved exact facts (CC-WP08-L1, L2, L3): E A_field=0; E C_field=-Cov(Z,A_field); the only admissible slope is a_d ~ a_eff := E C/Var Z >= 2 - ||Proj_2 Z||^2/Var Z = 2 - O(d^-5)/Var Z (CC-C042+CC-C046). '
   'Closure further NECESSITATES relative concentration E|C-EC|/EC -> 0, m_d-EZ -> 0 and A/a_d + (Z-EZ) -> 0 in L1 (L2). '
   'Exact weaker criterion (L3): the density p of Z satisfies (c p)\'=alpha p with alpha(z)=E[A|Z=z], c(z)=E[C|Z=z]. So Z is N(m,v) iff alpha = c\' - c(z-m)/v; affine closure is the special case c=const. '
   'Empirically (d=8,12,16, about 4e3 regularized endpoint solves): a_eff = 10.2, 9.3, 8.2 at d=8, 12, 16, alpha=0, strongly alpha-dependent (5.6, 10.2, 15.8 at alpha=+1, 0, -1, d=8), so a_d=1 or 2 is excluded. The carre du champ does NOT concentrate: E|C-EC|/EC = 0.68, 0.58, 0.54 and CV(C) about 0.9-1.05, at most slowly decreasing from d=8 to 16. corr(A,Z) is only about -0.5, and the affine residual of A carries 2-3.4 times a_eff^2 Var Z. '
   'The persistent component is a strong monotone state dependence: E[C|Z]/EC falls from about 2.0-2.4 in the lowest Z-quintile to about 0.37-0.43 in the highest at every tested d. The mechanism is that more-infeasible states need larger dual residuals (C proportional to sum y_i^2 g_i^TX^2g_i), and only about 6 rows carry C (median participation). Also, about 61-63% of E C is angular at alpha=0 (radial share 0.37, 0.39 at d=12, 16), while WP03 found about 97% of Var Z is radial, so the angular OU sector is strongly superconcentrated and inflates a_eff. '
   'So the L1 closure fails at these d by a non-vanishing state-dependent carre-du-champ. Whether it is restored asymptotically, or only the weaker heteroskedastic criterion holds, is open.'),
 theorem=dict(model='Actual endpoint, regularized V (beta=d^2, mu=d^-5 or d^-4, lambda=1), Z=kappa d V.',quantifiers='Fixed d for L1/L3; sequences d->inf with m=mu_d-alpha d+o(d) for L2.',
   assumptions=['For L2: Var Z_d -> v>0 and {Z_d^2} uniformly integrable (open; not implied by W1 convergence).','For the weak Fourier form (handoff Section 31) no further assumption is analysed here.'],
   conclusion=('L1 (exact, fixed d): E A=0, E C=-Cov(Z,A) = sum_k (k/2)||Proj_kZ||^2, a_eff=E C/Var Z >= 2-||Proj_2Z||^2/Var Z. '
     'L2 (necessity): if E|A+a_d(Z-m_d)|/a_d -> 0 and E|C-a_dv_d|/a_d -> 0 with v_d->v>0, then a_d/a_eff->1, EZ-m_d->0, E|C-EC|/EC->0 and E|A/a_d+Z-EZ|->0; in particular liminf a_d>=2. '
     'L3 (exact, fixed d): for every C^1 compactly supported psi, E[psi(Z)alpha(Z)] = -E[psi\'(Z)c(Z)] (i.e. (cp)\'=alpha p weakly); Z is Gaussian N(m,v) iff alpha(z)=c\'(z)-c(z)(z-m)/v for a.e. z in the support (when p>0 and c is weakly differentiable). '
     'Empirical: the necessary condition E|C-EC|/EC->0 of L2 is violated at d=8,12,16 at levels 0.68, 0.58, 0.54 (no evidence of decay to 0 at the needed rate).'),
   normalization='Handoff normalization; a_d is not set to 1 or 2.'),
 proof_steps=['L1: stationarity with h(z)=z gives E A=0; h=z^2/2 gives E[Z A]+E C=0, so E C=-Cov(Z,A). OU/2 spectral decomposition: E Gamma(Z) = sum_k (k/2)||Proj_kZ||^2; odd chaos vanish by row-sign symmetry; Var Z = sum_{k>=2 even}||Proj_k||^2; hence E C - 2Var Z = -||Proj_2||^2 + sum_{k>=6}(k/2-2)||Proj_k||^2 >= -||Proj_2||^2 (handoff Section 33). ||Proj_2Z||^2 = 2kappa^2 d lambda^2(E||y||^2)^2/m and E||y||^2=O(d^-2) (CC-C046), so ||Proj_2||^2=O(d^-5).',
   'Mean-degree reading: a_eff = E C/Var Z is half the variance-weighted mean Gaussian-chaos degree of Z. a_eff about 9-10 means mean degree about 18-20, far from the quadratic-feature degree 2.',
   'L2: E C = a_d v_d + O(E|C-a_dv_d|) = a_d(v+o(1)) and E C = a_eff Var Z = a_eff(v+o(1)), so a_d/a_eff->1. E|C-EC| <= E|C-a_dv_d| + |a_dv_d-EC| <= 2E|C-a_dv_d| = o(a_d) = o(EC). Since E A=0, |a_d(EZ-m_d)| <= E|A+a_d(Z-m_d)| = o(a_d). Combine L1 for liminf a_d >= 2.',
   'L3: take h with h\'=psi in the stationarity identity: E[psi(Z)A+psi\'(Z)C]=0; condition on Z. For Gaussian p, (cp)\'/p = c\'-c(z-m)/v, and conversely the first-order ODE (cp)\'=alpha p with c>0 determines p up to normalization.',
   'Numerics (embedded closure_mc.py, analyze.py): stationarity checks E A about 0 within 0.3 se-scale and E C vs -Cov(Z,A) agree within sampling error (d=8: 1.075 vs 1.117; d=12: 1.655 vs 1.487).',
   'Persistent component: binned E[C|Z]/EC (quintiles) d=8: 2.00, 1.13, 0.87, 0.60, 0.40; d=12: 2.05, 1.13, 0.76, 0.64, 0.43; d=16: 2.09, 1.08, 0.79, 0.62, 0.42.',
   'First unproved implication: a dimension-uniform estimate showing either E|C-EC|/EC->0 (needed for the handoff L1 closure, contradicted by present data) or the heteroskedastic relation alpha_d = c_d\' - c_d (z-m)/v + o(a_d) in the Fourier-weighted sense.'],
 unproved_dependencies=['Var Z_d -> v>0 with uniform integrability.','Any dimension-uniform concentration or state-dependence law for C_field; current data contradict concentration at d<=16.','Signed drift closure alpha_d(z) relative to c_d(z).'],
 error_bounds=[dict(quantity='a_eff lower bound',bound='a_eff >= 2 - 2kappa^2 d lambda^2 (E||y||^2)^2/(m Var Z)',conditions='every fixed d, regularized V',critical_scale_consequence='subtracted term O(d^-5)/Var Z by CC-C046; numerically <= 1e-3'),
   dict(quantity='necessary concentration of C',bound='E|C-EC|/EC <= 2E|C-a_dv_d|/(a_d v_d) (1+o(1))',conditions='closure hypotheses',critical_scale_consequence='measured 0.54-0.74 at d=8..16, all tested alpha: closure fails at accessible d')],
 source_references=[dict(source_id_or_url='handoff response_notes.md Sections 31-33, 37',locator='CC-C041, CC-C042, CC-C046',use='closure theorem, Dirichlet calibration and second-chaos bound; L2/L3 are new here')],
 counterexample=None,
 numerical_evidence=dict(NUMPROT,table=table)))

def prof(d):
    out=[]
    for a in [1.0,0.0,-1.0]:
        r=S(d,a)
        if r: out.append(dict(alpha=a,m=r['m'],mean_Z=round(r['mean_Z'],4),var_Z=round(r['var_Z'],4),standardized_mean=round(r['mean_Z']/r['var_Z']**0.5,3),P_V_nonneg=round(r['P_V_nonneg'],4),gaussian_prediction=round(r['gauss_pred_P'],4),skew_Z=round(r['skew_Z'],3)))
    return out
PROF={'d=%d'%d:prof(d) for d in sorted(set(r['d'] for r in summ))}
ANS.append(dict(question_id='CC-Q08.3',status='blocked',
 result_summary=('No limiting profile can be computed from the endpoint fields, because the closure of CC-Q08.2 is not established and is empirically violated at d<=16. Conditional theorem (CC-WP08-L4): if the handoff L1 or Fourier closure holds with limits m(alpha), v(alpha)>0, then q_R(alpha) -> Phi(m(alpha)/sqrt(v(alpha))). This is a translated Gaussian profile Phi((alpha+b)/s) iff m(alpha)/sqrt(v(alpha)) is affine in alpha with slope 1/s>0; equal-width translation (m=ell(alpha+b), v=ell^2 s^2 with alpha-independent ell) is a special case. The alpha-dependence is NOT derivable from the endpoint fields alone, because the identity holds separately at each alpha with alpha-dependent a_eff. '
   'Empirical finite-d profile (regularized endpoint, d=8): P(V>=0)=0.992, 0.578, 0.019 at alpha=+1, 0, -1. Z is visibly non-Gaussian (skew about -1, excess kurtosis about 2 at alpha=0, -1). Var Z depends strongly on alpha (0.046, 0.105, 0.524), so the raw-margin width is not alpha-uniform at this d; a constant ell is not supported at finite d. These values are not asymptotic estimates of b or s.'),
 theorem=dict(model='Actual endpoint, regularized Z=kappa d V, exact sign bridge P({V>=0} symmetric difference {fit}) -> 0 (handoff polar_anticoncentration).',quantifiers='Each fixed alpha; d->inf along m=mu_d-alpha d+o(d).',
   assumptions=['Handoff endpoint closure (L1 or Fourier form) at each alpha with limits m(alpha), v(alpha)>0 (open; Q08.2 evidence against the L1 form at d<=16).'],
   conclusion='q_R(alpha) -> Phi(m(alpha)/sqrt v(alpha)). Translated Gaussian profile iff m(alpha)/sqrt v(alpha) = (alpha+b)/s. Monotonicity in alpha is automatic (nested rows), but affinity is not.',
   normalization='Profile uses the standard normal CDF Phi; b>0 means more feasible.'),
 proof_steps=['Handoff Section 31 gives Z_d => N(m,v) under closure; the endpoint sign bridge transfers to the fitting event; continuity of Phi at 0 since v>0.','Nested-row coupling: removing rows can only enlarge the equal-measurement set, so q_R is nonincreasing in m and nondecreasing in alpha; hence m/sqrt(v) is nondecreasing in alpha in any limit.','Nothing in the fixed-alpha stationarity identity relates different alpha; the coefficients a_eff(alpha), m(alpha), v(alpha) must be computed separately (empirically a_eff varies by a factor 3 between alpha=+1 and -1 at d=8).'],
 unproved_dependencies=['Endpoint closure at each alpha (CC-Q08.2).','Computation of m(alpha), v(alpha); affinity of m/sqrt(v) in alpha.'],
 error_bounds=[],
 source_references=[dict(source_id_or_url='handoff analytic_core.endpoint_stein center_scope; polar_anticoncentration',locator='CC-C041',use='conditional profile and sign bridge')],
 counterexample=None,
 numerical_evidence=dict(NUMPROT,profile=PROF,note='Finite-d regularized-endpoint sign frequencies; empirical only. Gaussian prediction uses Phi(mean/sd) of the same sample.')))

LEM=[
 dict(id='CC-WP08-L1',status='proved_in_this_audit',statement='E A_field=0, E C_field=-Cov(Z,A_field)=sum_k (k/2)||Proj_k Z||^2, a_eff:=E C/Var Z >= 2-||Proj_2Z||^2/Var Z at every fixed d (regularized actual endpoint).',proof='See CC-Q08.2 proof step 1.'),
 dict(id='CC-WP08-L2',status='proved_in_this_audit',statement='Necessity: the handoff L1 endpoint closure with v_d->v>0 and Var Z_d->v forces a_d/a_eff->1, m_d-EZ_d->0, E|C-EC|/EC->0, E|A/a_d+Z-EZ|->0, liminf a_d>=2.',proof='CC-Q08.2 proof step 3.'),
 dict(id='CC-WP08-L3',status='proved_in_this_audit',statement='Exact heteroskedastic Stein relation: (c p)\'=alpha p weakly, alpha(z)=E[A|Z=z], c(z)=E[C|Z=z]; Z~N(m,v) iff alpha=c\'-c(z-m)/v on the support. Affine closure is the special case c const.',proof='CC-Q08.2 proof step 4.'),
 dict(id='CC-WP08-L4',status='conditional_theorem',statement='Under per-alpha endpoint closure with limits m(alpha),v(alpha)>0: q_R(alpha)->Phi(m/sqrt v); translated Gaussian profile iff m/sqrt v affine in alpha.',proof='CC-Q08.3 proof steps.'),
 dict(id='CC-WP08-L5',status='proved_in_this_audit',statement='Generator normalization and field formulas of analytic_core.endpoint_stein (full rows, retained intercept, J contraction) re-derived; verified by finite differences in raw Gaussian coordinates.',proof='CC-Q08.1 proof steps.')]

CLAIMS=[
 dict(claim_id='CC-C040',assessment='confirmed',status_after='proved_in_this_audit',reason='Re-derived and verified by finite differences in g (rel. err <= 4e-6); no factor 1/2; C_field >= 0.'),
 dict(claim_id='CC-C042',assessment='confirmed',status_after='proved_in_this_audit',reason='Re-derived; numerically a_eff is about 5.6-15.8 >> 2 (bound far from tight); the subtracted second-chaos mass is <= 1e-3 at d=8..16.'),
 dict(claim_id='CC-C041',assessment='needs_more_assumptions',status_after='conditional_theorem',reason='The implication is correct, but its hypothesis E|C-a_dv_d|/a_d->0 forces E|C-EC|/EC->0 (CC-WP08-L2), which is 0.68, 0.58, 0.54 at d=8, 12, 16, with strong state dependence E[C|Z]. The weaker heteroskedastic criterion CC-WP08-L3 is the appropriate replacement target.'),
 dict(claim_id='CC-C046',assessment='consistent',status_after='proved_in_this_audit',reason='Empirical d^2 E||y||^2 = 2.69, 1.87, 1.34 (d=8, 12, 16) at alpha=0, consistent with O(d^-2) (not a check of the proof).')]

EMB=[dict(name=n,purpose=p,encoding='utf-8',sha256=sha(txt(n).encode()),content=txt(n)) for n,p in [('endpoint.py','Regularized endpoint solver and exact fields'),('fdcheck.py','Finite-difference verification (CC-Q08.1)'),('closure_mc.py','Closure Monte Carlo (CC-Q08.2/3)'),('analyze.py','Summary/binning analysis'),('build_cc08.py','Builds this JSON')]]
EMB.append(dict(name='closure_per_instance_data.json.gz.b64',purpose='All per-instance data and seeds',encoding='gzip+base64',sha256_uncompressed=sha(raw),content=B64,
  extractor="import json,gzip,base64,hashlib; a=[x for x in json.load(open('ellipsoid_clt_agent_response_CC-WP08.json'))['artifacts'] if x['name']=='closure_per_instance_data.json.gz.b64'][0]; b=gzip.decompress(base64.b64decode(a['content'])); assert hashlib.sha256(b).hexdigest()==a['sha256_uncompressed']; data=json.loads(b)"))

R=dict(schema_version='ellipsoid-critical-center-response/1.0',agent_id='radial_stein',work_package_ids=['CC-WP08'],answers=ANS,claim_updates=CLAIMS,new_lemmas=LEM,artifacts=EMB,
 remaining_obstruction=('The first genuinely unproved step is control of the endpoint carre du champ C_field. Its relative fluctuation is 0.54-0.74 at d<=16 and is strongly state dependent (E[C|Z] decreasing by a factor about 6 across Z-quintiles), so the handoff L1 closure (C about a_d v_d) appears false at accessible d. '
   'A Gaussian endpoint law then requires the exact heteroskedastic balance alpha = c\' - c(z-m)/v (CC-WP08-L3) to emerge asymptotically. Proving that needs joint control of the signed drift and of C as functions of the state, which is the same signed-response problem as in CC-WP03/WP04. The effective slope a_eff about 9-10 (alpha=0) shows the endpoint fields are dominated by superconcentrated angular directions: about 61-63% of E C is angular at alpha=0, whereas the variance is about 97% radial (WP03).'),
 recommended_next_questions=['Prove or refute E|C-EC|/EC->0 at the endpoint (it is necessary for CC-C041); test d=20-32 with the embedded code.','Use a radial-only (inverse-chi-square diffusion) Stein pair, as in WP03-L7, to avoid the superconcentrated angular Dirichlet energy, and test its closure.','Estimate alpha(z), c(z) at larger d and test the heteroskedastic criterion alpha=c\'-c(z-m)/v.'])
json.dump(R,open(OUT,'w'),indent=1)
req=["schema_version","agent_id","work_package_ids","answers","claim_updates","new_lemmas","artifacts","remaining_obstruction","recommended_next_questions"]
assert all(k in R for k in req); assert {a['question_id'] for a in ANS}=={'CC-Q08.1','CC-Q08.2','CC-Q08.3'}
print('written',OUT)
