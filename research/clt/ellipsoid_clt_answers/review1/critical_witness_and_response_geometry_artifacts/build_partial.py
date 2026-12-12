import json, hashlib, os, glob, tarfile, numpy as np
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
here=os.path.dirname(os.path.abspath(__file__))
OUT=str(_CLT / 'ellipsoid_clt_answers/review1/ellipsoid_clt_review1_answer_witness_geometry.json')
BUNDLE=str(_CLT / 'ellipsoid_clt_answers/review1/critical_witness_and_response_geometry_bundle.tar.gz')
R3=json.load(open(os.path.join(here,'r03_rhoY.json'))); R4=json.load(open(os.path.join(here,'r04_spread.json'))); R5=json.load(open(os.path.join(here,'r05_response.json')))
def med(L,k): return float(np.median([r[k] for r in L]))
t3=[]
for a in [-1.0,0.0,1.0]:
    for d in sorted(set(r['d'] for r in R3)):
        S=[r for r in R3 if r['d']==d and r['alpha']==a]
        t3.append(dict(alpha=a,d=d,N=len(S),**{k:med(S,k) for k in ['rhoY','lam_max_YmI','YmI_fro2_over_d','Xc_lmin','Xc_op','corr_op','c_theta_times_d','R1_op_over_sqrtd','s_over_m','oneMone_over_m','lam_min_M','lam_max_M','sigma_X','bound_main','bound_corr','zeta_max']},max_recon_err=max(r['recon_err'] for r in S)))
t4=[]
for d in sorted(set(r['d'] for r in R4)):
    S=[r for r in R4 if r['d']==d]
    row=dict(d=d,N=len(S),d_Zstar_fro2_median=med(S,'d_Zstar_fro2'),d_Zstar_fro2_max=max(r['d_Zstar_fro2'] for r in S),W_fro_over_sqrtd_median=med(S,'W_fro_over_sqrtd'))
    for x in [-4,-1,0,1,4]:
        rows=[[q for q in r['rows'] if q['x']==x][0] for r in S]
        row['R0_over_sqrtd_x%g'%x]=float(np.median([q['R0_over_sqrtd'] for q in rows])); row['R0_lower_over_sqrtd_x%g'%x]=float(np.median([q['lower_bound_over_sqrtd'] for q in rows]))
        if x>0: row['spread_lemma_all_ok_x%g'%x]=all(q['spread_lemma_ok'] for q in rows)
    t4.append(row)
t5=[]
for d in sorted(set(r['d'] for r in R5)):
    S=[r for r in R5 if r['d']==d]
    row=dict(d=d,N=len(S),schur_lam_min_median=float(np.median([r['schur']['lam_min'] for r in S])),schur_mean_inv_median=float(np.median([r['schur']['mean_inv'] for r in S])),
             iso_curv_times_d=float(np.median([r['schur']['iso_curv_times_d'] for r in S])),worst_curv_times_d=float(np.median([r['schur']['worst_dir_curv_times_d'] for r in S])))
    for x in [0.25,1.0,2.0]:
        rows=[[q for q in r['C_rows'] if q['x']==x][0] for r in S]
        row['ratio_1mrho_to_pred_x%g'%x]=float(np.median([q['one_minus_rho']/q['pred_one_minus_rho'] for q in rows]))
        row['d_1mrho_x%g'%x]=float(np.median([q['d_one_minus_rho'] for q in rows]))
        row['dN_general_x%g'%x]=float(np.median([q['dN_general_norm'] for q in rows])); row['Pi_dN_general_x%g'%x]=float(np.median([q['Pi_dN_general_norm'] for q in rows]))
        row['dN_fixedgeom_x%g'%x]=float(np.median([q['dN_norm'] for q in rows]))
    row['envelope_max_relerr']=float(max(abs(e['fd']-e['formula'])/abs(e['fd']) for r in S for e in r['envelope']))
    t5.append(row)
files=sorted(f for f in os.listdir(here) if f.endswith('.py') or f.endswith('.json') or f.endswith('.log'))
with tarfile.open(BUNDLE,'w:gz') as tf:
    for f in files: tf.add(os.path.join(here,f),arcname='critical_witness_and_response_geometry_artifacts/'+f)
sha=lambda p: hashlib.sha256(open(p,'rb').read()).hexdigest()
arts=[dict(name=f,location=os.path.join(here,f),sha256=sha(os.path.join(here,f))) for f in files]+[dict(name='bundle',location=BUNDLE,sha256=sha(BUNDLE),purpose='all code, per-seed data, logs; rerun: python3 r03_rhoY.py r03_rhoY.json; python3 r04_spread.py r04_spread.json; python3 r05_response.py r05_response.json')]
code={f:open(os.path.join(here,f)).read() for f in files if f.endswith('.py')}
NOTE='float64 numerical certificates only (no exact arithmetic). Queries s=tau+x/d are oracle-centred deterministic diagnostics, labelled exploratory; no adaptive filtration. Seeds fixed in scripts.'
ans=[
dict(question_id='R07-03',status='proved',
 result_summary='rhoY=O(1) w.p.->1 for rank-one data, uniformly for m/d^2 in a compact subset of (0,1/2) (so over the critical window). Key: in polar coordinates the radial trace noise is EXACTLY independent of the direction design, and Y-I is an exact linear function of it: Y-I=(1+mu)^{-1}[X_c - c_theta R_b]. Main term via Brailovskaya-van Handel Cor. 2.17 (sharp, O(1)) or matrix Bernstein (O(sqrt log d)); correction O(lambda_-^{-3/2}) by elementary moment bounds. Numerics d<=80: rhoY ~1.8-2.1, consistent with the Gaussian/free prediction rhoY->2 (semicircle of radius 2); no non-Gaussian leading correction (heavy inverse-chi-square right tail affects only lambda_max(Y-I)).',
 theorem_statement='Units: E_i=u_iu_i^T-I/d (unit directions), M=Gram(E_i) (m x m), lambda_-=lambda_min(M); Q-feature rows Q_i^0=(|g_i|^2/sqrt2)E_i so Gram(Q^0)=D M D, D=diag(|g_i|^2/sqrt2), and REV-L03/MW26 Lemma 2.6 (Gram(Q^0)>=c d^2) gives lambda_->=2c(1-o(1)). b_i=1/r_i^2=1+zeta_i, mu=E zeta=2/(d-2), zeta_c=zeta-mu, Var zeta=2d^2/((d-2)^2(d-4)). (a) Exact: Y-I=(1+mu)^{-1}E^*M^{-1}P_b^{perp,M}zeta_c = (1+mu)^{-1}[X_c-c_theta R_b], X_c=E^*M^{-1}zeta_c=sum_i zeta_{c,i}W_i, W_i=E^*M^{-1}e_i, R_b=E^*M^{-1}b, c_theta=<zeta_c,b>_{M^-1}/<b,b>_{M^-1}. (b) Conditional on directions, zeta_c is iid and independent of (W_i). sigma(X_c)^2=Var(zeta)||sum W_i^2||<=Var(zeta) d/lambda_- ; v(X_c)^2=Var(zeta)/lambda_-; R<=t_d lambda_-^{-1/2} after truncation |zeta_c|<=t_d=C sqrt(log d/d). Hence ||X_c||op<=2 sigma(X_c)+O(d^{-1/6}(log d)^{5/6}) w.p.>=1-O(d^{-1}). (c) c_theta<=(1+o_P(1))Var(zeta)/lambda_- and ||R_b||op<=(1+mu)sqrt(1^T M^{-1}1)+||X_c||op<=sqrt(m/lambda_-)+O(1), so ||c_theta R_b||op<=(1+o(1))(2 sqrt(m)/d) lambda_-^{-3/2}. (d) Therefore rhoY<=||Y-I||op<=(1+o(1))[2 sqrt(2/lambda_-)+(2sqrt(m)/d)lambda_-^{-3/2}] w.p.->1.',
 assumptions=['MW26 Lemma 2.6 feature edge as used in REV-L03 (Gram of Q_i^0 >= c d^2 w.p.->1)','m/d^2 in compact subset of (0,1/2)'],
 proof_steps=['Polar factorization (RAD-C001): v_i=r_i u_i, directions independent of radii. L={X: u_i^TXu_i proportional to b_i}. Write trace-d X=I+Z, Z traceless: E Z=kappa b-1; minimum norm over (kappa,Z) gives Y-I=E^*M^{-1}(kappa*b-1), kappa*=<b,1>_{M^-1}/<b,b>_{M^-1}; i.e. Y-I=-E^*M^{-1}P_b^{perp}1. Since 1=(b-zeta_c)/(1+mu), P_b^perp 1=-P_b^perp zeta_c/(1+mu). Verified numerically against the direct construction to 1e-14.','HS argument: for unit x, sum_i|W_i x|^2 is the squared HS norm of a->(E^*M^{-1}a)x, a rank<=d map of operator norm <=lambda_-^{-1/2}; so ||sum W_i^2||<=d/lambda_-. Cov(X_c) has nonzero spectrum Var(zeta)*spec(M^{-1}).','Brailovskaya-van Handel arXiv:2201.05142v3 Corollary 2.17 (self-adjoint case: ||X||<=2sigma+C(v^{1/2}sigma^{1/2}(log d)^{3/4}+sigma_* t^{1/2}+R^{1/3}sigma^{2/3}t^{2/3}+Rt) w.p.>=1-4de^{-t}) applied to truncated recentred coefficients; chi-square tails (Laurent-Massart) make truncation fail w.p. <=2m d^{-C\'}; recentring error times ||sum W_i||<=sqrt(s) is negligible. Fallback without free probability: matrix Bernstein gives O(sqrt(log d)).','Correction: numerator (1+mu)<zeta_c,1>+||zeta_c||^2_{M^-1}; Chebyshev gives |<zeta_c,1>_{M^-1}|<=omega sqrt(Var s/lambda_-)=o(s); ||zeta_c||^2<=m Var(1+o(1)); s=1^TM^{-1}1>=m^2/(1^TM1) and 1^TM1=m(1-1/d)+U, U a degenerate U-statistic with Var U=4 C(m,2) Var((u.v)^2)~4m^2/d^2, so s>=m(1-O_P(1/d)). This avoids any upper-edge bound on M.','Uniformity over the window: union bound over the O(d) values of m.'],
 unproved_dependencies=['Sharp limit rhoY->2 needs the free-model edge computation and ||R_1||op=o(d) (observed R_1op/sqrt d ~1.4); not needed for O(1).'],
 error_bounds=[dict(quantity='rhoY',bound='<=(1+o(1))[2sqrt(2/lambda_-)+lambda_-^{-3/2}] at m~d^2/4',critical_scale_consequence='REV-L02 radius R0<=d rhoY=O(d); oracle cost O(d^2/eta_d) accelerated steps')],
 source_references=['Brailovskaya-van Handel, Universality and sharp matrix concentration inequalities, arXiv:2201.05142v3, Corollary 2.17, Theorem 2.16 (PDF text checked)','MW26 Lemma 2.6 via REV-L03','Tropp 2012 matrix Bernstein (fallback)'],
 counterexample=None, numerical_evidence=dict(note=NOTE,table=t3), next_questions=['Compute the free-model edge exactly (Lehner formula) to prove rhoY->2.']),
dict(question_id='R07-04',status='blocked_with_explicit_gap',
 result_summary='Proved: (i) spread monotonicity: for every s>tau, Z_s=U_s/TrU_s satisfies ||Z_s||F<=||Z*||F for EVERY breakpoint dual optimizer, Z_s->Z_min (minimum-norm dual optimizer) as s->tau+, and lim ||U_s||/(s-tau)=1/||Z_min||F; so positive-displacement spread is implied by breakpoint spread but not conversely at fixed s. (ii) R0(s)>=TrN/sqrt d=(TrU_s+d(1-s))/sqrt d, so C sqrt d is the optimal order. (iii) R0(tau)=min ||X-tau I||F over primal optimizers (canonical primal witness). (iv) For s<=lambda_min(Y): R0(s)<=||Y-sI||F<=||Y-I||F+sqrt d(1-s)=O(sqrt d) w.p.->1 (REV-L03). (v) For s in [lambda_min Y,tau], convex interpolation bound in terms of ||W||. Gap: no proof that ||Z_min||F<=C/sqrt d or ||X_opt||op=O(1) (equivalently R0(tau)<=C sqrt d since ||W||F^2<=||W||op d(1-tau)). Numerics d<=14: d||Z*||^2 ~2.7-3.0, R0/sqrt d ~1.6-2.2 across x in [-4,4], spread lemma held in all cases. The conditional O(d/eta_d) oracle bound is NOT claimed.',
 theorem_statement='see result_summary', assumptions=['deterministic for (i)-(iii),(v); (iv) w.p.->1'],
 proof_steps=['(i) FND-C010: ||U_s||=max_{Z in K,TrZ=1}(s-<Y,Z>)_+/||Z||, attained at Z_s; comparing with Z*: (s-tau)/||Z*||<=(s-<Y,Z_s>)/||Z_s||<=(s-tau)/||Z_s||. Limit points of Z_s are optimal (<Y,Z_s><=s) with norm<=||Z_min||, so equal the unique min-norm optimizer.','(ii) every minimizer has TrN=TrU_s+d(1-s) (WP07-L2) and ||N||F>=TrN/sqrt(rank).','(iii) at s=tau, U=0 and N>=0 with PiN=Y-tau I iff N+tau I is a primal optimizer.','(iv) N=Y-sI is feasible when s<=lambda_min(Y).'],
 unproved_dependencies=['H_Z: ||Z_min||F<=C/sqrt d w.p.->1','H_N at s>=lambda_min(Y): ||X_opt||op=O(1) and continuity of R0 on (tau,tau+K/d]'],
 error_bounds=[], source_references=['FND-C010','WP07-L2','REV-L03'], counterexample=None, numerical_evidence=dict(note=NOTE,table=t4), next_questions=['Primal operator-norm bound for the canonical witness.']),
dict(question_id='R07-05',status='conditional_result',
 result_summary='(1) First-order response needs no inverse: delta tau=<dY,Z>+<X-Y,(dQ)Z> (verified to 1e-7 for one-row, OU and true-radial perturbations); delta E(s)=-<U_s,dY+(dQ)N_s>. (2) REV-L08 compatibility is automatic: for neutral h in Sym(range N) cap S^perp, <h,(dQ)N-dB>=0 (use QB=0, (dQ)Q=(I-Q)dQ and (dU)_NN=0). Under N_P there are no neutral directions at s>tau (numerically 0 in all cases). (3) Near-neutral structure: 1-rho(C)=(s-tau)mu+O((s-tau)^2), mu=lambda_min of the compression of the weights z_q/(||Z||^2 w_p) to V0=S^perp cap T_P (breakpoint data); ratio actual/predicted ->1.01 at small x; d(1-rho)~0.035 at x=1 explains WP07 observed 0.033/d. (4) Cancellation: ||dN|| ~1/(s-tau) for general forcing but the divergent part lies in V0 subset S^perp, so ||Pi dN||=O(1) and dU=O(1); for fixed-geometry dB in S the forcing is O(s-tau) on V0 and dN=O(1). As s->tau the contracted response reduces to the breakpoint Schur operator Sc of WP04-L4 (curvature <e,Sc^{-1}e>). (5) Smallest inverse moment needed: mean-level (OU drift, true-radial Stein q_d sum c_i^2 d_i y_i, one-row Lindeberg sums) are traces tr(Sc^{-1}Sigma_e) -> first negative moment of Sc weighted by the perturbation covariance; variance-level needs the second moment; lambda_min(Sc)^{-1} only for worst-case directions. Numerically mean inverse 0.2-0.5 vs 1/lambda_min up to 5; isotropic curvature x d ~1-2.6 vs worst ~10-23.',
 theorem_statement='see result_summary', assumptions=['strict complementarity, N_P and N_Q at the breakpoint; right-differentiability of the s-path of (N_s,U_s/(s-tau)) for item (3)'],
 proof_steps=['Envelope: Lagrangian <Y,Z>-<Lam,QZ>-<W,Z>-t(TrZ-1) gives X=Y-QLam, Lam=Y-X.','Degenerate first-order perturbation of C=J^{1/2}QJ^{1/2} around J_0=projector onto T_P with J=J_0-Delta, Delta_pq=u_q/(w_p+u_q), U_s~(s-tau)Z/||Z||^2.','Pi J^{1/2}y=-Pi Delta y/2 for y in V0.'],
 unproved_dependencies=['Probability bounds for mu and for weighted trace moments of Sc^{-1}; integrability against small-gap events (gap-free bound of WP04-L4(4) is the proposed route).'],
 error_bounds=[], source_references=['REV-L08','WP04-L4','WP07-L8'], counterexample=None, numerical_evidence=dict(note=NOTE,table=t5), next_questions=['Prove E tr(Sc^{-1})/dim=O(1) at criticality.'])]
J=dict(review_format_version='1.0', agent_id='witness_response', status='partial (interrupted; saved on coordinator request)', assigned_question_ids=['R07-03','R07-04','R07-05'], answers=ans,
 claim_updates=[dict(claim_id='REV-L03',assessment='strengthened',reason='rhoY=O(1) (not only O(sqrt d)) w.p.->1 via polar independence + sharp matrix concentration.'),
                dict(claim_id='WP07-L6',assessment='needs_more_assumptions',reason='Spread monotonicity proved; H_Z,H_N still open; numerics c~0.59, nu~2 confirmed.'),
                dict(claim_id='WP07-L8/REV-L08',assessment='strengthened',reason='1-rho_loc=(s-tau)mu+O((s-tau)^2) explicit; neutral compatibility automatic; Pi dN bounded despite ||dN||~1/(s-tau).')],
 new_lemmas=['R03 exact polar decomposition of Y-I','R04 spread monotonicity and R0 bounds','R05 projector-language envelope, compatibility, near-neutral first-order law'],
 artifacts=arts, embedded_code=code,
 remaining_obstructions='Breakpoint dual spread H_Z and primal operator norm (H_N); probabilistic control of the Sc inverse moments.')
json.dump(J,open(OUT,'w'),indent=1)
req=['review_format_version','agent_id','assigned_question_ids','answers','claim_updates','new_lemmas','artifacts','remaining_obstructions']
assert all(k in J for k in req); print('written',OUT)
