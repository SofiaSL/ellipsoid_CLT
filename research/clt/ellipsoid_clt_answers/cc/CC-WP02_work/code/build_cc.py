import json, gzip, base64, hashlib, os, numpy as np
from pathlib import Path

_CLT = Path(__file__).resolve().parents[4]
here = os.path.dirname(os.path.abspath(__file__))
OUT = str(_CLT / 'ellipsoid_clt_answers/cc/ellipsoid_clt_agent_response_CC-WP02.json')
L = lambda f: json.load(open(os.path.join(here, f)))
def emb(f):
    b = open(os.path.join(here, f), 'rb').read()
    return dict(path=f, encoding='gzip+base64', sha256_uncompressed=hashlib.sha256(b).hexdigest(), content=base64.b64encode(gzip.compress(b)).decode())
def med(S, k): return float(np.median([r[k] for r in S]))
R3 = L('r03_rhoY.json'); RK = L('reg_kkt.json'); OP = L('opnorm_scan.json'); PG = L('path_gram.json')
t3 = [dict(alpha=a, d=d, N=len(S), rhoY_median=med(S, 'rhoY'), rhoY_max=max(r['rhoY'] for r in S), YmI_fro2_over_d=med(S, 'YmI_fro2_over_d'),
           main_term_lmin=med(S, 'Xc_lmin'), correction_op=med(S, 'corr_op'), lam_min_M=med(S, 'lam_min_M'), sigma_X=med(S, 'sigma_X'),
           bound_main=med(S, 'bound_main'), bound_corr=med(S, 'bound_corr'), max_recon_err=max(r['recon_err'] for r in S))
      for a in [-1.0, 0.0, 1.0] for d in sorted(set(r['d'] for r in R3)) for S in [[r for r in R3 if r['d'] == d and r['alpha'] == a]]]
keys = ['lmin_X', 'Xop', 'X_fro_over_sqrtd', 'd_lmaxZ', 'd_froZ2', 'H_lmin', 'H_lmin_over_mu', 'ker_curv_lmin_times_d', 'Tgram_min_over_d2',
        'inv_one_plus_ell_median', 'ell_median', 'contracted_random_median', 'contracted_row_median', 'global_inv_norm', 'ridge_inv', 'd3_sum_y2']
tk = [dict(d=d, N=len(S), **{k: med(S, k) for k in keys}, max_grad=max(r['grad_norm'] for r in S)) for d in sorted(set(r['d'] for r in RK)) for S in [[r for r in RK if r['d'] == d]]]
to = [dict(d=d, N=len(S), Xop_over_3pi2=[round(r['Xop_over_3pi2'], 3) for r in S], d_froZ2=[round(r['d_froZ2'], 3) for r in S], d_lmaxZ=[round(r['d_lmaxZ'], 3) for r in S],
           lminY=[round(r['lminY'], 3) for r in S], max_abs_gap=max(abs(r['gap']) for r in S)) for d in sorted(set(r['d'] for r in OP)) for S in [[r for r in OP if r['d'] == d]]]
tp = [dict(d=d, inf_smin_over_d=[round(r['inf_smin_over_d'], 3) for r in S], smax_A_over_d=[round(r['smax_A_over_d'], 3) for r in S],
           mp_lower=round(S[0]['mp_lower_edge'], 3), mp_upper=round(S[0]['mp_upper_edge'], 3)) for d in sorted(set(r['d'] for r in PG)) for S in [[r for r in PG if r['d'] == d]]]
NUMP = ('float64 numerical diagnostics only, not certificates. Hard SDP: numpy HKM interior point + AHO Newton polish (wp04_core.py), each instance self-checked '
        '(primal/dual feasibility, |gap|<3e-15). Regularized problem: damped Newton to ||grad||<4e-13. Seeds fixed inside each script; per-seed data embedded.')
MODELU = ('Handoff notation. Actual endpoint rows B_i=Q_i=(g_ig_i^T-I)/sqrt2, m=round(p/2) unless stated; trace gauge tau; path B_i(theta)=T_i e+s_i[sqrt(theta)U_i+sqrt(1-theta)H_i0]. '
          'Unit conversion to my earlier v-units (v_i=g_i/sqrt d, A_i=v_iv_i^T): A_i-barA=(sqrt2/d)(Q_i-barQ), so dual coefficients y_Q=sqrt2 y_v/d and ||y_Q||^2=2||y_v||^2/d^2; '
          'direction-unit Gram M_E (rows u_iu_i^T-I/d) relates to Gram(Q_i^0)=D M_E D, D=diag(||g_i||^2/sqrt2).')

L1 = dict(id='CC-WP02-L1_exact_scalar_decomposition_and_rhoY_O1', status='proved (actual endpoint); pointwise-in-theta extension proved under the stated scalar moments; uniform-in-theta conditional',
  theorem=dict(model=MODELU, quantifiers='m/d^2 in a compact subset of (0,1/2) (covers the critical window); probability ->1.',
    assumptions=['Lower Gram edge lambda_min(Gram of angular rows)>=c d^2 (Q-units), i.e. CC-C028/MW26 Lemma 2.6.', 'For the path extension: scalar pairs (T_i,s_i) iid, independent of angular rows, with w=1/s, nu=sqrt(d)T/s having Var(nu)=O(d), Var(w)=O(1/d), and sub-exponential tails after truncation (true for actual chi-square radii).'],
    conclusion=('(a) Exact identity (any theta): with G_i the traceless angular rows, M their Gram, w_i=1/s_i, nu_i=sqrt(d)T_i/s_i, '
                'Y_theta-I=-E^*M^{-1}P_w^{perp,M} nu = -[X_xi - c_theta R_w], X_xi=E^*M^{-1}xi=sum_i xi_i W_i, W_i=E^*M^{-1}e_i, R_w=E^*M^{-1}w, '
                'c_theta=<xi,w>_{M^-1}/<w,w>_{M^-1}, where xi_i=eps_i-Eeps-(Eeps/Ew)(w_i-Ew), eps=nu-beta w, beta=E[nu w]/E[w^2]; xi is iid, centered and, conditional on angles, independent of the W_i. '
                '(b) sigma(X_xi)^2<=Var(xi) d/lambda_min(M), v(X_xi)^2=Var(xi)/lambda_min(M). (c) Brailovskaya-van Handel Cor. 2.17 => ||X_xi||op<=2 sigma(X_xi)+o(1) w.p.>=1-O(d^-1). '
                '(d) ||c_theta R_w||op=O_P(1). Hence rho_Y(theta)=1-lambda_min(Y_theta)<=||Y_theta-I||op=O_P(1). At the actual endpoint, in direction units: rho_Y<=(1+o(1))[2 sqrt(2/lambda_-)+(2 sqrt(m)/d) lambda_-^{-3/2}], lambda_-=lambda_min(M_E).'),
    normalization='rho_Y as in the review notation; E_i in direction or Q units as specified.'),
  proof_steps=['Write trace-d X=I+Z, Z traceless. <B_i,X>=sqrt(d)T_i+s_i<G_i,Z>. Common level q: <G_i,Z>=q w_i-nu_i. Minimum Frobenius norm over (q,Z): Z=E^*M^{-1}(q* w-nu), q* minimizing the M^{-1}-norm, i.e. Z=-E^*M^{-1}P_w^perp nu.',
    'P_w^perp nu=P_w^perp(nu-beta w)=P_w^perp eps; and P_w^perp 1=-P_w^perp(w-Ew 1)/Ew, so P_w^perp eps=P_w^perp xi. Expanding P_w^perp xi=xi-c_theta w gives (a). Verified at the actual endpoint against the direct construction to 2e-15 (r03_rhoY.py, check_direct).',
    'HS bound: for unit x, sum_i|W_i x|^2 is the squared Hilbert-Schmidt norm of a->(E^*M^{-1}a)x, a rank<=d map with operator norm<=lambda_min(M)^{-1/2}; hence ||sum W_i^2||<=d/lambda_min(M). Cov(X_xi) has nonzero spectrum Var(xi) spec(M^{-1}).',
    'Truncate xi at t_d=C sqrt(log d) sd(xi) (chi-square tails, union bound over m rows), recentre (error times ||sum W_i||op<=sqrt(1^TM^{-1}1) negligible), apply BvH arXiv:2201.05142v3 Corollary 2.17 with t=(K+2)log d: R(X)<=t_d max_i||W_i||F, so v^{1/2}sigma^{1/2}(log d)^{3/4}=O(d^{-1/4}(log d)^{3/4}), R^{1/3}sigma^{2/3}t^{2/3}=O(d^{-1/6}(log d)^{5/6}), Rt=O(d^{-1/2}(log d)^{3/2}). Matrix Bernstein gives the weaker O(sqrt(log d)) without free probability.',
    'Correction: c_theta numerator Ew<xi,1>+<xi,w_c>; Chebyshev/Bernstein conditional on angles for both linear and quadratic forms; denominator <w,w>_{M^-1}>=(Ew)^2 s(1-o(1)) with s=1^TM^{-1}1>=m^2/(1^TM1); 1^TM1=||sum_i G_i||^2 has mean m E||G||^2 and is concentrated (degenerate U-statistic, variance O(m^2 E<G,G\'>^2)). This avoids any upper Gram edge. ||R_w||op<=||R_w||F=<w,w>_{M^-1}^{1/2}. Combining gives O_P(1).',
    'Uniformity in theta (conditional): theta=cos^2 t; Y_t is smooth in t on the uniform Gram event with ||dY/dt||F<=poly(d); a mesh of size d^{-K} plus per-point failure O(d^{-K-2}) (BvH with t=(K+3)log d, Bernstein for the scalar forms) gives sup_t rho_Y(t)=O_P(1). The Lipschitz constant was not written out in full; hence the uniform statement is labelled conditional.'],
  dependencies=['CC-C028', 'MW26 Lemma 2.6 via REV-L03', 'Brailovskaya-van Handel Cor. 2.17'])

L2 = dict(id='CC-WP02-L2_bounded_lower_margin_and_sqrt_d_Frobenius', status='proved at the actual endpoint; uniform over theta conditional on L1 uniformity',
  theorem=dict(model=MODELU + ' Regularized value V with lambda=1, beta=d^2, mu=d^-4 or d^-5.', quantifiers='w.p.->1, m/d^2 in compact of (0,1/2).',
    assumptions=['CC-WP02-L1', 'CC-C043', 'CC-C031 residual bound'],
    conclusion='tau>=lambda_min(Y)=1-rho_Y>=-C, and the regularized optimizer has lambda_min(X_reg)>=V>=tau-log(d)/d^2-O(d^-2)>=-C-o(1). By CC-C043 (common-level residual RMS=||r||/sqrt(m)=O(d^-2)): ||X_hard||F, ||X_reg||F<=C_rho(1+2C)sqrt(d)+o(1), i.e. Tr X^2=O_P(d). This strengthens CC-C031 (O(d^{3/2})) and CC-C044/C046 (O(d)) to O(sqrt d) at the endpoint.',
    normalization='trace d'),
  proof_steps=['Y is feasible, so tau>=lambda_min(Y). smin_beta(X)<=lambda_min(X) and V<=smin_beta(X_reg), while V>=tau-log d/beta-(mu/2)d(d-1)(1-tau)^2 (bridge) and (1-tau)<=1+C.',
    'Apply CC-C043 with q=common mean level: sqrt(||X||F^2+q^2)<=C1 sqrt(d/m)||X||_*+C2 RMS, ||X||_*<=d(1+2M), M=C+o(1).',
    'Moments: CC-C046 controls the complement events polynomially; the bounded-margin event has probability ->1 only (no rate beyond L1), so moment statements are not upgraded here.'],
  dependencies=['CC-WP02-L1', 'CC-C043', 'CC-C031', 'CC-C044'])

L3 = dict(id='CC-WP02-L3_leverage_contraction_and_Schur_split', status='proved (deterministic identities); scale statements empirical/conditional',
  theorem=dict(model=MODELU + ' Retained-intercept Hessian H_full=diag(Kb+mu,0)+sum_j a_ja_j^T/lambda (REV-L11), Kb=-D^2 smin_beta restricted to Sym0 = divided-difference weights kappa_ij=(z_i-z_j)/(x_j-x_i), kappa_ii=beta z_i, minus beta zz^T.',
    quantifiers='Deterministic, every regularized instance.', assumptions=['mu>0, m>=2'],
    conclusion=('(i) lambda^{-1}<a_i,H_full^{-1}a_i>=ell_i/(1+ell_i)<1, so the k^2-part of D_i^2V equals -(k^2/lambda)/(1+ell_i) with no inverse control needed. '
                '(ii) After eliminating z, H=Kb+mu+T^*T/lambda; on range(T^*) the penalty is >=sigma_min(T)^2/lambda>=c^2 d^2 (CC-C028); the inverse on response directions e_A=(P0A,0) is governed by the compression of Kb to ker T (equal-measurement directions). If lambda_max(Z_beta)<=C/d then ||Kb||<=C d << c^2 d^2 and H^{-1}=(P_ker(Kb+mu)P_ker)^{-1}+O(d^{-2}) up to relative O(1/d). '
                '(iii) As beta->infinity on a strictly complementary nondegenerate instance, the ker-compression converges to the WP04-L4 quotient: zero weight on Sym(P), weight z_q/w_p on PQ, infinite on QQ; it is invertible iff the dual constraint nondegeneracy N_P holds, with lambda_min>=gamma_P^2 min_pq kappa_pq.')),
  proof_steps=['Sherman-Morrison: H_full=H_{-i}+a_ia_i^T/lambda gives a^T H_full^{-1} a=ell/(1+ell). Substituting into D_i^2V=-k^2/lambda+<v,u>, v=(r_i e_A+k a_i)/lambda (REV-L11).',
    'Schur complement of the z block reproduces T^*T with P_1perp; block-diagonal perturbation bound for (ii).', '(iii): WP04-L5 kappa limits; principal-angle constant gamma_P as in WP04-L4.'],
  dependencies=['REV-L11', 'WP04-L4', 'WP04-L5', 'CC-C028'])

ans = []
ans.append(dict(question_id='CC-Q02.1', status='proved',
  result_summary=('Audit confirms CC-C028 and CC-C045. Every step of the singular-value quantile coupling is valid: (1) both edges and the weak limit of AA^T/d^2 (KNH Thm 1.2(2a), Sec. 2 Case 2) and of the Gaussian reference give uniform quantile convergence because the limit CDF is continuous and strictly increasing on its support; '
                  '(2) G\'=U_A^T G V_A and G\'\'=U_H G\' V_H^T are standard Gaussian and independent of (A,H) by orthogonal invariance, measurability of the SVD selection suffices; (3) the reference path cos t H+sin t G\'\' is Gaussian at each t and Cd-Lipschitz in t on a norm event, so a fixed finite mesh works; '
                  '(4) diag(s)-Id costs max|s_i-1|*||G||=o_P(d); (5) T_theta^* restricted to 1-perp is bounded below by its off-diagonal coordinates. CC-C045: inf_t sigma_min is O(sqrt d)-Lipschitz on the product of per-row norm balls, McShane extension keeps the constant, the order-d median follows from the qualitative theorem, Gaussian concentration gives exp(-c d), and removal from regularized response expectations is Cauchy-Schwarz against the polynomial L2 budget of CC-C036 (no indicator is differentiated). '
                  'Finite-d caveat (empirical): the convergence is slow because max_i|s_i-1|~sqrt(8 log m/d) is large at accessible d; at d<=40 the top singular value of A is 1.4-1.6 d versus the MP edge 1.21 d (radial-outlier BBP effect, explained quantitatively), and inf_t sigma_min/d is 0.14-0.17 versus the limit 0.20. No inverse moments are claimed.'),
  theorem=dict(model=MODELU, quantifiers='m/d^2->rho in (0,1/2); probability ->1, upgraded to 1-exp(-c_rho d).', assumptions=['KNH arXiv:2410.17515v1 Theorem 1.2(2a) (abstract checked; theorem text taken from the handoff locator, not re-read in full)'],
    conclusion='inf over the whole path of sigma_min>=c_rho d and sup ||.||op<=C_rho d; sup_theta||T_theta^dagger||=O_P(1/d) with failure probability exp(-c d).', normalization='off-diagonal coordinates g_ia g_ib, rows of Q-units'),
  proof_steps=['Step-by-step audit as in result_summary; numerical diagnostic path_gram.py (41-point t grid, d=10..40, 3 seeds).',
    'Note for downstream use: the coupling needs BOTH edges; a version that needs only the lower edge would be more robust at finite d but is not required asymptotically.'],
  unproved_dependencies=[], error_bounds=[dict(quantity='inf_t sigma_min/d', bound='>=c_rho>0; limit 1/sqrt2-sqrt(rho)', conditions='w.p.>=1-exp(-c d)', critical_scale_consequence='||T^dagger||=O(1/d) uniformly')],
  source_references=['https://arxiv.org/abs/2410.17515v1 (abstract verified 2026-12-08)', 'geometry_notes.md Sec. 19; response_notes.md Secs. 16, 36'],
  counterexample=None, numerical_evidence=dict(note=NUMP, table=tp)))
ans.append(dict(question_id='CC-Q02.2', status='conditional',
  result_summary=('NEW (proved at the actual endpoint): rho_Y=1-lambda_min(Y)=O_P(1), via an exact decomposition of Y-I into a sum of independent random matrices conditional on angles plus an O(1) correction (CC-WP02-L1). Hence a bounded lower margin tau>=-C, and with CC-C043, ||X||F=O_P(sqrt d) (Tr X^2=O_P(d)) for both the hard and the regularized optimizer (CC-WP02-L2), strengthening CC-C031/C044/C046. '
                  'Pointwise-in-theta the same proof applies to the whole angular path (angular rows independent of scalar pairs); uniformity over theta is conditional on a mesh/Lipschitz step that is sketched, not written in full. '
                  'NOT proved: ||X_theta||op=O_P(1) and ||Z_dual||F=O_P(d^-1/2). Evidence (d<=32, actual endpoint): ||X||op/(3pi/2) in [0.91,1.34]; d||Z||F^2 in [2.5,3.15]; d lambda_max(Z) in [3.6,5.2]; these match the Gaussian projection-witness predictions 3pi/2 and 9pi^2/32~2.78 (a heuristic comparison, not an identification). Critical dual scale: d^3 sum y_i^2 ~10-22 (regularized, Q-units), i.e. O(d^-3) empirically, sharper than the proved O(d^-2) of CC-C046.'),
  theorem=L1['theorem'], proof_steps=L1['proof_steps'] + L2['proof_steps'],
  unproved_dependencies=['Uniform-in-theta mesh Lipschitz bookkeeping for L1.', 'Operator flatness ||X_theta||op=O_P(1).', 'Dual flatness ||Z_theta||F=O_P(d^-1/2) and integrated moments.', 'Moment (not only probability) versions of the bounded-margin event.'],
  error_bounds=[dict(quantity='rho_Y', bound='<=(1+o(1))[2sqrt(2/lambda_-)+(2sqrt m/d)lambda_-^{-3/2}] (direction units)', conditions='actual endpoint, w.p.->1', critical_scale_consequence='lower margin >=-C; Frobenius O(sqrt d); REV-L02 oracle radius O(d)'),
                dict(quantity='observed rho_Y', bound='1.6-2.2 at d=10..80 (median ~1.9 at alpha=0)', conditions='float64, r03_rhoY.json', critical_scale_consequence='consistent with the free-model prediction rho_Y->2')],
  source_references=['Brailovskaya & van Handel, arXiv:2201.05142v3, Corollary 2.17 and Theorem 2.16 (PDF text checked)', 'CC-C043, CC-C031, CC-C046'],
  counterexample=None, numerical_evidence=dict(note=NUMP, rhoY_table=t3, hard_optimizer_scan=to, regularized_table=tk)))
ans.append(dict(question_id='CC-Q02.3', status='conditional',
  result_summary=('Three different scales must be separated (CC-WP02-L3). (1) Row/intercept directions a_i: the contracted quantity lambda^-1<a_i,H^-1a_i>=ell_i/(1+ell_i) is deterministically <1; the leverage factor 1/(1+ell_i) is tiny (median 7e-3 at d=8 to 9e-4 at d=16; ell_i~d^{2.9} empirically), so the k^2 term of D_i^2V is suppressed with no inverse control. Row-normalized directions see only the measurement Gram: contracted inverse ~0.15 ~ 1/(sigma_min(T)^2). '
                  '(2) Generic traceless response directions e_A: governed by the compression of the soft-min curvature to ker T; contracted <e_A,H^-1e_A> ~3-10 (d=8..16). (3) Global ||H^-1||: 40-330, attained on ker T (ker-compression lambda_min ~ the global one), growing roughly like d^{2.8} on this small grid, but 100-230 times below the ridge bound mu^-1=d^4. '
                  'Thus the measurement Gram bound O(d^-2) controls only (1); the relevant contracted inverse for e_A is O(d^{1+}) empirically; its proof needs dual flatness (lambda_max(Z_beta)=O(1/d) makes the range/kernel split rigorous) and a quantitative dual constraint nondegeneracy constant (gamma_P) on ker T.'),
  theorem=L3['theorem'], proof_steps=L3['proof_steps'],
  unproved_dependencies=['dual flatness lambda_max(Z_beta)=O_P(1/d)', 'w.h.p. lower bound for gamma_P (dual constraint nondegeneracy) and for min PQ weights z_q/w_p over an adaptive split'],
  error_bounds=[dict(quantity='lambda^-1<a_i,H^-1a_i>', bound='<1 deterministic', conditions='mu>0', critical_scale_consequence='k^2 part of the row Hessian bounded by k^2/(lambda(1+ell_i))'),
                dict(quantity='||H^-1||', bound='<=1/mu deterministic; observed ~d^{2.8}<<d^4', conditions='empirical d<=16', critical_scale_consequence='ridge inactive on all instances')],
  source_references=['REV-L11; WP04-L4/L5 (my first-round answer)'], counterexample=None, numerical_evidence=dict(note=NUMP, table=tk)))
ans.append(dict(question_id='CC-Q02.4', status='conditional',
  result_summary=('Use mu=d^-4 (CC-C044). Conditional ridge-free statement: on the event {lambda_max(Z_beta)<=C/d, gamma_P>=g0, adaptive-split PQ weights >=w0/d}, H>=min(c^2d^2, g0^2 w0/d)-type lower bound on the split range+kernel, so ||H^-1||<=C\'d independent of mu, and mu=d^-4 changes the dominant response by O(mu d)=O(d^-3) relative. Empirically the ridge is inactive: lambda_min(H)/mu=63-227 and increasing with d (d=8..16), ||H^-1||=40-330 versus mu^-1=4096-65536. No explicit critical instability was found in 15 instances. '
                  'Not proved: the nondegeneracy event has probability ->1; the empirical growth of ||H^-1|| (~d^{2.8}) is faster than the conditional O(d) bound, so the small-gap/adaptive-split part is not yet controlled.'),
  theorem=dict(model=MODELU + ' lambda=1, beta=d^2, mu=d^-4.', quantifiers='deterministic on the stated event', assumptions=['dual flatness', 'gamma_P>=g0', 'split weights'],
    conclusion='Ridge-free contracted bound on the event; ridge contribution to the response O(mu||H^-1||)<<1.', normalization='Q-units'),
  proof_steps=['Block lower bound from CC-WP02-L3 (ii)-(iii); resolvent identity H^-1-H_0^-1=-mu H^-1H_0^-1.'],
  unproved_dependencies=['probability of the nondegeneracy event', 'small-gap control for the adaptive split'],
  error_bounds=[dict(quantity='lambda_min(H)/mu', bound='observed 63-227 (medians), increasing', conditions='d=8..16, 3 seeds each', critical_scale_consequence='ridge removal plausible; unproved')],
  source_references=['CC-C044', 'CC-C036'], counterexample=None, numerical_evidence=dict(note=NUMP, table=tk)))
ans.append(dict(question_id='CC-Q02.5', status='blocked',
  result_summary=('Audit of geometry_notes Sec. 22: the K_{d,L} calibration is correct (lambda_max(H_+)/(Tr H_+/d)->3pi/2; Tr H_+ is sqrt(d)-Lipschitz so its lower tail is exp(-c d^2); the 14|t|||H|| optimizer bound with t=c/d gives O(1) operator and O(sqrt d) trace perturbations against an order-sqrt(d) gap; nesting under trace deformation holds for L>=1; monotone equal-limit argument gives d(tau-tau_cap)->0; Sec. 22.4 correctly separates the cone cap from a hard cap at negative margins and proves only existence of bounded near-optimal witnesses). '
                  'Precise needed actual-endpoint theorem (open): for some fixed L>3pi/2, d(tau_R-tau^hard_{R,L})->0 in probability, equivalently existence of a trace-d common-level matrix with lambda_min>=tau_R-o(1/d) and ||X||op<=L. First unproved step: a bounded NEAR-OPTIMAL witness; the only bounded witness proved here is Y (||Y-I||op=O(1) by CC-WP02-L1), whose margin is -O(1), and convex combination with the optimizer gives no operator bound. '
                  'Evidence about the SELECTED optimizer (not required by the theorem): ||X_opt||op/(3pi/2)=0.91-1.34 at d=16..32, so for L just above 3pi/2 the selected optimizer violates the cap in most instances at accessible d, while L=2*(3pi/2) was never violated (0 of 17 at d=16..32, and in my 276 first-round instances d<=20 max ||X||op<=8.8<9.42).'),
  theorem=dict(model=MODELU, quantifiers='target statement only', assumptions=[], conclusion='Not proved.', normalization='trace d'),
  proof_steps=['Audit as summarized.', 'Reduction: if ||X_opt||op<=L\' w.p.->1 then saturation holds for every L>L\' (trivial); conversely saturation does not require it.'],
  unproved_dependencies=['actual-model bounded near-optimal witness'], error_bounds=[], source_references=['geometry_notes.md Sec. 22'], counterexample=None,
  numerical_evidence=dict(note=NUMP, hard_optimizer_scan=to)))

files = ['wp04_core.py', 'r03_rhoY.py', 'reg_kkt.py', 'opnorm_scan.py', 'path_gram.py', 'build_cc.py', 'r03_rhoY.json', 'reg_kkt.json', 'opnorm_scan.json', 'path_gram.json']
J = dict(schema_version='ellipsoid-critical-center-response/1.0', agent_id='witness_response', work_package_ids=['CC-WP02'], answers=ans,
  claim_updates=[dict(claim_id='CC-C028', assessment='confirmed', reason='Independent audit of every coupling step; finite-d convergence slow (radial outliers).'),
                 dict(claim_id='CC-C045', assessment='confirmed', reason='Lipschitz/McShane/median/Cauchy-Schwarz chain checked.'),
                 dict(claim_id='CC-C031', assessment='strengthened', reason='At the actual endpoint ||X-I||F=O_P(sqrt d) (was O_P(d^{3/2})), via rho_Y=O(1)+CC-C043.'),
                 dict(claim_id='CC-C044', assessment='strengthened', reason='The missing bounded lower margin is now proved at the endpoint (CC-WP02-L1), giving the O_P(sqrt d) Frobenius scale there; uniform-theta version conditional.'),
                 dict(claim_id='CC-C046', assessment='strengthened_in_probability_only', reason='Frobenius O_P(sqrt d) at the endpoint; moment version and Sigma y^2=O(d^-3) remain open (empirical d^3 Sigma y^2 ~10-22).'),
                 dict(claim_id='REV-L03', assessment='strengthened', reason='rho_Y=O_P(1) rather than O_P(sqrt d).'),
                 dict(claim_id='CC-C043', assessment='confirmed_as_used', reason='Applied with the new bounded margin.')],
  new_lemmas=[L1, L2, L3], artifacts=[emb(f) for f in files] + [dict(path='review1 partial answer', location=str(_CLT / 'ellipsoid_clt_answers/review1/ellipsoid_clt_review1_answer_witness_geometry.json'), note='R07-03..05 partial results with embedded code (spread monotonicity, R0 bounds, REV-L08 near-neutral law)')],
  extractor='import json,gzip,base64,hashlib;j=json.load(open(F));[open(a["path"],"wb").write(gzip.decompress(base64.b64decode(a["content"]))) for a in j["artifacts"] if a.get("encoding")=="gzip+base64"]',
  remaining_obstruction=('Operator flatness of the primal optimizer and dual flatness (||Z||F=O(d^-1/2)) are unproved; they are exactly what is needed to (a) make the range/kernel split of the KKT Hessian rigorous, (b) remove the ridge, and (c) prove actual-endpoint cap saturation. The bounded lower margin (new) closes the Frobenius scale but not these.'),
  recommended_next_questions=['Prove dual flatness lambda_max(Z_beta)=O_P(1/d) at the actual endpoint, e.g. by comparing the Gibbs density with the projection witness of a bounded-margin primal.',
                              'Write out the uniform-in-theta mesh argument for CC-WP02-L1.',
                              'Quantify gamma_P (dual constraint nondegeneracy) w.h.p. over the Pataki rank window.',
                              'Compute the free-model edge of X_xi exactly to prove rho_Y->2.'])
json.dump(J, open(OUT, 'w'), indent=1)
req = ['schema_version', 'agent_id', 'work_package_ids', 'answers', 'claim_updates', 'new_lemmas', 'artifacts', 'remaining_obstruction', 'recommended_next_questions']
assert all(k in J for k in req) and len(ans) == 5
for a in ans: assert all(k in a for k in ['question_id','status','result_summary','theorem','proof_steps','unproved_dependencies','error_bounds','source_references','counterexample','numerical_evidence'])
print('ok', OUT, os.path.getsize(OUT))
