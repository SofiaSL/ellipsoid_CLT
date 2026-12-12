"""Builds ellipsoid_clt_answer_WP01_centering_calculation.json from the summaries in this directory."""
import json, glob, hashlib, os, numpy as np
A = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(A), 'ellipsoid_clt_answer_WP01_centering_calculation.json')

def load(f):
    p = os.path.join(A, f)
    return json.load(open(p)) if os.path.exists(p) else {}

def diff_table():
    rows = []
    for f in ['summary_main.json', 'summary_c16.json', 'summary_c24.json', 'summary_c32.json', 'summary_d40.json', 'summary_d48.json']:
        s = load(f)
        for key, r in s.items():
            d, a = key.split('_'); d = int(d); a = float(a)
            if 'R' not in r or 'H' not in r: continue
            ent = dict(d=d, alpha_eff=a)
            for k, v in r.items():
                ent[k] = dict(mean_zeta=round(v['mean'], 4), se=round(v['se'], 4), sd=round(v['sd'], 3), p_fit=round(v['pfit'], 4), n=v['n'])
                if k != 'H':
                    ent[k + '_minus_H'] = [round(v['mean'] - r['H']['mean'], 4), round(float(np.hypot(v['se'], r['H']['se'])), 4)]
            rows.append(ent)
    # deduplicate (keep the entry with most kinds)
    best = {}
    for e in rows:
        k = (e['d'], e['alpha_eff'])
        if k not in best or len(e) > len(best[k]): best[k] = e
    return [best[k] for k in sorted(best)]

TAB = diff_table()
SEQ = load('summary_seq.json')
DUAL = load('duality_small_d.json')
CUM = open(os.path.join(A, 'check_cumulants.out')).read() + open(os.path.join(A, 'check_cumulants_se.out')).read()

def rh(d, a=0.0):
    for e in TAB:
        if e['d'] == d and abs(e['alpha_eff'] - a) < 1e-9: return e.get('R_minus_H')
alpha0 = {e['d']: e['R_minus_H'] for e in TAB if abs(e['alpha_eff']) < 1e-9}
seqrh = {int(d): [round(v['R_minus_H']['value'], 4), round(v['R_minus_H']['se'], 4)] for d, v in SEQ.items() if 'R_minus_H' in v}

ens = {
 'R': 'actual rank-one model, features g_i g_i^T, g_i~N(0,I_d)',
 'H': 'canonical Frobenius Gaussian features G_i (retained-intercept reference; kernel exactly Haar of codimension m-1)',
 'S': 'naive covariance-only frame surrogate of U-C017: Gaussian features with covariance Id-(d/m)P_I',
 'W': 'rank-two Wishart features g g^T+h h^T (every normalized row-cumulant correction of order 1/d per row halved; single odd-cycle sectors scaled by 1/sqrt2)',
 'Z': 'rows (eps_i Q_i, 1) with eps_i independent of the intercept: same covariance, same 12TrB^4 and 80(TrB^3)^2, but the mixed intercept x odd-cycle sector (8sqrt2 a0 TrB^3, 288sqrt2 a0 TrB^5, -80sqrt2 a0^3 TrB^3) removed',
 'P': 'polar form with uniform directions u_i and symmetric radial RHS c_i=1+v_d xi_i (truncated-and-rescaled Gaussian, exact mean 1 and variance v_d^2=2/(d-4) of the true (d-2)/chi^2_d, zero third cumulant)',
}

CONV = {
 'notation': 'Matches the review notation block of ellipsoid_clt_WP02_WP07_review_and_followups.json: Q_i=(g_i g_i^T-I)/sqrt2 (covariance Id on Sym_d), G_i canonical Frobenius Gaussian, S=T_space+R I, Y the trace-d min-norm element, tau=max{lambda_min X: Pi X=Y}. No penalty parameter lambda is used in any formula of this report, so no lambda conversion is needed. Where ROOT_C07/WP05 quantities appear, lambda is in Q-feature units as in the review.',
 'sign': 'WP05 convention: zeta=c_star d tau_tr -> N(alpha+b, sigma_eff^2), P(fit)->Phi((alpha+b)/sigma_eff); b>0 = MORE feasible. Transition location m_R^*=mu_d+b d. Equivalently q_R(d,m) ~ q_H(d,m-b d) (transport form); with b about -0.2 this is q_R(d,m) ~ q_H(d,m+0.2d).',
 'exact_comparable_bias_formula': ('Exact (resummed, no Taylor expansion): q_R(d,m)-q_H(d,m)=sum_{i=1}^m E[1{cavity_i feasible}(P(G in C_i)-P(Q in C_i))] (WP02-L4 kill-set telescoping, hybrid cavities). '
    'Define b_d through q_R(d,m)=Phi((alpha+b_d)/sigma) at alpha=0, i.e. b_d=sigma*Phi^{-1}(q_R)-sigma*Phi^{-1}(q_H) (probit form), or through means b_d=E zeta_R-E zeta_H, or b_d=(E N_R-E N_H)/d (sequential form). The three agree within error here. '
    'Per-row size: at alpha=0 the average per-row kill-probability defect is (q_R-q_H)/m ~ b phi(0)/(sigma m) ~ 4.05 b/d^2, i.e. about -0.8/d^2 for b=-0.2. The Haar per-row kill hazard of a feasible cavity at q=1/2 is phi(0)/(sigma d q) ~ 2.03/d. So the relative signed hazard defect averaged over the window is gamma ~ b*(phi/(sigma m))/(phi/(sigma d))=4b/d (about -0.8/d), i.e. a c/d defect with c of about -0.8 (rank-one kills more often). '
    'Expansion form (formal coefficients only; to be used with WP05 qbar_w resummation): per-row h\' coefficient S_cav/(2 qbar_w^2 a) + curvature-fluctuation term; per-row 1/d cumulant sector {12TrB^4, 8sqrt2 a0TrB^3, 80(TrB^3)^2}.'),
}

numerics_main = {
  'conventions': CONV,
  'd40_rank_one_only': 'E zeta_R=-0.1634+-0.0169, sd 0.409, P(fit)=0.3385, n=585 (Haar run not reached; Haar trend about +0.02)',
  'consistency_with_WP07': 'WP07 review1 reports a negative rank-one conditional-mean defect for z (-0.97 at d=12, -0.61 at d=40) with Haar exact. The sign agrees with b<0 here: rank-one is less feasible, and its margin is pushed down. Magnitudes are not directly comparable (different statistic and policy).',
  'small_d_reversal': 'At d=3,4 rank-one is MORE feasible than Haar (e.g. q_R(4,6)=0.594 vs q_H(4,6)=0.494, n=10^4). The sign reverses by d=8; see duality_small_d.json.',
  'ensembles': ens,
  'observable': 'zeta=c_star*d*tau_tr with c_star=16/(9pi^2); tau_tr=max lambda_min(X) s.t. Tr X=d and <F_i-Fbar,X>=0. The sign of zeta is exactly the fitting event. b>0 means MORE feasible (WP05 convention).',
  'gauge_and_m_rule': 'trace gauge; m=round(d(d+1)/4-alpha*d), alpha_eff=(mu_d-m)/d recorded; alpha in {-1,0,1} for R,H,S and alpha=0 for W,Z,P.',
  'solver': 'Clarabel 0.x interior point (via direct API) on the LMI max t s.t. Y+N z-tI PSD over the exact affine slice; gap/feasibility tolerances 1e-9. Reported lambda_min is the exact smallest eigenvalue of a point of the slice, i.e. a valid lower bound; it agrees with the solver objective to about 1e-9. Statuses Solved or AlmostSolved (about 0.1%, objective still agreeing to 1e-9) are included; nothing was excluded. Cross-checked against an independent cvxpy/SCS formulation on 10 random instances at d=6 (max error 2.2e-9) and on the regression case m=1 (tau=1).',
  'not_certified': 'Floating-point interior-point labels, not certified enclosures. Near-zero instances have |zeta| >= about 1e-7 in almost all cases, far above the solver accuracy, but no rigorous enclosure was computed.',
  'seeds': 'numpy default_rng, per-instance seed (master*1000003+d*10007+round((alpha+10)*100)*101+ord(kind))*100000+r, recorded in every jsonl line.',
  'table_alpha_grid': TAB,
  'sequential_transition_index': {
     'definition': 'For one infinite i.i.d. stream, N=max{m: the first m points admit a PSD fit}; feasibility is monotone in m, so q(d,m)=P(N>=m) and E N=sum_m q(d,m). N is computed exactly (sign-bracketing of tau_tr on nested prefixes; brute-force agreement checked at d=12). (E N_R-E N_H)/d is a calibration-free estimate of the centering shift b (in alpha units), and sd(N)/d estimates the transition width sigma_eff.',
     'results': SEQ,
  },
}

answers = []

answers.append(dict(
 question_id='Q01.1',
 status='numerical_evidence',
 result_summary=(
  'No cancellation. The actual rank-one centering is NOT that of the Haar benchmark at the finite dimensions accessible, and the difference grows with d rather than vanishing. '
  'At equal (d,m) the rank-one model is LESS feasible: in the WP05 sign convention, b_d:=E[zeta_R]-E[zeta_H] at alpha=0 equals '
  + ', '.join(f'{v[0]:+.3f}+-{v[1]:.3f} (d={d})' for d, v in sorted(alpha0.items())) +
  '. The calibration-free sequential estimate (E N_R-E N_H)/d gives '
  + ', '.join(f'{v[0]:+.3f}+-{v[1]:.3f} (d={d})' for d, v in sorted(seqrh.items())) +
  '. A rank-one-only run at d=40 gives E zeta_R=-0.163+-0.017 (Haar trend about +0.02). The sign agrees with the negative rank-one conditional-mean defect that WP07 review1 reports. For d>=16 the shift of mean zeta is the same at alpha=-1,0,+1 within error, so it acts as a translation of alpha. That is the signature of an order-d centering correction of the transition: m_R^* = d(d+1)/4 + b*d with b<0. A plausible limit is b in about [-0.30,-0.18]; the fits a+c/d and a+c/sqrt d give the two ends. The data cannot exclude slow growth such as log d. '
  'Analytically, I give the exact form of the first correction. At O(d) precision, b is the sum over rows of the per-row 1/d (second-order Edgeworth) sector of the row-cumulant difference. In the full-row direction (B,a0) that sector consists of exactly {12TrB^4, 8sqrt2 a0 TrB^3, 80(TrB^3)^2} (Q01.4). I also give the exact sixth-cumulant difference, verified symbolically. The response factors that multiply these cumulants (cavity curvature M, two-triangle products) remain open; see WP05. '
  'Do not read the naive whitened shift +32/(9pi^2) as a bias. The measured surrogate shift S-H is +0.36, which reproduces U-C017 to within 0.01. The actual shift has the opposite sign.'),
 theorem=dict(
  model='Rank-one model with g_i~N(0,I_d) versus the retained-intercept Gaussian (exact Haar codimension m-1) reference, at equal (d,m).',
  quantifiers='d in {8,12,16,20,24,32} on the alpha grid {-1,0,1}; m=round(d(d+1)/4-alpha d). One rank-one-only point at d=40, alpha=0 (n=585; the run was stopped for time): E zeta_R=-0.163+-0.017 and P(fit)=0.339, against a Haar trend E zeta_H of about +0.02, so R-H is about -0.18.',
  assumptions=['Floating-point SDP labels (not certified enclosures).', 'Extrapolation in d is heuristic.'],
  conclusion=('Numerically, E zeta_R - E zeta_H is negative, approximately alpha-independent, and increasing in magnitude from -0.065 (d=8) to about -0.2 (d=32). '
              'The same holds for the event-based shift (E N_R-E N_H)/d. Conditional analytic form (exact algebra, open response factors): '
              'b = lim_d (sigma/phi(alpha/sigma)) * sum_{i<=m} E[ (1/24) Delta kappa_4 : D^4 f_i + (1/72) Sym(kappa_3 (x) kappa_3) : D^6 f_i ] restricted to the 1/d sector, '
              'with Delta kappa_4(B,a0)=12TrB^4+8sqrt2 a0 TrB^3 and the sixth-order survivor 80(TrB^3)^2. Here f_i is a row-sign-invariant smoothed event functional. '
              'WP05/WP02 show that this must be organized by the exact one-row (Legendre) resummation, not by the row-zero Taylor series of ROOT_C07, which diverges. So the displayed derivative tensors are formal coefficients, and the true response factors are the resummed ones (qbar_w in place of lambda).'),
  normalization='zeta=c_star d tau_tr, c_star=16/(9pi^2); b>0 = more feasible; P(fit)->Phi((alpha+b)/sigma_eff).'),
 proof_steps=[
  'Exact oracle: tau_tr solved as an LMI over the affine slice X=Y+Nz (Y the trace-d min-norm element of T^perp, N a basis of S^perp), validated against SCS and against regression cases.',
  'For each (d,m), independent samples of R and H. The difference of means and P(fit) is computed with binomial and normal standard errors (artifact table).',
  'Haar calibration check: E zeta_H(alpha=0)=+0.076,+0.040,+0.031,+0.018,+0.028,+0.026 for d=8..32, tending to 0 as FND-C014 requires. The surrogate S reproduces U-C017: S-H=+0.34,+0.37,+0.36,+0.37,+0.35,+0.36 at alpha=0, against 32/(9pi^2)=0.3603. This validates calibration and pipeline at the 0.01 level.',
  'Translation test: at d=24 the R-H differences at alpha=-1,0,+1 are -0.170,-0.168,-0.166 (each +-0.013-0.017); at d=32 they are -0.179,-0.198,-0.175. The correction is a shift of alpha, not a change of shape.',
  'Event-based confirmation, independent of the value calibration: the sequential index N gives (E N_R-E N_H)/d of the same sign and size.',
  'Perturbative-structure test (W): rank-two Wishart features give W-H=-0.066,-0.092,-0.110 at d=16,24,32, i.e. 0.48,0.55,0.55 times R-H. This is consistent with b scaling linearly in the 1/k-scaled cumulants (kappa_4 and kappa_3^2), as the Edgeworth 1/d sector predicts for rank-k Wishart rows. It does not fit a dominant sector linear in a single kappa_3, which would give a ratio of about 0.71.',
  'Sector diagnostics (Z,P): removing the radial skewness (P) moves the center to about -0.41 (d=16,24,32), so the radial third cumulant contributes about +0.25 in the feasible direction. Decoupling the intercept sign from the matrix sign (Z) moves it to about -0.98. Both sectors are separately much larger than the net b and enter with opposite signs. So any claimed b=0 needs an exact cancellation between the radial-skewness/mixed-intercept sector and the four-cycle sector, and the data show that this cancellation does not happen.',
  'Analytic form: see Q01.4 for the exact cumulant algebra and Q01.2 for why the signed and fixed-intercept bookkeeping agree. Converting q_R-q_H at fixed m into an alpha translation uses q=Phi((alpha+b)/sigma), so q_R-q_H ~ b phi(alpha/sigma)/sigma.'],
 unproved_dependencies=[
  'A controlled resummed row comparison. The zero-row Taylor route is provably unusable (WP02-T1), and ROOT_C07 needs q/lambda=o(1) (WP05).',
  'The law of the cavity curvature operator M and the two-triangle response products (WP05 Q05.3) needed to evaluate b analytically.',
  'Convergence in d of the numerically measured b_d (possible slow growth).'],
 error_bounds=[dict(quantity='b_d=E zeta_R-E zeta_H at alpha=0', bound='statistical SE 0.008-0.024 per d (table)', conditions='floating-point labels; independent samples', critical_scale_consequence='the shift is resolved at more than 6 SE for every d>=12; b=0 is excluded at each such d at the 1e-9 level.')],
 source_references=[dict(source_id_or_url='FND-C014 / U-C017 (agenda)', locator='Haar CLT; surrogate shift', use='calibration checks'),
                    dict(source_id_or_url='ellipsoid_clt_answer_WP05_graph_tensors.json', locator='Q05.3-Q05.4 conventions and resummation', use='sign convention; resummation caveat on ROOT_C07')],
 counterexample=None,
 numerical_evidence=numerics_main,
 next_questions=['Push the R-H comparison to d=64-96 with a first-order certified solver to decide between convergence (b about -0.25) and slow growth.',
                 'Evaluate the resummed one-row contraction (WP05 Q05.4) on actual cavities at d=8-16 and compare with the measured b_d per row.']))

answers.append(dict(
 question_id='Q01.2',
 status='proved',
 result_summary=('Retaining the Rademacher intercept gives NO improvement of any Lindeberg bound for row-sign-invariant observables. That class includes every kernel/event functional and the proxy V_{beta,lambda,mu}. '
   'Term by term, the signed full-row expansion equals the fixed-sign (+1) full-row expansion, and so do the integral remainders. The vanishing of unconditional odd cumulants is pure bookkeeping, because the observable is already even. '
   'The genuine gain of ROOT_C02 is different: it keeps the intercept coordinate non-Gaussian rather than Gaussianizing it, which removes the pure-scalar differences (-2a0^4, and +16a0^6 at sixth order) exactly. '
   'Against a matrix-only path (intercept fixed at 1, Q scaled): that path has a nonzero third-order term (1/6)E[kappa_3(Q):D_Q^3 f(0,1)]. Expanding it in the intercept, its a0^1 part equals exactly the mixed fourth-order full-row term 4 a0 Delta-moment(B^3 e)/24, its a0^3 part reproduces the -80sqrt2 a0^3 TrB^3 sixth-order term, and so on. The two representations are reorganizations of one series, and neither gains an order. Both remainders contain the same sup_s |D^6 f| (or D^4 f) along a path through the zero-row singularity. WP02 shows this is unbounded at critical regularization, so neither yields a usable bound.'),
 theorem=dict(
  model='One row z in Sym_d x R inserted into a fixed cavity; f_i(z) any C^6 function with f_i(-z)=f_i(z). Actual a=(Q,1) or eps(Q,1); reference b=(G,1) or eps(G,1).',
  quantifiers='Every cavity and every even C^6 f_i.',
  assumptions=['f_i even in the full row (true for every functional of ker of the row system and for V_{beta,lambda,mu}, since P_{Sc}=S P_c S for a sign flip S).'],
  conclusion=('(i) E f_i(eps a)=E f_i(a) exactly, for each of the two rows a and b. (ii) In the Taylor expansion at z=0, D^k f_i(0)=0 for odd k. So E f_i(a)-E f_i(b)=sum_{k even>=4} (1/k!) (E a^{(x)k}-E b^{(x)k}):D^k f_i(0)+R_K, with R_K of identical form for signed and unsigned rows (D^K f_i is even, so D^K f_i(t eps a)[(eps a)^K]=D^K f_i(t a)[a^K]). '
              '(iii) In direction (B,a0): E(q+a0)^4-E(h+a0)^4=12TrB^4+8sqrt2 a0TrB^3; E(q+a0)^6-E(h+a0)^6=(480TrB^6+15*12TrB^4*TrB^2+80(TrB^3)^2)+6a0(48sqrt2TrB^5+20sqrt2TrB^3TrB^2)+15a0^2*12TrB^4+20a0^3*2sqrt2TrB^3. '
              '(iv) Matrix-only path: (1/6)E[Q^(x)3]:D_Q^3 f(0,a0)=sum_{j odd} (a0^j/(6 j!)) E[Q^(x)3]:D^{3+j}f(0)[.,e^j]; the j=1 term equals the mixed fourth-order full-row term.')),
 proof_steps=[
  'Evenness: a sign flip of a full row (B_i,c_i) leaves its kernel unchanged. For V: A(X)_i and c_i both flip, P_{Sc}=S P_c S, so ||P_{Sc} S A X||=||P_c A X||.',
  'Even f implies that odd derivatives vanish at 0. Hence only even moments enter, and even moments of eps a and a coincide.',
  'Integral remainder: D^K f is even of order K, so the remainder integrands coincide pathwise after the substitution a -> eps a.',
  'Moment formulas: expand E(q+a0)^k using the cumulants kappa_r(q_B)=2^{r/2-1}(r-1)!TrB^r. Verified symbolically with exact rational arithmetic (check_cumulants.py) and by Monte Carlo at d=3: Delta kappa_4 MC 4.2506+-0.0074 versus 4.2522.',
  'Matrix-only path: Taylor-expand f(sQ,a0) in s at fixed a0, then expand D_Q^3 f(0,a0) in a0 around 0 and match the coefficients of s^3 a0^j with the full-row coefficient of s^{3+j} in f(s(Q,a0)). The binomial factor C(3+j,3)/(3+j)!=1/(3! j!) matches.',
  'No gain: both organizations have the same leading terms, and their remainders involve the same derivative tensors along paths through the zero-row point. WP02-T1 proves that point forces a remainder of at least c/(d eps_tot) per row.'],
 unproved_dependencies=[], error_bounds=[], source_references=[dict(source_id_or_url='ellipsoid_clt_answer_WP02_critical_comparison.json', locator='WP02-T1', use='remainder floor on zero-row paths')],
 counterexample=None, numerical_evidence=None,
 next_questions=['Use a base point away from zero, e.g. the exact one-row Legendre form (WP05 Q05.4) or the kill-set identity (WP02-L4).']))

answers.append(dict(
 question_id='Q01.3',
 status='conditional_result',
 result_summary=('The reconciliation is exact at the event level and is verified numerically. Whitening is a common random congruence X -> C^{1/2}XC^{1/2}, which preserves PSD and hence the event exactly. So [frame higher-correlation contribution] = (b_R - 32/(9pi^2)) exactly, where b_R is the actual shift. '
   'Numerically the surrogate shift is S-H=+0.360+-0.018 at d=32 (U-C017 predicts 0.3603), and the actual shift is b_d of about -0.2. The higher-correlation frame terms therefore contribute about -0.56. They more than cancel the trace-deformation shift. '
   'Missing contraction: the frame trace-variance deficit (1-d/m) is created by the cubic trace-bulk-bulk cumulant of the actual rows, sum_j kappa_3(Q; I/sqrt d, E_j, E_j) = 2sqrt2 Tr(sum_j E_j^2)/sqrt d = sqrt2 (d+1) sqrt d. Rank-one structure makes ||Q||_F^2 a deterministic function of the radius Tr Q, and the self-term of C^{-1} feeds it into the trace coordinate. For Gaussian rows this contraction is 0, so the same whitening produces no order-d/m trace deficit. '
   'A covariance-only Gaussian replacement keeps the deficit (a deterministic non-congruence map Id+tP_I, t=-2/d) but drops the cubic and quartic cross-row cumulants (C_22 ~ 1/m per pair, m^2 pairs) that undo it. The shift +32/(9pi^2) is therefore a coordinate artifact. In original coordinates the covariances match Haar exactly and no trace-deformation term ever appears.'),
 theorem=dict(model='Rank-one features; frame features u_i u_i^T with U=G(G^TG)^{-1/2}; covariance-only surrogate Sigma=Id-(d/m)P_I.',
  quantifiers='All d,m with m>=d (exact identity); numerics as in Q01.1.',
  assumptions=['b_S=32/(9pi^2) from U-C017 (confirmed numerically here and by WP05)', 'b_R defined as the actual centering limit, if it exists'],
  conclusion='Event(frame features)=Event(original features) almost surely, so the frame non-Gaussian correction equals b_R-b_S. Numerically b_S - b_R is about 0.5-0.56 for d in [16,32]. The surrogate shift is not an actual-model bias and has the wrong sign.'),
 proof_steps=['Congruence invariance: <C^{-1/2}A_iC^{-1/2},X> = <A_i, C^{-1/2}XC^{-1/2}>, and X -> C^{-1/2}XC^{-1/2} is a bijection of PSD (C positive definite a.s. for m>=d).',
  'Hence the frame-coordinate event is literally the original event. Any expansion in frame coordinates must sum to the original-coordinate answer.',
  'Leverage: ||u_i||^2=h_ii ~ Beta(d/2,(m-d)/2) gives Var reduced by (1-d/m)m/(m+2) relative to ||g_i||^2/m. Sherman-Morrison: h_ii=s_i/(1+s_i) with s_i independent of the cavity whitening. In cavity coordinates (common congruence W_{-i}^{-1/2}) row i is exactly a non-isotropic rank-one Gaussian row with no deficit.',
  'The deficit is the coupling Cov(||Q_i||_F^2, Tr Q_i)=sum_j kappa_3(I,E_j,E_j)=2sqrt2 Tr(sum_j E_j^2)=sqrt2 d(d+1) (using sum_j E_j^2=((d+1)/2)I over an ON basis of Sym_d), which is zero for Gaussian rows.',
  'Numerical verification: S-H measured at +0.34 to +0.37 for d=8..32, while R-H is -0.07 to -0.20.'],
 unproved_dependencies=['An explicit frame-side evaluation of the compensating cross-row cumulant sum (WP05 tensors C_4,C_22 and the order-3 tensor) showing that it equals -32/(9pi^2)+b_R term by term.'],
 error_bounds=[], source_references=[dict(source_id_or_url='U-C017, U-C016 (agenda); WP05 answer', locator='surrogate derivation; frame tensors', use='surrogate value and tensors')],
 counterexample=None, numerical_evidence={'S_minus_H_alpha0': {e['d']: e.get('S_minus_H') for e in TAB if abs(e['alpha_eff']) < 1e-9}, 'R_minus_H_alpha0': alpha0},
 next_questions=['Contract the WP05 frame tensors against the Haar response to verify the -32/(9pi^2) compensation analytically.']))

answers.append(dict(
 question_id='Q01.4',
 status='conditional_result',
 result_summary=('Exact all-order cumulant algebra (proved, verified symbolically and by Monte Carlo): Delta kappa_6(B,a0)=480TrB^6+288sqrt2 a0TrB^5-80sqrt2 a0^3TrB^3+80(TrB^3)^2. Every odd and second-order difference vanishes. '
   'Exact inequality: for every PSD direction B with ||B||_F=1, 1/d <= (TrB^3)^2 <= TrB^4. So the two-triangle sixth-order term 80(TrB^3)^2 is never smaller than order 1/d and is at least comparable to the four-cycle term 12TrB^4. For a flat witness (B about I/sqrt d) the coefficient ratio is 80/12. '
   'Classification under the natural directional scaling (standardized row statistic r with kappa_k/kappa_2^{k/2}; intercept component a0=O(d^{-1/2})). The per-row 1/d sector is exactly {12TrB^4 (order 4), 8sqrt2 a0TrB^3 (order 4), 80(TrB^3)^2 (order 6)}. This is the classical second Edgeworth term kappa_4/24 He_4 + kappa_3^2/72 He_6. All other order-6 terms (480TrB^6, 288sqrt2 a0TrB^5, -80sqrt2 a0^3TrB^3) and all order>=8 terms are O(d^{-2}) per row, hence O(1) in m in total and negligible at O(d). '
   'Hence a fourth-order truncation is insufficient: it omits a same-order sixth-order term. A "fourth order plus kappa_3^2" Edgeworth closure is the minimal one. '
   'Correction in light of WP05: after the one-row resummation, the whole law-of-r (h") sector, including R_cav and 80(TrX^3)^2, is O(1/d) relative to the curvature-fluctuation (h\') sector. The O(1) center is then set by S_cav and the curvature-fluctuation two-triangle terms. My classification concerns the cumulant ordering within each sector. It does not supply a remainder bound, because the row-zero series diverges (WP02/WP05). A resummation is necessary.'),
 theorem=dict(model='Full rows eps(Q,1) versus eps(G,1); direction (B,a0).',
  quantifiers='All symmetric B, all real a0.',
  assumptions=['For the classification: scaling hypothesis a0=O(d^{-1/2}) relative to ||B||_F, and derivative growth of the resummed observable at the natural fluctuation scale (open).'],
  conclusion='Exact Delta kappa_4, Delta kappa_6 as stated, plus the inequality 1/d <= (TrB^3)^2 <= TrB^4 for PSD unit B. The 1/d sector is {kappa_4, a0 kappa_3, kappa_3^2}.'),
 proof_steps=['CGF: log E e^{t eps(q+a0)}=K_even(t)+log cosh(a0t+K_odd(t)) (ROOT_C03, confirmed). Expand tanh and sech^2: the t^6 coefficient is kappa_6/720+a0kappa_5/120-a0^3kappa_3/18+kappa_3^2/72. Multiply by 720 and insert kappa_r=2^{r/2-1}(r-1)!TrB^r.',
  'Verified by an independent route (cumulants -> moments -> sign-symmetrized moments -> cumulants) in exact rational arithmetic for three (spectrum,a0) cases. Monte Carlo at d=3: Delta kappa_6 = 64.51+-0.63 versus 64.14.',
  'Inequality: Cauchy-Schwarz gives (sum l^2)^2 <= (sum l)(sum l^3) and (sum l^3)^2 <= (sum l^2)(sum l^4) for l>=0. With sum l^2=1 and sum l <= sqrt d this yields TrB^3 >= 1/sqrt d and (TrB^3)^2 <= TrB^4.',
  'Scaling: kappa_k(r)/kappa_2(r)^{k/2}=O(d^{1-k/2}) for a trace-d witness with bounded spectrum, and products of odd cumulants (kappa_3)^{2j} scale as d^{-j}. Count the order of each term.'],
 unproved_dependencies=['A remainder bound for a resummed (non-zero-row) expansion; the zero-row series diverges (WP05 Q05.4, WP02-T1).'],
 error_bounds=[], source_references=[dict(source_id_or_url='ellipsoid_clt_answer_WP05_graph_tensors.json', locator='Q05.3 (sectors), U-C006 update (Delta kappa_8)', use='cross-check: their Delta kappa_6 and Delta kappa_8 expansions agree with mine')],
 counterexample=None, numerical_evidence={'cumulant_checks': CUM},
 next_questions=['Bound the resummed one-row remainder at order (kappa_3)^2.']))

dual_txt = {}
for key, q in DUAL.items():
    kind, dd = key.split('_d'); d = int(dd); p = d*(d+1)//2
    dual_txt[key] = {f'q(m)+q(p+2-m), m={m}': round(q[str(m)] + (q[str(p+2-m)] if str(p+2-m) in q else 1.0), 4) for m in range(2, p+1) if m <= p+2-m and (str(p+2-m) in q or p+2-m < 2)}
    dual_txt[key]['q'] = q

answers.append(dict(
 question_id='Q01.5',
 status='disproved',
 result_summary=('The candidate identities do not force b=0, and the conclusion they would give is contradicted numerically. '
   '(a) PSD self-duality: by Gordan, 1-q(d,m)=P(span{A_i-Abar} meets int PSD). For Haar this is q_H(d,p+2-m) because the complement is again Haar, so q_H(m)+q_H(p+2-m)=1 and the center is p/2. For rank-one, span{A_i-Abar} is spanned by differences of rank-one matrices and has a different law from any rank-one equal-measurement kernel. The identity fails already at d=2: two points always admit a centered ellipse, so q_R(2,2)=1 while q_R(2,3)>0, giving q_R(2,2)+q_R(2,3)>1. See the d=2,3,4 table. '
   '(b) O(d)-invariance holds for both models and does not fix the Sym_d-level law. (c) Gaussian integration by parts in g acts on second-chaos features and does not close: it gives Stein-kernel identities involving the response, not a vanishing mean. '
   'The mechanism is real: the sector diagnostics show radial skewness (+0.25) and the mixed/four-cycle sectors (about -0.4 to -1) entering with opposite signs, with a measured net of about -0.2.'),
 theorem=dict(model='Rank-one versus Haar.', quantifiers='Exact identity for all d; counterexample at d=2.',
  assumptions=[], conclusion='The self-duality relation q(m)+q(p+2-m)=1 holds for Haar and fails for rank-one, e.g. q_R(2,2)+q_R(2,3)=1+q_R(2,3)>1. Self-duality of PSD therefore gives no constraint on the rank-one center.'),
 proof_steps=['Gordan alternative for the self-dual PSD cone: L cap PSD={0} iff L^perp cap int PSD is nonempty.',
  'Haar: L^perp is Haar of dimension m-1 = codimension p-m+1, hence q_H(m)+q_H(p+2-m)=1 (a.s. genericity).',
  'Rank-one, d=2, m=2: X=(G^{-1})^T G^{-1} with G=[g_1 g_2] fits, so q_R(2,2)=1. For m=3, X is unique and is PSD with positive probability (numerically about 0.3), so the sum exceeds 1.',
  'Monte Carlo table for d=2,3,4 in the artifact: Haar sums equal 1 within SE; rank-one sums do not.'],
 unproved_dependencies=[], error_bounds=[], source_references=[],
 counterexample={'d2': 'q_R(2,2)=1 exactly; q_R(2,3)>0 (numerical value in table)', 'table': dual_txt},
 numerical_evidence={'duality_small_d': dual_txt},
 next_questions=[]))

def sha(f):
    return hashlib.sha256(open(os.path.join(A, f), 'rb').read()).hexdigest()
arts = []
for f, purp in [('margin_lib.py', 'exact tau_tr LMI oracle and ensembles'), ('features_polar.py', 'polar/symmetric-radial ensembles'),
                ('run_bias.py', 'Monte Carlo of zeta at fixed m'), ('run_seq.py', 'sequential transition index N'),
                ('analyze.py', 'summaries'), ('analyze_seq.py', 'sequential summaries'), ('check_cumulants.py', 'exact and MC cumulant checks'),
                ('check_cumulants_se.py', 'MC cumulant checks with SE'), ('duality_small_d.py', 'self-duality test'), ('validate_oracle.py', 'oracle vs SCS'),
                ('build_answer.py', 'builds this JSON')]:
    if os.path.exists(os.path.join(A, f)):
        arts.append(dict(name=f, purpose=purp, location=os.path.join(A, f), sha256=sha(f),
                         reproduction_command=f'cd {A} && python {f}'))
for f in sorted(glob.glob(os.path.join(A, '*.jsonl'))) + sorted(glob.glob(os.path.join(A, 'summary_*.json'))):
    arts.append(dict(name=os.path.basename(f), purpose='raw per-instance records / summaries', location=f, sha256=sha(os.path.basename(f))))

resp = dict(
 agenda_format_version='1.0.0', report_id='WP01_centering_calculation_2026-12-08', agent_id='centering_calculation',
 work_package_ids=['WP01'], assigned_question_ids=['Q01.1', 'Q01.2', 'Q01.3', 'Q01.4', 'Q01.5'],
 answers=answers,
 claim_updates=[
  dict(claim_id='ROOT_C02', assessment='confirmed', reason='Delta kappa_4=12TrB^4+8sqrt2 a0TrB^3 verified exactly (symbolic) and by MC (4.2506+-0.0074 vs 4.2522). Clarification: the Rademacher sign brings no gain for even observables (Q01.2); the gain is from not Gaussianizing the intercept.', corrected_statement=None),
  dict(claim_id='ROOT_C03', assessment='confirmed', reason='Identity verified by two independent exact routes. Extension: Delta kappa_6=480TrB^6+288sqrt2 a0TrB^5-80sqrt2 a0^3TrB^3+80(TrB^3)^2.', corrected_statement=None),
  dict(claim_id='ROOT_C07', assessment='needs_more_assumptions', reason='R_cav and S_cav verified by MC with SE (R_cav 364.4+-1.2 vs 362.5; S_cav 73.35+-0.15 vs 73.19). I concur with WP05/WP02 that the row-zero s^4 coefficient is the leading term only if q/lambda=o(1). The truncated expansion must not be used to evaluate b.', corrected_statement=None),
  dict(claim_id='U-C017', assessment='confirmed', reason='Surrogate shift measured at +0.34 to +0.37 (d=8..32) against 0.3603. It is NOT the actual bias: the actual shift has the opposite sign.', corrected_statement=None),
  dict(claim_id='U-C001', assessment='needs_more_assumptions', reason='Its implicit premise that the rank-one center equals the Haar center d(d+1)/4 at O(d) is contradicted by numerics up to d=32 (and an R-only point at d=40): b_d is about -0.2 and not decreasing in magnitude. The target TARGET_MAIN (Phi(alpha/sigma)) may be false as stated. A likely corrected form is Phi((alpha+b)/sigma_eff) with b<0, and possibly sigma_eff>sigma: sd(N)/d is about 0.47 for rank-one versus 0.41 for Haar at d=16-24.', corrected_statement='Conjecture (numerical): q_R(d,mu_d-alpha d) -> Phi((alpha+b)/sigma_eff) with b in about [-0.30,-0.18], if a limit exists.')],
 new_lemmas=[
  dict(id='WP01-L1', status='proved', theorem=dict(model='Even one-row functionals', quantifiers='all cavities', assumptions=['f even in the full row'], conclusion='The signed and fixed-sign full-row Lindeberg expansions and their remainders coincide (Q01.2).'), proof_steps=['See Q01.2.'], dependencies=[]),
  dict(id='WP01-L2', status='proved', theorem=dict(model='q_B, eps(q_B+a0)', quantifiers='all B,a0', assumptions=[], conclusion='Delta kappa_6 formula and 1/d<=(TrB^3)^2<=TrB^4 for PSD unit B.'), proof_steps=['See Q01.4.'], dependencies=['ROOT_C03']),
  dict(id='WP01-L3', status='proved', theorem=dict(model='rank-one equal-measurement problem', quantifiers='all d,m>=d', assumptions=[], conclusion='The frame-coordinate event equals the original event; the frame non-Gaussian correction equals b_R-b_S exactly.'), proof_steps=['Congruence invariance (Q01.3).'], dependencies=[])],
 artifacts=arts,
 remaining_obstruction=('The centering correction b is numerically nonzero and negative (about -0.2 at d=32; rank-one less feasible than Haar), alpha-independent, and not shrinking with d up to the largest d tested. An analytic value requires the resummed one-row response (WP05 curvature operator M, two-triangle products, radial curvature-fluctuation term), because the row-zero expansion diverges. '
   'The first concrete open item is to compute, for actual critical cavities, the resummed per-row h\' coefficient sum_i E[S_cav/(2 qbar_w^2 a)] plus the curvature-fluctuation term, and to check it against the measured b_d per row (b_d/m).'),
 recommended_next_questions=['Large-d (64-128) certified R-H comparison with a first-order solver to decide whether b_d converges.',
   'Re-examine whether TARGET_MAIN should be restated with a shifted center; at minimum, do not claim b=0.',
   'Measure the transition width sigma_eff for rank-one at larger d (sd(N)/d about 0.47 versus Haar 0.41 at d<=24).'],
)
json.dump(resp, open(OUT, 'w'), indent=1)
print('wrote', OUT)
