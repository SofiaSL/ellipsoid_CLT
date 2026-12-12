"""Build ellipsoid_zo2_response_ZO2-WP04.json (embeds code, protocol, analyses, raw-data digests)."""
import json, hashlib, base64, gzip, os, glob
W = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(W), 'ellipsoid_zo2_response_ZO2-WP04.json')
B = json.load(open(os.path.join(W, 'runs', 'analysis_B.json')))
A = json.load(open(os.path.join(W, 'runs', 'analysis_A.json')))
DS = [12, 16, 24, 32, 40]


def art(path, name=None, big=False):
    raw = open(path, 'rb').read()
    rec = dict(name=name or os.path.basename(path), uncompressed_sha256=hashlib.sha256(raw).hexdigest(),
               uncompressed_bytes=len(raw))
    if big or len(raw) > 40000:
        rec.update(encoding='gzip+base64', data=base64.b64encode(gzip.compress(raw, 9)).decode())
    else:
        rec.update(encoding='utf-8', content=raw.decode())
    return rec


def r3(x): return None if x is None else round(x, 3)


def ciS(c): return '[' + ', '.join('%.3f' % x for x in c) + ']'


tabB = []
for d in DS:
    x = B[str(d)]
    tabB.append(dict(d=d, n_reps=x['n_reps'], depth_Lambda=r3(x['Lam']['value']), depth_ci95=x['Lam']['ci95'],
                     half_drop_width_w=r3(x['w']['value']), w_ci95=x['w']['ci95'],
                     effective_height_Rbar_on_0_w=r3(x['Heff']['value']), Heff_ci95=x['Heff']['ci95'],
                     TV_grid_b=r3(x['TV']['value']), TV_ci95=x['TV']['ci95'],
                     W1_over_d=r3(x['W1']['value']), W1_ci95=x['W1']['ci95'], W1_noise_floor=r3(x['noise_floor_over_d']['W1']),
                     b1_minus_b0=r3(x['b1_minus_b0']['value']), b1_minus_b0_ci95=x['b1_minus_b0']['ci95'],
                     path_grid_over_d_plain=r3(x['path']['value']), path_noise_floor=r3(x['noise_floor_over_d']['path']),
                     path_minus_floor=r3(x['path']['value'] - x['noise_floor_over_d']['path']),
                     sign_incoherence_over_d=r3(x['incoh']['value']),
                     unresolved_sign_queries=x['unresolved_queries'], total_sign_queries=x['total_queries'],
                     interval_feasibility_envelope=x['interval_feasibility_envelope_max_abs_change'],
                     b_profile=[[e['theta'], r3(e['b']), [r3(e['ci95'][0]), r3(e['ci95'][1])]] for e in x['b']],
                     Rbar_secants=[[e['interval'], round(e['Rbar'], 2), [round(e['ci95'][0], 2), round(e['ci95'][1], 2)]]
                                   for e in x['Rbar_secant']]))

tabA = [dict(d=c['d'], theta=c['theta'], m=c['m'], n_cavities=c['n_cavities'], ratio_dDelta_over_p=r3(c['ratio']),
             ratio_ci95=c['ratio_ci95'] and [r3(v) for v in c['ratio_ci95']], ratio_status=c['ratio_status'],
             p=round(c['p'], 5), p_ci95=c['p_ci95'], Delta=round(c['Delta'], 5), Delta_ci95=c['Delta_ci95'],
             Delta_interval_over_unresolved=c['Delta_interval_over_unresolved'],
             unresolved_cavities=c['unresolved_cavities'], unresolved_fresh_solves=c['unresolved_fresh_solves'],
             total_kills=c['total_kills']) for c in A]

summA = '; '.join('d=%d: ' % d + ', '.join('th=%s %s %s' % (('%.4g' % c['theta']), r3(c['ratio']), c['ratio_ci95'] and ciS(c['ratio_ci95'])) for c in A if c['d'] == d)
                  for d in sorted(set(c['d'] for c in A)))
summB = '; '.join('d=%d: Lambda=%.3f %s, w=%.3f %s, Heff=%.2f, TV=%.3f, W1/d=%.3f' % (
    d, B[str(d)]['Lam']['value'], ciS(B[str(d)]['Lam']['ci95']), B[str(d)]['w']['value'], ciS(B[str(d)]['w']['ci95']),
    B[str(d)]['Heff']['value'], B[str(d)]['TV']['value'], B[str(d)]['W1']['value']) for d in DS)

FITS = json.load(open(os.path.join(W, 'runs', 'fits.json')))

T1 = dict(id='ZO2-WP04-T1', name='Label (Bernstein) representation of the mixture hazard', status='proved_deterministic',
          statement=[
              'For m>=1 and 0<=k<=m let a_{m,k}=P(E_m) when exactly k of the m rows are Q rows and m-k are H rows (all independent). By the row-permutation invariance of E_m this does not depend on which rows carry the Q label.',
              'q_theta(m)=sum_k C(m,k) theta^k (1-theta)^(m-k) a_{m,k}.',
              'Delta_theta(m)=E[a_{m,K+1}-a_{m,K}], K~Bin(m-1,theta). Hence theta->Delta_theta(m) is the Bernstein polynomial of the label increments delta_k(m)=a_{m,k+1}-a_{m,k}.',
              'int_0^t m Delta_theta(m) dtheta = q_t(m)-q_0(m) for every t; in particular m int_0^1 Delta = q_R(m)-q_H(m).',
              'Variation diminishing: the number of sign changes of theta->Delta_theta(m) on (0,1) is at most the number of sign changes of k->delta_k(m); TV_theta q_theta(m)<=TV_k a_{m,k}.'],
          proof=[
              'Condition on the label vector; given labels, rows are independent with the prescribed laws; E_m is invariant under permutations of rows, so the conditional probability depends only on the number k of Q labels. Labels are iid Bernoulli(theta).',
              'Since E_m (m rows) implies E_{m-1} (its cavity), 1_cav(1-h_X)=P(cavity plus fresh X row feasible | cavity). Taking expectations with K Q-labels in the cavity, E[1_cav h_H]-E[1_cav h_R]=P(cav+Q feasible)-P(cav+H feasible)=E a_{m,K+1}-E a_{m,K}.',
              'The derivative of a degree-m Bernstein polynomial is m times the degree-(m-1) Bernstein polynomial of the forward differences; integrate.',
              'Bernstein operators are variation diminishing (total positivity of the binomial kernel; Schoenberg 1959); TV of a Bernstein polynomial is at most the TV of its coefficients.'],
          use='Localizes any theta-layer: variation of Delta on theta-scale t comes from label increments at K~theta m, i.e. a layer at theta<=t corresponds to cavities containing about t*d^2/4 rank-one rows. A layer at theta~1/m would mean that single rank-one rows change the hazard at order one.')

T2 = dict(id='ZO2-WP04-T2', name='Mean-slope identity: the band-averaged ratio is the threshold-mean slope', status='proved_deterministic',
          statement=[
              'dE N_theta/dtheta = sum_m m Delta_theta(m) (finite sum, m<=D+1).',
              'For theta in (0,1), with R_theta(m)=d Delta_theta(m)/p_theta(m) (and terms with p_theta(m)=0 omitted, for which Delta_theta(m)=0), Rbar(theta):=d (dE N_theta/dtheta)/(E N_theta+1) = sum_m w_theta(m) R_theta(m), where w_theta(m)=m p_theta(m)/E[N_theta+1] are probability weights.',
              'Equivalently b_theta=(E N_theta-mu_d)/d has derivative b_theta prime=(E N_theta+1) Rbar(theta)/d^2=(1/4+O(1/d)) Rbar(theta) on any event range where E N_theta=mu_d+O(d).'],
          proof=['E N_theta=sum_{m>=1} q_theta(m) (N_theta<=D); differentiate termwise using partial_theta q=m Delta (ZO-L02/T1).',
                 'p_theta(m)=P(N_theta=m-1), so sum_m m p_theta(m)=E[N_theta+1]. If p_theta(m)=0 with 0<theta<1 then E[1_cav h_H]=E[1_cav h_R]=0 since p is a positive combination of both, so Delta_theta(m)=0.'],
          use='Gives an exactly identified, cheaply estimable version of the hazard ratio: the m-weighted p-average over the whole sample-count distribution. It is the quantity that enters the integrated budgets (T3).')

T3 = dict(id='ZO2-WP04-T3', name='Chord, arc length, layer cost and tail budget', status='proved_deterministic',
          statement=[
              'W1(N_R,N_H)=sum_m|q_1(m)-q_0(m)|=sum_m m|int Delta| <= B_d=int sum_m m|Delta_theta(m)| dtheta = sum_m TV_theta q_theta(m) = sup over partitions 0=t_0<...<t_J=1 of sum_j W1(Law N_{t_j},Law N_{t_{j+1}}): B_d is the W1 arc length of theta->Law(N_theta) and W1 is its chord.',
              'B_d >= TV_{[0,1]}(theta->E N_theta) >= |E N_R-E N_H|, with equality in the first inequality iff for a.e. theta the signs of partial_theta q_theta(m) agree over m.',
              'Layer cost: for any theta-interval I and band M of sample counts, int_I sum_{m in M} m|Delta| <= (max M/d) int_I sup_{m in M}|R_theta(m)| P(N_theta+1 in M) dtheta. With M within mu_d+O(d log^(1/2) d), a layer of height H and width w costs at most (1/4+o(1)) H w d. Conversely int_I sum_m m|Delta| >= |E N_{sup I}-E N_{inf I}|, so a drop of E N_theta by Lambda d across I forces at least Lambda d of budget, regardless of how the hazard ratio is distributed in theta.',
              'Tail budget: for m outside M=[m_-,m_+], m|Delta_theta(m)| <= m(E[1_cav h_H]+E[1_cav h_R]) with E[1_cav h_X]<=min(q_theta(m-1), P(N^X_theta<m)), N^X_theta the threshold with one row forced to type X. Hence Tail_d<=int_0^1 [(D+1)^2 P(N_theta>=m_+-1) + m_-^2 (P(N^H_theta<m_-)+P(N^R_theta<m_-))] dtheta.'],
          proof=['q_theta(m) is a polynomial in theta, so TV_theta q_theta(m)=int|partial_theta q_theta(m)|; for integer variables W1=sum_m|difference of survival functions|; a sum of suprema over partitions equals the supremum of sums since refinement increases each term.',
                 'E N_theta=sum_m q_theta(m); |sum_m partial_theta q|<=sum_m|partial_theta q| with equality iff signs agree.',
                 'm|Delta|=(m/d)|R| p and sum_{m in M} p_theta(m)=P(N_theta+1 in M)<=1; the reverse bound is the triangle inequality applied to T2.',
                 'E[1_cav h_X]=P(cavity feasible, cavity+X infeasible) is at most P(cavity feasible)=q_theta(m-1) and at most P(m rows with one X row infeasible)=P(N^X_theta<m) by exchangeability; sum over m with weight m<=D+1.'],
          consequence='If uniformly in theta and for the forced-row variants P(|N-mu_d|>A_d d)<=C d^-3 with A_d=C0 sqrt(log d) (sub-Gaussian concentration at scale d), then Tail_d=O(d) and B_d<=(1/4+o(1)) d int_0^1 sup_{|m-mu_d|<=A_d d}|R_theta(m)| dtheta + O(d). For theta=0 the Haar tail is a published input (conic kinematic concentration, Amelunxen-Lotz-McCoy-Tropp 2014, Thm 7.1, statistical dimension D/2 with variance scale O(D)); for theta>0 it is open and is of the same strength as the outer law itself, so this tail step is proved_conditional and potentially circular for a comparison route.')

T4 = dict(id='ZO2-WP04-T4', name='Second-order signed cancellation for the decrement route (conditional)', status='proved_conditional',
          statement=[
              'Exact moments: for symmetric W, E<H,W>=E<Q,W>=0, E<H,W>^2=E<Q,W>^2=||W||_F^2, E<H,W>^3=0, E<Q,W>^3=2 sqrt2 Tr W^3, E<H,W>^4=3||W||_F^4, E<Q,W>^4=3||W||_F^4+12 Tr W^4.',
              'Conditional lemma. Suppose (decoupling D1) conditional on a sigma-field G, tau_cav is independent of (D_H,D_R) and has a C^2 density f_G near 0 with |f_G second|<=F2_G on [0,max(D_H,D_R)]; D_X>=0. Then Delta=E[f_G(0)E(D_H-D_R|G)]+(1/2)E[f_G prime(0)E(D_H^2-D_R^2|G)]+R3, |R3|<=(1/6)E[F2_G E(D_H^3+D_R^3|G)].',
              'If moreover (D2) D_X=l_X^2/(2 k_G) with l_X=<X,W_G>, (W_G,k_G) G-measurable (a quadratic-decrement model), then E(D_H-D_R|G)=0 and E(D_H^2-D_R^2|G)=-(4 Tr W_G^4/||W_G||_F^4) E(D_H^2|G). Under operator spread d||W_G||op<=C with Tr W_G scale fixed so that d||W_G||_F^2>=1, the factor is <=4C^2/d.',
              'Order count: with |f_G prime(0)|=O(d^3) (the old L=O(d^3)), E D^2=O(d^-4) and F2_G E D^3=O(d^-2), (D1)+(D2)+operator spread give |Delta|=O(d^-2), i.e. relative hazard O(p/d) at p~1/d. Without the signed difference the remainder is E[L(D_H^2+D_R^2)]~d^3 d^-4=d^-1, which is d times larger than the target p/d~d^-2: this is why L=O(d^3) is insufficient (ZO2-C06).'],
          proof=['<Q,W>=sum_i l_i(z_i^2-1)/sqrt2 in the eigenbasis of W; cumulants of chi^2_1-1 are 2^(n-1)(n-1)!, giving kappa_2=||W||^2, kappa_3=2sqrt2 TrW^3, kappa_4=12 TrW^4; E X^4=3kappa_2^2+kappa_4. H is Gaussian with identity covariance on Sym_d. Monte Carlo check embedded (moment_check.out).',
                 'Delta=E[F_G(D_H)-F_G(D_R)], F_G(x)=P(0<=tau<x|G)=int_0^x f_G (by D1); Taylor expand F_G to second order with Lagrange remainder.',
                 'Under D2, E(l_H^2-l_R^2|G)=0 and E(l_H^4-l_R^4|G)=-12TrW^4 while E l_H^4=3||W||^4; Tr W^4<=||W||op^2||W||F^2.'],
          not_proved=['D1: in the actual model the natural choice G=sigma(cavity) makes tau_cav G-measurable (no density); no sigma-field is known for which tau_cav has a density and is conditionally independent of the decrements. D1 is therefore an unproved modelling assumption, not a lemma.',
                      'D2 is only a leading-order model: the true decrement has cubic corrections, whose first-order contribution f_G(0)E(D_H-D_R|G) involves 2sqrt2 Tr W^3, which is relatively O(d^-1/2) only (not O(d^-1)) for spread W unless the relevant W is traceless/centred; this term must be shown to be O(d^-3).',
                      'Operator spread of the cavity witness, the density scale f_G(0)=O(d) and the moment bounds are all open in the actual model.'])

answers = [
    dict(question_id='ZO2-Q04.1', status='numerical_evidence_only',
         result_summary=('No shrinking boundary layer at theta=0 is seen on d=12..40. Experiment B (coupled mixture thresholds, 15-point theta grid with geometric refinement to 1/256) estimates the exactly identified band-averaged ratio Rbar(theta) (T2). Rbar is about -2..-5 across all of [0,1/4], not concentrated near 0; it changes sign near theta=1/2 and is about +1..+2 near theta=1. b_theta=(E N_theta-mu_d)/d dips to a minimum at theta~1/2-3/4. The predeclared half-drop width w_d stays at 0.15-0.20 (log-log slope ' +
                         '%.2f+-%.2f' % (FITS['w'][0], FITS['w'][1]) + '), and the effective height on [0,w_d] is -2.5..-3.9 (slope ' + '%.2f' % B['fit_log_absHeff_vs_log_d_slope'] + '). The depth Lambda_d=b(0)-min b grows slowly, 0.22 to 0.31 (slope ' + '%.2f+-%.2f' % (FITS['Lam'][0], FITS['Lam'][1]) +
                         '). Per cell: ' + summB + '. Experiment A gives the pointwise ratio R_theta(m) at the central m. At theta=0 it is -3.1, -4.5, -4.4, -4.9 for d=12,16,24,32, which is milder than the ZO-WP06 value -6.5 at d=32 and within its CIs. It is not localized at theta=0: at d=32 it is -7.0 at theta=1/16 and -5.0 at theta=1/8. It decays to about -1..-2.6 by theta=1/4 and turns positive by theta=1/2. The CIs are wide at d>=24 (half-width about 3-6) and are consistent with Rbar. On this range the large-ratio region therefore has width of order 0.15-0.25 in theta and height about 3-5, with no sign of shrinking width. Pointwise cells: ' + summA + '.'),
         definitions_and_units='Model and units of the handoff (model_and_units); N_theta=coupled-prefix threshold of nu_theta rows; b_theta=(E N_theta-mu_d)/d; Rbar(theta)=d dE N_theta/dtheta/(E N_theta+1) (T2, the m p_theta-weighted average of R_theta(m)=d Delta_theta(m)/p_theta(m)); pointwise R at m=floor(mu_d+1/2) (alpha=0). Lambda_d=b(0)-min_grid b; w_d half-drop width; Heff=mean Rbar on [0,w_d].',
         precise_statement='Finite-d estimates for d in {12,16,24,32,40} (B) and {12,16,24,32} (A); diagnostic only. On this range, |Rbar| does not exceed about 5 anywhere outside the noisiest 1/256-1/64 secants, and the theta-mass of the large-|Rbar| region does not shrink.',
         quantifiers='Fixed theta grids and rep counts declared in PROTOCOL_predeclared.txt (embedded, written before the runs; one amendment after a 6-rep timing test). Contiguous-prefix stopping rule; all targets were reached.',
         assumptions=['float64 a-posteriori FAP sign certificates (not exact arithmetic)', 'common random numbers across theta (labels U_i<theta), which is valid for differences of means and survival functions since each marginal is exact'],
         proof=['Estimator identities T2 and T1; paired bootstrap over reps (2000); noise floors for absolute sums; unresolved brackets propagated (envelope changes <=0.005 d in every statistic).'],
         unproved_dependencies=['Whether sup_band|R_theta| or Rbar stays integrable in theta as d->infinity; whether Lambda_d stays bounded (slow growth d^0.28+-0.06 on the measured range cannot be distinguished from saturation).'],
         error_bounds=[dict(quantity='sign labels', bound='float64 certificates; unresolved queries: d12 35, d16 22, d24 9, d32 12, d40 3 of all sign queries, propagated as intervals', conditions='all runs', critical_scale_consequence='max envelope change of b <=3e-4, of W1/d and path/d <=0.005'),
                       dict(quantity='Rbar secants on [0,1/256],[1/256,1/128],[1/128,1/64]', bound='bootstrap CIs width of order 5-15 at d>=24', conditions='few labels change on these intervals', critical_scale_consequence='near-zero resolution is limited; averages over [0,1/16] are stable (-3.3,-3.0,-2.4,-4.0,-3.7)')],
         counterexample_if_any=None,
         numerical_evidence_refs=['NE-B', 'NE-A'], claim_ids_affected=['ZO2-C14', 'ZO-WP06-Q01 interpretation']),
    dict(question_id='ZO2-Q04.2', status='partially_resolved',
         result_summary=('Exact facts (T1-T3): W1(N_R,N_H)=sum_m|q_1-q_0| is the chord and B_d=int sum_m m|Delta| is the W1 arc length of theta->Law N_theta. Also B_d>=TV(E N_theta)>=|E N_R-E N_H|, and a layer of height H and width w costs at most (1/4+o(1))Hwd inside a band of width O(d sqrt(log d)), plus a separately stated tail budget. Data (B): W1/d=0.13,0.15,0.16,0.21,0.21 (noise floor 0.015-0.04), which is close to |b(1)-b(0)|, so the endpoint profiles are sign-coherent. The rigorous grid lower bound TV(b) on B_d/d is 0.31,0.34,0.37,0.39,0.40. The grid path length minus its noise floor is about 0.19-0.23 (lower bound in expectation, noisy). Band fraction is 1 within 3d; no tail samples occur. Both quantities are of order d on the measured range. B_d exceeds W1 by the dip of b_theta, a factor of about 2. Both grow slowly (W1 slope %.2f+-%.2f, TV slope %.2f+-%.2f in log-log), which is not resolvable from saturation. Order-d control is therefore supported numerically for both, with W1 the weaker and safer target. Neither is proved.' % (FITS['W1'][0], FITS['W1'][1], FITS['TV'][0], FITS['TV'][1])),
         definitions_and_units='As T3; band |m-mu_d|<=3d for the data, A_d=C0 sqrt(log d) for the analytic band; normalized by d.',
         precise_statement='T3 (proved_deterministic) plus the conditional consequence: if P(|N_theta^(.)-mu_d|>A_d d)<=C d^-3 uniformly in theta (forced-row variants included), then B_d<=(1/4+o(1)) d int_0^1 sup_band|R_theta| dtheta+O(d). Hence B_d=O(d) iff, up to the tail, the band-sup ratio has bounded theta-integral; W1=O(d) needs only |q_R(m)-q_H(m)| summed, i.e. only the signed theta-integral.',
         quantifiers='All m, all theta in [0,1]; constants explicit (1/4 from max M/d^2 -> 1/4); the tail hypothesis is uniform in theta.',
         assumptions=['for the conditional consequence: uniform sub-Gaussian-type tail of mixture thresholds at scale d (open for theta>0)'],
         proof=T3['proof'],
         unproved_dependencies=['uniform-in-theta tail P(|N_theta-mu_d|>A_d d)<=C d^-3 for theta>0 (forced-row variants included)', 'int_0^1 sup_{band}|R_theta(m)| dtheta=O(1) uniformly in d (for B_d)', 'sum_m |q_R(m)-q_H(m)|=O(d) (for W1; equivalent to the target, not reduced)'],
         error_bounds=[dict(quantity='grid path length', bound='upward-biased by noise; floor sum_m sqrt(2/pi) SE_m reported', conditions='15-point grid', critical_scale_consequence='only TV(b) and W1 are used as firm lower-bound diagnostics')],
         counterexample_if_any=None, numerical_evidence_refs=['NE-B'], claim_ids_affected=['ZO2-C14', 'ZO2-C10', 'ZO-W2']),
    dict(question_id='ZO2-Q04.3', status='proved_conditional',
         result_summary='Why L=O(d^3) fails: E[L_G(D_H^2+D_R^2)] is about d^3 d^-4=d^-1, while the target |Delta|<=c p/d is about d^-2, so it is off by a factor d. T4 identifies an explicit signed second-order cancellation. H and Q rows share their first two moments against any fixed W, and their fourth moments differ only by 12 Tr W^4, a relative factor of 4Tr W^4/||W||_F^4<=4C^2/d under operator spread. Under decoupling (D1) and the quadratic-decrement model (D2), the second-order term is therefore O(d^-2) even with L=O(d^3), and the third-order remainder is O(d^-2) at the natural scale F2=O(d^4). Decoupling is not proved. With G=sigma(cavity) it is vacuous (tau_cav is G-measurable), and no sigma-field giving a density and conditional independence is known. The cubic decrement correction brings in Tr W^3, which is only relatively O(d^-1/2) unless W is centred. So the route is not closed. Recommendation: the comparison route does not need it, because T2 gives the integrated quantity directly as a threshold-mean slope.',
         definitions_and_units='tau_cav: cavity margin; D_X=tau_cav-tau_{cav+X}>=0, so Delta=E[1{0<=tau_cav<D_H}-1{0<=tau_cav<D_R}] (exact, ZO audit H4); G a sub-sigma-field; W_G a G-measurable witness/dual density.',
         precise_statement=' | '.join(T4['statement']),
         quantifiers='Pointwise in m within the band; constants C (operator spread), f_G scales as stated; the expectations need mixed moments, not bounds in probability.',
         assumptions=['D1 conditional independence and C^2 density', 'D2 quadratic decrement in a G-measurable linear form', 'operator spread d||W_G||op<=C', 'scales f_G(0)=O(d), |f_G prime|=O(d^3), F2_G=O(d^4), D=O(d^-2) with moments'],
         proof=T4['proof'], unproved_dependencies=T4['not_proved'],
         error_bounds=[dict(quantity='|Delta|', bound='|f0 E(D_H-D_R)|+(2C^2/d)E[|f_G prime(0)| E(D_H^2|G)]+(1/6)E[F2_G E(D_H^3+D_R^3|G)]', conditions='D1, operator spread; D2 makes the first term vanish', critical_scale_consequence='O(d^-2)=O(p/d) at the natural scales')],
         counterexample_if_any=None, numerical_evidence_refs=['moment_check'], claim_ids_affected=['ZO2-C06', 'ZO-WP01-Q04'])]

resp = dict(
    schema_version='ellipsoid-zero-one-round2-response/1.0',
    agent_id='ZO2-WP04', work_package_ids=['ZO2-WP04'],
    responds_to=dict(filename='ellipsoid_zero_one_round2_handoff.json', sha256='4ab27198dff1f50e3a8b0c81d8ab1eae9ecee06f212162afd7436fc2def166d6'),
    executive_summary=('The theta=0 growth reported by ZO-WP06 is a pointwise effect at the central m. It is not a shrinking boundary layer in the quantity that enters the budgets. Exact identities: Delta_theta(m) is the Bernstein polynomial of label increments (T1); the m p-weighted average of d Delta/p equals d dE N_theta/dtheta/(E N_theta+1) (T2); B_d is the W1 arc length and W1 the chord of theta->Law N_theta, with layer cost <=(1/4)Hwd plus a separately bounded tail (T3). Coupled-threshold numerics at d=12..40 show this ratio at -2..-5 over a theta-region of fixed width 0.15-0.20, with no shrinking layer. The b_theta dip depth grows from 0.22 to 0.31. W1/d is 0.13-0.21 and the grid lower bound on B_d/d is 0.31-0.40, both of order d on the range measured. For the decrement route, the L=O(d^3) bound loses a factor d. A signed fourth-cumulant cancellation (T4) repairs the order count only under unproved decoupling. Completion: no full chain is closed.'),
    answers=answers,
    claim_updates=[
        dict(claim_id='ZO-WP06-Q01 interpretation / ZO2-C14', update='Diagnostic refined: the band-averaged ratio Rbar has no shrinking theta=0 layer on d<=40 (width 0.15-0.20 stable, height O(1)); the pointwise central-m growth at theta=0 does not reflect the integrated budget. Still no asymptotic conclusion.', status='numerical_evidence_only'),
        dict(claim_id='ZO2-C06', update='Confirmed: L=O(d^3) gives remainder d^-1 vs target d^-2. Added T4: an explicit signed cancellation (moment matching through order 2, fourth-cumulant 12TrW^4) restores O(d^-2) conditional on decoupling D1, quadratic decrement D2 and operator spread.', status='proved_conditional'),
        dict(claim_id='ZO-W1/ZO-W2 hazard identities', update='Supplemented by the exact label representation T1 and mean-slope identity T2; B_d identified as W1 arc length (T3).', status='proved_deterministic')],
    new_theorems=[T1, T2, T3, T4],
    counterexamples=[],
    numerical_evidence=[
        dict(id='NE-B', description='Experiment B: coupled-prefix mixture thresholds on the theta grid', certification='float64 a-posteriori FAP sign certificates; not exact', stopping_rule='sign query stops when certified lower>=0 or upper<0, or 300 s (unresolved -> interval); fixed rep counts, contiguous prefix', seeds='SeedSequence(0x20B204, spawn_key=(d,rep)), PCG64', table=tabB, scaling_fits=FITS,
             reference_check='b(0) should equal 1/(2d) exactly in expectation (E N_H=mu_d+1/2); measured b(0) is consistent within about 2.5 SE.'),
        dict(id='NE-A', description='Experiment A: pointwise hazard ratio at m=floor(mu_d+1/2), alpha=0', certification='float64 a-posteriori FAP sign certificates', stopping_rule='fixed cavities per cell, contiguous prefix; small-p rule p lower CI>0 and >=30 kills', seeds='SeedSequence(0x20B2A4, spawn_key=(d,theta_index,0,cavity))', table=tabA),
        dict(id='moment_check', description='Monte Carlo check of the Q-row moment identities of T4', output=open(os.path.join(W, 'runs', 'moment_check.out')).read())],
    artifacts=[art(os.path.join(W, f)) for f in ['PROTOCOL_predeclared.txt', 'mixture_threshold.py', 'hazard_A.py', 'analyze_B.py', 'analyze_A.py', 'moment_check.py', 'build_response.py', 'runB.sh', 'runA.sh']]
    + [art(os.path.join(W, 'runs', 'analysis_B.json'), big=True), art(os.path.join(W, 'runs', 'analysis_A.json'), big=True)]
    + [art(f, 'runs/' + os.path.basename(f), big=True) for f in sorted(glob.glob(os.path.join(W, 'runs', 'B_d*.jsonl')))]
    + [dict(name='reused_unmodified', note='ellcore.py sha256 86707e92403693d91da353ccae12d8e616da35073a8a93082ccf40157ca541fa and prefix_threshold.py sha256 1dabf067f8c4e3734443b3d313726bd2d915d1d3a840017ed7916f4f8f6f494d are byte-identical to the copies embedded in embedded_inputs.current_response (ZO-WP06). The ZO2-C13 Hessian correction concerns endpoint.smin_parts only, which none of this code calls: not applicable, recorded.'),
       dict(name='runs/A_*.jsonl', note='Raw Experiment A cavity records are summarized cell by cell in analysis_A.json (embedded). Raw-file digests follow.', digests={os.path.basename(f): hashlib.sha256(open(f, 'rb').read()).hexdigest() for f in sorted(glob.glob(os.path.join(W, 'runs', 'A_d*.jsonl')))})],
    remaining_obstructions=['Uniform-in-theta tail of mixture thresholds at scale d (needed for the tail budget of B_d; same strength as the outer law).',
                            'int_0^1 sup_band|R_theta(m)| dtheta=O(1) (B_d route), or directly sum_m|q_R-q_H|=O(d) (W1 route); neither is proved.',
                            'Decrement route: decoupling D1, cubic decrement term (Tr W^3), operator spread, density scales.'],
    recommended_next_questions=['Use T2: bound dE N_theta/dtheta (a single scalar per theta) rather than pointwise hazards; e.g. via an interpolation/Lindeberg identity for E N_theta in theta.',
                                'Identify the minimum of b_theta near theta~1/2-3/4: is the dip a finite-d effect of mixed H/Q rows (non-monotone label profile a_{m,k} in k), and does its depth saturate?',
                                'Estimate label increments delta_k(m) directly (T1) to test unimodality in k, which via variation diminishing bounds the sign changes of Delta_theta.'],
    completion_answer='No. No chain establishing the nested outer-tail limit is closed by this package. Exact unproved estimates: (i) sum_m|q_R(m)-q_H(m)|=O(d) or the stronger int sup_band|R_theta|=O(1); (ii) uniform-in-theta tails P(|N_theta-mu_d|>A_d d)<=Cd^-3; (iii) for the decrement route D1, a cubic decrement bound E(D_H-D_R|G)=O(d^-3), operator spread, and density scales.')
json.dump(resp, open(OUT, 'w'), indent=1, ensure_ascii=False)
print('wrote', OUT, os.path.getsize(OUT))
