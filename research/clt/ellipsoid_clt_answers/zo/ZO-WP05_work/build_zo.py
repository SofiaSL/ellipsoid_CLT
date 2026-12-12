import json, gzip, base64, hashlib, os, numpy as np
from pathlib import Path

_CLT = Path(__file__).resolve().parents[3]
here = os.path.dirname(os.path.abspath(__file__))
OUT = str(_CLT / 'ellipsoid_clt_answers/zo/ellipsoid_zo_response_ZO-WP05.json')
L = lambda f: json.load(open(os.path.join(here, f)))
def emb(f):
    b = open(os.path.join(here, f), 'rb').read()
    return dict(path=f, encoding='gzip+base64', sha256_uncompressed=hashlib.sha256(b).hexdigest(), content=base64.b64encode(gzip.compress(b)).decode())
PR = L('path_rhoY.json'); SC = L('schur_check.json'); CP = L('cap_margin.json') if os.path.exists(os.path.join(here, 'cap_margin.json')) else []
tpr = [dict(d=r['d'], seed=r['seed'], sup_t_rhoY=round(r['sup_rhoY'], 4), rhoY_actual=round(r['rhoY_t0'], 4), rhoY_gauss_angles=round(r['rhoY_tpi2'], 4), inf_t_lam_min_M_over_d2=round(r['inf_lam_min_M_over_d2'], 4)) for r in PR]
tsc = []
for r in SC:
    c = r['contracted']
    tsc.append(dict(d=r['d'], seed=r['seed'], eps_actual=round(r['eps_actual'], 4), eps_bound=round(r['eps_bound'], 4), normK_over_d=round(r['normK_over_d'], 3), Dmin_over_d2=round(r['dmin_over_d2'], 4),
                    kerZ=r['ker_Z_norm'], kerZ_pred_mu_Y=r['ker_Z_pred'], ker_over_exact_min=round(min(x['ker_part'] / x['exact'] for x in c), 4),
                    schur_upper_over_exact_median=round(float(np.median([x['schur_upper'] / x['exact'] for x in c])), 3),
                    any_bound_violation=any(x['schur_upper'] < x['exact'] * (1 - 1e-9) for x in c)))
tcp = []
for d in sorted(set(r['d'] for r in CP)):
    S = [r for r in CP if r['d'] == d]
    row = dict(d=d, N=len(S), Xop_over_3pi2=[round(r['Xop'] / (1.5 * np.pi), 3) for r in S])
    for f in [1.0, 1.1, 1.25, 1.5, 2.0]:
        rows = [[q for q in r['rows'] if q['L_over_3pi2'] == f][0] for r in S]
        row['d_gap_L%.2f' % f] = [round(q['d_gap'], 5) for q in rows]
        row['ipm_residual_max_L%.2f' % f] = max(q['ipm_res'] for q in rows)
    tcp.append(row)
NUMP = ('float64 diagnostics only (no exact arithmetic, no certificates). Seeds fixed in each script; all code and per-seed data embedded below. '
        'Interior-point accuracy for the capped SDP ~1e-6 in d*(tau-tau_cap). Finite-d values are not asymptotic statements (ZO-C08).')
UNITS = ('Binding ZO units: Q_i=(g_ig_i^T-I)/sqrt2, trace gauge tau, common-level slice. Path: B_i(t)=T_i e+s_i[cos(t)U_i+sin(t)H_i0], theta=cos^2 t (t=0 actual rows), '
         'T_i=<Q_i,e>=(|g_i|^2-d)/sqrt(2d), s_i=|g_i|^2/sqrt(d(d+2)), U_i=P0Q_i/s_i, ||U_i||F^2=N=p-1, H_i0 canonical Gaussian on Sym0. E_t: Sym0->R^m, (E_tZ)_i=<G_i(t),Z>, G_i(t)=cos t U_i+sin t H_i0, M_t=E_tE_t^*. '
         'w_i=1/s_i, nu_i=sqrt(d)T_i/s_i=sqrt(d(d+2)/2)(1-d/|g_i|^2); xi=nu-(E nu/E w)w (iid, centered, independent of all angular data), Var(xi)=O(d). Y_t=min-Frobenius trace-d common-level matrix; rho_Y(t)=1-lambda_min(Y_t).')

A1 = dict(question_id='ZO-WP05-Q01', status='proved',
  result_summary='Yes. sup over the whole angular path of ||Y_t-I||op is O_P(1) (explicit constants below), with failure probability O(d^-1)+exp(-c d). The mesh needs only O(d) points because t->E_t^*M_t^{-1} is O(1/d)-Lipschitz in operator norm (R^m->Frobenius) on the uniform Gram event, and the radial vector xi does not depend on t. Consequently inf_t tau_t>=-C and (via CC-C043, which is already simultaneous in theta) sup_t ||X_t||F=O_P(sqrt d) for hard and regularized optimizers. Numerically sup_t rho_Y(t) is 1.5-3.4 for d=12..48 (diagnostic).',
  precise_statement=('Let m/d^2 lie in a compact subset of (0,1/2). There are constants C,c>0 (depending only on that subset and on the CC-C028 constant) such that P( sup_{0<=t<=pi/2} ||Y_t-I||op > C ) <= C d^{-1} + exp(-c d) for all large d. '
                     'In particular inf_t tau_t >= 1-C, inf_t lambda_min(X_t^reg) >= 1-C-o(1), and sup_t ||X_t||F <= C\' sqrt(d) w.p. -> 1.'),
  definitions_and_units=UNITS, quantifiers='uniform over t in [0,pi/2] and over the critical window (union over O(d) sample counts m with the same bounds).',
  assumptions=['Uniform Gram event G1: inf_t lambda_min(M_t)>=c0^2 d^2 and sup_t ||E_t||,||E_t\'||<=C0 d, probability >=1-exp(-c d) (CC-C028/CC-C045; the radius-free rows G_i(t) follow from the s_i-weighted rows because max|s_i-1|<=1/2 w.p. 1-m e^{-cd}).', 'Brailovskaya-van Handel arXiv:2201.05142v3 Corollary 2.17 (statement verified previously and by the reviewer).'],
  proof=['Exact representation (CC-WP02-L1(a), checked by the reviewer): Y_t-I=-[X(t)-c(t)R(t)], Phi_t:=E_t^*M_t^{-1}, X(t)=Phi_t xi, R(t)=Phi_t w, c(t)=<xi,w>_{M_t^-1}/<w,w>_{M_t^-1}. xi and w are t-independent.',
    'Lipschitz bound on G1: Phi_t\'=E_t\'^*M_t^{-1}-E_t^*M_t^{-1}M_t\'M_t^{-1}, M_t\'=E_t\'E_t^*+E_tE_t\'^*. With ||M_t^{-1}||<=1/(c0^2d^2), ||E_t||,||E_t\'||<=C0d: ||Phi_t||<=1/(c0 d), ||Phi_t\'||<=C0/(c0^2 d)+2C0^3/(c0^4 d)=:L1/d. Also ||(M_t^{-1})\'||<=2C0^2/(c0^4 d^2).',
    'Radial event G2 (t-independent): |xi_i|<=x_d:=C2 sqrt(d log d) for all i, ||xi||_2<=2 sqrt(m Var xi)<=C d^{3/2}, ||w_c||_2<=C sqrt(m/d), min_i w_i>=2/3; chi-square tails give P(G2^c)<=d^-2 for C2 large. Truncation/recentering: replace xi by xi~=xi 1{|xi|<=x_d}-E[...]; the recentering constant is <=d^{-10} and multiplies ||Phi_t 1||F<=sqrt(m)/(c0 d)=O(1).',
    'Mesh: t_k=k/d, k=0..ceil(pi d/2). On G1 cap G2, sup_{|t-t_k|<=1/d}||X(t)-X(t_k)||F<=(L1/d)||xi||(1/d)=O(d^{-1/2}).',
    'At each mesh point, conditional on all angular data, X~(t_k)=sum_i xi~_i W_i(t_k) is a sum of independent centered bounded matrices. sigma^2<=Var(xi)||sum_i W_i^2||<=Var(xi) d/lambda_min(M)<=C/c0^2 (HS argument: a->(Phi a)x has rank<=d and norm<=lambda_min^{-1/2}); v^2=Var(xi)/lambda_min(M)=O(1/d); sigma_*<=v; R<=x_d max_i||W_i||F<=x_d/(c0 d)=O(sqrt(log d/d)). Corollary 2.17 with t_BvH=3 log d+log(4d): P(||X~(t_k)||op>2sigma+C(v^{1/2}sigma^{1/2}(log d)^{3/4}+sigma_* t^{1/2}+R^{1/3}sigma^{2/3}t^{2/3}+R t))<=d^{-3}; every error term is o(1). Union over the O(d) mesh points: failure O(d^{-2}).',
    'Correction term, uniformly in t: ||c(t)R(t)||op<=|N(t)|/sqrt(D(t)) with N(t)=<xi,w>_{M_t^-1}, D(t)=<w,w>_{M_t^-1}=||R(t)||F^2. Lower bound by Cauchy-Schwarz: D(t)>=(1^Tw)^2/(1^TM_t1)>=(2m/3)^2/||sum_i G_i(t)||F^2 and ||sum_i G_i(t)||F<=||sum_i U_i||F+||sum_i H_i0||F. Pinelis/Hilbert-space Hoeffding for the bounded iid U_i (||U_i||=sqrt N) and chi-square for the Gaussian sum give ||sum U_i||,||sum H_i0||<=2 sqrt(mN) w.p.>=1-2e^{-m/2}, so inf_t D(t)>=c3>0.',
    'Numerator: N(t)=Ew<xi,1>_{M_t^-1}+<xi,w_c>_{M_t^-1}. Second term <=||xi|| ||w_c||/lambda_min(M_t)=O(d^{3/2} sqrt(d)/d^2)=O(1) deterministically on G1 cap G2. First term: for each mesh point, conditional on angles, Bernstein for the truncated xi with coefficient vector a=M^{-1}1 (||a||_2<=sqrt(m)/(c0^2d^2)=O(1/d), ||a||_inf<=||a||_2) gives P(|xi~^Ta|>1)<=2exp(-c min(d, sqrt(d/log d))); its t-Lipschitz constant is ||xi|| sqrt(m)||(M^{-1})\'||=O(sqrt d), so mesh 1/d costs O(d^{-1/2}). Hence sup_t|N(t)|=O(1) w.p. 1-O(d^{-2}).',
    'Combine: sup_t||Y_t-I||op<=2 sup_k sigma(t_k)+o(1)+sup_t|N|/sqrt(c3)<=C. Then tau_t>=lambda_min(Y_t)>=1-C. CC-C043 (simultaneous in theta, X, q, prob 1-e^{-cm}) with ||X||_*<=d(1+2M) gives the Frobenius bounds; for the regularized optimizer use lambda_min(X^reg)>=V>=tau-log(d)/d^2-(mu/2)d(d-1)(1-tau)^2 and residual RMS=O(d^{-2}) (CC-C031).',
    'Uniformity over the window: the critical window contains O(d) sample counts m (nested prefixes). Taking t_BvH=4 log d and C2 larger makes every per-m, per-mesh-point failure O(d^{-4}); the union over O(d^2) pairs is O(d^{-2}); the Gram events are exp(-c d) each.'],
  unproved_dependencies=[], error_bounds=[dict(quantity='sup_t||Y_t-I||op', bound='<=2 sqrt(C_xi)/c0+C/sqrt(c3)+o(1), C_xi:=Var(xi)/d', conditions='prob >=1-O(d^-1)-e^{-cd}', critical_scale_consequence='bounded lower margin and O(sqrt d) Frobenius scale along the whole path; still only a -O(1) margin, not an O(1/d) one')],
  counterexample=None, numerical_evidence=dict(note=NUMP, table=tpr), source_references=['arXiv:2201.05142v3 Cor. 2.17', 'CC-C028, CC-C043, CC-C045, CC-C031', 'Pinelis (1994), optimum bounds for martingales in Banach spaces (Hilbert-space Hoeffding)'])

A2 = dict(question_id='ZO-WP05-Q02', status='conditional_result',
  result_summary=('Proved: localized moments on an event of probability 1-exp(-c d): for every fixed k, E[sup_t||Y_t-I||op^k; G]=O_k(1), E[sup_t||X_t^hard||F^k; G]=O_k(d^{k/2}). Proved unconditionally for the REGULARIZED optimizer (mu=d^-4, lambda=1, beta=d^2): E sup_t||X_t^reg||F^k=O_k(d^{k/2}) and E sup_t(-lambda_min(X_t^reg))_+^k=O_k(1), because off G the regularized optimizer has the deterministic polynomial bound mu||X-I||^2<=||P_1perp A I||^2 (CC-C036). '
                  'Not proved: UNLOCALIZED moments of the hard objects Y and X_opt. ||Y-I||F^2=d^2/||Pi_L I||^2-d, so E||Y-I||^k off G needs a small-ball estimate E||Pi_L I||^{-2k}<=e^{o(d)} for the distance from I to the contrast span; this is the narrowest missing lemma.'),
  precise_statement=('(a) Let G=G1 cap {CC-C043 event} cap {max_i|s_i-1|<=1/2} cap {||sum U_i||,||sum H_i0||<=2sqrt(mN)}; P(G^c)<=exp(-c d). For each fixed k: E[sup_t||Y_t-I||op^k 1_G]<=C_k and E[sup_t||X_t||F^k 1_G]<=C_k d^{k/2} for hard optimizers. '
                     '(b) For the regularized optimizer, E[sup_t||X_t^reg||F^k]<=C_k d^{k/2} and E[sup_t(1-lambda_min(X_t^reg))^k]<=C_k, unconditionally. '
                     '(c) Conditional: if E[||Pi_{L_t}I||F^{-2k}]<=exp(o(d)) uniformly in t, then (a) holds without the indicator.'),
  definitions_and_units=UNITS, quantifiers='fixed k, d->infinity, m in the critical window',
  assumptions=['Q01 inputs', 'CC-C036 deterministic regularized bound', 'moments of d/chi^2_d of fixed order k<d/2'],
  proof=['(a) On G, the proof of Q01 shows sup_t||Y_t-I||op<=2sigma+E_trunc+sup_t|N|/sqrt(c3)+O(d^{-1/2}) where only the radial truncation event and two scalar tail events remain random. Conditional on angles, Corollary 2.17 gives a tail P(||X~||>2sigma+C eps(u))<=4d e^{-u} for all u, integrated against u gives E[sup_k||X~(t_k)||^k|angles]<=C_k (union over O(d) mesh points costs a log d inside eps(u), absorbed by the o(1) factors). On the truncation-failure event, ||X(t)||F<=||xi||/(c0 d), and E[||xi||^{2k}]^{1/2} P(trunc fail)^{1/2}<=poly(d) d^{-C2\'} -> 0. The scalar terms have sub-Gaussian/sub-exponential tails. Thus E[sup||Y-I||^k 1_G]=O(1). Frobenius: on G, ||X||F<=C(1+2M)sqrt d by CC-C043 with M=(rho_Y-1)_+, so its moments follow from those of rho_Y.',
    '(b) Off G use CC-C036: mu||X-I||F^2+||r||^2/lambda<=||P_1perp A I||^2/lambda, so ||X^reg-I||F<=d^2||A I||, whose moments are polynomial in d; Cauchy-Schwarz with P(G^c)<=e^{-cd} makes the off-G contribution o(1). lambda_min(X^reg)>=V>=tau-o(1)>=lambda_min(Y)-o(1) on G; off G use lambda_min>=-||X^reg-I||F-1 and the same Cauchy-Schwarz.',
    '(c) ||Y-I||op<=||Y-I||F=(d^2/||Pi_LI||^2-d)^{1/2}; Cauchy-Schwarz on G^c.'],
  unproved_dependencies=['small-ball lemma for ||Pi_L I||F (distance of I to the span of the centered actual rows) with sub-exponential inverse moments, needed only for unlocalized hard-object moments'],
  error_bounds=[dict(quantity='E sup_t||X_t^reg||F^k', bound='C_k d^{k/2}', conditions='unconditional, fixed k', critical_scale_consequence='usable inside response expectations (ZO-L04/L05) without discarding events')],
  counterexample=None, numerical_evidence=None, source_references=['CC-C036, CC-C043, CC-C046', 'arXiv:2201.05142v3 Cor. 2.17 (tail form)'])

A3 = dict(question_id='ZO-WP05-Q03', status='conditional_result',
  result_summary=('Corrected inverse comparison (ZO-C07), proved as an explicit Schur complement: with H=[[A,B],[B^*,C+D]] in the ker T / range T^* split, (1-eps)A<=S_K:=A-B(C+D)^{-1}B^*<=A with eps=||Ktil||/(||Ktil||+sigma_min(T)^2/lambda)<1, valid without dual flatness because ||Ktil||<=beta always; eps=O(1/d) under dual flatness. Two-sided quadratic-form bounds including range terms are stated below; no additive full-inverse claim is made. '
                  'On ker T the curvature is exactly diagonal up to a rank-one term of size beta mu^2||Y||^2 (since <Z_beta,h>=mu<X-I,h> for h in ker T; verified to 1e-15). The contracted kernel inverse obeys a representation (energy) bound <v,A^{-1}v><=min{||w||^2/delta: P_K Pi_delta w=v} for every threshold delta, so only the low-curvature sector that v actually meets enters; no uniform lower bound on all PQ weights is needed. What remains is a lower bound for the cost of representing the specific response directions through the delta-sector, i.e. a transversality statement for the low-curvature (primal-support) sector, not a weight lower bound. Numerically (d=8..16) the exact contracted inverse of random traceless directions equals the kernel compression inverse to within 1-38% (within 1% at d=16), although the worst-case eps is 0.5-0.9 at these d.'),
  precise_statement=('Let Ktil=-D^2 smin_beta(X) restricted to Sym0 (PSD, ||Ktil||<=beta lambda_max(Z_beta)<=beta), A=P_K(Ktil+mu)P_K, B=P_K Ktil P_R, C=P_R Ktil P_R, D=P_R T^*T P_R/lambda>=s_T^2/lambda, s_T=sigma_min(T). (i) B(C+D)^{-1}B^*<=eps A with eps=||C||/(||C||+s_T^2/lambda); hence (1-eps)A<=S_K<=A. '
                     '(ii) For v=(v_K,v_R): <v,H^{-1}v> = <v_R,(C+D)^{-1}v_R> + <v_K-B(C+D)^{-1}v_R, S_K^{-1}(v_K-B(C+D)^{-1}v_R)>, so for v_R=0: <v_K,A^{-1}v_K> <= <v,H^{-1}v> <= (1-eps)^{-1}<v_K,A^{-1}v_K>; in general <v,H^{-1}v> <= 2(1-eps)^{-1}<v_K,A^{-1}v_K> + ||v_R||^2 (lambda/s_T^2)(1+1/(2(1-eps))). '
                     '(iii) For h in ker T: <Z_beta,h>=mu<X-I,h>; so <h,Ktil h>=sum_ij kappa_ij h_ij^2-beta mu^2<X-I,h>^2 with kappa the Gibbs divided differences. (iv) For any delta>0 and the coordinate projection Pi_delta onto Gibbs-eigenbasis entries with kappa_ij>=delta: <v,A^{-1}v> <= min{||w||^2/delta + O(beta mu^2||X-I||^2 ||w||^2/delta^2): P_K Pi_delta w=v}.'),
  definitions_and_units=UNITS + ' Regularized endpoint with lambda=1, beta=d^2, mu=d^-4.', quantifiers='deterministic (i)-(iv); scale statements empirical',
  assumptions=['mu>0; s_T from CC-C028 (s_T^2>=c^2 d^2 w.p.1-e^{-cd})'],
  proof=['(i) [[A0,B],[B^*,C]] with A0=P_KKtilP_K is the compression of the PSD Ktil, so B=A0^{1/2}K C^{1/2} with ||K||<=1; then B(C+D)^{-1}B^*=A0^{1/2}K C^{1/2}(C+D)^{-1}C^{1/2}K^*A0^{1/2}<=||C^{1/2}(C+D)^{-1}C^{1/2}|| A0<=eps A0<=eps A, using x/(x+s) increasing.',
    '(ii) Block inversion; the range-term bound uses ||S_K^{-1/2}B(C+D)^{-1}v_R||^2<=(1-eps)^{-1}||C^{1/2}(C+D)^{-1}v_R||^2<=(1-eps)^{-1}||v_R||^2/(4 s_T^2/lambda) and (a+b)^2<=2a^2+2b^2.',
    '(iii) KKT of the regularized problem in Sym0: P0 Z_beta=T^*r/lambda+mu(X-I) (sign as in geometry_notes Sec. 20); pair with h in ker T. D^2 smin_beta[h,h]=-sum kappa_ij h_ij^2+beta<Z,h>^2.',
    '(iv) For v=P_K Ktil^{1/2}u, <v,(P_KKtilP_K)^{-1}v><=||u||^2 by Cauchy-Schwarz in the variational formula sup_h 2<v,h>-<h,Ktil h>. Take u=Ktil^{-1/2}Pi_delta w on the diagonal part, ||u||^2<=||w||^2/delta; the rank-one term is handled by Sherman-Morrison.',
    'Numerics (schur_check.py): all bounds satisfied in 90 direction tests; ker/exact ratio 0.62-1.00; eps_actual 0.53-0.90; ||Ktil||/d 2.7-4.8 (consistent with d lambda_max(Z_beta)~4); <Z,h>=mu<X-I,h> reproduced to machine precision.'],
  unproved_dependencies=['quantitative transversality of the low-curvature sector (entries with kappa<delta: primal-support PP block and small z_q/w_p PQ entries) relative to the response directions, with probability bounds', 'dual flatness for eps=O(1/d)'],
  error_bounds=[dict(quantity='S_K vs A', bound='(1-eps)A<=S_K<=A, eps<=1/(1+c^2) unconditionally on the Gram event; eps<=C/d under lambda_max(Z_beta)<=C/d', conditions='deterministic given s_T', critical_scale_consequence='kernel compression is the relevant contracted operator; leverage cancellation (ZO-P03) unaffected')],
  counterexample=None, numerical_evidence=dict(note=NUMP, table=tsc), source_references=['REV-L11', 'CC-WP02-L3 (corrected here per ZO-C07)', 'reviewer audit new_response_kkt_audit.md Sec. 2'])

A4 = dict(question_id='ZO-WP05-Q04', status='blocked',
  result_summary=('No proof that d(tau-tau_cap)=O_P(1) for a fixed cap. First unproved step: a near-optimal (margin tau-O(1/d)) witness with bounded operator norm. The available bounded witness Y has margin -O(1) (Q01), and every repair of a spectral truncation of X_opt back into the common-level slice costs O(||(X_opt-L)_+||F)=O(sqrt d) in Frobenius norm with no mechanism forcing operator norm O(1/d); this is the precise obstruction. '
                  'Transfer mechanism (proved reduction): tau_cap<=tau gives q_R(m)>=q_R,cap(m) for free, so the FEASIBLE side of the outer law transfers from any capped comparison without saturation. The INFEASIBLE side needs (H1) tightness of Delta_d:=d(tau-tau_cap) uniformly over the critical window, plus (H2) a capped comparison at deformed caps: for each fixed x, P(tau_cap(m)>=-x/d)->0 at m=mu_d+Ad as A->infinity. Then P(Fit(m))<=P(Delta_d>x)+P(tau_cap>=-x/d), choose x then A. Numerically (22 instances, d=8..20, float64, IPM accuracy ~1e-6): d(tau-tau_cap)<=1e-5 for every instance with L>=1.5*(3pi/2), and for L>=1.25*(3pi/2) when d>=12; at L=3pi/2 it is <=0.25 for d=12..20 (<=0.97 at d=8). This holds even in instances where the selected optimizer has ||X_opt||op up to 1.4*(3pi/2): bounded near-optimal witnesses exist although the selected optimizer violates the cap. This is finite-d evidence for (H1), not a proof.'),
  precise_statement='Reduction R-cap: if (H1) for every eta there is x_eta with limsup_d sup_{|m-mu_d|<=Ad} P(d(tau_m-tau_cap,m)>x_eta)<=eta, and (H2) holds, then q_R(mu_d+Ad)->0 as d->infinity then A->infinity; together with q_R>=q_cap and a capped feasible-side comparison this gives the outer 0-1 law. (H1),(H2) are open for the actual model.',
  definitions_and_units=UNITS + ' Cone cap K_L={W>=0, W<=(L/d)Tr(W)I}; tau_cap(L)=max{s: X in slice, X-sI in K_L} (equivalently lambda_min X>=s, lambda_max X<=s+(1-s)L); hard cap as in geometry_notes Sec. 22.4.',
  quantifiers='fixed L>3pi/2', assumptions=['monotonicity tau_cap<=tau', 'nested monotonicity in m'],
  proof=['Feasible side: X in slice with X-tau_cap I in K_L is in particular PSD-feasible when tau_cap>=0.', 'Infeasible side: {tau>=0} subset {Delta_d>x} cup {tau_cap>=-x/d}.',
    'Obstruction analysis: with ||X_opt||F<=C sqrt d (Q01), at most C^2 d/L^2 eigenvalues exceed L, E=(X_opt-LI)_+ has ||E||F<=C sqrt d; restoring common level by the minimum-norm correction Phi P_1perp A(E) costs ||A E||/(c0 d)<=C\'||E||F, i.e. O(sqrt d), versus the needed O(1/d) operator perturbation. Convex combinations with Y do not lower lambda_max of the X_opt part.'],
  unproved_dependencies=['(H1) bounded near-optimal witness / operator flatness of near-optimizers', '(H2) capped deformed-cone comparison for actual rows'],
  error_bounds=[], counterexample=None, numerical_evidence=dict(note=NUMP, table=tcp), source_references=['geometry_notes.md Sec. 22 (handoff)', 'ZO-L01'])


A5 = dict(question_id='ZO-WP05-RELAY-G1-G2-S', status='blocked',
  result_summary=('Relay answer to ZO-WP02/WP03/WP04: dual spread (S) d||W||F^2=O_P(1), equivalently G1 for the hard dual, is NOT proved. Narrowest equivalent form (proved): (S) holds iff the projection energy grows at full rank immediately above the breakpoint, lim_{s->tau+} ||U_s||F/((s-tau) sqrt d) >= 1/sqrt(C_S); the ratio ||U_s||/(s-tau) is nondecreasing in s, so measurements at a positive displacement only give UPPER bounds on this limit and can never certify (S). Equivalently: for every eps->0 there is a trace-one Z in K with <Y,Z><=tau+eps and ||Z||F<=sqrt(C_S/d) (near-optimal spread dual witness); the bounded spread witness I/d has gap 1-tau=O(1), the dual analogue of the primal obstruction in Q04. '
                  'G2: only lambda_max(X)<=||X||F<=C sqrt(d) is proved (Q01/Q02), uniformly along the path and with localized moments; for -aI<=X<=LI one has the consumable Rayleigh bound g^T X^2 g<=(L+a)(g^TXg+a||g||^2)+a^2||g||^2, and the exact identity g_i^TXg_i=d+sqrt2(y_i-z) makes every row Rayleigh quotient 1+O(|y_i|+|z|)/d. Plugged into ZO-WP03 this gives only C=O(sqrt d) F_P, not O(1). Entropic route (checked, insufficient): Gibbs optimality gives H(P_beta)>=H(Z*) for every hard optimizer Z*, but Shannon entropy close to log d only bounds lambda_max(P_beta) by O(1/log d), not d||P_beta||^2=O(1).'),
  precise_statement=('Lemma S-eq (deterministic): Let Z_min be the minimum-Frobenius-norm dual optimizer. f(s):=||U_s||F is convex on [tau,1] with f(tau)=0, f(s)=max_{Z in K,TrZ=1}(s-<Y,Z>)_+/||Z||F, and f(s)/(s-tau) is nondecreasing with limit 1/||Z_min||F as s->tau+. Moreover Z_s:=U_s/TrU_s satisfies ||Z_s||F<=||Z*||F for every dual optimizer Z* and Z_s->Z_min. Hence d||Z_min||F^2<=C_S iff f(s)>=(s-tau)sqrt(d/C_S) for all s>tau.'),
  definitions_and_units=UNITS, quantifiers='deterministic', assumptions=[],
  proof=['f(s)=max over the trace-one slice of (s-<Y,Z>)_+/||Z||F (FND-C010 support-function representation); a supremum of functions affine in s, hence convex; f(tau)=0 so f(s)/(s-tau) is nondecreasing.',
         'Competitor Z*: (s-tau)/||Z*||<=f(s)=(s-<Y,Z_s>)/||Z_s||<=(s-tau)/||Z_s||. Limit points of Z_s are optimal (since <Y,Z_s><=s) with norm <=||Z_min||, hence equal Z_min by strict convexity; so f(s)/(s-tau)->1/||Z_min||.',
         'Near-optimal spread equivalence: if Z_eps exist, a limit point is optimal with norm<=sqrt(C_S/d), so ||Z_min|| obeys the same bound; the converse takes Z_eps=Z_min.',
         'Rayleigh bound: eigenvalue-wise, x^2-(L+a)(x+a) is convex on [-a,L] with values a^2 at x=-a and -2aL-a^2<=a^2 at x=L, so x^2<=(L+a)(x+a)+a^2; apply to g.'],
  unproved_dependencies=['(S): full-rank right-derivative of the projection energy at the breakpoint, in probability or L2'],
  error_bounds=[dict(quantity='lambda_max(X_opt)', bound='<=C sqrt(d) uniformly on the path, localized moments', conditions='Q01/Q02', critical_scale_consequence='insufficient for ZO-WP03 (needs O(1))')],
  counterexample=None, numerical_evidence=dict(note='float64 diagnostics: d||Z*||^2 in 2.5-3.15 for d<=32; ||U_s||/((s-tau)sqrt d) in 0.585-0.628 at s=tau+x/d, x in (0,4], d<=14 (consistent with 1/sqrt(2.8)); by Lemma S-eq these positive-displacement values are upper bounds for the s->tau limit and certify nothing.'),
  source_references=['FND-C010', 'review1 R07-04 (spread monotonicity, first stated there)'])

files = ['wp04_core.py', 'reg_kkt.py', 'schur_check.py', 'path_rhoY.py', 'cap_margin.py', 'build_zo.py', 'path_rhoY.json', 'schur_check.json'] + (['cap_margin.json'] if CP else [])
J = dict(schema_version='ellipsoid-zero-one-response/1.0', agent_id='witness_response', work_package_ids=['ZO-WP05'], answers=[A1, A2, A3, A4, A5],
  claim_updates=[dict(claim_id='ZO-P02 / CC-WP02-L1', update='uniform path version proved (O(d) mesh); localized moments proved; unlocalized hard moments reduced to a small-ball lemma'),
                 dict(claim_id='CC-WP02-L3 / ZO-C07', update='replaced by explicit Schur-complement two-sided relative bound; additive O(d^-2) inverse statement withdrawn'),
                 dict(claim_id='CC-C044/CC-C046', update='regularized Frobenius moments O(d^{k/2}) along the path (was O(d^k))'),
                 dict(claim_id='CC-Q02.5 / cap saturation', update='reduction R-cap stated; obstruction isolated; no saturation claimed')],
  artifacts=[emb(f) for f in files],
  extractor='import json,gzip,base64;j=json.load(open(F));[open(a["path"],"wb").write(gzip.decompress(base64.b64decode(a["content"]))) for a in j["artifacts"]]',
  remaining_obstructions=['Operator flatness of near-optimal witnesses (blocks cap tightness and a critical O(1/d) margin bound).', 'Transversality of the low-curvature KKT sector for contracted kernel inverses.', 'Small-ball lemma for ||Pi_L I|| for unlocalized hard moments.', 'None of these give threshold tightness by themselves; the ZO-L02/L03/L04 hypotheses remain open.'],
  recommended_next_questions=['Prove dual flatness lambda_max(Z_beta)=O_P(1/d) and use it with the Schur bound to control the ZO-L05 energy d^2 E sum y_i^2||X g_i||^2.', 'Small-ball lemma for dist(I, contrast span).', 'Capped deformed-cone comparison (H2) via bounded-domain interpolation.'])
json.dump(J, open(OUT, 'w'), indent=1)
for k in ['schema_version', 'agent_id', 'work_package_ids', 'answers', 'claim_updates', 'artifacts', 'remaining_obstructions', 'recommended_next_questions']: assert k in J
af = ['question_id', 'status', 'result_summary', 'precise_statement', 'definitions_and_units', 'quantifiers', 'assumptions', 'proof', 'unproved_dependencies', 'error_bounds', 'counterexample', 'numerical_evidence', 'source_references']
for a in J['answers']: assert all(k in a for k in af) and a['status'] in ['proved', 'conditional_result', 'disproved_with_exact_counterexample', 'empirical', 'blocked', 'not_attempted']
print('ok', OUT, os.path.getsize(OUT), 'cap rows', len(CP))
