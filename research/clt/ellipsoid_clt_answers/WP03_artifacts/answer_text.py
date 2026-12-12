# Content of the WP03 answer. Executed by build_answer.py with `rows`, `ART`, `sha` in scope.
NOT=("Notation (WP03, polar section only): directions u_i uniform on S^{d-1}, radial variables c_i=(d-2)/chi^2_d iid, independent of u (RAD-C001,RAD-C004). "
     "mu=mu_d is the law of c, density rho(c) proportional to c^{-d/2-1}exp(-(d-2)/(2c)). q=q_d=2/(d-2); v^2=v_d^2=Var(c)=2/(d-4)=q/(1-q); E c^2=1/(1-q); beta_d=d/(d-2). "
     "phi_u(c)=min_{y in D_u} c.y (RAD-C003); y(c)=grad phi_u(c) a.e.; tau_aff=beta_d*phi_u. a_d=c_star*d*beta_d (affine calibration) or c_star*d (trace gauge). "
     "Generator L=sum_i [q c_i^2 d_i^2+(1-c_i)d_i], carre du champ Gamma(f,g)=q sum_i c_i^2 d_if d_ig (E[f(-L)g]=E Gamma(f,g), no factor 1/2). "
     "Tilted laws mu^(k)=c^{2k}mu/E c^{2k} (normalizable iff d>4k) with generators L_k=q c^2 d^2+(1-(1-2kq)c)d. P^[i]_t is the product semigroup in which coordinate i runs L_1 and the others run L_0; mu^[i] is mu^{otimes m} with coordinate i replaced by mu^(1). "
     "g(c)=(1/c-(1+q))^2-q(1+q) (centered square of the Gamma variable w=1/c=chi^2_d/(d-2)); V_g=Var g(c)=8d(d+6)/(d-2)^4.")

def eb(qty,bound,cond,crit): return dict(quantity=qty,bound=bound,conditions=cond,critical_scale_consequence=crit)
def ref(s,l,u,v=None):
    r=dict(source_id_or_url=s,locator=l,use=u)
    if v: r['version_checked']=v
    return r
SRC_CH=ref('SRC_CHATTERJEE07 (https://arxiv.org/pdf/0705.1224)','Second-order Poincare inequality (Theorem 2.2 there, Gaussian case) and its Stein-kernel mechanism',
           'Structural template only: our Lemma WP03-L8 is the analogue for the inverse-gamma diffusion, proved directly here (Poincare constant 1 from WP03-L2 replaces the Gaussian Poincare inequality). Nothing is imported as a black box.','arXiv:0705.1224v3 (not re-fetched in this session; used only as template)')
SRC_CGS=ref('Chen, Goldstein, Shao, Normal Approximation by Stein\'s Method (Springer 2011)','Lemma 2.3 (Kolmogorov Stein solution: 0<f_z<=sqrt(2 pi)/4, |f_z\'|<=1) and Lemma 2.4 (Lipschitz h: ||f_h\'||<=sqrt(2/pi)||h\'||)',
            'Constants in the Kolmogorov and Wasserstein Stein bounds of WP03-L7 after rescaling to N(0,s^2).')
SRC_FS=ref('Forman and Sorensen, The Pearson diffusions: a class of statistically tractable diffusion processes, Scand. J. Statist. 35 (2008)','Reciprocal-gamma diffusion section (spectrum: eigenvalues n(alpha-n)theta/(alpha-1), n<alpha/2, plus continuous spectrum)',
           'Consistency check only (alpha=d/2, theta=1 gives eigenvalues n(1-(n-1)q) and continuous spectrum above d^2/(8(d-2))>1). Our spectral-gap/Poincare statement WP03-L2 is proved independently by the tilt argument and does not rely on this reference.')

lemmas=[]
def lem(i,status,model,quant,assum,concl,steps,deps,norm=None,unif=None):
    th=dict(model=model,quantifiers=quant,assumptions=assum,conclusion=concl)
    if norm: th['normalization']=norm
    if unif: th['uniformity']=unif
    lemmas.append(dict(id=i,status=status,theorem=th,proof_steps=steps,dependencies=deps))

lem('WP03-L1','proved','One coordinate of the exact inverse-gamma radial diffusion (RAD-C007) and its tilted relatives L_k.',
    'All integers k>=0, all d>2, all t>=0, all c>0, all g in C^1(0,inf) with g\' bounded (extends to Lipschitz g).',
    ['C^(k)_t solves dC=(1-(1-2kq)C)dt+sqrt(2q)C dB, C_0=c.'],
    'Intertwining: d/dc E[g(C^(k)_t)] = exp(-(1-2kq)t) E[g\'(C^(k+1)_t)]. Equivalently E[J^(k)_t g\'(C^(k)_t)] = exp(-(1-2kq)t) E[g\'(C^(k+1)_t)], where J^(k)_t=dC^(k)_t/dc. At the generator level (L_k g)\'=L_{k+1}g\'-(1-2kq)g\'. mu^(k) is the reversible law of L_k (zero-flux), normalizable iff d>4k. For the product diffusion: d_i P_t f = exp(-t) P^[i]_t d_i f.',
    ['Explicit solution: C_t=J_t(c+int_0^t J_s^{-1}ds) with J_t=exp(-(1-2kq)t-qt+sqrt(2q)B_t); hence C_t is affine in c with slope J_t, and d/dc g(C_t)=J_t g\'(C_t) pathwise.',
     'Write J_t=exp(-(1-2kq)t)*E_t with E_t=exp(sqrt(2q)B_t-qt), a mean-one exponential martingale (Novikov is trivial).',
     'Under dQ=E_t dP, B~_s=B_s-sqrt(2q)s is a Brownian motion (Girsanov), and dC=(1-(1-2kq)C+2qC)ds+sqrt(2q)C dB~ = (1-(1-2(k+1)q)C)ds+sqrt(2q)C dB~, i.e. C is the L_{k+1} diffusion started at c.',
     'Therefore E[J_t g\'(C_t)] = exp(-(1-2kq)t) E_Q[g\'(C_t)] = exp(-(1-2kq)t) P^(k+1)_t g\'(c). Dominated convergence (g\' bounded, E J_t finite) justifies differentiating under E.',
     'Generator identity verified symbolically: d/dc[q c^2 g\'\'+(1-(1-2kq)c)g\'] = q c^2 g\'\'\'+(1-(1-2(k+1)q)c)g\'\'-(1-2kq)g\' (artifact exact_checks.py, k=0,1,2).',
     'Zero-flux: (q c^2 rho_k)\' = (1-(1-2kq)c) rho_k for rho_k proportional to c^{2k} rho (verified symbolically).',
     'Product case: coordinates are independent diffusions, J_i depends only on B_i, so only coordinate i is tilted.'],
    ['RAD-C007'])

lem('WP03-L2','proved','Product inverse-gamma law mu^{otimes m} and the tilted laws mu^(k).',
    'd>4(k+1); all m; all Lipschitz f (or f in the Dirichlet domain).',
    [],
    'Var_{mu^{otimes m}}(f) <= E Gamma(f) = q sum_i E[c_i^2 (d_i f)^2], with equality for f=c_1 (spectral gap exactly 1). More generally Var_{mu^(k)}(g) <= (1-2kq)^{-1} E_{mu^(k)}[q c^2 g\'^2]; for the i-tilted product mu^[i] the gap is at least 1-2q (d>8).',
    ['Var f = 2 int_0^inf E Gamma(P_t f) dt (d/dt E(P_tf)^2 = -2E Gamma(P_tf); P_tf -> Ef in L^2 by the synchronous-coupling contraction of RAD-C007/RAD-C008 for Lipschitz f).',
     'By WP03-L1, Gamma(P_tf)(c)=q sum_i c_i^2 exp(-2t)(P^[i]_t d_if)^2. Integrate against mu: q E[c_i^2 h(c)] = q E c^2 * E_{mu^[i]}[h], so E Gamma(P_tf) = q E c^2 exp(-2t) sum_i E_{mu^[i]}[(P^[i]_t d_if)^2].',
     'mu^[i] is invariant for P^[i]_t (WP03-L1 zero flux) and Jensen gives E_{mu^[i]}[(P^[i]_t h)^2] <= E_{mu^[i]}[h^2]. Hence E Gamma(P_tf) <= exp(-2t) E Gamma(f); integrate: Var f <= E Gamma(f).',
     'Same argument one level up with rate exp(-2(1-2kq)t) gives the tilted statements.',
     'Equality for f=c: Var c = v^2 = q/(1-q) = q E c^2.',
     'Remark: Bakry-Emery fails (in the natural coordinate s=log(c)/sqrt(q) the curvature is 1/c -> 0 as c -> inf), so this tilt argument is genuinely needed; the result is consistent with the published Pearson-diffusion spectrum (Forman-Sorensen 2008).'],
    ['WP03-L1'])

lem('WP03-L3','proved','Exact radial two-run identity for fixed directions (true inverse-chi-square law).',
    'd>4 (d>8 for the two-sided tail), Lipschitz f on (0,inf)^m, fixed u.',
    [],
    'Let omega_f(s)=E Gamma(f,P_sf) = E[sum_i q C_{0,i}^2 J_i(s) d_if(C_0) d_if(C_s)] (the RAD-C008 integrand). Then omega_f(s) = v^2 exp(-s) sum_i <d_if, P^[i]_s d_if>_{mu^[i]} = v^2 exp(-s) sum_i ||P^[i]_{s/2} d_if||^2_{mu^[i]} >= 0; exp(s)omega_f(s) is completely monotone (in particular nonincreasing and log-convex); Var f = int_0^inf omega_f; Cov(f(C_0),f(C_T)) = int_T^inf omega_f. With gbar_i = E_{mu^[i]}[d_if] = E[c_i^2 d_if]/E c^2 and Lin(f) = sum_i Cov(f,c_i)^2/v^2 = v^2 sum_i gbar_i^2: for d>8, exp(-T) Lin(f) <= Cov(f(C_0),f(C_T)) <= exp(-T) Lin(f) + exp(-(2-2q)T) v^2 sum_i Var_{mu^[i]}(d_if)/(2-2q).',
    ['E[C_{0,i}^2 J_i(s) d_if(C_0) d_if(C_s)] = E_mu[c_i^2 d_if(c) E[J_i(s) d_if(C_s)|C_0=c]] = E_mu[c_i^2 d_if exp(-s) P^[i]_s d_if] by WP03-L1, = E c^2 exp(-s) E_{mu^[i]}[d_if P^[i]_s d_if]. Multiply by q and use qE c^2=v^2.',
     'P^[i] is self-adjoint in L^2(mu^[i]) (reversibility of each factor), so <h,P_s h>=||P_{s/2}h||^2 and by the spectral theorem equals int exp(-lambda s) nu_h(d lambda) with nu_h>=0: complete monotonicity.',
     'Var f=int_0^inf omega_f is RAD-C008; the tail identity is -d/dT Cov(f,P_Tf)=omega_f(T).',
     'Split d_if = gbar_i + (d_if - gbar_i). Constants are invariant; the centered part decays at least like exp(-(1-2q)s/2) in L^2(mu^[i]) by WP03-L2 (gap of mu^[i] >= 1-2q for d>8). Integrate exp(-s)[gbar_i^2 + exp(-(1-2q)s)Var] from T to inf.',
     'Stein (RAD-C006): Cov(f,c_i)=q E[c_i^2 d_if] = v^2 gbar_i, so v^2 sum gbar_i^2 = sum Cov(f,c_i)^2/v^2.',
     'Checked exactly for f=c (integral 2/(d-4)) and f=c^2 (integral = Var(c^2)) in check_overlap.py.'],
    ['WP03-L1','WP03-L2','RAD-C006','RAD-C008'])

lem('WP03-L4','proved','Radial chaos sandwich for the true inverse-gamma law.',
    'd>8, fixed u, f in C^2 with sum_{ij} E[c_i^2 c_j^2 (d_ij f)^2] < inf.',[],
    'Lin(f) <= Var f <= Lin(f) + [q^2/(2(1-q)(1-2q))] sum_{i,j} E_mu[c_i^2 c_j^2 (d_ij f)^2].',
    ['Integrate the two-sided bound of WP03-L3 from T=0.',
     'Poincare for mu^[i] (gap >= 1-2q, WP03-L2): Var_{mu^[i]}(d_if) <= (1-2q)^{-1} q sum_j E_{mu^[i]}[c_j^2 (d_ijf)^2] = (1-2q)^{-1} (q/E c^2) sum_j E_mu[c_i^2 c_j^2 (d_ijf)^2].',
     'Multiply by v^2/(2-2q) and use v^2/E c^2 = q.',
     'The bound is attained for f=c^2 (check_overlap.py), so the constant is sharp.'],
    ['WP03-L3'])

lem('WP03-L5','proved','Exact trace-second-degree identity and radial variance lower bound (true inverse-chi-square radii, any fixed generic directions).',
    'd>4; every m<=p with u_i spanning R^d and u_iu_i^T linearly independent (RAD-C002); every a>0; conditionally on u.',[],
    '(i) sum_i Cov(phi_u(c), g(c_i) | u) = q (E[phi_u|u] - 1) exactly. (ii) The functions {c_i-1}, {g(c_i)} are mutually orthogonal in L^2(mu^{otimes m}). Hence Var(a phi_u | u) >= sum_i [a q E(c_i^2 y_i|u)]^2/v^2 + a^2 q^2 (1-E[phi_u|u])^2/(m V_g). (iii) For a=c_star d beta_d: Var(c_star d tau_aff | u) >= c_star^2 [d^3/(2m(d+6))] (1-E[phi_u|u])^2 + Lin. (iv) In the critical window m=d(d+1)/4-alpha d+O(1), d^3/(2m(d+6)) = 2d^2/((d+6)(d+1-4alpha)) + O(d^{-2}) -> 2. So on the event d|E[phi_u|u]| <= K_d with K_d=o(d) (a macroscopic statement), E Var(c_star d tau_aff|u) >= 2c_star^2 - o(1) = 512/(81 pi^4) - o(1) = 0.0649 - o(1), i.e. at least 41.8% of sigma^2=4/pi^2-1/4=0.1553. (v) Corollary (anti-delocalization of the witness): combining with Poincare (WP03-L2), d E[sum_i c_i^2 y_i^2|u] >= (d-2)^3 (1-E[phi_u|u])^2/(4m(d+6)) -> 1, so the dual coefficient vector cannot be spread over all m ~ d^2/4 coordinates: its weighted participation number 1/||y||^2 is at most d(1+o(1)) in mean. This answers the lower half of RAD-Q006.',
    ['One-dimensional integration by parts against mu: for h(c)=log c + 1/c one has h\'=(c-1)/c^2 and -L h = g(c) (direct computation: q c^2 h\'\'+(1-c)h\' = -(1+q)+2(1+q)/c-1/c^2). Boundary terms vanish: c^2 rho h\' = (c-1)rho -> 0 at 0 and at inf (d>2) even against linearly growing test functions.',
     'Hence for Lipschitz f: Cov(f, g(c_i)) = E[f(-L)h(c_i)] = E Gamma(f,h(c_i)) = q E[c_i^2 d_if (c_i-1)/c_i^2] = q E[(c_i-1) d_if]. (Exact rational check for f=c^j, j<=4, at d=20 in exact_checks.py.)',
     'phi_u is concave, positively 1-homogeneous and Lipschitz (RAD-C003), hence differentiable a.e. with gradient y in D_u, so sum_i y_i=1 and (Euler) sum_i c_i y_i=phi_u a.e. Thus sum_i (c_i-1) y_i = phi_u - 1 a.e. and sum_i Cov(phi_u,g(c_i)) = q(E phi_u - 1).',
     'Orthogonality: E g=0; Cov(c,g(c)) = q E[(c-1)*1] = 0 by the same identity with f=c; independence across coordinates gives the rest. V_g: w=1/c is Gamma(d/2, scale 2/(d-2)), Var w = q(1+q), mu_4(w)=3k(k+2)theta^4 with k=d/2, theta=2/(d-2), so V_g=2k(k+3)theta^4=8d(d+6)/(d-2)^4 (verified symbolically for d=10,14,20).',
     'Bessel inequality onto span{c_i-1, g(c_i)}: Var f >= sum_i Cov(f,c_i)^2/v^2 + sum_i Cov(f,g(c_i))^2/V_g, and Cauchy-Schwarz sum_i x_i^2 >= (sum_i x_i)^2/m. Cov(phi,c_i) = q E[c_i^2 y_i] by RAD-C006.',
     'Constants: (a q)^2/(m V_g) with a=c_star d beta_d, beta_d q = 2d/(d-2)^2, gives c_star^2 d^3/(2m(d+6)).',
     'phi_u <= mean(c) because y=1/m is feasible, so 1-E[phi_u|u] >= 0 always; no sign issue.',
     'Corollary: Var(phi|u) <= q E[sum c_i^2 y_i^2|u] (WP03-L2) and Var(phi|u) >= q^2(1-E phi)^2/(m V_g) give E[sum c_i^2y_i^2|u] >= q(1-E phi)^2/(m V_g) = (d-2)^3(1-E phi)^2/(4md(d+6)).',
     'Numerical check: the Monte Carlo estimate of sum_i Cov(c_star d beta phi, g(c_i)|u) matches c_star d beta q(E phi - 1) within error at d=10,12,16,20,24 (diagnostics sumcov_g_aff vs id_aff).'],
    ['RAD-C002','RAD-C003','RAD-C006'])

lem('WP03-L5T','conditional_result','Trace-gauge version of WP03-L5 for the rank-one model (tau_tr as a function of c for fixed u).',
    'd>4; fixed generic u; tau_tr locally Lipschitz in c with integrable gradient (regularity assumption, see below).',
    ['Regularity: tau_tr(.;u) is locally Lipschitz on (0,inf)^m with E|grad tau_tr|^2 c^2 finite (needed for the integration by parts; not proved here).'],
    'For every c and s>-1/kappa, tau_tr(c+s1) = max over trace-d optimal X of (lambda_min X + kappa(X)s)/(1+kappa(X)s), where U(X)=kappa(X)c. Hence the directional derivative along 1 is (1-tau_tr)max kappa, and at differentiability points sum_i d_i tau_tr = kappa(1-tau_tr), sum_i c_i d_i tau_tr = 0. Consequently sum_i Cov(tau_tr, g(c_i)|u) = -q E[kappa(1-tau_tr)|u] and Var(c_star d tau_tr|u) >= c_star^2 d(d-2)^2/(2m(d+6)) (E[kappa(1-tau_tr)|u])^2 -> 2 c_star^2 whenever E[kappa(1-tau_tr)|u] -> 1. Moreover |kappa cbar - 1| <= ||B_u-I||_op (1+2(-tau_tr)_+), B_u=(d/m)sum u_iu_i^T, so kappa -> 1 at rate O(d^{-1/2}).',
    ['U(I)=1 because ||u_i||=1. If U(X)=kappa c and Tr X=d, then U(X+kappa s I)=kappa(c+s1); renormalizing to trace d gives the stated bijection and lambda_min formula; Danskin gives the directional derivative.',
     'Degree-0 homogeneity gives Euler sum c_i d_i tau_tr = 0, so sum (c_i-1) d_i tau_tr = -sum d_i tau_tr, then integrate by parts as in WP03-L5.',
     'Averaging u_i^T X u_i = kappa c_i: kappa cbar = Tr(B_u X)/d, and |Tr((B_u-I)X)| <= ||B_u-I||_op ||X||_* <= ||B_u-I||_op d(1+2(-tau)_+) (RAD-C018 argument).',
     'Numerically sum_i Cov(c_star d tau_tr,g(c_i)) and -q c_star d E[kappa(1-tau_tr)] agree (diagnostics sumcov_g_tr vs id_tr); E kappa(1-tau_tr) = 0.75, 0.80 at d=10,12, increasing toward 1.'],
    ['WP03-L5','RAD-C018'])

lem('WP03-L6','proved','Haar/Gaussian reference with retained intercept: rows G_i Frobenius-standard, t_i=Tr(G_i)/sqrt(d) ~ N(0,1) iid, independent of the traceless parts G_i^0; tau_H=max{lambda_min X: Tr X=d, <G_i,X> equal for all i}.',
    'Every d, m<=p, generic G^0.',[],
    'Conditionally on G^0, t -> tau_H(t) is concave, satisfies tau_H(t+s1)=tau_H(t) and tau_H((1+delta)t)=(1+delta)tau_H(t)-delta for delta>-1; so tau_H = 1 - h_K(t) for a compact convex K in 1^perp (h_K the support function): the conditional law of c_star d tau_H given G^0 is an affine image of the supremum of a Gaussian linear process. Gaussian integration by parts then gives sum_i Cov(tau_H, t_i^2-1 | G^0) = E[tau_H|G^0]-1 and Var(c_star d tau_H | G^0) >= c_star^2 d^2 (1-E[tau_H|G^0])^2/(2m) -> 2c_star^2 in the critical window. This is the exact analogue of WP03-L5, with the trace channel t_i in the role of the radial variables.',
    ['G_i+delta t_i I/sqrt(d) = G_i + delta P_I G_i, and <G_i+delta P_I G_i, X> = <G_i, X+delta P_I X>; so the equal-measurement space transforms by (Id+delta P_I)^{-1}. For trace-d X in the old space, X\'=(1+delta)X-delta I has trace d and lambda_min(X\')=(1+delta)lambda_min(X)-delta.',
     'Adding s I/sqrt(d) to every row adds the same constant s sqrt(d) to every measurement of a trace-d matrix, so the equal-measurement space is unchanged.',
     'Concavity: tau_H is the value of a convex program whose right-hand side is linear in t.',
     'A finite concave positively 1-homogeneous function minus its value at 0-direction is minus a support function; Gaussian IBP E[(t^2-1)F]=E[t d_tF] and Euler sum t_i d_i tau_H = tau_H - 1.',
     'Numerical check: sum_i Cov(c_star d tau_H, t_i^2-1) matches c_star d(E tau_H -1) (diagnostics sumcov_H vs id_H).'],
    [])

lem('WP03-L7','proved','Conditional normal approximation by the exact radial Stein kernel (no Gaussian replacement, no smoothing needed for the bound itself).',
    'd>4, fixed u, F Lipschitz on (0,inf)^m with E[F|u]=0 and s^2>0.',[],
    'U=int_0^inf P_tF dt exists in L^2 (gap 1), d_iU = int_0^inf exp(-t) P^[i]_t d_iF dt (so |d_iU|<=||d_iF||_inf), and T_F=Gamma(U,F)=sum_i q c_i^2 d_iF d_iU = int_0^inf E[sum_i q c_i^2 J_i(t) d_iF(c) d_iF(C_t)|C_0=c]dt. Then E T_F = Var F and d_K(Law(F|u),N(0,s^2)) <= E[|T_F-s^2| |u]/s^2, d_W <= sqrt(2/pi) E[|T_F-s^2||u]/s.',
    ['P_t contracts L^2_0 at rate exp(-t) by WP03-L2, so U converges; d_iU formula from WP03-L1.',
     'E[F h(F)] = E[(-LU)h(F)] = E Gamma(U,h(F)) = E[h\'(F)T_F] for Lipschitz h: chain rule for the local carre du champ; at the (single) nondifferentiability point of the Kolmogorov Stein solution, grad F=0 a.e. on the level set {F=x} (Sobolev level-set property), so T_F=0 there and the identity holds.',
     'Stein solutions for N(0,s^2): f(x)=g(x/s)/s (Kolmogorov) has ||f\'||<=1/s^2; f(x)=g(x/s) with h rescaled (Wasserstein) has ||f\'||<=sqrt(2/pi)/s (Chen-Goldstein-Shao Lemmas 2.3/2.4). Then |E h(F)-E h(sN)| = |E[f\'(F)(s^2-T_F)]|.',
     'This confirms RAD-C021 including its constant 1/s^2 and shows only Lipschitz regularity is needed for the inequality.'],
    ['WP03-L1','WP03-L2','RAD-C021'])

lem('WP03-L8','proved','Second-order Poincare inequality for the radial Stein kernel (inverse-gamma analogue of Chatterjee 2009).',
    'd>16; fixed u; F in C^2 with bounded Hessian (e.g. F=a phi_epsilon, epsilon>0, for which ||D_c y_eps|| <= 1/(epsilon lambda_min(M)) by RAD-C012), centered.',[],
    'Var(T_F|u) <= E Gamma(T_F) <= 3q^3 Lambda_d^2 G_8^2 [4 G_inf8^2 + 2 chi_8^2], where with g_hat=(c_i d_iF)_i, H_hat=(c_i c_j d_ijF): G_8=|| ||g_hat||_2 ||_{L^8(mu)}, G_inf8=|| max_i|g_hat_i| ||_{L^8}, chi_8=|| ||H_hat||_op ||_{L^8}, and Lambda_d=int_0^inf || max_i R_i(t) ||_{L^8} dt, R_i(t)=c_iJ_i(t)/C_{t,i} in (0,1]. Explicitly Lambda_d <= max(log 2/(1+q), log(2K_d)/(1-7q)) + 1/(1-7q), K_d=(1+q)(2m)^{1/8} || max_i c_i ||_{L^8}, so Lambda_d=O(log d).',
    ['Poincare (WP03-L2) applied to T_F.',
     'c_j d_jT_F = q[2 g_hat_j u_hat_j + (H_hat u_hat)_j + (H_hat_U g_hat)_j] with u_hat=(c_i d_iU), H_hat_U=(c_ic_j d_ijU); (x+y+z)^2<=3(x^2+y^2+z^2).',
     'Flow representation: c_i d_iU(c)=int E[R_i(t) g_hat_i(C_t)|c]dt and H_hat_U(c)=int E[D_R(t) H_hat(C_t) D_R(t)|c]dt (pathwise derivative of C_t in c is J_t; c_iJ_i=R_iC_{t,i}).',
     'Minkowski, conditional Jensen, Holder, and stationarity (C_t ~ mu^{otimes m} when C_0 ~ mu^{otimes m}): ||u_hat||_{L^4} <= Lambda_d G_8, || ||H_hat_U||_op ||_{L^4} <= Lambda_d chi_8 (R^2<=R).',
     'R-decay: R_i(t) <= min(1, c_i/int_0^t J_i^{-1}) and int_0^t J_i^{-1} >= exp(-sqrt(2q)M_i(t))(exp((1+q)t)-1)/(1+q), M_i(t)=max_{s<=t}B_i(s) =d |B_i(t)|; E exp(8 sqrt(2q) max_i M_i(t)) <= 2m exp(64 q t); independence of c and B. Integrate min(1,K exp(8qt)/(exp((1+q)t)-1)).'],
    ['WP03-L1','WP03-L2','RAD-C012'])

lem('WP03-L9','proved','Exact smart-path comparison of the true inverse-chi-square radii with Gaussianized radii c^G=1+v_d xi (same mean and variance).',
    'd>6, fixed u, f in C^2 with polynomial growth of second derivatives (for phi use phi_epsilon, or the Gaussian-smoothing form below for Lipschitz f).',[],
    'With c(s)=1+sqrt(s)(c-1)+sqrt(1-s)v xi: E f(c)-E f(c^G) = (1/2) int_0^1 sum_i E[(q c_i^2 - v^2) d_ii f(c(s))] ds, and q c^2 - v^2 = q v^2(xi_c^2-1)+2 sqrt(q(1-q)) xi_c with xi_c=(c-1)/v. One further exact step: E[(q c^2-v^2)h(c)] = (q^2/(1-q)) E[(c^2+c^3) h\'(c)]. The first adaptive correction is B_3 = (kappa_3(c)/6) sum_i E[d_i^3 f] + O(q^2 sum_i E|...4th|), kappa_3(c)=16/((d-4)(d-6)); for f=c_star d beta phi_eps this is (8c_star/(3d))(1+O(1/d)) sum_i E[d_i^2 y_{eps,i}].',
    ['d/ds E f(c(s)) = sum_i E[d_if((c_i-1)/(2 sqrt s) - v xi_i/(2 sqrt(1-s)))]; apply the inverse-gamma Stein identity (RAD-C006) in c_i and Gaussian IBP in xi_i.',
     'v^2=q/(1-q) and E[q c^2]=v^2 give the mean-zero kernel discrepancy; c^2-Ec^2 = [2(c-1)-L(c^2)]/(2(1-q)) and IBP give the second formula.',
     'E[(q c^2-v^2)(c-1)] = kappa_3/2 exactly (exact_checks.py), and int_0^1 sqrt(s)ds=2/3 give kappa_3/6.',
     'For Lipschitz f, E[w(c_i) d_ii f(c(s))] is defined by moving one derivative onto the Gaussian part: = E[w(c_i) xi_i d_if(c(s))]/(v sqrt(1-s)), integrable in s.'],
    ['RAD-C005','RAD-C006'])

lem('WP03-L10','proved','Angular conditional mean of the rank-one margin.',
    'Every d, m; M(u)=E[F(u,c)|u] for any O(d)-invariant statistic F(Ou,c)=F(u,c), F(..,-u_i,..)=F (e.g. phi_u, tau_tr, phi_eps).',[],
    'E[M|u_i]=E M for every i (the first-order Hoeffding/ANOVA component of the angular mean vanishes identically); E[M|u_i,u_j] is a function of (u_i.u_j)^2 only. Hence Var M = sum over |S|>=2 of Hoeffding components, driven by pair and higher overlap statistics. Moreover, for epsilon>0, Var M_eps <= [4a^2/(d-1)] E sum_i y_{eps,i}^2 ||(I-u_iu_i^T) X_eps u_i||^2 with X_eps=-epsilon log Z_eps (spherical Poincare constant 1/(d-1)).',
    ['E[M|u_i=w] = E M(w,u_{-i}) = E M(Ow,O u_{-i}) = E M(Ow,u_{-i}) since u_{-i} is O(d)-invariant in law; choose O with Ow=w0.',
     'Pairs: the stabilizer argument leaves only the angle; sign invariance removes its sign.',
     'Regularized envelope: Z_eps is positive definite, so the PSD constraint is inactive and d/dA_i of [c.y+eps Tr Z log Z] at fixed y equals eps y_i(log Z_eps+I); for tangent perturbations A_i\' = u w^T + w u^T (w perp u) this is -2 y_i w^T X_eps u (the identity part drops).',
     'Spherical Poincare (Lichnerowicz, Ricci=d-2 on S^{d-1}) Var <= E|grad|^2/(d-1), applied coordinatewise (Efron-Stein tensorization), and Jensen ||E[grad|u]||^2 <= E[||grad||^2|u].',
     'This bound is O(1) on the natural delocalized scale, so it cannot by itself show that angular fluctuations vanish.'],
    [])

lem('WP03-L11','proved','Stable combination of conditional radial normality with angular fluctuations.',
    'Any sequence F_d=M_d(u)+R_d with E[R_d|u]=0, s_d(u)^2=Var(R_d|u).',[],
    'd_K(F_d-m_d, N(0,s_r^2+s_a^2)) <= E[Delta_d(u) wedge 1] + E[min(1, |lambda(u)-1|/(min(1,lambda(u)) sqrt(2 pi e)))] + d_K(M_d-m_d, N(0,s_a^2)), with Delta_d(u)=sup_x|P(R_d<=x|u)-Phi(x/s_d(u))|, lambda(u)=s_r/s_d(u). Hence if Delta_d -> 0 and s_d(u)^2 -> s_r^2 in probability and M_d-m_d => N(0,s_a^2), then F_d-m_d => N(0,s_r^2+s_a^2): variances add because the conditional radial fluctuation is asymptotically independent of u. Conversely, if s_d(u)^2 => S^2 nondegenerate and asymptotically independent of M_d, the limit is the non-Gaussian mixture with characteristic function E[exp(i theta M)] E[exp(-theta^2 S^2/2)].',
    ['P(F<=x)=E[P(R<=x-M|u)] = E[Phi((x-M)/s(u))] + O(E Delta).',
     '|Phi(lambda w)-Phi(w)| <= |lambda-1| |w| phi(min(1,lambda)|w|) <= |lambda-1|/(min(1,lambda) sqrt(2 pi e)).',
     'E Phi((x-M)/s_r) = P(M+s_r N<=x) with N independent; conditioning on N, d_K(M+s_rN, m+s_aN\'+s_rN) <= d_K(M, m+s_aN\').',
     'Converse: a Laplace transform equal to exp(-c theta^2) for all theta forces S^2=c a.s.'],
    [])

lem('WP03-L12','proved','Regularization removal in variance form (entropy witness, RAD-C011).',
    'Any epsilon>0, d>4, fixed u; R_0=a(phi-E[phi|u]), R_eps=a(phi_eps-E[phi_eps|u]).',[],
    'delta_eps^2 := Var(a(phi_eps-phi)|u) <= a^2 q E[sum_i c_i^2 (y_{eps,i}-y_i)^2|u] (Poincare constant 1), |s_0-s_eps| <= delta_eps, and d_K(R_0,N(0,s_0^2)) <= d_K(R_eps,N(0,s_eps^2)) + (3/2)(2 delta_eps^2)^{1/3}(2 pi s_eps^2)^{-1/3} + |s_eps/s_0-1|/(min(1,s_eps/s_0) sqrt(2 pi e)). The deterministic part of phi_eps-phi (between -epsilon log d and 0) is absorbed into the conditional centering; only witness stability d E||c.(y_eps-y)||^2 -> 0 is needed, not d epsilon log d -> 0, for the conditional fluctuation. The center itself is handled through M_d(u) without regularization.',
    ['phi_eps-phi is Lipschitz with gradient y_eps-y a.e.; WP03-L2.',
     'P(R_0<=x) <= P(R_eps<=x+eta)+P(|R_0-R_eps|>eta) <= Phi((x+eta)/s_eps)+d_K(R_eps)+delta^2/eta^2, symmetric lower bound; optimize eta=(2 delta^2 s_eps sqrt(2pi))^{1/3}.',
     'For each fixed d and a.e. c the unregularized optimizer is unique and y_eps -> y (entropy selects the optimal face point), with |y_eps|,|y| <= max_{D_u}||y||, so delta_eps -> 0 as eps -> 0 by dominated convergence: for each d an eps_d with delta_{eps_d} <= 1/d exists. The quantitative tension is only with the derivative hypothesis H_SUSC at that eps_d.'],
    ['WP03-L2','RAD-C011'])

lem('WP03-L13','proved','Exact response sum rule for the entropy witness.',
    'epsilon>0, fixed u, true radial law, d>4.',[],
    'q E[sum_i c_i^2 (-d_i y_{eps,i})|u] = 1 - E[phi_eps|u] + epsilon E[Tr Z_eps log Z_eps|u] in [1-E phi_eps - epsilon log d, 1-E phi_eps]. Since -D_c y_eps is positive semidefinite, the number of its weighted eigenvalues exceeding lambda is at most (1/(q lambda))(1-E phi_eps) in expectation, and ||D_c y_eps||_HS^2 >= (Tr)^2/(m-1). At criticality the weighted trace is d/2+O(1); the minimal possible operator norm is about 2/d.',
    ['RAD-C013 mean identity; entropy in [-log d,0]; concavity of phi_eps.'],
    ['RAD-C013','RAD-C011'])

# ---------------- answers ----------------
def T(r,k): return r[k]
tab=[]
for r in rows:
    tab.append({'d':r['d'],'m':r['m'],'alpha':r['alpha'],'n_u':r['n_u'],'n_r':r['n_r'],
      'trace_gauge_true_radii':{k:r['true_radial_trace'][k] for k in ['mean','radial','radial_ci95','angular','angular_ci95','total','angular_share','condvar_rel_sd_across_directions']},
      'trace_gauge_gaussianized_radii':{k:r['gaussianized_radial_trace'][k] for k in ['mean','radial','angular','total']},
      'affine_gauge_true_radii':{k:r['true_radial_affine'][k] for k in ['mean','radial','angular','total','angular_share']},
      'affine_gauge_gaussianized_radii':{k:r['gaussianized_radial_affine'][k] for k in ['mean','radial','total']},
      'haar_trace_channel':{k:r['haar_trace_channel_vs_traceless'][k] for k in ['mean','radial','radial_ci95','angular','angular_ci95','total','angular_share','condvar_rel_sd_across_directions']},
      'lower_bound_WP03_L5_affine(c_star dbeta scale)':r['diagnostics_mean_and_se']['lb2_aff'][0],
      'lower_bound_WP03_L5T_trace':r['diagnostics_mean_and_se']['lb2_tr'][0],
      'lower_bound_WP03_L6_haar':r['diagnostics_mean_and_se']['lb2_H'][0],
      'linear_chaos_trace_gauge':r['diagnostics_mean_and_se']['linS_tr'][0],
      'identity_check_affine[MC lhs, exact rhs]':[r['diagnostics_mean_and_se']['sumcov_g_aff'][0],r['diagnostics_mean_and_se']['id_aff'][0]],
      'identity_check_trace[MC lhs, exact rhs]':[r['diagnostics_mean_and_se']['sumcov_g_tr'][0],r['diagnostics_mean_and_se']['id_tr'][0]],
      'identity_check_haar[MC lhs, exact rhs]':[r['diagnostics_mean_and_se']['sumcov_H'][0],r['diagnostics_mean_and_se']['id_H'][0]],
      'd*||y||^2':r['diagnostics_mean_and_se']['d_y2'][0],'max_i|y_i|':r['diagnostics_mean_and_se']['ymax'][0],
      'E kappa(1-tau_tr)':r['diagnostics_mean_and_se']['sum_grad_tr'][0]})
NUM_COMMON=dict(ensemble='Rank-one: u_i uniform on S^{d-1}, c_i=(d-2)/chi^2_d (true radii) or c_i=1+v_d N(0,1) (Gaussianized radii, comparison only); Haar: G_i=(Z+Z^T)/2, trace channel t_i=Tr G_i/sqrt(d) resampled with traceless parts G_i^0 fixed.',
    design='Nested: n_u independent direction (or traceless-row) configurations; for each, n_r independent radial (trace-channel) replicas. radial=mean over u of the conditional sample variance; angular=sample variance of conditional means minus radial/n_r (unbiased finite-replica correction; may be slightly negative, never clamped); 95% CI by 2000 bootstrap resamples over u.',
    gauges='affine: c_star d beta_d phi_u(c) (=c_star d tau_aff); trace: c_star d tau_tr; Haar: c_star d tau_H. c_star=16/(9 pi^2).',
    grid=GRID,
    solver='cvxpy 1.9.4 + Clarabel, gap/feasibility tolerances 1e-10 with fallbacks 1e-8 and default; replicas where any of the five SDPs failed were discarded and counted (n_failed); inaccurate-status counts reported (n_nonoptimal). Values are floating-point SDP solutions, not certified brackets; their errors (<1e-6 in tau) are far below the 1/d scale, but labels are numerical only.',
    seeds='master_seed = 20261208+1000d+round(10 alpha); per-configuration seeds from numpy SeedSequence(master).spawn(n_u); PCG64.',
    reproduction='cd WP03_artifacts; python nested2.py <d> <n_u> <n_r> [alpha]  (needs numpy, cvxpy, clarabel; 8 worker processes)',
    status_label='numerical_evidence')

ANSWERS=[]
ANSWERS.append(dict(question_id='Q03.1',status='conditional_result',
 result_summary=('Proved (WP03-L7): for fixed directions and any Lipschitz F (the unregularized margin included), the true-radial Stein kernel T_F=Gamma(U,F) gives d_K(F|u,N(0,s^2)) <= E|T_F-s^2|/s^2, with the exact flow/tilt representation d_iU = int exp(-t) P^[i]_t d_iF dt. Proved (WP03-L8): Var(T_F|u) <= 3q^3 Lambda_d^2 G_8^2[4G_inf8^2+2chi_8^2], Lambda_d=O(log d). Proved (WP03-L5): s^2 >= 2c_star^2-o(1) on the critical window, so the normalizing variance is nondegenerate for free. '
   'Conditional corollary: if the entropy witness at some eps_d satisfies H_DELOC (d||c.y_eps||^2=O_P(1)), H_SUSC (log d*(||max_i|c_iy_eps,i| ||_{L^8}+|| ||diag(c)D_cy_eps diag(c)||_op ||_{L^8}) -> 0) and H_STAB (d E||c.(y_eps-y)||^2 -> 0), then the conditional law of c_star d tau_aff given u is asymptotically N(E[.|u], s^2(u)) in Kolmogorov distance. Here H_SUSC is split into an off-diagonal operator-norm part and a diagonal part. The target needs only the unscaled weighted Hessian to be o(1/log d), which is much weaker than Chatterjee-type ||Hess F||_op -> 0. The first obstacle is the diagonal term. WP04 finds the top Hessian mass on one short sample that also carries a large dual coefficient, which is exactly the coincidence H_SUSC_diag must exclude.'),
 theorem=dict(model='Rank-one model in polar form, fixed directions u, true inverse-chi-square radii; F=a_d(phi_eps-E[phi_eps|u]) with a_d=c_star d beta_d, or F=a_d(phi-E[phi|u]).',
   quantifiers='Every d>16, every m in the critical window m=d(d+1)/4-alpha d+O(1), every fixed alpha, every generic u, every epsilon>0.',
   assumptions=['H_DELOC (WP04): kappa_y:=d*|| ||c.y_eps||_2 ||_{L^8(mu|u)}^2 = O_P(1) (WP04 numerics: d||y||^2 ~ 5-12 median; WP03-L5(v) proves the matching lower bound d E||c.y||^2 >= 1-o(1)). No l_inf delocalization of sample coefficients is assumed (WP04 reports it fails); Y_inf enters only through H_SUSC_diag.',
                'H_SUSC = H_SUSC_off + H_SUSC_diag (revised after WP04). Write H_hat=diag(c)D_cy_eps diag(c)=D_hat+O_hat (diagonal plus off-diagonal). H_SUSC_off: Lambda_d*chi_off -> 0 with chi_off=|| ||O_hat||_op ||_{L^8}. H_SUSC_diag: Lambda_d^2 * d * sum_j || (c_j^2 d_j y_eps,j)(c_j y_eps,j) ||_{L^4}^2 -> 0 (a single-coordinate curvature spike is harmless unless it sits on a coordinate that also carries a large direction coefficient). All quantities are in DIRECTION coordinates (c_i y_i with y the polar dual coefficients, i.e. WP04 r_i^2 y_i^sample), as WP04 recommends. Unscaled: the minimal possible chi is about 2/d. WP04 (Q04.3, WP04-L5) gives the eps-uniform entropic bound chi <= 3 z_max (1+1/gamma_r)^2/g, so H_SUSC_off follows from H_GAPND: Lambda_d * || z_max(1+1/gamma_r)^2/g ||_{L^8} -> 0, i.e. with z_max ~ 4.5/d, || (1+1/gamma_r)^2/g ||_{L^8} = o(d/log d) for a spectral split with gap g >> eps.',
                'H_STAB (WP04): d E[||c.(y_eps-y)||^2|u] -> 0 in probability over u for the same eps=eps_d.',
                'H_MACRO: d|E[phi_u|u]| = o_P(d) (margin o(1) in conditional mean; implied by tightness of the conditional mean).'],
   conclusion=('E[|T_F-s^2(u)| | u] <= sqrt(Var(T_F|u)) <= sqrt(24) c_star^2 beta_d^2 (d^4/(d-2)^3 * kappa_y/d)^{1/2} Lambda_d (4Y_inf^2+2chi_y^2)^{1/2}, and since s^2(u) >= 2c_star^2(1-o(1)) (WP03-L5), d_K(Law(F|u), N(0,s^2(u))) <= (sqrt(24 kappa_y)/2) beta_d^2 Lambda_d (4Y_inf^2+2chi_y^2)^{1/2} (1+o(1)) -> 0. '
               'With WP03-L12 the same holds for the unregularized conditional fluctuation a_d(phi-E[phi|u]). Without H_SUSC the statement remains the explicit target Var(T_F|u) -> 0, equivalently vanishing of the connected four-run overlap (Q03.3).'),
   normalization='a_d=c_star d beta_d (affine). The trace-gauge statement follows only after tightness, via RAD-C018 (multiplicative 1+O(||B_u-I||) comparison); no gauge conversion is used inside the proof.',
   uniformity='Bounds are explicit for each d and u; the randomness over u enters only through kappa_y, Y_inf, chi_y and s^2(u).'),
 proof_steps=['WP03-L7 (exact Stein identity and Kolmogorov constant 1/s^2).','WP03-L8 (second-order Poincare with flow representation and R-decay; scale q^3 a^4 = 8c_star^4 beta^4 d^4/(d-2)^3).',
   'Insert g_hat=a c.y_eps, H_hat=a diag(c)D_cy_eps diag(c): G_8^2=a^2 kappa_y/d, G_inf8=a Y_inf, chi_8=a chi_y.',
   'Lower bound s^2 >= 2c_star^2 d^2/((d+6)(d+1-4alpha))(1-E phi)^2 from WP03-L5, so no separate nondegeneracy hypothesis is needed.',
   'Regularization removal at the level of conditional fluctuations by WP03-L12 (needs only H_STAB, not d eps log d -> 0).',
   'Split (H_hat u_hat)_j = D_hat_jj u_hat_j + (O_hat u_hat)_j. The diagonal part contributes at most 3q^3 Lambda_d^2 a^4 sum_j ||(c_j^2 d_jy_j)(c_jy_j)||_{L^4}^2 (per-coordinate R-decay as in WP03-L8), and the off-diagonal part gives the operator-norm term with chi_off.',
   'Obstruction note (revised with WP04; heuristic). Under constraint nondegeneracy N_P, N_Q (WP04 correction of RAD-C014), the KKT map is strongly regular and y is locally Lipschitz, so the distributional Hessian has no singular part on the nondegenerate set. Large curvature comes from loss of nondegeneracy (small gamma_Q), not from small primal eigenvalues (WP04 Q04.3). The entropic 1/eps blowup occurs only when no spectral split has gap g >> eps. Hence an eps-window with H_SUSC_off and H_STAB is plausible. The variance-form removal (WP03-L12) is what makes such a window usable: the value-accuracy condition d eps log d -> 0 is NOT required for the conditional fluctuation.'],
 unproved_dependencies=['H_SUSC_off (or H_GAPND via WP04-L5) and H_SUSC_diag (WP04 witness susceptibility in L^8 along the stationary radial law).','H_DELOC (WP04).','H_STAB (WP04).','Conditional-variance concentration s^2(u) -> s_r^2 (Q03.6, H_CONDVAR) to replace s^2(u) by a deterministic constant.'],
 error_bounds=[eb('E|T_F-s^2(u)| given u','<= sqrt(3 q^3) Lambda_d G_8 (4G_inf8^2+2chi_8^2)^{1/2}','d>16, F in C^2 (eps>0)','O(Lambda_d (Y_inf+chi_y)) with Lambda_d=O(log d): needs (Y_inf+chi_y)=o(1/log d)'),
   eb('Lambda_d','<= max(log2/(1+q), log(2K_d)/(1-7q)) + 1/(1-7q), K_d=(1+q)(2m)^{1/8}||max_i c_i||_{L^8}','d>16','O(log d)'),
   eb('s^2(u) lower bound','>= c_star^2 d^3/(2m(d+6)) (1-E[phi|u])^2','all d>4','-> 2c_star^2=0.0649 (41.8% of sigma^2)')],
 source_references=[SRC_CH,SRC_CGS,ref('Agenda RAD-C021, RAD-C012, RAD-C014','technical_appendices/radial_and_response','Stein-kernel setup, generic response bounds, KKT curvature identity')],
 counterexample=None,numerical_evidence=None,
 next_questions=['WP04: prove or refute H_SUSC for some eps_d with Lambda_d chi_y -> 0, and H_STAB for the same eps_d.','Numerically estimate chi_y(eps) and d||y_eps-y||^2 versus eps at d<=24 to locate the window log d/d << eps << 1.']))

ANSWERS.append(dict(question_id='Q03.2',status='conditional_result',
 result_summary=('Proved (WP03-L1/L3): the weighted two-run overlap is an exact tilted-stationary overlap. Omega(t):=d E[sum_i C_i(0)^2 J_i(t) y_i(C_0) y_i(C_t)|u] = d E[c^2] exp(-t) sum_i ||P^[i]_{t/2} y_i||^2_{mu^[i]}. It is nonnegative and exp(t)Omega(t) is completely monotone. It decays exactly like exp(-t)Omega_inf + O(exp(-(2-2q)t)), where Omega_inf = d sum_i (E[c_i^2 y_i|u])^2/E c^2 is the first-chaos part, and Var(c_star d phi|u) = c_star^2 d q int_0^inf Omega. '
   'This removes the J_t/y(C_t) correlation problem exactly. Under the J-weight, coordinate i follows the diffusion with drift 1-(1-2q)c and stationary law c^2 mu, so factoring E J_t=exp(-t) is legitimate after the change of drift and never otherwise. '
   'The d->infinity limit of the integral is not identified. It equals the radial variance s_r^2; WP03-L5 gives s_r^2 >= 2c_star^2 (in c_star d beta scale). Numerically the trace-gauge radial variance is 0.165, 0.185, 0.206, 0.199 at d=10, 12, 16, 20. It exceeds the Haar trace-channel value (about 0.145-0.149) at these d, and the true-radial value differs markedly from the Gaussianized one (0.105-0.14).'),
 theorem=dict(model='Fixed generic u, true inverse-chi-square radii, product radial diffusion RAD-C007.',
   quantifiers='All d>4 (two-sided tail: d>8), all t>=0, all T>=0.',
   assumptions=['Limit identification additionally needs H_OVERLAP2 (WP04): the normalized tilted overlap d sum_i <y_i, P^[i]_t y_i>_{mu^[i]} converges for each t to a deterministic function rho(t), uniformly integrable in t.'],
   conclusion=('Omega(t) = d(1-q)^{-1} exp(-t) sum_i ||P^[i]_{t/2} y_i||^2 (E c^2=1/(1-q)); Omega(0)=d E[sum_i c_i^2 y_i^2|u]; exp(-t)Omega_inf <= Omega(t) <= exp(-t)[Omega_inf + exp(-(1-2q)t)(Omega(0)-Omega_inf)]; '
               'Var(c_star d phi|u) = c_star^2 d q int_0^inf Omega(t)dt, between c_star^2 d q Omega_inf and c_star^2 d q [Omega_inf + (Omega(0)-Omega_inf)/(2-2q)]; uniform tail int_T^inf Omega <= exp(-T)Omega_inf + exp(-(2-2q)T)(Omega(0)-Omega_inf)/(2-2q). Under H_OVERLAP2, s_r^2 = lim c_star^2 d q int Omega = 2c_star^2 int_0^inf exp(-t) rho(t)dt (using dq->2), and WP03-L5 forces this to be >= 2c_star^2.'),
   normalization='Coefficient c_star^2 d q_d as requested (F=c_star d phi); multiply by beta_d^2 for the affine-calibrated c_star d tau_aff.'),
 proof_steps=['WP03-L1 for each coordinate: E[J_i(t)h(C_t)|C_0=c] = exp(-t)P^[i]_t h(c).','Weight c_i^2 converts mu into E c^2 mu^[i] (size-biased stationary law of the tilted run): WP03-L3.','Spectral theorem for the self-adjoint P^[i] on L^2(mu^[i]); gap >= 1-2q (WP03-L2, d>8).','First-chaos identification via Stein: E[c_i^2 y_i] = Cov(phi,c_i)/q.','Exact checks: f=c gives 2/(d-4), f=c^2 gives Var(c^2) (check_overlap.py).'],
 unproved_dependencies=['H_OVERLAP2 for the value of the limit.'],
 error_bounds=[eb('Tail int_T^inf Omega','exp(-T)Omega_inf + exp(-(2-2q)T)(Omega(0)-Omega_inf)/(2-2q)','d>8','time truncation at T costs c_star^2 dq exp(-T)Omega(0) in variance; RAD-C008 coarse bound L^2 m Var(c) exp(-(1-q)T) is valid but loses the factor m and the rate'),
   eb('Radial variance sandwich','Lin <= s^2 <= Lin + q^2/(2(1-q)(1-2q)) sum_ij E[c_i^2c_j^2(d_ij F)^2]','d>8, F in C^2','with trace(-Dy) pinned at d/2 (WP03-L13), the HS remainder is >= about 2c_star^2, consistent with WP03-L5')],
 source_references=[ref('Agenda RAD-C008, RAD-C007','technical_appendices/radial_and_response/claims/6-7','exact flow derivative and covariance identity being sharpened')],
 counterexample=None,
 numerical_evidence=dict(NUM_COMMON,table=[{k:t[k] for k in ['d','m','alpha','trace_gauge_true_radii','trace_gauge_gaussianized_radii','linear_chaos_trace_gauge','d*||y||^2','max_i|y_i|']} for t in tab],
   note='The radial variance is the integral of the weighted two-run overlap; at these d the true-radial and Gaussianized-radial values differ by tens of percent, so Gaussian replacement of the radii is not innocuous at accessible d. The linear (first-chaos) share in the trace gauge is small (about 0.06-0.07 of about 0.17-0.19).'),
 next_questions=['Compute rho(t) (or at least int exp(-t)rho) for the Haar trace channel, where conditional on G^0 the statistic is a Gaussian support function (WP03-L6), as a benchmark for the radial limit.']))

ANSWERS.append(dict(question_id='Q03.3',status='conditional_result',
 result_summary=('Proved: an exact covariance expansion of the radial Stein kernel as a four-run object. T_F = int_0^inf tau_t dt with tau_t(c)=E[sum_i q c_i^2 J_i(t) d_iF(c) d_iF(C_t)|C_0=c] = v^2 exp(-t) sum_i w_i d_iF (P^[i]_t d_iF), w_i=c_i^2/E c^2. '
   'Var(T_F|u) = int int sum_{i,j} kappa_ij(t,s) dt ds, where kappa_ij is the covariance between two continuation runs from the shared initial point c, one tilted in i to time t and one tilted in j to time s, driven by independent Brownian motions. '
   'The diagonal part is bounded by q^2 Lambda_d^2 sum_i ||c_i d_iF||_{L^8}^4, which vanishes under l^4 delocalization (d^2 sum_i y_i^4 -> 0). The connected off-diagonal part is the explicit target H_OV4. Its sufficient condition is H_SUSC via WP03-L8. No unconditional bound at the critical scale is obtained.'),
 theorem=dict(model='Fixed u, true radii, F=a(phi_eps - E[phi_eps|u]), a=c_star d beta_d.',quantifiers='All d>16, epsilon>0.',
   assumptions=['H_OV4: Omega_4^conn := sum_{i != j} int int kappa_ij(t,s) dt ds -> 0 in probability over u.','H_DELOC4: d^2 E sum_i (c_i y_eps,i)^4 -> 0 (or the L^8 version in the bound).'],
   conclusion=('kappa_ij(t,s) = v^4 exp(-t-s) Cov_mu( w_i d_iF P^[i]_t d_iF , w_j d_jF P^[j]_s d_jF ) = q^2{E[c_i^2c_j^2 d_iF(c)d_jF(c) J_i(t) J\'_j(s) d_iF(C_t) d_jF(C\'_s)] - E[c_i^2 J_i d_iF d_iF(C_t)] E[c_j^2 J\'_j d_jF d_jF(C\'_s)]} (C, C\' independent continuations from the same c; the subtracted product uses independent base points). '
               'Diagonal: sum_i int int kappa_ii <= q^2 Lambda_d^2 sum_i || c_i d_iF ||_{L^8}^4 ~ 4c_star^4 beta^4 d^2 sum_i ||c_i y_i||_8^4. Off-diagonal: <= Var(T_F) <= 3q^3 Lambda_d^2 G_8^2[4G_inf8^2+2chi_8^2] (WP03-L8). Under H_OV4 and H_DELOC4, Var(T_F|u) -> 0 and Q03.1 follows with s^2(u).'),
   normalization='After d normalization each kappa_ij carries q^2 a^4 ~ 4c_star^4 d^2, and there are m^2 ~ d^4/16 pairs, so H_OV4 requires average connected pair correlations o(d^{-6}) in units of y_i^2 y_j^2 (y_i ~ d^{-3/2} when delocalized).'),
 proof_steps=['Flow form of d_iU (WP03-L7) and Fubini.','Square and take expectations; independence of the two continuation Brownian motions given c; tilt (WP03-L1) for each J factor.','Diagonal bound: Cauchy-Schwarz and the R-decay representation |c_i d_iU| <= int E[R_i |C_{t,i} d_iF(C_t)|]dt as in WP03-L8.','Sufficient condition from WP03-L8.'],
 unproved_dependencies=['H_OV4 (or H_SUSC) for the actual adaptive witness.'],
 error_bounds=[eb('Diagonal connected part','<= q^2 Lambda_d^2 sum_i ||c_i d_iF||_{L^8}^4','d>16','-> 0 if d^2 sum_i ||y_i||_8^4 log^2 d -> 0; satisfied if ||y||_inf = o(d^{-1/2}/log d) with d||y||^2 = O(1)')],
 source_references=[SRC_CH],counterexample=None,numerical_evidence=None,
 next_questions=['Estimate kappa_ij numerically for the Haar trace channel (Gaussian tilt-free version) at d<=16 to test H_OV4.']))

ANSWERS.append(dict(question_id='Q03.4',status='conditional_result',
 result_summary=('Proved (WP03-L10): the angular conditional mean M_d(u)=E[c_star d phi|u] has identically vanishing first-order Hoeffding component, E[M|u_i]=E M. This holds because every rank-one traceless feature u_iu_i^T-I/d has the same spectrum. Its fluctuations therefore come only from pair and higher overlap statistics of the (u_i.u_j) cycles. Var M_eps <= [4a^2/(d-1)] E sum_i y_i^2 ||(I-u_iu_i^T)X_eps u_i||^2 is O(1) on the delocalized scale, so it is not small by any proved bound and was not discarded. '
   'Numerical evidence (nested design, exact radii): the angular share of the total variance is small, nonzero (confidence intervals exclude 0) and decreasing over the accessible range: trace gauge 4.2%, 2.6%, 1.5%, 1.1% at d=10, 12, 16, 20. The Haar traceless channel behaves similarly (3.3%, 2.0%, 1.4%, 0.2%; the last is not significant). The data are consistent with s_a^2 -> 0 at roughly rate 1/d, but this is not proved. A CLT for M_d is not proved, and neither is M_d-EM_d=o_P(1).'),
 theorem=dict(model='Rank-one model, M_d(u)=E[F|u] for F=c_star d beta_d phi_u (or c_star d tau_tr, or regularized versions).',quantifiers='Every d, m.',
   assumptions=['For the Poincare upper bound: epsilon>0 (smooth regularized statistic).','For a CLT or vanishing statement (open): H_ANG, i.e. Var(M_d) -> s_a^2 with M_d-EM_d asymptotically normal, or s_a^2=0.'],
   conclusion='E[M_d|u_i]=E M_d for all i; E[M_d|u_i,u_j]=G_d((u_i.u_j)^2); Var(M_d)=sum_{|S|>=2} Var(M_S) (Hoeffding); 0 <= Var(M_eps) <= [4a^2/(d-1)] E[sum_i y_{eps,i}^2 ||P_{u_i^perp} X_eps u_i||^2]. Total-variance identity Var F = E Var(F|u) + Var M_d (RAD-C020) retained; no assumption that Var M_d -> 0.'),
 proof_steps=['WP03-L10.','The heuristic size of the Poincare bound (semicircle-type primal spectrum, (1/d)||X-I||_F^2 approx 9 pi^2/32-1 = 1.78, d||y||^2=O(1)) is O(1), the same order as sigma^2, so no conclusion can be drawn from it alone.'],
 unproved_dependencies=['H_ANG (angular CLT, or Var M_d -> 0) for the actual witness: requires pair-overlap (graph-matrix) control of the second Hoeffding component.'],
 error_bounds=[eb('Var(M_eps)','<= 4a^2/(d-1) E sum_i y_i^2||P_perp X_eps u_i||^2','epsilon>0','O(1) if d||y||^2=O(1) and ||X_eps||_op=O(1): no decay proved')],
 source_references=[ref('Agenda RAD-C020','technical_appendices/radial_and_response/claims/19','total variance identity')],counterexample=None,
 numerical_evidence=dict(NUM_COMMON,table=[{k:t[k] for k in ['d','m','alpha','trace_gauge_true_radii','affine_gauge_true_radii','haar_trace_channel']} for t in tab],
   note='angular = Var over directions of the conditional mean (finite-replica corrected); its share is a few percent and does not vanish within the accessible range; whether it tends to 0 is open.'),
 next_questions=['Estimate the second Hoeffding component G_d((u_i.u_j)^2) directly (pair resampling) to determine whether d^4 Var(G_d) stays bounded.','Graph-matrix expansion of M_d in the cycle statistics prod (u_{i1}.u_{i2})...(u_{ik}.u_{i1}).']))

ANSWERS.append(dict(question_id='Q03.5',status='conditional_result',
 result_summary=('Proved (WP03-L9): the exact smart-path identity E f(c)-E f(c^G) = (1/2) int_0^1 sum_i E[(q c_i^2-v^2) d_ii f(c(s))]ds between true and Gaussianized radii. Its kernel discrepancy is q c^2-v^2 = q v^2(xi^2-1)+2 sqrt(q(1-q)) xi, exactly the standardized generator discrepancy of RAD-C009. '
   'The first adaptive correction to the critical center is B_3=(kappa_3/6) sum_i E[d_i^3 F] = (8c_star/(3d))(1+O(1/d)) sum_i E[d_i^2 y_i] for F=c_star d beta phi. It is retained unless sum_i E[d_i^2 y_i]=o(d) is proved. '
   'The raw radial mean shift is harmless: beta_d is a positive common scale and cancels from feasibility; the trace gauge is degree 0 in c. Var(c)=2/(d-4) is used exactly throughout. '
   'Numerically, the Gaussianized radii shift the trace-gauge center by -0.32, -0.32, -0.29 (d=10, 12, 16) in c_star d tau units relative to the true radii, with no visible decay, so Gaussian replacement of the radii is not innocuous. Cross-check with WP01: the true-radial minus Haar center difference here is -0.08, -0.13, -0.155, -0.164 at d=10, 12, 16, 20, matching WP01 b_d of about -0.12 to -0.20 (d=12..32). Our Gaussianized-radii center of about -0.40 to -0.42 matches the WP01 value of about -0.41 with radial skewness removed. So the radial sector carries an O(1), non-shrinking centering effect. The positive skewness of the inverse-chi-square radii moves the center up by about +0.3 relative to Gaussian radii, but not all the way to the Haar center. The asymptotic size of B_3 is open.'),
 theorem=dict(model='Fixed u; true radii c versus Gaussianized radii c^G=1+v_d xi with the same mean 1 and variance 2/(d-4).',quantifiers='d>6; f in C^2 (phi_eps), or Lipschitz f in the Gaussian-smoothing form.',
   assumptions=['No assumption for the identity. For "no bias": the open estimate sum_i E[d_i^2 y_eps,i(c(s))] = o(d) uniformly in s, plus q sum_i E|fourth-order| = o(1).'],
   conclusion='E[c_star d beta phi_eps(c)|u]-E[c_star d beta phi_eps(c^G)|u] = (c_star d beta/2) int_0^1 sum_i E[(q c_i^2-v^2) d_i y_eps,i(c(s))]ds = (c_star d beta q^2/(2(1-q))) int_0^1 sqrt(s) sum_i E[(c_i^2+c_i^3) d_i^2 y_eps,i(c(s))]ds. Leading term (kappa_3/6) c_star d beta sum_i E[d_i^2 y_i] with kappa_3=16/((d-4)(d-6)).'),
 proof_steps=['WP03-L9.','beta_d: tau_aff=beta_d phi and c_star d tau_aff = beta_d c_star d phi; near zero the factor beta_d=1+2/(d-2) changes an O(1) quantity by O(1/d) and never changes the sign (RAD-C004).'],
 unproved_dependencies=['Asymptotic size of sum_i E[d_i^2 y_i] (third-order witness response), needed to decide whether B_3 survives.'],
 error_bounds=[eb('True-vs-Gaussianized center shift','exact integral formula above; leading (8c_star/(3d)) sum_i E d_i^2 y_i','d>6, eps>0','O(1) shift of the calibrated center (O(d) samples) unless sum_i E d_i^2 y_i = o(d)')],
 source_references=[ref('Agenda RAD-C005, RAD-C009','technical_appendices/radial_and_response/claims/4,8','cumulants (re-verified exactly through order 8) and generator discrepancy')],counterexample=None,
 numerical_evidence=dict(NUM_COMMON,table=[{'d':t['d'],'alpha':t['alpha'],'trace_mean_true':t['trace_gauge_true_radii']['mean'],'trace_mean_gaussianized':t['trace_gauge_gaussianized_radii']['mean'],'affine_mean_true':t['affine_gauge_true_radii']['mean'],'affine_mean_gaussianized':t['affine_gauge_gaussianized_radii']['mean'],'haar_mean':t['haar_trace_channel']['mean']} for t in tab],
   note='Differences of means are deterministic-center effects of the radial law beyond its first two moments (all orders at these small d, where kappa_3 is not small).'),
 next_questions=['Estimate sum_i E[d_i^2 y_i] (or directly the true-minus-Gaussianized center) at larger d with certified brackets to decide whether B_3 -> 0.']))

ANSWERS.append(dict(question_id='Q03.6',status='conditional_result',
 result_summary=('Proved (WP03-L11): an explicit Kolmogorov combination bound. If the conditional radial law is asymptotically N(0,s^2(u)), s^2(u) -> s_r^2 in probability, and M_d-m_d => N(0,s_a^2), then F_d-m_d => N(0,s_r^2+s_a^2). The variances add because the radial fluctuation is conditionally centered and asymptotically independent of u. '
   'If instead s^2(u) has a nondegenerate limit, the total law is a non-Gaussian variance mixture, so concentration of the conditional variance (H_CONDVAR) is necessary in the asymptotically independent case. '
   'Numerically the relative spread of s^2(u) across directions decreases: 0.34, 0.23, 0.16, 0.09 at d=10, 12, 16, 20 (trace gauge), and 0.16, 0.11, 0.04, 0.08 in the Haar trace channel, where the total law is known to be Gaussian. So H_CONDVAR is numerically supported. For the target, s_r^2+s_a^2 must equal 4/pi^2-1/4, with s_r^2 >= 2c_star^2 proved and the angular share numerically a few percent.'),
 theorem=dict(model='F_d=c_star d tau_aff (or trace gauge after tightness), M_d=E[F_d|u], R_d=F_d-M_d.',quantifiers='Every d; limits along any m=mu_d-alpha d+o(d).',
   assumptions=['(C1) conditional normality: E[Delta_d(u)] -> 0 (from Q03.1 under H_SUSC/H_DELOC/H_STAB).','(C2) H_CONDVAR: s^2(u) -> s_r^2 in probability.','(C3) H_ANG: M_d-m_d => N(0,s_a^2) (s_a^2=0 allowed).','For TARGET_MARGIN additionally m_d -> alpha (centering, Q03.5 and WP02/WP05) and s_r^2+s_a^2 = 4/pi^2-1/4; then the trace/affine gauge transfer RAD-C018 applies after tightness.'],
   conclusion='d_K(F_d-m_d, N(0,s_r^2+s_a^2)) <= E[Delta_d] + E[min(1,|lambda-1|/(min(1,lambda)sqrt(2 pi e)))] + d_K(M_d-m_d,N(0,s_a^2)), lambda=s_r/s_d(u). Under (C1)-(C3) F_d-m_d => N(0,s_r^2+s_a^2) and Var additivity holds in the limit under uniform integrability.'),
 proof_steps=['WP03-L11.','Gauge transfer is applied last: once c_star d tau_aff is tight, RAD-C018 gives c_star d tau_tr = c_star d tau_aff (1+O_P(d^{-1/2})) + o_P(1) on |tau| <= K/d, so the limits coincide.'],
 unproved_dependencies=['H_CONDVAR','H_ANG','conditional normality hypotheses of Q03.1','exact centering m_d -> alpha'],
 error_bounds=[eb('Kolmogorov distance of the total law','E Delta + E min(1,|lambda-1|/(min(1,lambda)sqrt(2 pi e))) + d_K(M)','none beyond definitions','all three terms must be o(1)')],
 source_references=[],counterexample=None,
 numerical_evidence=dict(NUM_COMMON,table=[{'d':t['d'],'alpha':t['alpha'],'trace_total':t['trace_gauge_true_radii']['total'],'trace_radial':t['trace_gauge_true_radii']['radial'],'trace_angular':t['trace_gauge_true_radii']['angular'],'trace_condvar_rel_sd':t['trace_gauge_true_radii']['condvar_rel_sd_across_directions'],'haar_total':t['haar_trace_channel']['total'],'haar_condvar_rel_sd':t['haar_trace_channel']['condvar_rel_sd_across_directions'],'radial_lower_bound_trace':t['lower_bound_WP03_L5T_trace'],'radial_lower_bound_haar':t['lower_bound_WP03_L6_haar']} for t in tab],
   target_sigma2=0.15528, two_c_star_sq=0.06489,
   note='Finite-d totals are not expected to equal sigma^2. At d=16 the total variance depends strongly on alpha in both models (trace gauge 0.105/0.209/0.407 and Haar 0.079/0.149/0.299 at alpha=+1/0/-1): the finite-d margin is not a pure translate in alpha, a finite-size effect in the Haar model too, where the limit is proved; the Haar column shows the size of finite-d deviations in a model where the limit is proved.'),
 next_questions=['Prove H_CONDVAR via Efron-Stein over directions for s^2(u)=E[T_F|u].']))

CLAIMS=[
 dict(claim_id='WP01 centering b_d (relay)',assessment='confirmed',reason='Independent nested runs (different code and seeds, cvxpy/Clarabel) give true-radial trace-gauge mean minus Haar mean = -0.08, -0.13, -0.155, -0.164 at d=10, 12, 16, 20, alpha=0, and a Gaussianized-radii center of about -0.40 to -0.42, consistent with WP01 (b_d about -0.12 to -0.20; about -0.41 without radial skewness). WP03-L9 gives the exact formula for the radial part of this shift.'),
 dict(claim_id='WP04-Q04.5 (relay item 4)',assessment='needs_more_assumptions',reason='Correct as stated for the d^2 collective common-coordinate directions (the contraction sum_j grad_{v_j}tau v_j^T). It does NOT imply that the per-sample radial channel is negligible. The m individual radial derivatives r_j d_{r_j}tau = v_j^T grad_{v_j}tau only have their trace sum constrained (= the trace of that contraction), and WP03-L5 proves the per-sample radial channel carries at least 2c_star^2 - o(1) = 41.8% of sigma^2. Numerically it carries 96-99% (WP03 nested decomposition). Downstream users must not read Q04.5 as radial negligibility.',corrected_statement='The collective (GL_d) part of the radial/covariance response is O(F^2/d^2) of ||grad F||^2; the per-sample radial part is order one and is bounded below by WP03-L5.'),
 dict(claim_id='RAD-C014',assessment='corrected',reason='Accepting the WP04 correction: the linearization needs constraint nondegeneracy N_P and N_Q (strict complementarity is insufficient), and Xdot_QQ = taudot I. WP03 uses RAD-C014 only in a heuristic note, now revised accordingly.',corrected_statement='See WP04-L4 (KKT blocks, quotient QP).'),
 dict(claim_id='FND-C019',assessment='needs_more_assumptions',reason='Per WP04, ||C-I|| <= 1/4 fails at all tested d (about 0.86 at d=20). WP03 applies the trace/affine gauge conversion only asymptotically, after tightness (Q03.6), and reports both gauges separately at small d, where they differ substantially.'),
 dict(claim_id='RAD-C005',assessment='confirmed',reason='Cumulants kappa_2..kappa_8 recomputed symbolically from the exact moments; recursion and displayed kappa_3, kappa_4 and leading Catalan-type coefficients (2r-2)!/r! verified (check_cumulants.py).'),
 dict(claim_id='RAD-C006',assessment='confirmed',reason='Stein recurrence verified in exact rational arithmetic for d in {10,12,16,20,32}.'),
 dict(claim_id='RAD-C007',assessment='confirmed',reason='Explicit solution and E J_t, E J_t^2 correct. Addition (WP03-L1): E[J_t h(C_t)] = exp(-t) E[h(C~_t)], where C~ is the diffusion with drift 1-(1-2q)c (stationary law c^2 mu/E c^2); hierarchy L_k.',corrected_statement=None),
 dict(claim_id='RAD-C008',assessment='confirmed',reason='Identity and coarse tail are valid. Sharpened (WP03-L3): the integrand equals v^2 exp(-t) sum_i ||P^[i]_{t/2} d_if||^2 >= 0, completely monotone after multiplying by exp(t), with exact tail exp(-T)Lin + O(exp(-(2-2q)T)).'),
 dict(claim_id='RAD-C009',assessment='confirmed',reason='Generator, discrepancy and eigenvalues verified. Addition: the spectral gap is exactly 1 (Poincare constant 1, WP03-L2) although Bakry-Emery curvature (1/c) is not bounded below; the discrepancy reappears as the exact smart-path kernel q c^2-v^2 (WP03-L9).'),
 dict(claim_id='RAD-C013',assessment='confirmed',reason='Consistent with WP03-L13 sum rule. Note the exact trace-chaos identity (WP03-L5) needs only first derivatives and no distributional Hessian.'),
 dict(claim_id='RAD-C018',assessment='confirmed',reason='Nuclear-norm argument re-derived and reused to show kappa -> 1 in WP03-L5T.'),
 dict(claim_id='RAD-C020',assessment='confirmed',reason='Retained. Numerically the angular term is a few percent of the total at d<=24 (not zero). WP03-L5 adds that the radial term alone is >= 2c_star^2-o(1).'),
 dict(claim_id='RAD-C021',assessment='confirmed',reason='Kolmogorov constant 1/s^2 and Wasserstein constant sqrt(2/pi)/s verified via rescaled Stein solutions; the inequality needs only Lipschitz F; the flow formula for d_iU equals the tilt formula exp(-t)P^[i]_t (WP03-L7).'),
 dict(claim_id='RAD-C012',assessment='needs_more_assumptions',reason='The generic bounds are correct but useless at critical eps (agreed). They are complemented by the exact sum rule (WP03-L13), and the value-accuracy requirement d eps log d -> 0 is replaced, for conditional fluctuations, by the weaker witness-stability condition of WP03-L12.'),
 dict(claim_id='RAD-F009',assessment='corrected',reason='Naive factoring of E[J_t]=exp(-t) out of E[J_t y(C_t)] is wrong, but the exact statement is a Girsanov tilt.',corrected_statement='E[J_i(t) y_i(C_t)|C_0=c] = exp(-t) E[y_i(C~^(i)_t)|C~_0=c], where in C~^(i) coordinate i has drift 1-(1-2q)c (stationary law c^2 mu/E c^2) and all other coordinates are unchanged.')]

ANSWER=dict(agenda_format_version='1.0.0',report_id='WP03_radial_stein_2026-12-08',agent_id='radial_stein',work_package_ids=['WP03'],
 assigned_question_ids=['Q03.1','Q03.2','Q03.3','Q03.4','Q03.5','Q03.6'],
 answers=ANSWERS,claim_updates=CLAIMS,new_lemmas=lemmas,
 artifacts=[dict(name=n,purpose=p,location=ART+'/'+n,sha256=sha(ART+'/'+n),**({'reproduction_command':rc} if rc else {})) for n,p,rc in [
   ('nested_decomposition_table.json','Aggregated nested radial/angular variance decomposition, identity checks, Haar benchmark',None),
   ('nested2.py','Nested decomposition driver (rank-one true/Gaussianized radii, affine/trace gauges, Haar trace channel)','python nested2.py 16 300 48'),
   ('margin.py','Polar affine margin SDP and dual gradient',None),('margin2.py','Trace-gauge margin with gradient; Haar margin',None),('solve_util.py','Solver fallbacks',None),
   ('exact_checks.py','Exact checks: tilt intertwining, zero flux, Stein recurrence, V_g, trace-chaos IBP, kappa_3','python exact_checks.py'),
   ('check_overlap.py','Exact check of the tilted two-run covariance formula and chaos sandwich','python check_overlap.py'),
   ('check_cumulants.py','Cumulants through order 8 and RAD-C005 recursion','python check_cumulants.py'),
   ('build_answer.py','Builds this JSON from the numerics',None),('WP03_bundle.tar.gz','tar.gz of all code, per-configuration (per-seed) pickles per_u_*.pkl and summary JSONs; SHA-256 of each file in SHA256SUMS.txt','tar xzf WP03_bundle.tar.gz; sha256sum -c SHA256SUMS.txt'),('SHA256SUMS.txt','SHA-256 of bundled files',None),('answer_text.py','Answer content',None)]],
 remaining_obstruction=('Every exact radial identity is now in hand without Gaussian replacement: tilt intertwining, Poincare constant 1, the tilted two-run overlap with sharp tail, the Stein bound, the second-order Poincare bound, the smart-path bias formula, and the stable combination. '
   'The CLT reduces to four witness statements: H_SUSC (L^8 operator-norm susceptibility o(1/log d) of the regularized witness), H_STAB (witness stability d||y_eps-y||^2 -> 0 at the same eps), H_CONDVAR (conditional variance concentration over directions) and H_ANG (angular conditional-mean CLT, with an angular share numerically a few percent). Exact centering also needs the third-order radial response sum_i E d_i^2 y_i = o(d) or its evaluation. '
   'A new structural fact constrains any answer. In both the rank-one model (radii) and the Haar model (trace channel), an exact Euler/scaling identity pins the trace-second-degree projection, forcing radial or trace-channel variance >= 2c_star^2 = 0.0649 (41.8% of sigma^2). Numerically 96-99% of the variance is radial or trace-channel at d=10..20 in both models, with the angular share decreasing in d. Centering: the radial law produces an O(1) center effect (true vs Gaussianized radii about +0.3), consistent with the non-shrinking WP01 rank-one correction. This points to a channel-wise comparison (radial <-> trace channel) as the natural bridge to Haar.'),
 recommended_next_questions=['WP04: H_SUSC and H_STAB for eps in (log d/d, o(1)).','Haar trace channel: compute the limiting conditional variance using the Gaussian support-function structure (WP03-L6), and compare channel-wise with the rank-one radial variance.','Third-order radial response sum_i E d_i^2 y_i (center bias).','Second Hoeffding component of the angular mean (graph-matrix cycle statistics).'])
