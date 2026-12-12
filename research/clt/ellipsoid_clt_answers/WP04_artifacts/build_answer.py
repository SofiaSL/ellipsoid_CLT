import json, hashlib, os
from pathlib import Path

_CLT = Path(__file__).resolve().parents[2]
here = os.path.dirname(os.path.abspath(__file__))
S = json.load(open(os.path.join(here, 'summary.json')))
OUT = str(_CLT / 'ellipsoid_clt_answers/ellipsoid_clt_answer_WP04_witness_response.json')

def sha(f):
    return hashlib.sha256(open(os.path.join(here, f), 'rb').read()).hexdigest()

MODEL = ("Rank-one model: g_1..g_m iid N(0,I_d), v_i=g_i/sqrt(d), A_i=v_i v_i^T, barA=mean A_i, T=span{A_i-barA}, "
         "S=T+R I, S_0=S cap I^perp, L=T^perp, Y=d Pi_L I/||Pi_L I||_F^2, tau=tau_tr=max{lambda_min X: X in L, Tr X=d}"
         "=min{<Y,Z>: Z in S PSD, Tr Z=1}. W-form: min Tr W s.t. P_{S_0}W=Y-I, W PSD; tau=1-Tr W/d, X=W+tau I, "
         "Z=(I-Lam)/d with Lam in S_0. Polar form: v_i=r_i u_i, b_i=1/r_i^2, U(X)_i=u_i^T X u_i. F=c_star*d*tau, c_star=16/(9 pi^2).")

NUMPROTO = ("Ensemble: exact rank-one Gaussian model, m=round(p/2) (alpha=0), p=d(d+1)/2, d in {6,...,20}; trace gauge. Solver: "
            "numpy primal-dual interior point (HKM, Mehrotra) from a strictly feasible start, then 4 Alizadeh-Haeberly-Overton Newton "
            "polish steps; every instance is self-certified (primal X in L with Tr X=d, dual Z in S PSD trace 1, |<Y,Z>-tau| and <W,dZ> "
            "below 3e-15). Double precision. Seeds are fixed in the scripts (rng=default_rng(1000*d+7) for statistics, 500+10d+s for "
            "identities, 900+..., 7000+10d+s for Hessians/influence). No unresolved instances: 276/276 statistics instances certified. "
            "Finite-difference steps: 1e-6 (gradients), 1e-5 (Hessians, from analytic gradients), 2e-3 (fixed-S second derivatives). "
            "All small-d values are finite-size numbers, not asymptotic conjectures, unless stated.")

ART = 'WP04_artifacts'
artifacts = []
for name, purpose, cmd in [
    ('wp04_core.py', 'SDP solver (IPM+AHO polish), geometry, witnesses, nondegeneracy constants, block QP curvature', 'import only'),
    ('wp04_stats.py', 'witness rank/norm/coefficient/Gram/nondegeneracy statistics and QP-vs-FD curvature check', 'python3 wp04_stats.py stats_alpha0.json'),
    ('wp04_grad_hess.py', 'envelope gradient, common-coordinate identities, tau_hat invariance, full Hessians in g', 'python3 wp04_grad_hess.py gradhess.json'),
    ('wp04_entropy.py', 'entropy-regularized margin, exact Gibbs curvature formula vs finite differences', 'python3 wp04_entropy.py entropy.json'),
    ('wp04_influence.py', 'single-sample resampling influence and row-block Hessians up to d=24', 'python3 wp04_influence.py influence.json'),
    ('wp04_summarize.py', 'aggregates all runs', 'python3 wp04_summarize.py > summary.json'),
    ('stats_alpha0.json', 'raw statistics data', ''), ('gradhess.json', 'raw identity/Hessian data', ''),
    ('entropy.json', 'raw entropy data', ''), ('influence.json', 'raw influence data', ''), ('summary.json', 'aggregated tables', '')]:
    a = dict(name=name, purpose=purpose, location=os.path.join(here, name), sha256=sha(name))
    if cmd:
        a['reproduction_command'] = f'cd "{here}" && OMP_NUM_THREADS=1 {cmd}'
    artifacts.append(a)

WT = S['witness_table']; HT = S['hessian_table']; IT = S.get('influence_table', []); IC = S['identity_checks']; EC = S['entropy_checks']

# ---------------------------------------------------------------- lemmas
L_CANON = dict(
    id='WP04-L1-canonical-witness', status='proved',
    theorem=dict(model=MODEL, quantifiers='Every deterministic instance with nonempty trace slice (Pi_L I != 0).',
                 assumptions=['D_S={Z in S PSD, Tr Z=1} contains a positive definite point (true: I/d).'],
                 conclusion=("(a) The dual optimal face F_D=argmin_{D_S}<Y,.> and the primal optimal face F_P=argmax lambda_min are nonempty compact convex. "
                             "(b) Canonical dual witness Z^nat := argmin_{Z in F_D} Tr(Z log Z) (maximum-entropy element) is unique, and the entropy-regularized "
                             "minimizers Z_eps of <Y,Z>+eps Tr Z log Z converge to Z^nat as eps->0. (c) Canonical primal witness X^nat := argmin_{X in F_P}||X||_F is unique. "
                             "(d) Both are Borel functions of the data and equal the unique optimizer whenever it is unique. (e) Every primal optimizer X and every dual optimizer Z "
                             "satisfy (X-tau I)Z=0; hence range(Z) lies in the tau-eigenspace of every primal optimizer.")),
    proof_steps=['Compactness: FND-C002/FND-C003 (superlevel sets of lambda_min on the trace slice are compact; D_S is compact).',
                 'Entropy is strictly convex on trace-one PSD matrices, so its minimizer on the compact convex face F_D is unique; ||.||_F^2 is strictly convex, so X^nat is unique.',
                 'Let Z* = Z^nat. Optimality of Z_eps gives <Y,Z_eps>+eps H(Z_eps) <= tau+eps H(Z*), and <Y,Z_eps> >= tau, so H(Z_eps)<=H(Z*) and 0<=<Y,Z_eps>-tau<=eps(H(Z*)-H(Z_eps))<=eps log d.',
                 'Any limit point Zbar of Z_eps lies in F_D (continuity of <Y,.>) and has H(Zbar)<=H(Z*) by lower semicontinuity; uniqueness gives Zbar=Z*. Compactness gives convergence of the whole family.',
                 'Measurability: the optimal faces are upper semicontinuous compact-valued correspondences of the data; argmin of a strictly convex continuous function over them is a Borel selection (Berge maximum theorem plus uniqueness).',
                 '(e) is complementary slackness <X-tau I,Z>=<X,Z>-tau=<Y,Z>-tau=0 (Pi X=Y and Z in S) for PSD X-tau I and Z.'],
    dependencies=['FND-C002', 'FND-C003', 'RAD-C011'])

L_UNIQ = dict(
    id='WP04-L2-as-dual-uniqueness-radial', status='proved',
    theorem=dict(model=MODEL, quantifiers='For every d>=2 and d<=m<=p, conditional on the directions u (any realization with U injective).',
                 assumptions=['b=(1/r_i^2) has a Lebesgue density on R^m_{>0} conditional on u (RAD-C001: radii iid, independent of directions).',
                              'Trace gauge only: some trace optimizer has positive common measurement kappa (automatic when ||C-I||op<=1/4 and |tau|<=1/4 by FND-C019).'],
                 conclusion=("(i) Affine gauge: the dual coefficient optimizer y in D_u={y: U*y PSD, 1^T y=1} of tau_aff(b)=min_{D_u} b^T y is unique for Lebesgue-a.e. b, hence almost surely. "
                             "(ii) Trace gauge: the dual optimizer Z of tau_tr is unique almost surely. Consequently Z^nat equals the unique dual optimizer a.s., in both gauges.")),
    proof_steps=['(i) tau_aff(b) is a finite concave function on R^m (support function of the compact D_u). By Rockafellar, Convex Analysis Thm 25.5 it is differentiable off a Lebesgue-null set, and by Thm 23.4/25.1 its superdifferential at b is conv(argmin), so argmin is a singleton wherever tau_aff is differentiable. Integrate the null set against the conditional density of b.',
                 '(ii) Trace-gauge reduction. With L(b)={X: U(X) in R b}, L^perp=U*(b^perp), the dual is min{d s: U*y+sI PSD, b^T y=0, 1^T y+ds=1} (use <Y,U*y>=kappa_Y b^T y=0). Put theta=ds and D_theta={y: U*y+(theta/d)I PSD, 1^T y=1-theta} (compact). Define Phi(theta,b)=min_{D_theta} b^T y.',
                 'Dinkelbach identity: Phi(theta,b)=max{lambda_min(X)-theta Tr X/d: U(X)=b} (minimax with lambda_min(X)=min_{Z PSD,TrZ=1}<X,Z>). Matrices with Tr X<=0 contribute <=(1-theta)TrX/d<=0; positive-trace ones equal (lambda_min(X_tr)-theta)/kappa(X_tr) with X_tr in the trace slice. Hence, given one trace optimizer with kappa>0, Phi(tau,b)=0 and the trace-dual optimal set is exactly argmin_{D_tau} b^T y.',
                 'Phi(theta,b+mu 1)=Phi(theta,b)+mu(1-theta) and argmin_{D_theta}(b+mu 1)^T y=argmin_{D_theta} b^T y, because 1^T y is constant on D_theta. Phi(.,b) is convex in theta (the graph {(theta,y)} is convex), hence locally Lipschitz on the open interval where D_theta is nonempty.',
                 'Let N={(theta,b): argmin_{D_theta} b^T y not a singleton}. For each theta its b-section is null by step (i) applied to D_theta and is invariant under b->b+mu 1. Write b=b_perp+mu 1 with b_perp in 1^perp; by Fubini, for a.e. b_perp the set N^{b_perp}={theta: (theta,b_perp) in N} is null in R.',
                 'For fixed b_perp, mu and theta=tau(b_perp+mu 1) satisfy Phi(theta,b_perp)+mu(1-theta)=0, so mu=h(theta):=-Phi(theta,b_perp)/(1-theta) (theta=tau<1). The bad mu-set is contained in h(N^{b_perp}), the image of a null set under a locally Lipschitz map, hence null. Fubini again shows that the bad set of b is null; integrate against the density of b. The map y->Z=U*y+(tau/d)I is injective, so Z is unique.'],
    dependencies=['RAD-C001', 'RAD-C002', 'RAD-C003', 'FND-C019 (only to guarantee kappa>0)'])

L_DET = dict(
    id='WP04-L3-deterministic-witness-bounds', status='proved',
    theorem=dict(model=MODEL, quantifiers='Every deterministic instance; bounds (a),(c),(d) hold for EVERY optimizer, (b) for every extreme optimizer and hence for the unique dual a.s.',
                 assumptions=['m-1=dim S_0 (generic full rank).'],
                 conclusion=("(a) For every primal optimizer: lambda_min X=tau, Tr W=d(1-tau), ||X||op<=d-(d-1)tau, ||X||_*<=d(1+2(-tau)_+). For every dual optimizer: Tr Z=1, ||Z||op<=1. "
                             "(b) Rank (Pataki): an extreme dual optimizer has rank r with r(r+1)/2<=p-m+1; an extreme primal optimizer has rank rho=rank W with rho(rho+1)/2<=m-1; always r+rho<=d, with equality iff strict complementarity. "
                             "Under strict complementarity and uniqueness: d-rho_+<=r<=r_+, where r_+(r_++1)/2<=p-m+1, rho_+(rho_++1)/2<=m-1; at m=p/2-alpha d this is r/d in [1-2^{-1/2}+O(1/d), 2^{-1/2}+O(1/d)]. "
                             "(c) Anti-flatness: ||Z-I/d||_F>=(1-tau)/||Y-I||_F, and ||Z||_F^2>=1/rank Z. "
                             "(d) Coefficients: writing Z-(tau/d)I=sum_i y_i(A_i-barA) with y perpendicular to 1 (unique), ||y||_2^2<=[||Z||_F^2+(2|tau|+tau^2)/d]/lambda_min(K), K_ij=<A_i-barA,A_j-barA> restricted to 1^perp.")),
    proof_steps=['(a) trace and minimum eigenvalue constraints; X=W+tau I with W PSD; the nuclear-norm bound is Tr X+2Tr X_-.',
                 '(b) The face of PSD_d at a rank-r matrix has dimension r(r+1)/2; an extreme point of the intersection of PSD with an affine space of codimension k satisfies r(r+1)/2<=k (Pataki 1998, Thm 2.1). Dual: affine set S cap {Tr=1} has codimension p-m+1. Primal: {W: P_{S_0}W=Y-I} has codimension m-1, and the optimal face is a face of the feasible set. WZ=0 gives r+rho<=d.',
                 '(c) <Y-I,Z>=tau-1 and Y-I is traceless, so |tau-1|<=||Y-I||_F ||Z-I/d||_F. Cauchy-Schwarz on the eigenvalues of Z.',
                 '(d) y^T K y=||sum_i y_i(A_i-barA)||_F^2=||Z-(tau/d)I||_F^2=||Z||_F^2-2tau/d+tau^2/d.'],
    dependencies=['FND-C002', 'FND-C003'])

L_KKT = dict(
    id='WP04-L4-KKT-blocks-quotient-QP', status='proved',
    theorem=dict(model=MODEL + ' Fixed subspace S, perturbation Y->Y+t Ydot with Ydot in S_0 (the general data case follows by adding the constraint-matrix motion, step 6).',
                 quantifiers='Deterministic, at a KKT point (W,Z) with strict complementarity.',
                 assumptions=['Strict complementarity: rank W + rank Z = d; common eigenbasis, P=range W (eigenvalues w_p>0), Q=range Z (eigenvalues z_q>0).',
                              '(N_Q) primal constraint nondegeneracy: S_0 cap Sym(Q)={0}; constant gamma_Q=min_{Lam in S_0,||Lam||=1}(||Lam||^2-||Lam_QQ||^2)^{1/2}>0.',
                              '(N_P) dual constraint nondegeneracy: (S^perp + R I) cap Sym(P)={0}; constant gamma_P defined likewise.'],
                 conclusion=("(1) Block equations: Zdot_PP=0, Wdot_QQ=0 (equivalently Xdot_QQ=taudot I_Q), Zdot_pq=-(z_q/w_p)Wdot_pq; envelope taudot=<Ydot,Z>. "
                             "(2) Quotient: (Wdot_PP,Wdot_PQ) is the unique minimizer of the QP  min 2 sum_{p,q}(z_q/w_p)Wdot_pq^2  s.t. P_{S_0}Wdot=Ydot, Wdot_QQ=0; Wdot_PP carries zero weight and is fixed only through N_P; the dual response Lamdot=-d Zdot is the unique multiplier in S_0 by N_Q. "
                             "(3) Curvature: -d^2tau[Ydot]=2 sum_{p,q}(z_q/w_p)Wdot_pq^2=<e,Sc^{-1}e>, where e=Pi_perp Ydot, Pi_perp projects S_0 onto the orthogonal complement of P_{S_0}Sym(P), Sc=Pi_perp A_PQ Omega^{-1} A_PQ^* Pi_perp, Omega_pq=2z_q/w_p, A_PQ the map B->P_{S_0}[[0,B],[B^T,0]]. "
                             "Dual form: -d^2tau[Ydot]=min{2 sum_{p,q}(z_q/w_p)(Ydot+N)_pq^2: N in S_0^perp, (Ydot+N)_QQ=0}. "
                             "(4) Bounds: -d^2tau[Ydot]<=2(z_max/w_min)(1+1/gamma_Q)^2||Ydot||_F^2 and, gap-free, for every delta>0 such that N_Q holds for Q_delta=Q u {p: w_p<delta} with constant gamma_delta: -d^2tau[Ydot]<=2(z_max/delta)(1+1/gamma_delta)^2||Ydot||_F^2. "
                             "(5) The only linear maps that must be inverted are P_{S_0} restricted to Sym(P) (injective by N_P) and Sc on Pi_perp S_0 (invertible by N_Q); no inversion of the full Douglas-Rachford Jacobian is needed. "
                             "(6) General data motion (rank-one rows): with y centered, Z=sum_i y_i(A_i-barA)+(tau/d)I, the linearization is <A_i-barA,Xdot>=-<Adot_i-Adotbar,X>, Tr Xdot=0, Zdot=sum ydot_i(A_i-barA)+sum y_i Adot_i+sdot I, plus (1); envelope taudot=-sum_i y_i<Adot_i,X>.")),
    proof_steps=['Differentiate WZ=0: Wdot Z+W Zdot=0. In blocks: W_P Zdot_PP=0, Wdot_QQ Z_Q=0, Wdot_PQ Z_Q+W_P Zdot_PQ=0, giving (1). Xdot=Wdot+taudot I.',
                 'Envelope: <Wdot,Z>=Tr(Wdot_QQ Z_Q)=0 and P_S Wdot=Ydot+(Tr Wdot/d)I, so 0=<Ydot,Z>+Tr Wdot/d and taudot=-Tr Wdot/d=<Ydot,Z>.',
                 'Second order: d^2tau=<Ydot,Zdot>=-<P_{S_0}Wdot,Lamdot>/d=-<Wdot,Lamdot>/d=-2 sum (z_q/w_p)Wdot_pq^2 using Lamdot_PP=0 and Lamdot_PQ=d W_P^{-1}Wdot_PQ Z_Q.',
                 'The relations Lamdot in S_0, Lamdot_PP=0, Lamdot_PQ=(d/2)Omega Wdot_PQ are exactly the KKT conditions of the stated QP with multiplier Lamdot; the QP is strictly convex in Wdot_PQ, Wdot_PP is determined by N_P, and the multiplier is unique by N_Q. Eliminating Wdot_PP by projecting onto the complement of P_{S_0}Sym(P) gives the Schur form <e,Sc^{-1}e>. The dual form is the Lagrange dual of this finite QP.',
                 'Bound (4): choose N in S_0^perp with N_QQ=-Ydot_QQ of norm <=||Ydot||/gamma_Q (gamma_Q is the smallest singular value of the compression S_0^perp->Sym(Q), equal to the principal-angle constant defined above); insert into the dual form. For the gap-free version kill the Q_delta x Q_delta block instead; only pairs with w_p>=delta remain.',
                 'DR quotient: at a differentiable fixed point W* of T_theta, DT[H]=H iff Q D|W*|[H]=-H, which forces H to be supported on the negative eigenspace of W* (where D|W*|=-Id) and to lie in S^perp; so ker(Id-DT)=Sym(ker U_theta) cap S^perp, exactly the multiplier ambiguity N->N+Ndot of FND-C010. It is invisible to U_theta=W*_+, so the response of U_theta and of the margin is governed by the projection KKT system, whose theta->tau limit (U_theta/(theta-tau) along FND-C010) is the system above. Mixed-sign eigenpairs enter D|W*| with factors |w_i+w_j|/|w_i-w_j|<1, which tend to 1 only when an eigenvalue of W* tends to zero (small gap): this slows DR but does not enter the response operator.',
                 '(6) is the same computation with the constraint matrices moving: differentiate <A_i-barA,X>=0, Tr X=d and the stationarity identity Z=sum y_i(A_i-barA)+sI; the envelope comes from the Lagrangian L=<Z,X>-sum y_i<A_i-barA,X>-s(Tr X-d), with sum_i y_i=0 removing the barA motion.'],
    dependencies=[])

L_ENT = dict(
    id='WP04-L5-exact-entropic-curvature-and-eps-uniform-bound', status='proved',
    theorem=dict(model=MODEL + ' phi_eps(Y)=min_{Z in D_S}<Y,Z>+eps Tr Z log Z=max_{N in S^perp} s_eps(Y+N), s_eps(X)=-eps log Tr exp(-X/eps).',
                 quantifiers='Every eps>0, deterministic instance, fixed S, Ydot in Sym.',
                 assumptions=['None beyond RAD-C011 (D_S contains a PD point).'],
                 conclusion=("(1) Gibbs structure: Z_eps=exp(-X_eps/eps)/Tr exp(-X_eps/eps), where X_eps (Pi X_eps=Y) is the unique soft-min maximizer; Z_eps and X_eps commute. "
                             "(2) Exact curvature: -d^2phi_eps[Ydot]=min_{N in S_0^perp} sum_{i,j} kappa_ij (Ydot+N)_ij^2 in the eigenbasis of X_eps, with kappa_ij=(z_i-z_j)/(x_j-x_i) for x_i!=x_j and kappa_ii=z_i/eps (the logarithmic mean of z_i,z_j divided by eps). "
                             "(3) eps-uniform bound: for any split index r with eigenvalue gap g=x_{r+1}-x_r>0 such that S_0 cap Sym(Q_r)={0} with constant gamma_r (Q_r = bottom r eigenvectors), -d^2phi_eps[Ydot]<=z_max(1+1/gamma_r)^2(2/g+1/(e(x_{r+1}-x_1)))||Ydot||_F^2<=3 z_max(1+1/gamma_r)^2||Ydot||_F^2/g, independent of eps. "
                             "(4) The RAD-C012 generic bound lambda_max(Z_eps)/eps is recovered only by taking the trivial split; it is attained only when no admissible split has g>>eps. "
                             "(5) As eps->0 on a strictly complementary nondegenerate instance, kappa_pq->z_q/w_p, kappa_PP->0, kappa_QQ->infinity, and (2) converges to the unregularized dual form of WP04-L4(3).")),
    proof_steps=['Gibbs variational principle: min_{Z PSD,TrZ=1}<X,Z>+eps Tr Z log Z=s_eps(X), attained at the Gibbs state; Lagrange duality over Z in S gives phi_eps(Y)=max_{N in S^perp}s_eps(Y+N) (Slater: I/d).',
                 'Second variation of a minimum of <A,Z>+eps H(Z) over Z in the affine set {Z in S, TrZ=1}: d^2phi=<Ydot,Zdot> with eps Dlog_Z[Zdot] in -Ydot+S_0^perp, Zdot in S_0. For the quadratic q(x)=(eps/2)<x,Dlog x>: inf_{x in S_0} q(x)+<Ydot,x>=-(1/2)min_{n in S_0^perp}<Ydot+n,(eps Dlog)^{-1}(Ydot+n)>.',
                 '(Dlog_Z)^{-1}=Dexp at log Z has eigen-weights L(z_i,z_j)=(z_i-z_j)/(log z_i-log z_j) (z_i on the diagonal); log z_i=(c-x_i)/eps converts L/eps into (z_i-z_j)/(x_j-x_i). This gives (2).',
                 'Bound: pick N in S_0^perp with (Ydot+N)_{Q_rQ_r}=0, ||N||<=||Ydot||/gamma_r. Pairs (p,q) in P_r x Q_r: kappa_pq<=z_q/(x_p-x_q)<=z_max/g. Pairs in P_r x P_r: kappa<=max(z_p,z_p\')/eps<=z_1 e^{-(x_{r+1}-x_1)/eps}/eps<=z_max/(e(x_{r+1}-x_1)), using sup_eps e^{-a/eps}/eps=1/(ea).',
                 'Numerical check (entropy.json): formula (2) agrees with finite differences to 1e-6 relative for eps in {0.1,...,0.001}, d in {6,8,10,12}.'],
    dependencies=['RAD-C011', 'RAD-C012'])

L_INV = dict(
    id='WP04-L6-common-coordinate-identities', status='proved',
    theorem=dict(model=MODEL + ' Congruence-normalized margin tau_hat(v)=tau_tr(C^{-1/2}v)=tau_aff(C^{-1/2}v), C=(d/m)sum v_i v_i^T.',
                 quantifiers='Every instance at which the relevant optimizers are unique (a.s. for tau_tr, tau_aff by WP04-L2) and the margins are differentiable.',
                 assumptions=['C positive definite.'],
                 conclusion=("(1) grad_{v_i}tau_tr=-2 y_i X v_i (y centered, trace-gauge KKT), grad_{v_i}tau_aff=-2 y_i X v_i (affine KKT, Z=sum y_i A_i). "
                             "(2) sum_i (grad_{v_i}tau_tr) v_i^T=-2 tau_tr (Z-X/d); sum_i (grad_{v_i}tau_aff) v_i^T=-2 tau_aff Z. Hence D tau[v->(I+tM)v]=-2tau(<Z,M>-<X,M>/d) (trace) and =-2tau<Z,M> (affine): the response to any common coordinate change is exactly proportional to tau. In particular tau_tr is invariant to common scaling (M=I) and rotations (M antisymmetric). "
                             "(3) tau_hat is invariant under v->Av for every A in GL_d, so sum_j (grad_{v_j}tau_hat) v_j^T=0. At a whitened configuration (C=I): grad tau_hat=P_{V^perp} grad tau_tr, explicitly grad_{v_k}tau_hat=-2y_k X v_k+(2 d tau/m)(Z-X/d)v_k, where V={(M v_k)_k: M in R^{dxd}}. "
                             "(4) In g-units, for F=c_star d tau_tr: ||P_V grad_g F||^2=4F^2<Z-X/d,(mC)^{-1}(Z-X/d)><=16F^2(1+|tau|)^2/(m lambda_min(C)). "
                             "(5) Gauge conversion: if ||C-I||op=eps_C<=1/4 and |tau_tr|<=1/4 then |tau_hat-tau_tr|<=(eps_C+3eps_C+3eps_C^2)|tau_tr|<=5eps_C|tau_tr| (U-C009 composed with FND-C019).")),
    proof_steps=['(1) Danskin/envelope at a unique saddle point of the Lagrangian <Z,X>-sum y_i<A_i-barA,X>-s(Tr X-d) (trace) or lambda_min(X)+sum y_i(1-<A_i,X>) (affine); <dA_i,X>=2v_i^T X dv_i; centering removes dbarA.',
                 '(2) sum_i y_i v_i v_i^T=Z-(tau/d)I (trace, centered y) or Z (affine); complementarity (X-tau I)Z=0 gives XZ=tau Z. So -2X(Z-(tau/d)I)=-2tau(Z-X/d). Trace of the right side is -2tau(1-1)=0; antisymmetric M pairs to zero with symmetric matrices.',
                 '(3) C(Av)=A C A^T, and (ACA^T)^{-1/2}A v_i=O C^{-1/2}v_i with O=(ACA^T)^{-1/2}A C^{1/2} orthogonal; tau_tr is invariant under common orthogonal rotations (Xhat->O Xhat O^T). Differentiate at A=I+tM. For whitened frames sum_i u_i u_i^T=(m/d)I, so the trace-d slice is exactly the affine slice and tau_tr=tau_aff=tau_hat. Chain rule at C=I with d(C^{-1/2})=-dC/2: grad_{v_k}tau_hat=grad_{u_k}tau_tr-(d/m)G v_k, G=sum_k grad_k v_k^T=-2tau(Z-X/d); the projection onto V at C=I is h_k->(d/m)(sum_j h_j v_j^T)v_k.',
                 '(4) P_V h=(sum h_k g_k^T)(sum g_k g_k^T)^{-1} g in g-units; sum_k grad_{g_k}F g_k^T=c_star d G=-2F(Z-X/d); ||Z-X/d||_F<=||Z||_F+||X||_*/d<=1+1+2|tau|.',
                 '(5) U-C009 gives |tau_hat-tau_aff|<=eps_C|tau_aff| and FND-C019 gives |tau_aff-tau_tr|<=3eps_C|tau_tr|, so |tau_aff|<=(1+3eps_C)|tau_tr|.',
                 'Numerics (gradhess.json, 12 instances d=6..12): envelope gradient vs FD rel. err <=%.1e; matrix identity residual <=%.1e; common-direction derivative error <=%.1e; tau_hat gradient error <=%.1e; tau_hat invariance FD <=%.1e.' % (
                     IC['max_rel_err_envelope_gradient'], IC['max_abs_err_matrix_identity'], IC['max_abs_err_common_direction'], IC['max_abs_err_hat_gradient'], IC['max_abs_hat_invariance_fd'])],
    dependencies=['U-C009', 'FND-C019', 'WP04-L2'])

L_HESS = dict(
    id='WP04-L7-full-Hessian-formula', status='proved',
    theorem=dict(model=MODEL + ' Entropy-regularized trace margin phi_eps as a function of v (equivalently g).',
                 quantifiers='Every eps>0 and every instance (phi_eps is C^infinity in v wherever the m-1 contrasts are linearly independent).',
                 assumptions=['Linear independence of {A_i-barA} (a.s.).'],
                 conclusion=("grad_{v_i}phi_eps=-2 y_i X_eps v_i and, for a perturbation dv, d^2phi_eps[dv]=-2 sum_i y_i dv_i^T X_eps dv_i + max{ <D^2 s_eps(X_eps)[Xdot],Xdot> - 2<sum_i y_i dA_i, Xdot> : <A_i-barA,Xdot>=-<dA_i-dbarA,X_eps> for all i, Tr Xdot=0 }, "
                             "with dA_i=dv_i v_i^T+v_i dv_i^T and <D^2 s_eps[H],H>=-sum kappa_ij H_ij^2+(1/eps)<Z_eps,H>^2 (kappa as in WP04-L5). In g-units multiply by c_star d/d=c_star (F=c_star d phi, v=g/sqrt d). "
                             "The unregularized analogue on a nondegenerate strictly complementary stratum replaces the curvature by -2 sum_{P x Q}(z_q/w_p)Xdot_pq^2 and adds the constraint Xdot_QQ in R I_Q.")),
    proof_steps=['Envelope as in WP04-L6 with X_eps, y^eps (Z_eps=sum y_i(A_i-barA)+sI).',
                 'Differentiate the gradient: d^2phi=-sum_i[ydot_i<dA_i,X>+y_i<dA_i,Xdot>+2y_i dv_i^T X dv_i]. Primal feasibility and centering give sum ydot_i<dA_i,X>=-<sum ydot_i(A_i-barA),Xdot>; stationarity gives sum ydot_i(A_i-barA)=D^2 s[Xdot]-sum y_i dA_i-sdot I; Tr Xdot=0. Substitute; the resulting linear conditions are the optimality system of the stated concave maximization.'],
    dependencies=['WP04-L5', 'WP04-L6'])

# ---------------------------------------------------------------- answers
wt_short = [{k: r[k] for k in ['d', 'm', 'N', 'frac_strict_complementarity', 'rankZ_mean', 'rankW_mean', 'd_lambda_max_Z_median', 'd_froZ2_median', 'X_op_median',
                                'X_fro2_over_d_median', 'd_y2_median', 'd_y2_q90', 'sqrt_m_ymax_over_y2_median', 'm_ymax_median', 'lambda_min_K_median', 'lambda_min_K_min',
                                'gammaQ_median', 'gammaQ_min', 'gammaP_median', 'gammaP_min', 'C_minus_I_op_median', 'max_certificate_gap']} for r in WT]

A1 = dict(
    question_id='Q04.1', status='conditional_result',
    result_summary=("Canonical witnesses are defined (max-entropy dual, min-norm primal; entropy limit) and the dual witness is proved a.s. unique in both affine and trace gauges via the independent radial density. "
                    "Deterministic bounds valid for every optimizer, Pataki rank windows r/d in [0.293,0.707] (under strict complementarity), an anti-flatness lower bound and an l2 coefficient bound in terms of the inverse contrast Gram are proved. "
                    "The sharp diffuseness statements (d lambda_max(Z)=O(1), ||X||op=O(1), lambda_min(K)>=c, d||y||^2=O(1)) are NOT proved; numerics at d<=20 support them strongly (d lambda_max Z ~4.5, d||Z||_F^2 ~2.9, ||X||op ~5, d||y||^2 ~5-12 median, rank Z=ceil(d/2) or +1, gamma_Q,gamma_P ~0.21). "
                    "Sample-coefficient delocalization in l_infty FAILS at accessible d: sqrt(m)||y||_inf/||y||_2 grows from 2.4 (d=6) to 4.8 (d=20), faster than sqrt(2 log m); the outliers are short samples (r_i^2~0.3-0.5) and are a finite-d radial-extreme effect; direction coefficients y'_i=r_i^2 y_i should be used."),
    theorem=dict(model=MODEL, quantifiers='Deterministic statements for every instance; probabilistic statements for every d>=2, m=p/2-alpha d, fixed alpha.',
                 assumptions=['Conditional part: H_K lambda_min(K|1^perp)>=kappa_0>0 and H_Z d||Z||_F^2<=C_Z with probability 1-o(1) (open).'],
                 conclusion=("Proved: WP04-L1, WP04-L2, WP04-L3. Conditional: on H_K and H_Z, d||y||_2^2<=(C_Z+3)/kappa_0 for the unique dual. Unconditional crude version: by U-C012 (sigma_min(R)^2>=(p-m+1)/(2m), failure prob<=C m exp(-c d^{1/4})) and A_i-barA=(sqrt2/d)(Q_i-barQ), "
                             "lambda_min(K|1^perp)>=(p-m+1)/(m d^2), hence d||y||^2<=(d+3) m d^2/(p-m+1)=O(d^3), far from sharp. Gauge input: ||C-I||op<=2u with probability>=1-2exp(d log 9-m u^2/8) (FND-C021)."),
                 normalization='Trace gauge, v_i=g_i/sqrt(d); y centered coefficients of Z-(tau/d)I in A_i-barA.',
                 uniformity='Deterministic parts uniform; crude probabilistic part uniform over |alpha|<=A for m<=(1-eta)p.'),
    proof_steps=['See new_lemmas WP04-L1 (canonical selection), WP04-L2 (a.s. dual uniqueness from the radial density; the trace-gauge proof uses the Dinkelbach function Phi(theta,b) and its shift identity under b->b+mu 1), WP04-L3 (deterministic and rank bounds).',
                 'Selected vs every optimizer: (a),(c),(d) of WP04-L3 hold for every optimizer; rank upper bounds hold for extreme optimizers, hence for the a.s.-unique dual; the primal optimizer is unique on the event N_P (gamma_P>0), which held in all 276 certified instances (min gamma_P=%.3f).' % min(r['gammaP_min'] for r in WT),
                 'Every primal optimizer contains range(Z) in its tau-eigenspace (complementarity), so the dual witness determines the active eigenspace for all primal optimizers simultaneously.'],
    unproved_dependencies=['H_K: lambda_min of the m x m Gram of A_i-barA on 1^perp bounded below by a constant w.h.p. at m~p/2 (observed ~0.04-0.05; requires a smallest-singular-value theorem for fat matrices with independent rank-one-tensor rows, not supplied by U-C012).',
                           'H_Z: d lambda_max(Z) or d||Z||_F^2 bounded w.h.p. for the optimal dual (observed 4.5 and 2.9). The whole slice D_S contains near-rank-one points, so this must use optimality.',
                           'Strict complementarity and N_P/N_Q with quantitative constants w.h.p. (observed 100%, gamma ~0.2).',
                           'Primal ||X||op=O(1) w.h.p. (observed ~5, driven by short samples).'],
    error_bounds=[dict(quantity='||y||_2^2 (unique dual coefficients)', bound='<=[||Z||_F^2+(2|tau|+tau^2)/d]/lambda_min(K)', conditions='deterministic', critical_scale_consequence='O(1/d) under H_K,H_Z; O(d^2) unconditionally via U-C012'),
                  dict(quantity='rank Z / d', bound='in [1-2^{-1/2}, 2^{-1/2}]+O(1/d)', conditions='uniqueness + strict complementarity, m=p/2-alpha d', critical_scale_consequence='Dual witness has linear rank; numerically rank Z=ceil(d/2) or ceil(d/2)+1'),
                  dict(quantity='||Z-I/d||_F', bound='>=(1-tau)/||Y-I||_F', conditions='deterministic', critical_scale_consequence='with ||Y-I||_F^2~1.3d (numerics) gives ||Z-I/d||_F>~0.9/sqrt(d)'),
                  dict(quantity='||C-I||op', bound='P(>2u)<=2exp(d log 9-m u^2/8)', conditions='0<u<=1 (FND-C021)', critical_scale_consequence='O_P(d^{-1/2}); the gauge hypothesis eps<=1/4 needs d of order several hundred (observed ||C-I||op=0.86 at d=20)')],
    source_references=[dict(source_id_or_url='Rockafellar, Convex Analysis (1970)', locator='Theorems 23.4, 25.1, 25.5', use='a.e. differentiability of support functions and singleton superdifferentials'),
                       dict(source_id_or_url='G. Pataki, Math. Oper. Res. 23 (1998) 339-358', locator='Theorem 2.1 (rank of extreme matrices)', use='rank windows', version_checked='not re-fetched; standard statement'),
                       dict(source_id_or_url='U-C012', locator='statement', use='crude inverse-Gram bound')],
    counterexample=dict(target='naive l_infty delocalization of the sample coefficients at accessible d',
                        data='sqrt(m)||y||_inf/||y||_2 medians by d: ' + ', '.join('d=%d: %.2f' % (r['d'], r['sqrt_m_ymax_over_y2_median']) for r in WT),
                        note='Not an asymptotic disproof. Largest coefficients sit on samples with small r_i^2 (e.g. d=12 instance seed 932: r_i^2=0.33, m y_i=-51); since min_i r_i^2=1-O(sqrt(log d/d)), this is a slowly decaying finite-size effect.'),
    numerical_evidence=dict(protocol=NUMPROTO, table=wt_short),
    next_questions=['Prove H_K via a dist-to-span / negative-second-moment argument with an order-one (not 1/d^2) lower bound, e.g. using hypercontractivity on Sym_0 projections.',
                    'Prove d lambda_max(Z)=O(1) for the optimal dual using complementarity with a primal witness of O(1) spectrum.'])

A2 = dict(
    question_id='Q04.2', status='conditional_result',
    result_summary=("The KKT response is reduced exactly to complementary spectral blocks: Zdot_PP=0, Xdot_QQ=taudot I_Q, Zdot_pq=-(z_q/w_p)Xdot_pq, with the quotient given by a strictly convex QP whose only inverted maps are P_{S_0}|Sym(P) (needs N_P) and a Schur operator Sc on the complement (needs N_Q). "
                    "The curvature equals <e,Sc^{-1}e> and has a dual min-formula. The DR neutral directions are exactly Sym(ker U_theta) cap S^perp and never enter. "
                    "Numerically the formula matches finite differences (max rel. error %.1e at d=16) and the actual curvature is ~1.2/d per unit ||Ydot||_F^2, while the generic bound 2z_max/(w_min gamma_Q^2) is ~300-600 times too large. "
                    "Probabilistic lower bounds on gamma_Q, gamma_P, lambda_min(Sc) are open (observed ~0.21, 0.21, 0.7-1.3)." % max(r.get('qp_vs_fd_relerr_max', 0) for r in WT if r['d'] == 16)),
    theorem=L_KKT['theorem'],
    proof_steps=L_KKT['proof_steps'],
    unproved_dependencies=['w.h.p. lower bounds for gamma_Q, gamma_P and lambda_min(Sc) at critical m; strict complementarity w.h.p.'],
    error_bounds=[dict(quantity='-d^2 tau[Ydot] (fixed S)', bound='<=2(z_max/delta)(1+1/gamma_delta)^2||Ydot||_F^2 for any admissible delta; exact value <e,Sc^{-1}e>', conditions='N_P, N_Q at Q_delta', critical_scale_consequence='with z_max~4.5/d, delta~c/d and gamma~0.2: O(1)||Ydot||^2; observed median d|d^2tau|~1.2 so true curvature ~1.2||Ydot||^2/d'),
                  dict(quantity='||Wdot_PQ||_F^2', bound='<=(w_max/(2z_min))<e,Sc^{-1}e>', conditions='same', critical_scale_consequence='controlled by z_min, which is the small-gap quantity on the dual side'),
                  dict(quantity='taudot', bound='=<Ydot,Z>, |taudot|<=||Ydot||_F||Z-I/d||_F', conditions='Ydot traceless', critical_scale_consequence='first-order response is O(||Ydot||/sqrt d) under H_Z')],
    source_references=[dict(source_id_or_url='F. Alizadeh, J.-P. Haeberly, M. Overton, Math. Program. 77 (1997) 111-128', locator='definitions of primal/dual nondegeneracy; nonsingularity of the Jacobian under strict complementarity+nondegeneracy', use='block conditions N_P, N_Q', version_checked='not re-fetched'),
                       dict(source_id_or_url='https://doi.org/10.1137/070681235', locator='Chan and Sun, SIAM J. Optim. 19 (2008) 370-396, abstract and main equivalence theorem', use='primal+dual constraint nondegeneracy <=> strong regularity (no strict complementarity needed)', version_checked='Crossref record and abstract checked 2026-12-08'),
                       dict(source_id_or_url='RAD-C014', locator='statement', use='corrected and completed here')],
    counterexample=None,
    numerical_evidence=dict(protocol=NUMPROTO, qp_vs_fd=[{k: r.get(k) for k in ['d', 'qp_vs_fd_relerr_max', 'd_times_minus_d2tau_median', 'd_times_minus_d2tau_max', 'crude_bound_over_true_median', 'schur_lammin_median']} for r in WT if 'qp_vs_fd_relerr_max' in r]),
    next_questions=['Bound gamma_Q from below w.h.p. via a principal-angle estimate between a random S_0 and Sym(Q) for the data-dependent Q (needs a union bound over Q or a leave-out argument).'])

A3 = dict(
    question_id='Q04.3', status='conditional_result',
    result_summary=("Exact entropic curvature formula with divided-difference weights kappa_ij=(z_i-z_j)/(x_j-x_i) (verified to 1e-6) and an eps-uniform bound 3z_max(1+1/gamma_r)^2/g: the inverse-eps blowup of RAD-C012 occurs only when no admissible spectral split has gap g>>eps. "
                    "Small primal eigenvalues are NOT the dangerous events: across %d instances (d=6..16) corr(log curvature, log d w_min)=%.2f while corr(log curvature, log gamma_Q)=%.2f; large curvature comes from loss of constraint nondegeneracy. "
                    "Rank switching (strict-complementarity failure) is a hypersurface, but under primal+dual constraint nondegeneracy the KKT map is strongly regular (Chan-Sun), hence locally Lipschitz, so the distributional Hessian has no singular part there; only a jump of the a.e. Hessian. "
                    "Small-gap events have positive density: P(d w_min<0.5) ~0.1, P(d w_min<0.1) ~0.03, so E[w_min^{-1}]=infinity and any response bound with a 1/w_min factor is not in L^1; the gap-free bound (adaptive Q_delta) avoids this." % (sum(r['N'] for r in WT if 'qp_vs_fd_relerr_max' in r), S['corr_log_curvature_vs_log_d_wmin'], S['corr_log_curvature_vs_log_gammaQ'])),
    theorem=dict(model=L_ENT['theorem']['model'], quantifiers='Deterministic for every eps>0; stratified statement on the nondegenerate set.',
                 assumptions=['For the stratified statement: primal and dual constraint nondegeneracy at the (unique) KKT point; strict complementarity is NOT assumed.'],
                 conclusion=L_ENT['theorem']['conclusion'] + (" (6) Stratified/weak derivative: on the open set of data where N_P and N_Q hold (with Q the dual range, no strict complementarity), tau has a locally Lipschitz gradient, so its distributional Hessian equals the a.e. classical Hessian; across rank-switching hypersurfaces the Hessian jumps but carries no singular measure. A singular part can live only on the set where constraint nondegeneracy fails or the dual optimizer is non-unique (Lebesgue-null by WP04-L2)."),
                 normalization='Trace gauge; eps the entropy weight, critical accuracy needs d eps log d->0 (RAD-C011).'),
    proof_steps=L_ENT['proof_steps'] + ['Stratified statement: Chan-Sun (2008) show for linear SDP that primal and dual constraint nondegeneracy at a KKT point are equivalent to strong regularity; Robinson strong regularity yields a locally unique, locally Lipschitz KKT solution map. In the W-form, primal constraint nondegeneracy is P_{S_0}(T_P)=S_0 (T_P={H: H_QQ=0}, Q=ker W), i.e. N_Q, and dual constraint nondegeneracy is S_0+{H: H_PP=0}=Sym (P=ker Z), i.e. N_P. The gradient of tau in Y is Z (envelope), so it is Lipschitz; a W^{1,infinity}_loc gradient has an L^infinity_loc distributional derivative.',
                                         'Gap-free adaptive split (WP04-L4(4) and L5(3)): enlarging Q by the near-zero eigenvalues keeps the bound finite as long as the enlarged block stays within the Pataki window r(r+1)/2<=p-m+1 with a positive principal-angle constant.'],
    unproved_dependencies=['Probability that constraint nondegeneracy degenerates (gamma small) at critical precision; the L^4 tail of 1/gamma over the admissible rank window.',
                           'That the set where nondegeneracy fails has codimension >=2 in the data space (or carries no gradient jump) for the rank-one parametrization.'],
    error_bounds=[dict(quantity='-d^2phi_eps[Ydot]', bound='<=3 z_max(1+1/gamma_r)^2||Ydot||_F^2/g, uniformly in eps', conditions='split r with gap g and N_Q constant gamma_r', critical_scale_consequence='eps-free; the crude RAD-C012 bound lambda_max(Z)/eps>=d log d diverges at critical eps'),
                  dict(quantity='P(d w_min<s)', bound='empirically ~0.2 s for s<=0.5 (d=6..20)', conditions='numerical', critical_scale_consequence='positive density at 0: 1/w_min not integrable; use the gap-free bound')],
    source_references=[dict(source_id_or_url='https://doi.org/10.1137/070681235', locator='abstract; main theorem', use='strong regularity without strict complementarity', version_checked='Crossref record and abstract checked 2026-12-08'),
                       dict(source_id_or_url='RAD-C012', locator='statement', use='generic bound sharpened'), dict(source_id_or_url='RAD-C013', locator='checks', use='distributional Hessian caveat consistent with (6)')],
    counterexample=None,
    numerical_evidence=dict(protocol=NUMPROTO, entropy_checks=EC,
                            small_gap_frequencies=[{k: r[k] for k in ['d', 'P_d_wmin_lt_0p5', 'P_d_wmin_lt_0p1', 'd_wmin_median', 'd_zmin_median']} for r in WT],
                            correlations=dict(log_curvature_vs_log_d_wmin=S['corr_log_curvature_vs_log_d_wmin'], log_curvature_vs_log_gammaQ=S['corr_log_curvature_vs_log_gammaQ'])),
    next_questions=['Quantify P(gamma_Q<t) at criticality; is it polynomially small in t uniformly in d?'])

ht = HT
A4 = dict(
    question_id='Q04.4', status='numerical_evidence',
    result_summary=(("Full gradient and Hessian are derived (envelope gradient -2c_star sqrt(d) y_i X v_i in g-units; Hessian = block-diagonal direct term + concave max over the linearized KKT set, WP04-L7). "
                    "Chatterjee's Theorem 2.2 (Gaussian case: d_TV<=2sqrt5 kappa_1 kappa_2/sigma^2, g in C^2) needs ||Hess F||op small. Numerically it is O(1)-O(10) at d=6..12 (medians %s) and does not decrease; the bound proxy is %s. "
                    "The failing term is the single-sample (row) block: the top Hessian eigenvector puts 35-53%% (median) of its mass on one sample, which is a short vector (small r_i^2) with a large dual coefficient. "
                    "Its exact form is the self-response block -2c_star[y_i X + sqrt(d) (d y_i/d g_i) (X v_i)^T + y_i (dX/dg_i) v_i] for that row; its direct part 2c_star|y_i| ||X||op ~ 14/d decays, the self-response part dominates. "
                    "Row-block lower bounds to d=24 (top-|y| samples): medians d=8: %.1f, 12: %.1f, 16: %.1f, 20: %.1f, 24: %.1f, so a slow decay may set in only beyond d~20; resampling influence is ~1.3/d on average but max_i|Delta_i F|~0.45-0.77 and sum_i|Delta_i F|^3~0.3-0.7 do not clearly decay. "
                    "The route is not viable at accessible d; it needs an a priori truncation of radial extremes or a radial/angular split, and its asymptotic viability is open.") % tuple([', '.join('d=%d: %.1f' % (h['d'], h['hess_op_median']) for h in ht), ', '.join('d=%d: %.0f' % (h['d'], h['chatterjee_bound_with_sigma2_limit']) for h in ht)] + [r['row_block_op_max_median'] for r in IT])),
    theorem=dict(model=MODEL + ' F=c_star d tau_tr as a function of the md independent standard Gaussian coordinates g.',
                 quantifiers='Exact formulas: every instance on the nondegenerate stratum (or every eps>0 for phi_eps). Viability: numerical, d<=24.',
                 assumptions=['C^2 regularity for Chatterjee Thm 2.2: holds for phi_eps (eps>0) but not for tau itself (Hessian jumps across rank-switching hypersurfaces; WP04-L5(6)).'],
                 conclusion=('Exact: WP04-L7. Identification: ||Hess_g F||op >= max_i ||row block i||op and the row block of the sample with the largest |y_i| dominates. Rate statements: direct part <=2c_star max_i|y_i| ||X||op (observed m max|y|~2d, so ~14/d); '
                             'the self-response part has no proved bound; full-Hessian operator norms do not decay for d=6..12 and row-block norms decay at most slowly up to d=24 (see influence_table).'),
                 normalization='F=c_star d tau_tr, g-units (v=g/sqrt d).'),
    proof_steps=['Gradient: WP04-L6(1) with dv=dg/sqrt(d): grad_{g_i}F=c_star d (1/sqrt d)(-2 y_i X v_i).',
                 'Hessian: WP04-L7 (regularized) and its unregularized stratum version; Chatterjee Thm 2.2 requires g in C^2 (checked in arXiv:0705.1224v3, Section 2), so apply it to phi_eps and pay the value error eps log d of RAD-C011 plus a Kolmogorov smoothing step.',
                 'Lower bound mechanism: the operator norm is at least the norm of any principal d x d block; FD row blocks for the top-|y| samples are computed to d=24.',
                 'Single-sample sensitivity: rescaling the short sample (r^2=0.33) of the d=12 instance by 1.2 moves F from -0.717 to -0.098, and rotating it by 0.3 (in g-units) moves F by 0.49: one sample has O(1) influence at this d.'],
    unproved_dependencies=['Any bound showing E||Hess F||op^4->0 (or of a truncated/regularized version) at critical m.', 'Lower bound on Var F (only numerics: Var F ~0.07-0.33 at d=6..20, target 4/pi^2-1/4=0.155).'],
    error_bounds=[dict(quantity='||grad_g F||', bound='^2=4c_star^2 d sum_i y_i^2|X v_i|^2<=4c_star^2 ||X||op^2 max_i|v_i|^2 d||y||^2', conditions='deterministic', critical_scale_consequence='O(1) under H_K,H_Z and ||X||op=O(1); observed median ||grad F||^2~2.2 while Var F~0.15, so the Gaussian Poincare bound is loose by >10'),
                  dict(quantity='direct Hessian part', bound='2c_star max_i|y_i| ||X||op', conditions='exact block-diagonal piece', critical_scale_consequence='~14/d if m max|y|~2d persists'),
                  dict(quantity='Chatterjee TV bound', bound='2sqrt5 kappa_1 kappa_2/sigma^2', conditions='C^2 surrogate', critical_scale_consequence='numerically 500-2100 at d=6..12: not informative')],
    source_references=[dict(source_id_or_url='SRC_CHATTERJEE07', locator='arXiv:0705.1224v3, Theorem 2.2 (Section 2)', use='TV bound 2sqrt5 kappa_1 kappa_2/sigma^2 for C^2 functions of standard Gaussians; Gaussian covariance version with ||Sigma||^{3/2}', version_checked='v3 PDF text extracted 2026-12-08')],
    counterexample=None,
    numerical_evidence=dict(protocol=NUMPROTO, hessian_table=ht, influence_table=IT),
    next_questions=['Split F into radial and angular parts (RAD-C001) and apply second-order Poincare only to the angular Gaussian coordinates after conditioning on radii, or truncate radii to |r_i^2-1|<=C sqrt(log d/d).',
                    'Is max_i (single-sample influence) o(1) as d->infinity? Fit the d-dependence of the row-block norm beyond d=24.'])

A5 = dict(
    question_id='Q04.5', status='proved',
    result_summary=("Yes for the first-order collective sector. tau_hat is GL_d-invariant, so sum_j grad_{v_j}tau_hat v_j^T=0 exactly; for the trace margin itself the same contraction is exactly -2tau_tr(Z-X/d) (affine: -2tau_aff Z). "
                    "So the response of the margin to the sample covariance (the d^2 common-coordinate directions V) is multiplicatively small, and its share of the squared gradient norm is <=16F^2(1+|tau|)^2/(m lambda_min C)=O(F^2/d^2) (observed median share %.4f). "
                    "At a whitened point grad tau_hat=P_{V-perp} grad tau_tr. Conversion back: |tau_hat-tau_tr|<=5||C-I||op|tau_tr| when ||C-I||op<=1/4, |tau_tr|<=1/4, so c_star d(tau_hat-tau_tr)->0 in probability as soon as either margin is O_P(1/d) (tightness transfers both ways). "
                    "Consequence for U-C017: the covariance-only frame surrogate's +32/(9pi^2)d shift cannot come from a first-order response of the margin to C, because that response vanishes identically for tau_hat and along M=I for tau_tr." % IC['common_sector_share_of_grad_norm2_median']),
    theorem=L_INV['theorem'],
    proof_steps=L_INV['proof_steps'] + ['Effect in mean/variance expansions: in any Gaussian covariance/IBP identity for F, the component of grad F along V has squared norm <=16F^2(1+|tau|)^2/(m lambda_min(C)); with lambda_min(C)>=1/2 w.p.>=1-2exp(d log 9-m/128) this is <=32F^2(1+|tau|)^2/m, so it contributes O(E F^2/d^2) to E||grad F||^2 and, by Cauchy-Schwarz, O(d^{-1}) to the covariance-identity integrand E<grad F(g),grad F(g_t)> when the projection is taken at one endpoint. In the mean, the exactly invariant direction M=I gives sum_i<g_i,grad_{g_i}F>=0, so the radial Euler term vanishes identically.'],
    unproved_dependencies=[],
    error_bounds=[dict(quantity='||P_V grad_g F||^2', bound='<=16F^2(1+|tau|)^2/(m lambda_min(C))', conditions='uniqueness (a.s.), C PD', critical_scale_consequence='O(F^2/d^2) w.h.p.'),
                  dict(quantity='|tau_hat-tau_tr|', bound='<=5||C-I||op|tau_tr|', conditions='||C-I||op<=1/4, |tau_tr|<=1/4', critical_scale_consequence='d|tau_hat-tau_tr|=O_P(d^{-1/2}) times d|tau_tr|; event-level transfer as in RAD-C018')],
    source_references=[dict(source_id_or_url='U-C009', locator='statement', use='|tau_hat-tau_aff|<=eps|tau_aff|'), dict(source_id_or_url='FND-C019', locator='difference bound', use='|tau_aff-tau_tr|<=3eps|tau_tr|'), dict(source_id_or_url='FND-C021', locator='Wishart bound', use='lambda_min(C)>=1/2 w.h.p.')],
    counterexample=None,
    numerical_evidence=dict(protocol=NUMPROTO, identity_checks=IC, note='At d<=20, ||C-I||op~0.86-1.4, outside the regime of the relative gauge bound; tau_hat and tau_tr differ by O(1) relative amounts there, consistent with the bound being asymptotic only.'),
    next_questions=['Track the second-order collective term -2 taudot(Z-X/d)-2tau(Zdot-Xdot/d) in the Hessian along V; it is O(|tau|) times a response and should be negligible.'])

claim_updates = [
    dict(claim_id='RAD-C012', assessment='confirmed',
         reason='All displayed equations (stationarity, linearized response, Dlog integral, coefficient system up to the sign of the multiplier, both generic bounds) re-derived. The generic bounds are valid but are attained only on small-gap/degenerate events.',
         corrected_statement='Sharpened: -d^2phi_eps[Ydot]=min_{N in S_0^perp} sum kappa_ij(Ydot+N)_ij^2 with kappa_ij=(z_i-z_j)/(x_j-x_i), kappa_ii=z_i/eps (Gibbs eigenbasis), and -d^2phi_eps<=3z_max(1+1/gamma_r)^2||Ydot||^2/g uniformly in eps for any spectral split with gap g and nondegeneracy constant gamma_r (WP04-L5).'),
    dict(claim_id='RAD-C014', assessment='corrected',
         reason='Formulas verified (QP curvature vs FD to <=4e-3 at d=6, <=5e-6 at d=16). Corrections: (i) the needed nondegeneracy is primal+dual constraint nondegeneracy N_Q: S_0 cap Sym(Q)=0 and N_P: (S^perp+RI) cap Sym(P)=0; (ii) in X-variables the block condition is Xdot_QQ=taudot I_Q; (iii) the response is the unique solution of a strictly convex QP (Schur form <e,Sc^{-1}e>), with Wdot_PP carrying zero weight; (iv) for the trace gauge the envelope term is -sum_i y_i<Adot_i,X> with CENTERED y; (v) strict complementarity is not needed for local Lipschitz continuity: N_P+N_Q alone give strong regularity (Chan-Sun 2008).',
         corrected_statement='See WP04-L4: under strict complementarity, N_P and N_Q the block equations hold and -d^2tau[Ydot]=<e,Sc^{-1}e>=min{2 sum(z_q/w_p)(Ydot+N)_pq^2: N in S_0^perp,(Ydot+N)_QQ=0}; without strict complementarity, N_P+N_Q still yield a locally Lipschitz KKT map.'),
    dict(claim_id='ROOT_C07', assessment='not_checked',
         reason='Read for context only. Relevant observation: its cavity inverse Hessian M is the ridge analogue of Sc^{-1} here; numerically the unregularized quotient is well conditioned (lambda_min(Sc)~0.7-1.3) but single short-sample rows have O(1) influence at d<=24, so the row-wise fourth-order terms may not be small at accessible d.'),
    dict(claim_id='SRC_CHATTERJEE07', assessment='confirmed',
         reason='Theorem 2.2 of arXiv:0705.1224v3 checked: g in C^2, kappa_1=(E||grad g||^4)^{1/4}, kappa_2=(E||Hess g||op^4)^{1/4}; Gaussian case d_TV<=2sqrt5||Sigma||^{3/2} kappa_1 kappa_2/sigma^2. It does not apply to tau_tr directly (not C^2).'),
    dict(claim_id='FND-C019', assessment='confirmed',
         reason='Used in Q04.5. Note: the hypothesis ||C-I||op<=1/4 fails at all d<=20 tested (median 0.86 at d=20, about 4/sqrt d), so the gauge transfer is purely asymptotic (d of order several hundred).')]

remaining = ("Witness diffuseness (d lambda_max Z=O(1), ||X||op=O(1)), the inverse contrast-Gram lower bound H_K and quantitative constraint nondegeneracy (gamma_Q, gamma_P bounded below w.h.p.) remain unproved, although numerics at d<=20 are stable. "
             "The second-order Poincare route fails at accessible d because single short-sample rows carry O(1) Hessian mass and O(1) influence; making it work requires a radial truncation or a radial/angular split. "
             "No step here proves TARGET_MAIN or TARGET_MARGIN.")

ans = dict(agenda_format_version='1.0.0', report_id='WP04-witness_response-2026-12-08', agent_id='witness_response',
           work_package_ids=['WP04'], assigned_question_ids=['Q04.1', 'Q04.2', 'Q04.3', 'Q04.4', 'Q04.5'],
           answers=[A1, A2, A3, A4, A5], claim_updates=claim_updates,
           new_lemmas=[L_CANON, L_UNIQ, L_DET, L_KKT, L_ENT, L_INV, L_HESS], artifacts=artifacts,
           remaining_obstruction=remaining,
           recommended_next_questions=['Prove H_K (order-one smallest eigenvalue of the centered rank-one Gram at m~p/2).',
                                       'Prove w.h.p. lower bounds on the constraint-nondegeneracy constants gamma_Q, gamma_P over the Pataki rank window.',
                                       'Quantify single-sample influence max_i |F-F^{(i)}| as d->infinity and its dependence on r_i^2; decide whether radial truncation at |r^2-1|<=C sqrt(log d/d) suffices for Lindeberg or second-order Poincare.',
                                       'Use the exact invariance of tau_hat to build the Gaussian comparison in GL_d-quotient coordinates, testing U-Q008.'])
json.dump(ans, open(OUT, 'w'), indent=1)
print('written', OUT)
