# Lower (SAT) side at relative slack f_K = K d^(-1/14) L^(5/14): audited prose proof (worker A03)

Status vocabulary: **proved (prose)** = complete argument written here, using only the cited
results listed in Section 0. **cited** = an external theorem used as stated. **open** = not
established. Nothing in this file is Lean-formalized. The numerics are not proofs (none were run).

Notation is the same as in the governing handoff. d >= 1, L = log(e d) = 1 + log d, mu_d = d(d+1)/4,
D = d(d+1)/2. x_1, x_2, ... iid N(0, I_d) (the handoff's g_i).
W_i = (x_i x_i^T - I)/sqrt(d). Gamma_i iid standard Gaussian in Sym_d (Frobenius-orthonormal
coordinates). G_i = sqrt(2/d) Gamma_i, independent of X. lambda := 2/d.
F_Z(R,c;beta) = (1/(2n)) sum_i (c - <Z_i,R>)^2 + beta (lambda ||R||_F^2 + c^2).
Phi_Z(D;beta) = inf_{R in D, c in R} F_Z(R,c;beta). A_Z(R) = P_{1perp}(<Z_i,R>)_i.

Lower parameters (the Lean-friendly identity): beta > 0 with **beta^7 d = L**, i.e.
beta = d^(-1/7) L^(1/7); gamma = beta/(d L); comparison threshold t = beta; epsilon = 1/n.
Slack f = f_K(d) = K d^(-1/14) L^(5/14). Spectral box a = f/98, b = 2450/f,
D_d = R_d^(a,b) = {a I < R < b I, Tr R = d} (open), closure Dbar_d = {a I <= R <= b I, Tr R = d}.

## 0. Cited inputs (exact statements used)

* [KS-2.9] KS arXiv:2608.27372 Theorem 2.9, eq. (24), (27) (printed p.19). Non-asymptotic: for each
  fixed N, n, beta, gamma > 0, any nonempty bounded convex relatively open D, any theta-self-concordant
  barrier B >= 0 on D, constants C_KS, n0 depending only on K_feat; if n gamma >= n0 then
  P(|Phi_W(D,B;beta,gamma) - Phi_G(D,B;beta,gamma)| > C_KS Lambda_ref^2 [(n gamma)^(-1/2) +
  sqrt(dim V_D)(tau/lambda_Sigma + 1)/n] + t) <= C_KS Lambda_ref^2/(n t^2),
  Lambda_ref = 1 + beta^(-1)(1 + inf_D {lambda_Sigma ||theta||^2 + gamma B(theta)}).
* [KS-2.6] KS Proposition 2.6: for Gaussian x, W is (K_feat, tau_d)-regular with K_feat <= C_reg,
  tau_d <= C_reg d^(-1/2), C_reg absolute (tensorization constant 1, bounded 8th moments).
* [KS-2.8] KS Lemma 2.8: B_{a,b}(R) = -log det(R - aI) - log det(bI - R) + d log((1-a)(b-1)) is a
  nonnegative 2d-self-concordant barrier on R_d^(a,b) for any 0 < a < 1 < b, B_{a,b}(I) = 0,
  dim V_D = D - 1. (Re-checked: the nonnegativity is the tangent-line inequality at s = 1 for the
  convex phi(s) = -log(s-a) - log(b-s), summed over eigenvalues; the linear terms cancel because
  Tr R = d. Nothing depends on a, b being fixed.)
* [KS-2.11] KS Lemma 2.11, eq. (28): deterministic,
  0 <= Phi_Z(D,B;beta,gamma) - Phi_Z(D;beta) <= eps F_Z(theta_ref,b_ref;beta) + gamma B(theta_ref)
  + gamma theta log(1/eps).
* [KS-1.9] KS Theorem 1.9 (p.9), proved from Theorem 2.3 (p.14) via Lemma 2.2 (p.12). Audited in
  Section 6 below, where its failure probability is quantified.
* [MW-2.3] Misiakiewicz-Wen arXiv:2608.10184 Lemma 2.3 (Gordon min-max lower tail): for T a nonempty
  compact subset of the unit sphere of a Euclidean space E, Gamma_1..Gamma_N iid standard Gaussian in E,
  P(inf_{||z||=1} sup_{R in T} sum_i z_i <Gamma_i,R> <= w(T) - E||g_N|| - t) <= 2 exp(-t^2/4).
  (Proof read: Gordon comparison on nets with an extra scalar gamma_0, 2-Lipschitz concentration
  of sup_T <h,R> - ||g_N||, symmetry removal of gamma_0. No convexity of T needed.)
* [MW-3.2] convex separation: if K is compact convex and 0 is not in A(K) for a linear A, then some
  z has <z, A v> < 0 for all v in K (standard strict separation).
* Standard Gaussian facts: Gaussian Lipschitz concentration P(|F - EF| >= u) <= 2 exp(-u^2/2) for
  1-Lipschitz F; Gaussian Poincare Var F <= 1; Davidson-Szarek E||H||_op <= 2 sqrt(d) for a d x d iid
  N(0,1) matrix; Laurent-Massart: for a_k >= 0, P(sum a_k(g_k^2-1) >= 2||a||_2 sqrt(t) + 2||a||_inf t)
  <= e^-t and P(sum a_k(g_k^2-1) <= -2||a||_2 sqrt(t)) <= e^-t.

## 1. Quantitative Gaussian well-conditioned fit (FIT_G) -- proved (prose), audit passes with correction

**Lemma FIT_G.** Let 0 < f <= 1, s = f/16, kappa = (3+s)/s, n <= (1-f) mu_d. Suppose d >= 360000,
sqrt(d) >= 8, f d >= 72 and (d+1) sqrt(p_E) <= 2 where p_E := 4 e^(-d/2) (true for d >= d_E absolute).
Then with probability >= 1 - 2 exp(-f^2 d^2/1024) - 4 e^(-d/2) there is R_G in Sym_d with
Tr R_G = d, <G_i,R_G> = 0 for all i <= n, spec(R_G) subset [1/kappa, 25 kappa] subset [f/49, 1225/f],
and ||R_G||_F <= 25 sqrt(d).

Proof.
(a) Good event E for a standard Gaussian Z in Sym_d: ||Z||_op <= 3 sqrt d; |Tr Z| <= d;
||Z_+||_F >= d/4; d^2/4 <= ||Z||_F^2 <= 0.64 d^2.
 * Z =d (H + H^T)/2 with H iid N(0,1) (diagonal variance 1, off-diagonal variance 1/2, matching
   Frobenius-orthonormal coordinates), so ||Z||_op <= ||H||_op; Davidson-Szarek and 1-Lipschitz
   concentration give P(||H|| > 3 sqrt d) <= e^(-d/2).
 * Tr Z = <Z, I> ~ N(0, d): P(|Tr Z| > d) <= 2 e^(-d/2).
 * E||Z_+||_F^2 = D/2 = mu_d exactly (Z =d -Z and ||Z_+||^2 + ||Z_-||^2 = ||Z||^2). Z -> ||Z_+||_F is
   1-Lipschitz (projection onto the PSD cone is nonexpansive), so Var <= 1 and
   E||Z_+||_F >= sqrt(mu_d - 1) >= d/2 for d >= 4; hence P(||Z_+|| < d/4) <= e^(-d^2/32).
 * ||Z||_F^2 ~ chi^2_D: Laurent-Massart gives failure <= e^(-d^2/40) + e^(-d^2/200) for d >= 50.
 Total P(E^c) <= 3e^(-d/2) + e^(-d^2/32) + e^(-d^2/40) + e^(-d^2/200) <= 4 e^(-d/2) = p_E for d >= 50.
(b) On E define Q_s = Z_+ + s sqrt(d) I and P_s = Q_s/||Q_s||_F. Then:
 (i) spec(Q_s) subset [s sqrt d, (3+s) sqrt d], so lambda_max(P_s) <= kappa lambda_min(P_s).
 (ii) Tr Z_+ = (Tr Z + ||Z||_*)/2 >= (||Z||_F^2/||Z||_op - d)/2 >= (d^(3/2)/12 - d)/2 >= d^(3/2)/25.
   The last step is equivalent to sqrt(d) >= 600, i.e. d >= 360000 (precision added to the source's
   "large d"; harmless). ||Q_s||_F <= ||Z_+||_F + s d <= 0.8 d + 0.2 d = d. Hence Tr P_s >= sqrt(d)/25.
 (iii) <Z, Q_s> = ||Z_+||^2 + s sqrt(d) Tr Z >= a^2 - c with a = ||Z_+||_F, c = s d^(3/2), and
   ||Q_s||_F <= a + b with b = s d. The identity (a^2-c)/(a+b) = a - b + (b^2-c)/(a+b) >= a - b - c/a
   gives <Z,P_s> >= ||Z_+||_F - s d - 4 s sqrt(d) (using a >= d/4).
 Let T = {R : R >= 0, lambda_max(R) <= kappa lambda_min(R), ||R||_F = 1, Tr R >= sqrt(d)/25}:
 nonempty (I/sqrt d in T), compact, in the unit sphere. P_s in T on E.
(c) Width. With the measurable selection v(Z) = P_s on E and I/sqrt(d) on E^c,
 w(T) >= E<Z, v(Z)> >= E||Z_+|| - s d - 4 s sqrt d - d sqrt(p_E) - sqrt(p_E)
 (Cauchy-Schwarz: E[||Z_+|| 1_{E^c}] <= sqrt(D) sqrt(p_E) <= d sqrt(p_E); <Z,I/sqrt d> ~ N(0,1)).
 Hence **w(T) >= (1/2 - s) d - 4 s sqrt(d) - 2**. This is the audited corrected width; the earlier
 "(1/2 - s)d - 3" dropped -4 s sqrt(d) and is wrong as written.
(d) Gordon margin. E||g_n|| <= sqrt(n) <= sqrt((1-f) mu_d) <= (1 - f/2)(d/2 + 1/4) <= d/2 - f d/4 + 1/4.
 So w(T) - E||g_n|| >= 3 f d/16 - f sqrt(d)/4 - 9/4 >= f d/8, because f d/32 >= f sqrt(d)/4 (sqrt d >= 8)
 and f d/32 >= 9/4 (f d >= 72). Apply [MW-2.3] with N = n, t = f d/16:
 inf_{||z||=1} sup_{R in T} sum_i z_i <Gamma_i,R> >= f d/16 > 0 except with probability
 2 exp(-f^2 d^2/1024).
(e) Separation. Every R in T has spectrum in [1/(kappa sqrt d), kappa/sqrt d] (||R||_F = 1 forces
 lambda_min <= 1/sqrt d <= lambda_max). Let B' = {(1/(kappa sqrt d)) I <= R <= (kappa/sqrt d) I,
 Tr R >= sqrt(d)/25, ||R||_F <= 1}: compact, convex, T subset B'. If 0 were not in
 {(<Gamma_i,R>)_i : R in B'}, [MW-3.2] would give z with sum z_i <Gamma_i,R> < 0 on B', hence on T,
 contradicting (d) (normalize z). So some R in B' has <Gamma_i,R> = 0 for all i.
(f) R_G = d R/Tr R. Tr R in [sqrt(d)/25, sqrt(d)] (Tr R <= sqrt(d) ||R||_F). Then
 lambda_min(R_G) >= d/(kappa sqrt d sqrt d) = 1/kappa >= f/49 (kappa = 1 + 48/f <= 49/f for f <= 1),
 lambda_max(R_G) <= 25 kappa <= 1225/f, ||R_G||_F <= d/(sqrt(d)/25) = 25 sqrt d, and
 <G_i,R_G> = sqrt(2/d)(d/Tr R)<Gamma_i,R> = 0. QED.

Consequence used below: R_G lies in the OPEN box D_d (f/49 > f/98 and 1225/f < 2450/f), and
F_G(R_G, 0; beta) = beta lambda ||R_G||_F^2 <= beta (2/d)(625 d) = 1250 beta.

## 2. Moving spectral box (SAT_BOX) -- proved (prose)

For each d separately, [KS-2.9] is applied with N = D, the sample size n = n(d), the domain D_d
(bounded, convex, relatively open in {Tr R = d}), barrier B_{a,b} with theta = 2d ([KS-2.8], valid for
the d-dependent a = f/98 < 1 < b = 2450/f because f < 98). The constants C_KS, n0 depend only on K_feat
(absolute here by [KS-2.6]); no constant depends on D. The only domain inputs are:
* Lambda_ref <= 1 + beta^(-1)(1 + lambda ||I||_F^2 + gamma B(I)) = 1 + 3/beta <= 4/beta (beta <= 1), using
  I in D_d, lambda ||I||_F^2 = 2, B_{a,b}(I) = 0.
* sqrt(dim V_D)(tau/lambda + 1)/n <= (d/sqrt 2)(C_reg d^(1/2)/2 + 1)/n <= C' d^(-1/2) for n >= d^2/8.
* anchor (I, 0): E F_Z(I,0;beta) = (1/2) Var<Z,I> + beta lambda d = 1 + 2 beta <= 3 for Z = W, G
  (Var <W,I> = Var(||x||^2)/d = 2).
The printed fixed-endpoint Corollary 2.13 is NOT used; only the finite-parameter Theorem 2.9 and the
deterministic Lemma 2.11.

## 3. Approximate actual fit -- proved (prose)

Assume d >= d_1 and d^2/8 <= n <= (1-f) mu_d (so 2 <= n <= d^2/2 and log n <= 2L).
**Value bound.** On the event
 E_cmp := {|Phi_W(D,B;beta,gamma) - Phi_G(D,B;beta,gamma)| <= C_KS (16/beta^2)[(n gamma)^(-1/2) + C' d^(-1/2)] + beta},
 E_anc := {eps F_G(I,0;beta) <= beta}, E_G := event of Lemma FIT_G,
 Phi_W(D_d;beta) <= Phi_W(D,B;beta,gamma)                         (B >= 0)
 <= Phi_G(D,B;beta,gamma) + [comparison error]                     (E_cmp)
 <= Phi_G(D_d;beta) + eps F_G(I,0;beta) + gamma*2d*log n + [err]   ([KS-2.11], B(I)=0)
 <= 1250 beta + beta + 4 beta + [err]                               (E_G, E_anc, gamma 2d log n = 2 beta log n / L <= 4 beta).
With n gamma = n beta/(d L) >= d beta/(8L): (n gamma)^(-1/2) <= sqrt(8) (L/(d beta))^(1/2), and
beta^(-2)(L/(d beta))^(1/2) = beta^(-5/2) (L/d)^(1/2) = beta exactly under beta^7 d = L. Also
beta^(-2) d^(-1/2) = d^(-3/14) L^(-2/7) <= beta for all d >= 1 (ratio d^(-1/14) L^(-3/7) <= 1).
So **Phi_W(D_d;beta) <= C1 beta** with C1 := 1256 + 16 C_KS (sqrt 8 + C') (absolute).
Note only F_G enters the anchor term on this side (F_W is not needed), and the condition
n gamma >= n0 holds once d beta/(8L) = d^(6/7) L^(-6/7)/8 >= n0.

Failure: P(E_cmp^c) <= C_KS (16/beta^2)/(n beta^2) <= 128 C_KS beta^(-4) d^(-2) = 128 C_KS d^(-10/7) L^(-4/7);
P(E_anc^c) <= E F_G/(n beta) <= 3/(n beta) <= 24 d^(-13/7) L^(-1/7) (Markov);
P(E_G^c) <= 2 exp(-f^2 d^2/1024) + 4 e^(-d/2).

**Minimizer.** For beta > 0, F_W(.,.;beta) is continuous and strongly convex on Dbar_d x R (compact x
line, coercive in c), so it has a unique minimizer (Rhat, chat), and Phi_W(D_d;beta) = min over
Dbar_d x R (D_d is the relative interior of the convex set Dbar_d, F continuous). The minimizer is a
continuous, hence Borel, function of (x_1..x_n) (Berge maximum theorem with unique argmin).
a I <= Rhat <= b I. Let r_i = <W_i,Rhat> - chat. Then (1/(2n)) ||r||_2^2 <= Phi_W(D_d;beta), so
on E_obj := {Phi_W(D_d;beta) <= C1 beta}: ||r||_2 <= sqrt(2 n C1 beta) <= d sqrt(C1 beta).

## 4. Leave-one-out sup-norm bound (LOO_RESIDUAL) with correct conditioning -- proved (prose)

For each i define F^(i)(R,c) = (1/(2n)) sum_{j != i}(c - <W_j,R>)^2 + beta(lambda||R||_F^2 + c^2)
(same 1/(2n) normalization), minimized over the SAME set Dbar_d x R; unique minimizer (R^(i), c^(i)),
a Borel function of (x_j)_{j != i}, hence measurable w.r.t. F^(i) := sigma(x_j : j != i).

(L1) Deterministic: Phi^(i) := min F^(i) <= Phi_W(D_d;beta) (pointwise F^(i) <= F_W). On E_obj:
 beta lambda ||R^(i)||_F^2 <= C1 beta => ||R^(i)||_F^2 <= C1 d/2; beta (c^(i))^2 <= C1 beta => |c^(i)| <= sqrt(C1);
 and ||R^(i)||_op <= b = 2450/f always. This holds for ALL i simultaneously on the single event E_obj.
(L2) Deterministic LOO comparison (no convexity needed): with l_i(u) = (1/(2n))(c - <W_i,R>)^2,
 F = F^(i) + l_i, F(uhat) <= F(u^(i)) and F^(i)(u^(i)) <= F^(i)(uhat) add to l_i(uhat) <= l_i(u^(i)), i.e.
 |r_i| <= |<W_i,R^(i)> - c^(i)|.
(L3) Concentration on a row-independent measurable event. Let N_i := {||R^(i)||_F^2 <= C1 d/2} in F^(i).
 Conditionally on F^(i), x_i ~ N(0,I_d) is independent; with A = R^(i) (Tr A = d),
 sqrt(d) <W_i,A> = x_i^T A x_i - Tr A =d sum_k lambda_k(A)(g_k^2 - 1). Splitting lambda into positive and
 negative parts in Laurent-Massart: P(|sum lambda_k(g_k^2-1)| >= 4||lambda||_2 sqrt(t) + 4||lambda||_inf t) <= 4 e^-t.
 Take t = 12 L. On N_i: |<W_i,R^(i)>| <= 4 sqrt(6 C1 L) + 117600 L/(f sqrt d) except with conditional
 probability <= 4 (ed)^(-12). Since f sqrt(d) = K d^(3/7) L^(5/14) >= sqrt(L) for K >= 1 and all d >= 1,
 the bound is <= C_HW sqrt(L), C_HW := 4 sqrt(6 C1) + 117600. Hence
 P(N_i and |<W_i,R^(i)>| > C_HW sqrt L) <= 4 (ed)^(-12), and a union bound over i <= n <= d^2 gives
 P(Bad_HW) <= 4 d^(-10), where Bad_HW := union_i (N_i and {|<W_i,R^(i)>| > C_HW sqrt L}).
(L4) Assembly. On E_obj \ Bad_HW: every N_i holds (L1), so |<W_i,R^(i)>| <= C_HW sqrt L for all i, and by
 (L2) ||r||_inf <= C_HW sqrt L + sqrt(C1) <= C_r sqrt L, C_r := C_HW + sqrt(C1).
 The full-objective failure P(E_obj^c) is added ONCE, outside the union bound:
 P(E_obj^c or Bad_HW) <= P(E_obj^c) + 4 d^(-10).
(L5) Centered residual y := -A_W Rhat = -P_{1perp} r (P_{1perp} kills chat 1). ||y||_2 <= ||r||_2 <= d sqrt(C1 beta);
 ||y||_inf <= ||r||_inf + |mean r| <= 2 C_r sqrt L. y in Range(A_W) (y = A_W(-Rhat)).

## 5. Exactification and rescaling (no traceless assumption) -- proved (prose)

On the event E_T of [KS-1.9] at this (n, d) (Section 6), there is a symmetric Delta with A_W Delta = y and
 ||Delta||_op <= C_T(||y||_2/d + (log d)^4 ||y||_inf/sqrt d) <= C_T sqrt(C1) sqrt(beta) + 2 C_T C_r L^(9/2) d^(-1/2) =: e_d.
(log d <= L.) Note sqrt(beta) = d^(-1/14) L^(1/14).
Condition (P): e_d <= f/196. It holds when K >= 392 C_T sqrt(C1) (since L^(1/14) <= L^(5/14)) and
2 C_T C_r L^(9/2) d^(-1/2) <= f/392, which holds for d >= d_2(K) because L^(9/2 - 5/14) d^(-1/2 + 1/14) -> 0.
Then:
* Positivity: R := Rhat + Delta >= (a - ||Delta||_op) I >= (f/196) I > 0.
* Common measurements: A_W R = A_W Rhat + y = 0, so <W_i,R> = t0 for all i (centeredMap kernel = constants),
  i.e. x_i^T R x_i = Tr R + sqrt(d) t0 =: c_d for all i.
* Positive level: x_1 != 0 almost surely, so c_d = x_1^T R x_1 >= (f/196)||x_1||^2 > 0.
* Fit: S := R/c_d is PSD (positive definite) with x_i^T S x_i = 1 for all i.
No claim Tr R = d is made. Optional, also proved: |Tr Delta| <= d ||Delta||_op <= d f/196, so
R' = d R/Tr R has spectrum in [(f/196)/(1+f/196), (2450/f + f/196)/(1 - f/196)] subset [f/197, 2463/f]
for f <= 1/2. Only this normalized statement (derived from the trace bound) may be used if spectral bounds of
a trace-d fit are wanted.

## 6. Audit of KS Theorem 1.9 / 2.3 and a quantified p_T -- proved (prose), modulo the cited tools

Chain: Thm 1.9 <= Lemma 2.2 (finite-dim LP duality, deterministic) + Thm 2.3. Thm 2.3 <= deterministic
shelling (Sec. 3.2) on the intersection of the events of Prop 3.1, Prop 3.3 (deterministic on Prop 3.1's
event once C(log d)^(3/2)/sqrt d <= 1/2) and Prop 3.4. Prop 3.4 (Sec. 3.5) <= Prop 2.4 (Sec. 3.3, a
probability bound for FIXED vectors, no exceptional event), Lemma 3.10 (deterministic covering),
Lemma 3.12 (deterministic on Prop 3.1 (45) in dimension p), Cor 3.13, Lemma 3.14 (conditional bound,
no exceptional event), and the net union bound. Lemma 3.9 / Sec. 3.4 is motivation only and not used.
I read Sections 3.1-3.5 and Lemma 2.2 line by line; I found no error. Checked points: Lemma 3.5 (scalar
anti-concentration and the Fourier integral via Kolmogorov-Rogozin), Lemma 3.8 (Brascamp-Lieb with
c_i = r_i^2, r_i <= s <= s0), Prop 2.4 (Sigma^(-1/2) normalization is a contraction; Gaussian noise
removal by Markov needs eta >= sqrt(2) s), Lemma 3.10 (covering ratio is gamma-free), Lemma 3.12 (count
#{i : ||P_H z_i||^2 <= dim H/2} <= 4 Lambda^2/dim H, deterministic, uniform in H), Lemma 3.14 (columns
j in I_l use x_ij, i not in I, independent of F^I_{l-1}), measurability of H_r, G_r for r < l in
F^I_{l-1}, and the choice order L(alpha), eps(alpha) -> K0 -> gamma -> K (no circularity; C0 enters
only through exp(o(d^2)) entropy).

Exceptional events (every "1 - o(1)" in KS Sec. 3), Gaussian x, n <= 0.3 d^2 (pad to n' = d^2 extra iid
samples: all events are monotone under adding samples, as KS note in Prop 3.1):
 (A1) Prop 3.1 (44) Q_I part: ALPT (46) first term exp(-c sqrt(m) log(e n'/(m sqrt(m/D)))) <= e^(-c sqrt d)
      with m = ceil(5K d log d); second term 2 P(max_i | ||w_i||^2/D - 1| >= theta_d) with
      theta_d = C(t_d + 1/d), t_d = log d/sqrt d. For Gaussian x, |E||x|| - sqrt d| <= 1 and
      ||x|| is 1-Lipschitz, so this is <= 2 * 2 n' exp(-(log d - 1)^2/2) <= 4 d^2 exp(-(log d - 1)^2/2).
 (A2) Prop 3.1 (44) X_I part: sum_{|I| <= m} 2 exp(-c C1^2 d log^2 d) <= 2 exp(-d log^2 d) for C1 large.
 (A3) Prop 3.1 (45): (46) with m = D, theta = 1/2: e^(-c d) + 4 n' e^(-c d).
 (B)  Prop 3.1 (45) in dimension p_l, l = 2..L (for Lemma 3.12 / Cor 3.13): <= L C d^2 e^(-c d).
 (C)  Cor 3.13 max_i ||u_{i,l}||^2 <= C d and Prop 3.4 (ii) max_i ||x_i||^2 <= 2d: <= (L+1) d^2 e^(-d/8).
 (D)  Net union bound in Prop 3.4: with L = 6, eps = 1/5 ((1-eps)(1-1/L)/2 = 1/3 > 0.3),
      P(E_bad and G_o) <= exp(C d log^2 d) (C/gamma)^(n) (C gamma)^((1-eps) D_L)
      <= exp(d^2 [0.63 log C + 0.03 log gamma] + C d log^2 d) <= exp(-d^2/2) after fixing gamma small.
**Result.** There are absolute C, c, d_T such that for d >= d_T and every n <= 0.3 d^2,
 **p_T(n,d) := P(E_T^c) <= 4 d^2 exp(-(log d - 1)^2/2) + C exp(-c sqrt d).**
In particular p_T(n,d) <= C_A d^(-A) for every A > 0, uniformly in n <= 0.3 d^2, and the constant C_T of
Theorem 1.9 is absolute (fixed by alpha-range n <= 0.3 d^2 and Gaussian K_x). Uniformity in n: Theorem 2.3
for n samples implies it for n'' <= n (zero padding of lambda; I(lambda) unchanged), and Theorem 1.9's
deduction uses only lambda in 1perp_{n''}, which pads into 1perp_n.
Remark (proved by the same lines): theta_d may be taken C (log d)^(3/2)/sqrt(d) in (A1) without changing
(44), improving the first term to 4 d^2 exp(-c (log d)^3).
Status caveat: the rate inherits (i) the ALPT [ALPTJ11, Thm 3.2] estimate exactly as transcribed in KS
(46) (I did not open ALPTJ11), (ii) Kolmogorov-Rogozin/Esseen (52), Brascamp-Lieb, Urysohn, and the
Vershynin facts cited in KS. KS is an unrefereed preprint. Constants c, C, d_T are not numerically explicit.

## 7. Theorem (lower side) -- proved (prose), conditional only on the cited inputs of Section 0 / 6

**Theorem LOWER.** There are absolute constants K_* >= 1 and, for each K >= K_*, d_0(K), such that for
d >= d_0(K), f = K d^(-1/14) L^(5/14), and every integer n with d^2/8 <= n <= (1-f) mu_d:
 P(no PSD S with x_i^T S x_i = 1 for all i <= n)
 <= 128 C_KS d^(-10/7) L^(-4/7) + 24 d^(-13/7) L^(-1/7) + 4 d^(-10) + 2 exp(-f^2 d^2/1024) + 4 e^(-d/2)
    + 4 d^2 exp(-(log d - 1)^2/2) + C exp(-c sqrt d)
 <= C'' d^(-10/7) L^(-4/7).
Here K_* = max(1, 392 C_T sqrt(C1)). d_0(K) collects: d >= 360000, sqrt d >= 8, f d >= 72, f <= 1/2,
d beta/(8L) >= n0, (1-f) mu_d >= d^2/8, d >= d_T, d >= d_E, and Condition (P)'s second part.
Proof: on E_cmp and E_anc and E_G and (E_obj \ Bad_HW) and E_T (E_obj contains the first three), Sections 3-5
produce a fit. Union bound over the listed complements; x_1 = 0 has probability 0.
Since m_-(d) = floor((1-f) mu_d) >= d^2/8 eventually, P(fit at m_-) -> 1, and by sample monotonicity
(fitProb antitone in n) every sequence with n(d) <= (1-f) mu_d eventually also has P(fit) -> 1.

**Answer to the assignment.** Yes: the lower (SAT) side holds with f_K = K d^(-1/14) L^(5/14), lower
parameters beta^7 d = L, gamma = beta/(d L), h = beta, for every K >= K_*. The positivity requirement
only needs f >= C d^(-1/14) L^(1/14), so the L^(5/14) required by the upper side is more than enough.
The SAT failure rate is explicit: O(d^(-10/7) L^(-4/7)); p_T is no longer an unquantified o(1) but is
<= 4 d^2 exp(-(log d - 1)^2/2) + C e^(-c sqrt d), subject to the Section 6 caveat.

Corrections recorded against the handoff: (1) width (1/2 - s)d - 4 s sqrt d - 2 confirmed (the -3 version
is wrong); (2) the trace floor Tr P_s >= sqrt(d)/25 needs d >= 360000 explicitly; (3) on the lower side only
F_G (not F_W) enters the anchor Markov term, so 3/(n beta) suffices (6/(n beta) is also valid); (4) the
handoff's "p_T unquantified" is superseded by Section 6 (inherited-tool caveat retained).

## 8. Interface for Lean workers A05 / A07 (specification, not compiled)

Names follow tighter/exactification.lean and tighter/residuals.lean (A07) and tighter/parameters.lean
(A05). All analytic inputs must enter as explicit named Prop hypotheses in a *_conditional.lean file.

### A05 scalar obligations (all with beta > 0, d >= 1, L >= 1, beta^7 * d = L; n real, d^2/8 <= n)
 S1 beta^(-5/2) * (L/d)^(1/2) = beta                     (feature term balance; = lower_balance_first)
 S2 beta^(-2) * d^(-1/2) <= beta                         (ratio d^(-1/14) L^(-3/7) <= 1)
 S3 beta^(-4)/n <= 8 * d^(-10/7) * L^(-4/7)              (comparison failure)
 S4 1/(n*beta) <= 8 * d^(-13/7) * L^(-1/7)               (anchor failure)
 S5 2*d*gamma*log n <= 4*beta when gamma = beta/(d*L) and log n <= 2L
 S6 n*gamma >= d^(6/7) * L^(-6/7)/8 -> infinity
 S7 sqrt beta = d^(-1/14) * L^(1/14) <= f/K, f = K d^(-1/14) L^(5/14)
 S8 eventually: L^(9/2) * d^(-1/2) <= f/C for each fixed C>0; f*d >= 72; f <= 1/2; f*sqrt d >= sqrt L (K>=1)
 S9 tendsto: 4 d^2 exp(-(log d - 1)^2/2) -> 0, d^2 * d^(-12) <= d^(-10), 2 exp(-f^2 d^2/1024) -> 0
 S10 floor((1-f) mu_d) >= d^2/8 eventually; mu_d = d(d+1)/4.

### A07 deterministic theorems (proved by elementary algebra; exact Lean-shaped statements)
```lean
-- already present (A07): hasEllipsoidFit_of_exactified, hasEllipsoidFit_of_centered_zero,
-- centeredMap_eq_zero_iff, neg_centeredMap_mem_range, phiObjLOO_le, residual_* lemmas.

/-- LOO comparison (Section 4, L2); no convexity. -/
theorem loo_term_le {n d : ℕ} (Z : Fin n → Mat d) (β : ℝ) (k : Fin n) (S : Set (Mat d × ℝ))
    {u u' : Mat d × ℝ} (hu : u ∈ S) (hu' : u' ∈ S)
    (hmin : ∀ v ∈ S, phiObj Z β u.1 u.2 ≤ phiObj Z β v.1 v.2)
    (hmin' : ∀ v ∈ S, phiObjLOO Z β k u'.1 u'.2 ≤ phiObjLOO Z β k v.1 v.2) :
    (u.2 - frobInner (Z k) u.1) ^ 2 ≤ (u'.2 - frobInner (Z k) u'.1) ^ 2

/-- KS Theorem 1.9 event, as a Prop on a feature family (hypothesis, NOT an axiom). -/
def ExactifierBound {n d : ℕ} (C L : ℝ) (Z : Fin n → Mat d) : Prop :=
  ∀ y ∈ LinearMap.range (centeredMap Z), ∃ Δ : Mat d, Δ.IsHermitian ∧ centeredMap Z Δ = y ∧
    QFBound Δ (C * (Real.sqrt (∑ i, y i ^ 2) / d + L ^ 4 * (⨆ i, |y i|) / Real.sqrt d))

/-- Deterministic SAT assembly (Section 5). -/
theorem hasEllipsoidFit_of_residual_bounds (hd : 0 < d) {v : Fin m → Fin d → ℝ} {R : Mat d}
    {a C L B2 Binf : ℝ} (hR : LoewnerLB R a) (hv : ∀ i, v i ≠ 0)
    (hex : ExactifierBound C L (features v))
    (h2 : Real.sqrt (∑ i, (centeredMap (features v) R i) ^ 2) ≤ B2)
    (hinf : ∀ i, |centeredMap (features v) R i| ≤ Binf)
    (hsmall : C * (B2 / d + L ^ 4 * Binf / Real.sqrt d) < a) : HasEllipsoidFit v
```
### A07 probabilistic interface (conditional module; each analytic input a named hypothesis)
```lean
/-- Lower side, conditional form. -/
theorem lower_tendsto_one_conditional
    (n : ℕ → ℕ) (f : ℕ → ℝ) (K : ℝ) (hf : ∀ d, f d = slack K d (logScale d))
    (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - f d) * ((d:ℝ) * (d + 1) / 4))
    -- named analytic inputs (to be discharged later):
    (hFitG : FitGaussianWitness)        -- Lemma FIT_G (Section 1) as a probability inequality
    (hComp : KSComparisonBox)           -- KS Thm 2.9 + Lemma 2.11 on the box (Section 2-3)
    (hHW   : GaussianHansonWrightLM)    -- Laurent-Massart two-sided chaos tail (Section 4)
    (hExact : ∃ C pT, Tendsto pT atTop (𝓝 0) ∧ ∀ᶠ d in atTop, ∀ N ≤ 3 * d ^ 2 / 10,
        stdGaussianSample d N {v | ¬ ExactifierBound C (logScale d) (features v)} ≤ pT d)
    (hK : K ≥ Kstar) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1)
```
Required probabilistic facts for A07 beyond the hypotheses: measurability of
{v | ExactifierBound ..} or use of outer measure (the event is not obviously Borel; recommend stating
hExact with an inner Borel event E_T ⊆ {ExactifierBound} that is measurable, e.g. the intersection of
KS's norm events, or using `MeasureTheory.measure_mono` on outer measure `stdGaussianSample` which is a
Measure and hence an outer measure on all sets); Borel measurability of the minimizers (Rhat, chat),
(R^(i), c^(i)) as functions of the sample (needed for the conditional Hanson-Wright step), or avoid it by
replacing "conditional on F^(i)" with Fubini over the product measure x_i ⊗ (x_j)_{j≠i}, which only needs
joint measurability of (x_i, rest) ↦ <W_i, R^(i)(rest)>.
Model bridge: the repository samples have covariance I/d; tighter/model_bridge.lean
`fitProb_eq_stdFitProb` transfers to N(0, I_d). The rows x_i must be nonzero a.s. (`hv`).

## 9. Lean conditional assembly (round 2) -- formalized conditional

File tighter/lower_conditional.lean (compiled, axioms propext, Classical.choice, Quot.sound; built
with `lake build tighter.lower_conditional`, exit 0). `lower_tendsto_one_conditional` holds for every
K > 0: since f_K = K sqrt(beta) L^(2/7), the requirement C sqrt(beta) < f/196 holds eventually for
every constant C, so the threshold K_* of Section 7 is not needed (any K > 0 works; the rate
statement of Section 7 needs d0 depending on K). The Lean proof uses eps-approximate minimizers with
eps = beta/(4(m+1)) instead of exact minimizers; (L2) becomes (c - <W_k,R>)^2 <= (c' - <W_k,R'>)^2 + 4 m eps
(`loo_sq_le`). The Hanson-Wright hypothesis is stated for all eps-approximate LOO minimizers; it follows
from the exact-minimizer statement of Section 4 because strong convexity gives
beta (2/d)||R - R*||_F^2 <= eps, so ||R - R*||_F^2 <= d/(8(m+1)) and |<W_k, R - R*>| <= ||W_k||_F ||R - R*||_F = O(1)
on the event max ||x_i||^2 <= 2d (failure d^2 e^(-d/8)).

## 10. Round 3 Lean status

* LOOHansonWrightHyp is discharged in Lean (`looHansonWrightHyp_lowerK`, tighter/lower_hw.lean) from A05's
  `stdGaussianPoint_quadForm_two_sided`. Measurability is handled by a countable dense subset t of box x R:
  each bad eps-minimizer yields q in t that is 2eps-minimal relative to t, has ||q||_F^2 <= rho+1, and
  |<W_k,q> - <W_k,R>| < 1, so the bad event lies in a countable union of measurable sets. Fubini is applied
  via `measurePreserving_piFinSuccAbove`. On each section, all relevant q lie within
  ||q - q0||_F^2 <= 4 eps d/beta of each other (midpoint strong convexity, `relMin_diam`), and
  |<W(x), Delta>| <= (|x|^2 + sqrt d)||Delta||_F/sqrt d. Rates: x1 = 3 log d and the event |x|^2 > 2d (A05 tail with A = I, x = d/8).
* KSExactifierHyp is reduced (`ksExactifierHyp_of_subLemmas`, tighter/lower_exactifier.lean) to KS Lemma 2.2
  (duality), Prop 3.1 (45), Prop 3.3 (48) and Prop 3.4. The shelling of Thm 2.3 is a greedy construction,
  and the case analysis and the Thm 1.9 deduction are proved.
* The canonical reference law is A04's `designMeasure (MatE d) n` pushed by `featG` (`refFeatureSample`).

## 11. Round 4 Lean status (lower_tendsto_one_final2, tighter/lower_final2.lean)

* KS Lemma 2.2 is proved in Lean (`ksDualityLemma`, tighter/lower_duality.lean).
* The value bound now uses the decoupled route (`lower_value_failure`, tighter/lower_value.lean):
  - Phi_W(closed box; beta) <= Phi_W(D,B;beta,gamma) <= E Phi_W + h by Chebyshev, using KSVarianceW.
  - E Phi_W <= E Phi_G + A by KSMeanBound.
  - E Phi_G <= 1250 beta + E[1_bad F] + eps E F + 2 gamma d log(1/eps), with E[1_bad F] <= E F^2/M + M P(bad).
  - The Gaussian anchor moments E F = 1 + 2beta and E F^2 <= 6 + 8beta^2 are proved.
  - P(bad) <= 2 exp(-f^2 d^2/1024) is A04's fit_final_gordon_only.
* Remaining hypotheses: GordonMinMaxStatement, the KS mean and variance bounds on the moving box,
  the box L^2/integrability conditions, and KS Prop 3.1 (45), Prop 3.3 and Prop 3.4.

## 12. KS Lemma 3.10 (LtNuclearCovering): exponent analysis and route (prose, open in Lean)

Target. Let K = γρ·B_* be the nuclear ball of p×q matrices (ρ ≍ d, with p, q ≤ d) and let P be the
‖·‖_{1,2}-ball of radius γ (a product of q column balls). The union bound needs
log N(K, P) ≤ C·pq with C absolute; this is the exponent of the small-ball bound (Cγ)^{mq}.

* One-step dual Sudakov in the Frobenius metric is insufficient. It gives
  log N(K, γB_F) ≤ C w(K)²/γ² with w(K) = γρ·E‖G‖_op ≈ γρ(√p + √q), i.e. log N ≈ C d³, a factor d
  too large.
* The χ² plus operator-norm substitute is insufficient: it halves the small-ball exponent, so the union
  bound fails at α = 1/4.
* The two-step route suffices.
  Step 1: Sudakov minoration gives log N(K, tB_F) ≤ C w(K)²/t², with no logarithm. At t = γ√ρ this is
  ≤ C ρ(√p + √q)² = O(d²). Maurey's empirical method instead incurs an extra log d, because the atoms
  must be discretized at precision ~ρ^(-1/2); it is not sufficient as stated.
  Step 2: cover the Frobenius ball of radius γ√ρ by P. Round the column-norm profile (a_j) to integer
  multiples k_j of γ; there are e^{O(d)} profiles. Take product volumetric column nets of size
  ∏_j (1 + 2k_j)^p. Then log N ≤ p Σ_j 2k_j ≤ 2p(√(qρ) + q) = O(d²).
* Lean status: open. Formalization needs (i) Sudakov minoration, i.e. Slepian on a separated set plus
  E max of N iid N(0,σ²) ≥ cσ√(log N), with the probability-form Slepian available through A01's
  `gordon_comparison`; (ii) E‖G‖_op ≤ C(√p + √q) for a rectangular Gaussian matrix; (iii) the
  elementary column-profile covering, using A11's `exists_l2_net`; (iv) composition of coverings.
