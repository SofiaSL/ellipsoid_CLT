# A08: consolidated two-sided proof at relative slack f = K d^(-1/8) (Gaussian points)

Status vocabulary: **proved (prose)** = complete argument here from the cited statements of Section 0.
**cited** = an external statement used exactly as written there. **conditional** = depends on a cited
statement that was read but not re-proved. Nothing here is Lean-formalized. No numerics are used as proof.

This file supersedes stretch_report.md where they differ. It incorporates the A09 corrections
(audit/adversarial_audit_stretch.json):
1. Lemmas B and C, the Main Lemma and the ridge/fit localization are stated **only for Gaussian points**
   x_i ~ N(0, I_d) and the matching Gaussian reference G_i. They are not stated for KS's general class.
2. The beta-free leave-one-out residual bound is used **only on the spectral box**.
3. The SAT side is written out at f = K d^(-1/8), beta = d^(-1/4), reusing A03's general-f lemmas
   (math/lower/lower_proof.md), each rechecked at the new parameters.
4. The comparison is stated as a modified Theorem 2.9 (Thm 2.9'). It is not a printed KS statement.
5. gamma = d^(-4/3) L^(-2/3) (negative exponent on L). This is used throughout.

## Notation

- d >= 3, L = log(e d), mu_d = d(d+1)/4, D = d(d+1)/2, lambda = 2/d.
- x_i are i.i.d. N(0,I_d), W_i = (x_i x_i^T - I)/sqrt d, G_i = sqrt(2/d) Gamma_i, with Gamma_i Frobenius-standard on Sym_d.
- F_Z(R,c;beta) = (1/(2n)) sum_i (c - <Z_i,R>)^2 + beta(lambda||R||_F^2 + c^2).
- Phi_Z(D;beta) is the infimum of F_Z over D x R, and Phi_Z(D,B;beta,gamma) adds gamma B(R).
- sigma^2(R,c) := lambda||R||_F^2 + c^2 = E(<Z,R> - c)^2 for Z ~ W and for Z ~ G.
- R_d = {R >= 0, Tr R = d}, and R_d^o is its relative interior.
- The box is Box_f = R_d^(a,b) with a = f/98 and b = 2450/f, and B_box = B_{a,b} (parameter 2d).

**Parameters (both sides).**
- beta = d^(-1/4)
- gamma = d^(-4/3) L^(-2/3)
- eps = 1/n
- value threshold h = beta
- f = K d^(-1/8), so f^2 = K^2 beta.

## 0. Dependency list (cited statements, with locators)

All KS locators refer to arXiv:2608.27372v1.

| id | statement used | locator |
|---|---|---|
| KS-2.6 | For Gaussian x, W is (K_feat, tau)-regular with K_feat <= C_reg and tau <= C_reg d^(-1/2), where C_reg is absolute. The Gaussian G satisfies (F1),(F2) (KS (18)). | Prop. 2.6, p.17; proof Sec. 4.2 |
| KS-2.8 | B_+ = -log det is a d-s.c. barrier on R_d^o. B_{a,b} is a nonnegative 2d-s.c. barrier on R_d^(a,b) for every 0<a<1<b. Both vanish at I, and dim V = D-1. | Lemma 2.8, p.18 |
| KS-2.11 | Deterministic: 0 <= Phi_Z(D,B;beta,gamma) - Phi_Z(D;beta) <= eps F_Z(theta_ref,b_ref;beta) + gamma B(theta_ref) + gamma theta log(1/eps). | Lemma 2.11, eq. (28), p.20 |
| KS-LB | Printed KS lemmas used verbatim inside the proof of Thm 2.9' (ks_theorem_2_9_moment_form.md): (35); (36) 0 <= Delta_i <= r_i^2/(2n); Prop. 2.14 (38) and (39) (via Lemma 4.2, requires n gamma >= n0); Prop. 2.16 (uses (64) ||Q^(i)||_op <= (2 beta lambda)^(-1) and (F2)); Efron–Stein step. Constants depend only on K_feat. | Sec. 2.2.3, pp.22–26; Sec. 4.1 (Lemmas 4.1, 4.2; proofs of Props 2.14, 2.16) |
| KS-1.9 | Exactifier: on an event E_T, every y in Range(A_W) has a symmetric Delta with A_W Delta = y and ||Delta||_op <= C_T(||y||_2/d + (log d)^4 ||y||_inf/sqrt d). For n <= 0.3 d^2, P(E_T^c) =: p_T <= 4 d^2 exp(-(log d - 1)^2/2) + C exp(-c sqrt d). The rate is A03's quantification, audited by A09 (adversarial_audit_lower.json). | Thm 1.9 p.9, Thm 2.3 p.14, Lemma 2.2, Secs. 3.1–3.5; A03 lower_proof.md Sec. 6 |
| MW-2.3/2.4 | Gordon lower-tail / escape. | arXiv:2608.10184, Lemma 2.3, Lemma 2.4 eq. (17), Lemma 2.1 eq. (11) |
| MW-3.2 | Strict convex separation. | arXiv:2608.10184 Lemma 3.2 |
| STD | Standard tools, each cited: Gaussian hypercontractivity (||X||_q <= (q-1)||X||_2 for degree <= 2 chaos); HDP Thm 4.7.1 (E||sum_{j<=k}(g_j g_j^T - I)|| <= C(sqrt(kd) + d)); HDP Cor. 4.4.8 (E||X||_op <= C sqrt d for GOE-type X); Ledoux–Talagrand Lemma 6.3 (symmetrization of centered sums) and Thm 4.12 (contraction); van der Vaart–Wellner Lemma 2.3.1 (symmetrization, independent non-i.i.d.); McDiarmid; Paley–Zygmund; Laurent–Massart chi-square tails; Davidson–Szarek. | textbooks |

KS-LB is no longer cited as an unprinted statement. Theorem 2.9' is stated precisely and proved in
**stretch/ks_theorem_2_9_moment_form.md**. That proof goes through KS's proof of Theorem 2.9 line by line:
- it uses verbatim only printed KS lemmas and equations: Lemma 2.15, Lemma 4.1 (63)–(64), Lemma 4.2, Prop. 2.14 (38)–(39), Prop. 2.16, (18) and (32)–(36);
- it replaces only (37) and the two expectation steps.

A09 had already read these internals and found no hidden dependence on Lambda_ref, on beta <= 1, or on
identical distribution.

Inherited lemmas, rechecked at the new parameters:
- GAP_G: A02 upper_proof.md Sec. 3 (requires d >= 5, 0 < f <= 1/2, f d^2 >= 168, (1+f)mu_d <= n <= d^2/2).
- FIT_G: A03 Sec. 1 (requires 0 < f <= 1, d >= 360000, f d >= 72, d >= d_E).
- Lemma BR: A02 Sec. 3.
- LOO steps L1–L5: A03 Sec. 4.
- Exactification assembly: A03 Sec. 5.

All of these are stated for general f. Their side conditions are checked below at f = K d^(-1/8).

## 1. Hybrid localization (proved, prose; Gaussian points only)

A **hybrid array** is a family (Z_j)_{j in J} of independent rows, each with the law of W_1 or the law of
G_1, with |J| = m. Throughout, m >= max(m0, d^2/9).

**(M) Moments.** For either row law and every (R,c) in R_d x R, put f_{R,c}(z) = (<z,R> - c)/sigma(R,c). Then:
- E f^2 = 1.
- E f^4 <= 100, because ||<Z,R>||_4 <= 3||<Z,R>||_2 by hypercontractivity (for W, a degree-2 chaos) and 3s + |c| <= sqrt(10) sigma.
- P(|f| >= 1/2) >= (9/16)/100 =: q0 (Paley–Zygmund).
- X := <Z,I>^2 has E X = 2 and E X^4 <= 7^8·16.

**Lemma C.** E||sum_{j in J} eps_j Z_j||_op <= C1 sqrt(m) for m >= d.
*Proof.* Split the rows into W rows and G rows.
- G part: the sum has the law of sqrt(|J_G|)·G, and E||G||_op <= C (HDP 4.4.8 applied to sqrt(d) G).
- W part: E||sum eps_j W_j|| <= 2E||sum W_j|| (LT 6.3, centered), and by HDP 4.7.1 this is <= 2C(sqrt(|J_W| d) + d)/sqrt d.
Adding the two gives C(sqrt m + sqrt d). ∎

**Lemma B (small ball, independent non-i.i.d. rows).** With probability >= 1 - exp(-q0^2 m/8): for all
(R,c) in R_d x R with sigma^2(R,c) >= A,
  (1/m) sum_j (<Z_j,R> - c)^2 >= c_sb sigma^2(R,c),
where c_sb = q0/32 and A is the absolute constant fixed in step 4.
*Proof.*
1. Let phi be 0 on [-1/4,1/4], 1 off (-1/2,1/2), and linear in between. Then phi is 4-Lipschitz, phi(0) = 0 and t^2 >= phi(t)/16, so
   (1/m) sum f^2 >= (q0 - Psi)/16, where Psi = sup_f |(1/m) sum(phi∘f(Z_j) - E phi∘f(Z_j))|.
   The supremum can be taken over a countable dense parameter set, by continuity.
2. McDiarmid with differences 1/m gives P(Psi >= E Psi + q0/4) <= exp(-q0^2 m/8).
3. vdV–W 2.3.1 and LT 4.12 give E Psi <= 16 R_m. Nuclear/operator duality (||R||_* = d) and |c| <= sigma give
   R_m <= (d/sqrt A)(C1/sqrt m) + m^(-1/2) <= 3C1/sqrt A + m^(-1/2).
4. Fix A with 48 C1/sqrt A <= q0/8 and m0 with 16 m0^(-1/2) <= q0/8. ∎

**Main Lemma (hybrid scale moments).** Let d >= d_1 and n >= max(101, d^2/8), and take the leave-one-out
array with m = n-1. Fix:
- any hybrid pattern and any deleted row i;
- any convex D in R_d^o with I in D, and any barrier B >= 0 on D with B(I) = 0;
- any gamma >= 0 and beta > 0.

Let (theta,c) be any point of closure(D) x R with F^(i)(theta,c) <= F^(i)(I,0). This includes the leave-one-out minimizer. Put S = sigma^2(theta,c). Then:
- S <= A' := max(A, 9/c_sb, 5) on the event E_i = (Lemma B event for rows j != i) ∩ {(1/m) sum_{j != i} <Z_j,I>^2 <= 3}.
- P(E_i^c) <= e^(-q0^2 m/8) + C/m^2.
- E S^2 <= A'^2 + C(1+beta^(-2))/m, and E S satisfies the same bound.
- Hence for beta >= 1/d: E S^2, E S <= Mbar, an absolute constant.

*Proof.*
1. Comparing with (I,0): loss + beta S + gamma B(theta) <= Y + 2beta, where Y = (1/2n) sum_{j != i} <Z_j,I>^2.
2. Hence S <= 2 + Y/beta (A1), and (1/m) sum (<Z_j,theta> - c)^2 <= (2n/m)(Y + 2beta) (A2).
3. On E_i we have Y <= 3/2.
   - If beta <= 1 and S >= A: c_sb S <= 2.1·1.5 + 5 < 9.
   - If beta > 1: S <= 3.5 by (A1).
4. The anchor event fails with probability at most C/m^2, by a fourth-moment Markov bound using E X^4 < infinity.
5. Off E_i, Hölder and (A1) give E[S^2 1_{E_i^c}] <= (E(2+Y/beta)^4)^(1/2) P(E_i^c)^(1/2) <= C(1+beta^(-2))/m. ∎

**Theorem 2.9' (moment form of KS Theorem 2.9; proved in stretch/ks_theorem_2_9_moment_form.md, Sec. 4 corollary; Gaussian points).**
Let D in R_d^o be convex, bounded and relatively open, with I in D. Let B >= 0 be a theta-s.c. barrier with B(I) = 0. Assume n gamma >= n0, beta >= 1/d and n >= max(101, d^2/8). Then:

  |E Phi_W(D,B;beta,gamma) - E Phi_G(D,B;beta,gamma)| <= C2[(n gamma)^(-1/2) + beta^(-1) d^(-1/2)],
  Var Phi_W(D,B;beta,gamma) + Var Phi_G(D,B;beta,gamma) <= C2/n.

C2 is absolute. *Proof.* See ks_theorem_2_9_moment_form.md. The general Theorem 2.9' there holds under the moment hypothesis (H_M), and the Main Lemma verifies (H_M) with M_1, M_2 <= Mbar. This gives:
- mean: C[(n gamma)^(-1/2)(1 + M_2) + beta^(-1) n^(-1) sqrt(dim V)(tau/lambda + 1) M_1];
- variance: C M_2/n.
Then use sqrt(dim V)(tau/lambda + 1)/n <= d(C_reg d^(1/2)/2 + 1)/n <= 8(C_reg/2 + 1) d^(-1/2) for n >= d^2/8. ∎

**Lemma FR' (fit localization; proved; Gaussian points).** Suppose a fit exists, and let the Lemma B event hold for the full array W_1..W_n (m = n). Then there is (R*,b*) in R_d x R with F_W(R*,b*;0) = 0 and sigma^2(R*,b*) < A. Hence F_W(R*,b*;beta) < A beta.
*Proof.* A02's Lemma FR, with the threshold A log d replaced by A, as Lemma B allows. ∎

**Scalar facts at the parameters (proved, algebra).**
- (P1) For n >= d^2/8: n gamma >= d^(2/3) L^(-2/3)/8, which tends to infinity, so n gamma >= n0 for d >= d_2.
- (P2) For n >= d^2/8: (n gamma)^(-1/2) <= sqrt(8) d^(-1/3) L^(1/3) <= sqrt(8)·1.237·beta <= 3.5 beta. This uses max_d d^(-1/12) L^(1/3) = 4^(1/3) e^(-1/4) < 1.237, attained at log d = 3.
- (P3) beta^(-1) d^(-1/2) = beta.
- (P4) For n <= d^2: theta gamma log(1/eps) <= 2d gamma·2L = 4 d^(-1/3) L^(1/3) <= 5 beta. This holds for theta in {d, 2d}.
- (P5) beta >= 1/d.

From (P2) and (P3), the mean error in Thm 2.9' is <= 4.5 C2 beta =: C3 beta.

## 2. UNSAT side (no fit above (1+f) mu_d)

**Theorem U'.** Let K_U := (196(A + 7 + C3))^(1/2). For K > K_U and d >= d_U(K), with f = K d^(-1/8) and n = m_+ = ceil((1+f) mu_d):

  P(Fit_n) <= 5 C2 d^(-3/2) + 15 d^(-7/4) + exp(-q0^2 d^2/40).

*Proof.* Use D = R_d^o, B = B_+ (theta = d). Let d_U(K) be large enough that:
- f <= 1/2, f d^2 >= 168, f^2 d^2 >= 392 log 2;
- d^2/5 <= n <= 3d^2/10;
- (P1) holds, and d >= d_1.
All of these are eventual.

The steps follow A02's decoupled route:

1. **Gaussian mean (deterministic).** Phi_G(D,B) >= Phi_G(R_d) >= 0. By GAP_G,
   E Phi_G(D,B) >= (f^2/98)(1 - e^(-f^2 d^2/392)) >= f^2/196.
2. **Events, all functions of x.**
   - E_sb: the Lemma B event with m = n. P(E_sb^c) <= e^(-q0^2 n/8) <= e^(-q0^2 d^2/40).
   - E_anc = {eps F_W(I,0;beta) <= beta}. By Markov, P(E_anc^c) <= 3/(n beta) <= 15 d^(-7/4).
   - E_var = {Phi_W(D,B) >= E Phi_W(D,B) - beta}. By Chebyshev and Thm 2.9', P(E_var^c) <= C2/(n beta^2) <= 5 C2 d^(-3/2).
3. **Chain on Fit_n ∩ E_sb ∩ E_anc ∩ E_var.** Lemma FR' and Lemma BR (A02) give
   Phi_W(D,B) <= F_W(R*,b*;beta) + eps F_W(I,0;beta) + gamma d log n <= A beta + beta + 5 beta.
   Then
   f^2/196 <= E Phi_G(D,B) <= E Phi_W(D,B) + C3 beta <= Phi_W(D,B) + beta + C3 beta <= (A + 7 + C3) beta.
   Since f^2 = K^2 beta, this gives K <= K_U, a contradiction.
4. **Union bound.** Fit_n is contained in E_sb^c ∪ E_anc^c ∪ E_var^c, so P(Fit_n) <= 5 C2 d^(-3/2) + 15 d^(-7/4) + e^(-q0^2 d^2/40). ∎

Ridge removal is used only at the fit point, so the "ridge" failure term is the small-ball term. The Gaussian escape enters only through the mean.

Sample monotonicity (model/monotone.lean: fitProb_antitone) extends the result to every n(d) >= (1+f) mu_d.

## 3. SAT side (a fit below (1-f) mu_d)

Let n be an integer with d^2/8 <= n <= (1-f) mu_d. Use D = Box_f and B = B_box (theta = 2d).
- KS-2.8 applies, since a = f/98 < 1 < b = 2450/f.
- I is in Box_f, and Box_f is a subset of R_d^o, so Thm 2.9' applies with constants independent of f.

**Step S1 (Gaussian mean, decoupled; proved).**
1. *FIT_G at the new f.* The conditions are 0 < f <= 1, d >= 360000, f d = K d^(7/8) >= 72 and d >= d_E, all eventual. Write E_G for the FIT_G event. On E_G there is R_G with spectrum in [f/49, 1225/f], which lies inside the open box, and ||R_G||_F <= 25 sqrt d. Hence Phi_G(Box_f;beta) <= F_G(R_G,0;beta) <= 1250 beta.
2. *Off E_G.* Phi_G(Box_f;beta) <= F_G(I,0;beta). Moreover E F_G(I,0;beta)^2 <= 16, because <G,I> ~ N(0,2), so E[((1/2n) sum <G_j,I>^2)^2] <= 3, and beta <= 1. Hence
   E Phi_G(Box_f;beta) <= 1250 beta + 4 P(E_G^c)^(1/2) <= 1250 beta + 4(2 e^(-K^2 d^(7/4)/1024) + 4 e^(-d/2))^(1/2) <= 1251 beta for d >= d_3(K).
3. *Barrier in expectation.* KS-2.11 with (I,0), B(I) = 0 and (P4) gives
   E Phi_G(Box_f,B) <= E Phi_G(Box_f;beta) + 3/n + 5 beta <= 1257 beta for d >= d_3.

No G-side event enters the failure probability.

**Step S2 (value bound; proved given Thm 2.9').**
Let E_var' = {Phi_W(Box_f,B) <= E Phi_W(Box_f,B) + beta}. Then P(E_var'^c) <= C2/(n beta^2) <= 8 C2 d^(-3/2).
On E_var':
  Phi_W(Box_f;beta) <= Phi_W(Box_f,B) <= E Phi_W(Box_f,B) + beta <= E Phi_G(Box_f,B) + C3 beta + beta <= C1' beta,
where C1' := 1258 + C3 is absolute. Write E_obj := {Phi_W(Box_f;beta) <= C1' beta}, which contains E_var'.

**Step S3 (minimizer and l2 residual; A03 Sec. 3, unchanged).**
- (Rhat, chat) is the unique minimizer over closure(Box_f) x R. It is Borel in x, and aI <= Rhat <= bI.
- r_i := <W_i,Rhat> - chat.
- On E_obj: ||r||_2 <= sqrt(2 n C1' beta) <= d sqrt(C1') d^(-1/8).

**Step S4 (LOO sup-norm on the box; A03 Sec. 4 rechecked).** Let (R^(i), c^(i)) be the minimizer of F^(i) over closure(Box_f) x R.
- (L1) On E_obj, for all i simultaneously: ||R^(i)||_F^2 <= C1' d/2 and |c^(i)| <= sqrt(C1'). This is beta-free, because the value bound and the ridge both scale with beta. Also ||R^(i)||_op <= 2450/f, a box property.
- (L2) |r_i| <= |<W_i,R^(i)> - c^(i)| (deterministic).
- (L3) Conditional Laurent–Massart with t = 12L on N_i = {||R^(i)||_F^2 <= C1' d/2} gives
  |<W_i,R^(i)>| <= 4 sqrt(6 C1' L) + 117600 L/(f sqrt d).
  Here f sqrt d = K d^(3/8) >= sqrt L for K >= 1 and d >= 3 (d^(3/4) >= 1 + log d for d >= 3). The bound is therefore <= C_HW sqrt L, with C_HW := 4 sqrt(6 C1') + 117600.
  This is **the only place where the box upper edge b = O(1/f) matters**. On R_d^o (||R||_op up to d) it fails, so this step is box-specific, as corrected.
  The bound fails with conditional probability <= 4(ed)^(-12). A union bound over i <= n <= d^2 gives P(Bad_HW) <= 4 d^(-10).
- (L4, L5) On E_obj \ Bad_HW: ||r||_inf <= C_r sqrt L with C_r = C_HW + sqrt(C1').
  The centered residual y = -A_W Rhat lies in Range(A_W), with ||y||_2 <= sqrt(C1') d^(7/8) and ||y||_inf <= 2 C_r sqrt L.

**Step S5 (exactification; A03 Sec. 5 rechecked).** On E_T (KS-1.9; valid since n <= 0.3 d^2):
  ||Delta||_op <= C_T(sqrt(C1') d^(-1/8) + 2 C_r L^(9/2) d^(-1/2)) =: e_d.

Condition (P'): e_d <= f/196 = K d^(-1/8)/196. It holds when:
- K >= 392 C_T sqrt(C1'), and
- 784 C_T C_r L^(9/2) d^(-3/8) <= K, which holds for d >= d_4(K).

Then:
1. R := Rhat + Delta >= (f/196) I.
2. A_W R = 0, so x_i^T R x_i = c_d for all i.
3. c_d = x_1^T R x_1 > 0 almost surely.
4. S := R/c_d is a fit.
No trace claim is made.

**Theorem L'.** Let K_L := max(1, 392 C_T sqrt(C1')). For K >= K_L, d >= d_L(K) and every n with d^2/8 <= n <= (1-f) mu_d, f = K d^(-1/8):

  P(no fit) <= 8 C2 d^(-3/2) + 4 d^(-10) + 4 d^2 exp(-(log d - 1)^2/2) + C exp(-c sqrt d)  <=  C'' d^(-3/2).

Here d_L(K) collects d >= max(360000, d_E, d_T, d_1, d_2, d_3(K), d_4(K)), f <= 1/2, and (1-f) mu_d >= d^2/8.
*Proof.* E_var' and E_T and not Bad_HW together imply a fit. ∎

## 4. Two-sided theorem

**Theorem 2S (conditional on the printed KS lemmas KS-LB used in ks_theorem_2_9_moment_form.md, on the textbook tools STD behind Lemmas B/C (HDP 4.7.1, 4.4.8, LT 6.3/4.12, vdV-W 2.3.1, McDiarmid, hypercontractivity), on MW-2.3/2.4 for GAP_G/FIT_G, KS-1.9 with the A03 rate, GAP_G/MW, FIT_G/MW; everything else proved here).**
Let K >= max(K_U + 1, K_L), f = K d^(-1/8), m_± as in the handoff. For d >= max(d_U(K), d_L(K)):

  P(fit at m_+) <= 5 C2 d^(-3/2) + 15 d^(-7/4) + exp(-q0^2 d^2/40),
  P(no fit at m_-) <= 8 C2 d^(-3/2) + 4 d^(-10) + 4 d^2 e^(-(log d - 1)^2/2) + C e^(-c sqrt d).

Both tend to 0. So the two-sided relative slack is K d^(-1/8), with failure O(d^(-3/2)) on both sides. The p_T rate carries A03's inherited-tool caveat.

Relation to T1: d^(-1/8) is smaller than d^(-1/14) L^(5/14), so the window is strictly tighter. In absolute half-width this is d^(15/8) versus d^(27/14).

## 5. Extra Lean interface beyond the d^(-1/14) route

These are proposed named Prop hypotheses for a `*_conditional.lean` file (not compiled). They are listed relative to A02 Sec. 5 and A03 Sec. 8.

1. **Replaced:** H_mean / H_var (KS Thm 2.9 with Lambda_ref^2) becomes **H_KS_LB_moments**, the moment form of Thm 2.9':
   for all d, n, beta, gamma, a box-or-R_d^o domain D with barrier B, and constants M1, M2:
   (∀ hybrid pattern p, ∀ i, E[S_p^(i)] <= M1 ∧ E[(S_p^(i))^2] <= M2) → n gamma >= n0 →
   |E Phi_W - E Phi_G| <= C (sqrt(1/(n gamma))·(1 + M2) + beta⁻¹·sqrt(dim V)·(tau/lambda + 1)/n·M1)
   ∧ Var Phi_W <= C·M2/n ∧ Var Phi_G <= C·M2/n.
   This needs a Lean definition of the Lindeberg hybrid law (product measure of x-rows and Gamma-rows indexed by a pattern) and of the leave-one-out barrier minimizer S_p^(i).
2. **New:** **H_hybrid_small_ball** (Lemma B) with absolute A, c_sb, q0, for every hybrid pattern and m >= max(m0, d^2/9). It can either be assumed, or be derived from the four sub-hypotheses below and McDiarmid / symmetrization / contraction, which are likely absent from Mathlib:
   - H_cov: E||sum_{j<=k}(x_j x_j^T - I)||_op <= C(sqrt(kd) + d);
   - H_goe: E||Gamma||_op <= C sqrt d;
   - H_hc: L4 and L8 hypercontractivity for <W,R>;
   - H_emp: non-i.i.d. symmetrization, contraction and bounded differences.
3. **New, provable from 2 plus elementary algebra:** **hybrid_scale_moment** (Main Lemma, conclusion E S^2 <= Mbar for beta >= 1/d). Its proof is elementary given item 2 and a fourth-moment anchor bound (needs E<Z,I>^8 < ∞).
4. **Changed:** H_sb in A02's interface now has threshold A instead of A log d. It is the same as item 2 with an all-W pattern.
5. **Unchanged, but at new parameters:** H_gap (GAP_G), FitGaussianWitness (FIT_G), GaussianHansonWrightLM, the exactifier event with the p_T rate, Lemma BR, loo_term_le, hasEllipsoidFit_of_residual_bounds.
   The new scalar obligations for A05 are (P1)–(P5); f sqrt d >= sqrt L for d >= 3; d^(-1/12) L^(1/3) <= 1.237; and L^(9/2) d^(-3/8) -> 0.
6. **Removed:** the G-side FIT_G failure no longer enters any probability bound (Step S1 is in expectation). The FitGaussianWitness hypothesis is still needed, inside an expectation bound.

Recommendation: formalize item 3 and the scalars only after T1 is integrated. Items 1–2 are the real cost. Item 1 is now proved in prose in ks_theorem_2_9_moment_form.md from printed KS lemmas. In Lean it can be split into named hypotheses, one per printed KS lemma: (38), (39), Prop. 2.16 and Lemma 4.2, plus the deterministic Lemma 4.1. Alternatively it can be kept as a single hypothesis that cites that file.


## 6. Lean assembly (added after A09's second audit)

File: tighter/stretch_conditional.lean (module tighter.stretch_conditional, namespace
EllipsoidFitting.TighterWindow.Stretch). Status: compiled; axioms propext, Classical.choice, Quot.sound.

- Main theorem: stretch_window_conditional, giving ∃ K > 0, RelativeWindow (fun d => K * d^(-1/8)).
- It takes seven named hypotheses: KSMomentForm, MainLemmaHyp, HybridSmallBallHyp, Upper.HGap, GaussMeanBoxHyp, LOOHansonWrightUniform and ExactifierUniform.
- Every law is fixed (gaussianSample, frobGaussSample, hybridLaw, stdGaussianSample), so there is no free reference measure (A09 correction 3).
- All scalar and parameter steps at beta = d^(-1/4), gamma = d^(-4/3) L^(-2/3) are proved in Lean.
- FIT_G enters only through Step S1 (GaussMeanBoxHyp), not as a separate hypothesis.

- Round 5:
  - MainLemmaHyp is discharged in tighter/stretch_main_lemma.lean (mainLemma_of_smallBall). It uses the proved anchor moments E(Tr Z)^8 ≤ K8 from tighter/stretch_trace_moments.lean.
  - stretch_window_of_smallBall removes MainLemmaHyp from the main theorem.
  - tighter/stretch_gauss_law.lean proves frobGaussSample = refFeatureSample.
  - HybridSmallBallHyp now has a leave-one-out form with failure rate Cf·exp(-q d).
