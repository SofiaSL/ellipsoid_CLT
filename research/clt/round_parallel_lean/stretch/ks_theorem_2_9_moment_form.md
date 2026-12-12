# KS Theorem 2.9 in moment form (Theorem 2.9'): statement and line-by-line proof (A08)

Status: **proved (prose)**. The proof re-runs the proof of Theorem 2.9 in Koehler–Sohn,
arXiv:2608.27372v1 (henceforth KS). Every step is marked as one of:
- **[V]**: KS lemma or argument used verbatim, with its locator;
- **[V*]**: KS argument used verbatim, with the deterministic content written out here;
- **[C]**: a step that changes because Lambda_ref is replaced by the S^(i) moments.

Nothing here is Lean-formalized. All KS locators refer to v1. Equation, lemma and section numbers are
authoritative. Page numbers are approximate: the main text is pp.22–26 (Sec. 2.2.3) and the appendix
proofs are pp.44–47 (Sec. 4.1).

KS's Theorem 2.9 applies only where its constant Lambda_ref is small. The change is confined to two places:
- KS (37), E(S^(i))^2 <= C Lambda_ref^2, is not used. Its role is taken by the hypothesis (H_M) below.
- The final absorption beta^(-1) E S^(i) <= Lambda_ref^2 is dropped.
Every other line of the KS proof is pointwise in S^(i), or conditional on F^(i), and is used unchanged.

## 1. Setting and statement

**Features (KS Def. 2.5, p.16).** Fix K_feat > 0 and tau >= 0. A random vector Z in R^N is
(K_feat, tau)-regular if:
- E Z = 0, Cov Z = Sigma, and lambda := ||Sigma||_op > 0;
- (F1) ||<Z,theta>||_{L4}^2 <= K_feat^2 lambda ||theta||^2 for all theta;
- (F2) Var(Z^T T Z) <= tau^2 ||T||_F^2 for all symmetric T.

Let W be (K_feat, tau)-regular, and let G ~ N(0, Sigma). By KS (18), p.16, G satisfies:
- (F1) with constant 3^(1/4);
- Var(G^T T G) <= 2 lambda^2 ||T||_F^2.

Let W_1..W_n be i.i.d. copies of W and G_1..G_n i.i.d. copies of G, all independent.

**Domain, barrier, objective.**
- D in R^N is nonempty, bounded, convex and relatively open in its affine hull. V := V_D is its direction space, and P_V is the orthogonal projection onto V.
- B: D -> [0, ∞) is a theta-self-concordant barrier (KS Def. 2.7, p.18: (SC) and (BP_theta)), with theta >= 1.
- beta > 0 and gamma > 0.
- For an array z = (z_j)_{j in J} of vectors, with J a subset of [n]:
  F_z(theta,b) := (1/(2n)) sum_{j in J} (b - <z_j,theta>)^2 + beta(lambda||theta||^2 + b^2) + gamma B(theta).
  The normalization is always 1/(2n), even when |J| = n-1.
- Phi_z := inf_{D x R} F_z. For a full array Z, Phi_Z = Phi_Z(D,B;beta,gamma) (KS (19), p.18).

**Leave-one-out arrays and scales.** Two families of arrays are used:
- Lindeberg family: for i in [n], Z^{(i),Lin} := (W_1,..,W_{i-1}, G_{i+1},..,G_n).
- Efron–Stein family: for Z in {W,G} and i in [n], Z^{(i),Z} := (Z_j)_{j != i}.

For each such array z, F_z has a unique minimizer (theta^(i), b^(i)) in D x R (Lemma 0 below). Define
  S^(i)[z] := lambda ||theta^(i)||^2 + (b^(i))^2      (KS p.23, before (36)).

**Moment hypothesis (H_M).** It is required for both families. Each leave-one-out objective has n-1 rows and keeps the 1/(2n) normalization, exactly as the Main Lemma assumes. There are numbers M_1, M_2 < ∞ such that, for every i in [n] and every array z in the two families,
  E S^(i)[z] <= M_1   and   E (S^(i)[z])^2 <= M_2.

**Theorem 2.9'.** There are constants C, n0 < ∞ depending only on K_feat with the following property. Under the setting above and (H_M), if n gamma >= n0, then:

  (25')  |E Phi_W - E Phi_G| <= C [ (n gamma)^(-1/2) (1 + M_2) + beta^(-1) n^(-1) sqrt(dim V) (tau/lambda + 1) M_1 ],
  (26')  Var Phi_W + Var Phi_G <= C M_2 / n,
  (27')  P( |Phi_W - Phi_G| > RHS(25') + t ) <= 4 C M_2 / (n t^2)   for every t > 0.

Here Phi_Z = Phi_Z(D,B;beta,gamma).

Remarks.
1. Theorem 2.9' contains KS Theorem 2.9 in the regime where KS (37) is valid, by taking M_2 = C Lambda_ref^2 and M_1 = sqrt(M_2). A02 noted that (37) needs beta·inf_D(...) <= 1 + beta; see math/upper/upper_proof.md Sec. 0.
2. (H_M) is an assumption on the laws only. No requirement such as beta <= 1, a domain shape or a reference point is imposed.
3. M_1 <= sqrt(M_2) always, so M_1 may be replaced by sqrt(M_2).

## 2. Preliminaries

**Lemma 0 (existence, uniqueness, measurability, integrability).**
Claim: for each fixed array z, F_z has a unique minimizer in D x R, and it is a continuous function of z. Moreover E Phi_{Z^[i]}^2 < ∞ for every hybrid Z^[i].

Proof. **[V*]** (KS states this implicitly after (33)).
1. F_z is continuous on D x R and strictly convex (the ridge is strictly convex, and B and the squares are convex).
2. F_z -> ∞ at the relative boundary of D, because B does (Def. 2.7). It also tends to ∞ as |b| -> ∞. Since D is bounded, every sublevel set is a compact subset of D x R. So a minimizer exists, and strict convexity makes it unique.
3. Continuity in z follows from Berge's maximum theorem applied on a compact sublevel set. That set is locally uniform in z, since F_z(theta0, 0) is continuous in z for a fixed theta0 in D.
4. Integrability: fix theta0 in D. Then 0 <= Phi_z <= F_z(theta0, 0) = (1/(2n)) sum <z_j,theta0>^2 + beta lambda||theta0||^2 + gamma B(theta0). Every row satisfies (F1), so the right side has a finite second moment.

All quantities below (Delta_i, l_i, r_i, H^(i)) are therefore measurable functions of the arrays, and all expectations exist. In particular Delta_i <= r_i^2/(2n) has finite expectation, because r_i has a finite L4 norm given F^(i) and S^(i) is integrable by (H_M).

**Notation [V].** This is KS (32)–(34), pp.22–23.
- Z^[i] = (W_1..W_i, G_{i+1}..G_n), Phi_i := Phi_{Z^[i]}.
- F^(i) := sigma(W_1..W_{i-1}, G_{i+1}..G_n), and E_i := E[· | F^(i)].
- F^(i)(theta,b) := F_{Z^{(i),Lin}}(theta,b) (KS (33)), with minimizer (theta^(i), b^(i)) and value m^(i).
- Delta_i(z) := inf_{D x R} {F^(i) + (b - <z,theta>)^2/(2n)} - m^(i), with inserted minimizer (theta_i(z), b_i(z)) and u_i(z) := (theta_i(z) - theta^(i), b_i(z) - b^(i)).
- H^(i) := D^2 F^(i)(theta^(i), b^(i)) on V ⊕ R.
- r_i(z) := b^(i) - <z,theta^(i)>, a(z) := (-P_V z, 1), and l_i(z) := <a(z), (H^(i))^(-1) a(z)>.
- S^(i) := S^(i)[Z^{(i),Lin}].

## 3. Proof

**Step 1 (telescoping) [V]: KS (35), p.23.** Phi_i = m^(i) + Delta_i(W_i) and Phi_{i-1} = m^(i) + Delta_i(G_i). Hence
E Phi_W - E Phi_G = sum_i E[Delta_i(W_i) - Delta_i(G_i)]. The sum is finite by Lemma 0.

**Step 2 (insertion bounds) [V]: KS (36), p.23.** 0 <= Delta_i(z) <= r_i(z)^2/(2n). This is deterministic: test the infimum at (theta^(i), b^(i)).

**Step 3 (Hessian lower bound) [V]: KS Lemma 4.1, eqs. (63)–(64), p.44.**
- <u, H^(i) u> >= 2beta(lambda||u^theta||^2 + (u^b)^2) + gamma ||u^theta||^2_{B,theta^(i)}.
- Writing (H^(i))^(-1) = [[Q, v], [v*, c]]: ||Q||_op <= (2 beta lambda)^(-1), ||v|| <= C beta^(-1) lambda^(-1/2), and 0 <= c <= (2beta)^(-1).
This is deterministic, and the only ingredient is that the least-squares Hessian is PSD. It holds for every array, so it holds for the hybrid one.

**Step 4 (self-concordance) [V]: KS Lemma 2.15, p.24.**
- (i) If theta+u is in D and D_B(theta+u, theta) <= c0, then ||u||_{B,theta} <= rho0 = 1/2 and D_B(theta+u, theta) >= ||u||^2_{B,theta}/3.
- (ii) If ||u||_{B,theta} <= 1/2, then theta+u is in D and |B(theta+u) - B(theta) - DB[u] - D^2B[u,u]/2| <= (2/3)||u||^3_{B,theta}.
This is deterministic. It uses only (SC), which is part of Def. 2.7.

**Step 5 (local quadratic expansion) [V]: KS (40)–(42), p.24, and Lemma 4.2, pp.44–45.**
1. First-order optimality at the interior minimizer gives (40)–(41), with remainder R_i(u) = gamma × (third-order Taylor remainder of B). It also gives the representation of Delta_i(Z_i) as an infimum over feasible u (p.24).
2. The unconstrained quadratic problem (42) has value r^2/(2(n+l)) and minimizer uhat_i(z) = -r_i(z)(n + l_i(z))^(-1) (H^(i))^(-1) a(z) (KS p.45).
3. Lemma 4.2 (deterministic given F^(i)): there are universal C and n0 such that if n gamma >= n0 and |r_i(z)| <= (n gamma)^(1/4), then:
   - theta^(i) + uhat^theta is in D;
   - ||u^theta||^2_{B,theta^(i)} <= C r^2/(n gamma) for u in {u_i, uhat_i};
   - |R_i(u)| <= C gamma^(-1/2) n^(-3/2) |r|^3 for those u.
   The proof uses Step 3 (barrier part of the Hessian), Bregman additivity, and Step 4. It does not use the distribution of any row, so it holds for hybrid arrays unchanged.

**Step 6 (conditional moments of the residual) [V]: KS Prop. 2.14, eq. (38); proof p.45.**
Given F^(i), Z_i in {W_i, G_i} is independent of F^(i), and (theta^(i), b^(i)) is fixed. Minkowski and (F1) give
  (E_i |r_i(Z_i)|^4)^(1/4) <= |b^(i)| + K' sqrt(lambda) ||theta^(i)|| <= C (S^(i))^(1/2),
with K' = max(K_feat, 3^(1/4)). Hence E_i r^4 <= C (S^(i))^2. This uses (F1) for the inserted row only.

**Step 6' [C]: KS (37) is NOT used.** KS's proof of (37) (p.45, eq. (65)) compares with theta_ref and produces C Lambda_ref^2. Here it is replaced by (H_M). No other step of KS's proof refers to (37), except Steps 8 and 9 below.

**Step 7 (quadratic approximation of Delta_i) [V]: KS Prop. 2.14, eq. (39); proof p.46.**
Conditionally on F^(i), with n gamma >= n0:
1. On {|r| <= (n gamma)^(1/4)}: Step 5 and the two competitor inequalities R_i(u_i) <= Delta_i - r^2/(2(n+l)) <= R_i(uhat_i) give an error of at most C gamma^(-1/2) n^(-3/2) E_i|r|^3, which is <= C gamma^(-1/2) n^(-3/2) (S^(i))^(3/2) by Hölder and Step 6.
2. On the complement: both Delta_i and r^2/(2(n+l)) lie in [0, r^2/(2n)] by Step 2 and l >= 0. So the error is at most E_i r^4/(2n(n gamma)^(1/2)) <= C gamma^(-1/2) n^(-3/2) (S^(i))^2.
3. Hence E_i|Delta_i(Z_i) - r_i^2/(2(n+l_i))| <= C gamma^(-1/2) n^(-3/2)(1 + (S^(i))^2). This is pointwise in S^(i), and the proof never uses (37).

**Step 8 (fluctuation of l_i) [V]: KS Prop. 2.16, p.25; proof p.46.**
1. Expand l_i(Z) = <P_V Z, Q P_V Z> - 2<P_V Z, v> + c.
2. Covariance matching gives lbar_i := E_i l_i(W_i) = E_i l_i(G_i) = tr(Q P_V Sigma P_V) + c >= 0.
3. (F2) for W, and (18) for G, with ||Q||_F <= sqrt(dim V) ||Q||_op (Step 3), give
   Var_i <PZ, QPZ> <= C(tau^2 + lambda^2) ||Q||_F^2 <= C beta^(-2) dim V (tau/lambda + 1)^2.
4. Also Var_i <PZ, v> <= lambda ||v||^2 <= C beta^(-2).
5. Hence E_i(l_i - lbar_i)^2 <= C beta^(-2) dim V (tau/lambda + 1)^2.
6. Also E_i r_i(W_i)^2 = E_i r_i(G_i)^2 = (b^(i))^2 + <theta^(i), Sigma theta^(i)>.
This step is deterministic in F^(i) and is used verbatim.

**Step 9 (one-step bound) [V]: KS display on p.25, "combining with Proposition 2.16 yields".**
From Steps 7 and 8, add and subtract r^2/(2(n+lbar)), whose conditional means agree by Step 8, item 6. Then use |1/(n+l) - 1/(n+lbar)| <= |l - lbar|/n^2, conditional Cauchy–Schwarz, and Step 6:
  |E_i(Phi_i - Phi_{i-1})| <= C gamma^(-1/2) n^(-3/2) (1 + (S^(i))^2) + C beta^(-1) n^(-2) sqrt(dim V)(tau/lambda + 1) S^(i).
This inequality is pointwise in S^(i) and is used verbatim.

**Step 10 (expectation and summation) [C]: replaces KS p.25, "Therefore, taking expectations, and using E(S^(i))^2 <= C Lambda_ref^2 (37) with Lambda_ref >= 1 + beta^(-1)".**
1. |E Phi_i - E Phi_{i-1}| = |E E_i(Phi_i - Phi_{i-1})| <= E|E_i(·)|.
2. Taking expectations in Step 9 and applying (H_M) to the Lindeberg arrays gives
   |E Phi_i - E Phi_{i-1}| <= C gamma^(-1/2) n^(-3/2)(1 + M_2) + C beta^(-1) n^(-2) sqrt(dim V)(tau/lambda + 1) M_1.
3. Summing over i in [n] and using Step 1 gives (25'). Note n · n^(-3/2) gamma^(-1/2) = (n gamma)^(-1/2), and n · n^(-2) = n^(-1).

The change from KS is exactly that KS bound the second term by beta^(-1) E S^(i) <= beta^(-1) Lambda_ref <= Lambda_ref^2. That merger is not performed here.

**Step 11 (Efron–Stein) [V up to the last line]: KS pp.25–26.**
1. Fix Z in {W,G}, and let Z_i' be an independent copy of Z_i. Write Phi_Z^(i) for the value with Z_i replaced by Z_i'.
2. Efron–Stein gives Var Phi_Z <= (1/2) sum_i E|Phi_Z - Phi_Z^(i)|^2.
3. With F^(i) = sigma(Z_j : j != i) and the leave-one-out array Z^{(i),Z}, we have Phi_Z - Phi_Z^(i) = Delta_i(Z_i) - Delta_i(Z_i'), with the same leave-one-out objective.
4. Steps 2 and 6 hold for this array verbatim, since they are deterministic or use (F1) for one row. So
   E_i|Phi_Z - Phi_Z^(i)|^2 <= (1/(4n^2)) E_i(r(Z_i)^2 + r(Z_i')^2)^2 <= (C/n^2)(S^(i)[Z^{(i),Z}])^2.
5. **[C]** Take expectations with (H_M) applied to the Efron–Stein arrays. This gives E|Phi_Z - Phi_Z^(i)|^2 <= C M_2/n^2. KS instead write C Lambda_ref^2 n^(-2) via (37). Summing over i gives (26').

**Step 12 (tail) [V*]: KS's "Chebyshev's inequality give (27)".**
On the event |Phi_W - Phi_G| > |E Phi_W - E Phi_G| + t, either |Phi_W - E Phi_W| > t/2 or |Phi_G - E Phi_G| > t/2. Chebyshev and (26') give the bound 4(Var Phi_W + Var Phi_G)/t^2 <= 4 C M_2/(n t^2). Combined with (25'), this is (27'). Only the marginal laws of Phi_W and Phi_G enter. ∎

**Constants.** C and n0 are the products of the constants of Steps 3–9. These depend only on K_feat, through (F1) and (18), and on the universal constants of Lemma 2.15 and Lemma 4.2. Nothing depends on D, B, theta, beta, gamma, N, n, M_1 or M_2.

**Audit trail of KS dependencies.**
- Verbatim, all deterministic or conditional on F^(i): Def. 2.5, Def. 2.7, (18), (32)–(36), (40)–(42), Lemma 2.15, Lemma 4.1, Lemma 4.2, Prop. 2.14 (38) and (39), Prop. 2.16, the one-step display, and the Efron–Stein identity.
- Changed: (37) is removed and replaced by (H_M); the final absorption on p.25 and the expectation on p.26 are changed.
- Unused: Lambda_ref (24), and Prop. 2.14 (37) with its proof (65).

## 4. Corollary for the ellipsoid setting (Gaussian points)

Take N = D(d) = d(d+1)/2, W = vec((xx^T - I)/sqrt d) with x ~ N(0, I_d), and G = sqrt(2/d) Gamma. Then:
- lambda = 2/d;
- K_feat and tau <= C_reg d^(-1/2) by KS Prop. 2.6 (p.17);
- alternatively, (F1) holds with K_feat = 3 by Gaussian hypercontractivity.

Let D be a convex domain in R_d^o containing I, with B >= 0 and B(I) = 0. Examples:
- (R_d^o, B_+), theta = d;
- (Box_f, B_{a,b}), theta = 2d.

**Verifying (H_M).** The Main Lemma of stretch_two_sided.md Sec. 1 applies to every leave-one-out array in both families: these are hybrid or pure arrays with m = n-1 rows, and the minimizer is a sublevel point by Lemma 0. Hence, for beta >= 1/d and n >= max(101, d^2/8), (H_M) holds with M_1, M_2 <= Mbar, an absolute constant.

**Conclusion.** Theorem 2.9' then gives, for n gamma >= n0:

  |E Phi_W - E Phi_G| <= C2 [(n gamma)^(-1/2) + beta^(-1) d^(-1/2)],    Var Phi_W + Var Phi_G <= C2/n.

This uses sqrt(dim V)(tau/lambda + 1)/n <= 8(C_reg/2 + 1) d^(-1/2) for n >= d^2/8.

This is exactly the "Theorem 2.9'" used in stretch_two_sided.md.
