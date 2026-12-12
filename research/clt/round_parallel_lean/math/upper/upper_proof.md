# A02: Upper side (UNSAT) at relative slack f_K = K d^(-1/14) L^(5/14): complete prose proof and audit

Worker A02, round PARALLEL-LEAN. This is a prose proof. Nothing here is a Lean proof.

Labels used below: **proved** (prose proof given here, complete modulo the listed cited theorems),
**cited** (an external theorem; I checked its statement and hypotheses and read its proof, but did
not re-derive it line by line), **open** (not supplied).

Source: Koehler and Sohn, arXiv:2608.27372v1 ("KS"). The PDF was downloaded fresh. Its sha256
a94e7d9f...92e7b matches the copy the earlier audit used. Printed locators: Theorem 2.9 is on p.19,
Lemmas 2.10 and 2.11 on p.20, Lemma 2.12 on p.21, the proof of Theorem 2.9 on pp.22-26 and 44-47
(Section 4.1), Proposition 2.6 on p.17 (proof pp.48-49), and Lemma 2.12's proof in Section 4.3 (pp.52-54).
Gordon escape is taken from Misiakiewicz-Wen, arXiv:2608.10184v1, Lemma 2.4, eq. (17), and Lemma 2.1, eq. (11).

---

## 0. Verdict

**The upper side holds with f_K(d) = K d^(-1/14) L^(5/14), L = log(e d), for every K > K_0, where K_0
is an absolute constant** (Theorem U below). The proof is complete modulo cited results C1-C5 (Section 2).
None of them is used on a moving domain. The domain R_d^o and the barrier -log det do not depend on
f. All constants are absolute because the model is Gaussian.

Failure probability at the endpoint m_+ = ceil((1+f_K) mu_d), for d >= d_0(K):

    P(fit) <= 80 C_KS d^(-10/7) L^(-6/7)  +  15 d^(-13/7) L^(-5/7)  +  2 exp(-q_0^2 d^2/40).

Each term has a source:
- Lindeberg variance (KS (26)) plus Chebyshev at t = h gives the first term.
- The anchor Markov bound gives the second.
- The small-ball event of the KS Lemma 2.12 proof gives the third.

The Gaussian escape probability exp(-f^2 d^2/392) does **not** appear as a separate failure term. In
this proof the Gaussian side enters only through the deterministic number E Phi_G (Section 3, step 5).

There are three improvements and corrections relative to the handoff `joint_parameter_derivation.upper`:

1. **Decoupling.** The proof uses KS (25) (means) and (26) (variance, W only) instead of (27). So W and G
   never need to share a probability space, and the G-side events are never intersected with the fit
   event. This simplifies the measure-theoretic interface for Lean (Section 5).
2. **Ridge removal is only needed at the fit point.** A fit gives a zero-loss pair (R*, b*). The KM
   small-ball event alone then forces (2/d)||R*||_F^2 + b*^2 < A log d. The Chebyshev event
   (1/n) sum <W_i,I>^2 <= B_I of the KS proof is unnecessary. The handoff's "C d^-2" ridge term
   disappears; only 2 exp(-q_0^2 n/8) remains.
3. **Barrier removal is elementary for B_+ with anchor I.** For R >= 0 with Tr R = d, set
   R_eps = (1-eps)R + eps I. Then R_eps >= eps I, so -log det R_eps <= d log(1/eps). Neither Lemma 2.10
   (the self-concordant gradient bound) nor density of R_d^o is needed. Only one competitor point is
   used. The same holds for B_{m,M} with constant 2d (useful for A03/A06).

There is also one minor issue in KS itself, which does not affect this proof. In the proof of
Prop. 2.14, eq. (37), the choice of theta_ref requires X*beta <= 1+beta, where
X = inf_D (lambda||theta||^2 + gamma B). For large beta and large X the stated bound E(S^(i))^2 <= C Lambda_ref^2
can fail. The correct general bound is E(S^(i))^2 <= C (1 + beta^-2) X^2. Here beta <= 1 and X <= 2,
so E(S^(i))^2 <= C' beta^-2 <= C' Lambda_ref^2, and Theorem 2.9 holds as stated in our regime.

---

## 1. Setup and normalization

- The dimension is d >= 1. The space Sym_d of real symmetric matrices carries the Frobenius inner
  product. Its dimension is D = d(d+1)/2, mu_d = D/2 = d(d+1)/4, and L = log(e d) >= 1.
- **Actual model.** g_1, ..., g_n are i.i.d. N(0, I_d). The fit event is
  Fit_n = {exists S >= 0 (PSD, singular allowed): g_i^T S g_i = 1 for all i <= n}.
  **Bridge to the project model.** model/basic.lean samples v_i ~ N(0, I_d/d) (gaussianPoint), so
  g_i = sqrt(d) v_i (model/invariance.lean: gaussianPoint_eq_map_smul). Also v^T Lambda v = 1 holds
  iff g^T (Lambda/d) g = 1, so {v : HasEllipsoidFit v} is the preimage of Fit_n under v -> sqrt(d) v,
  and fitProb d n = P(Fit_n).
- **Features.** W_i = (g_i g_i^T - I)/sqrt(d). The reference features are G_i = sqrt(2/d) Gamma_i,
  where the Gamma_i are i.i.d. Frobenius-standard Gaussians on Sym_d (diagonal entries N(0,1),
  off-diagonal entries N(0,1/2)). A direct computation gives Cov(vec W) = (2/d) Id_D:
  - Var(g_j^2 - 1)/d = 2/d.
  - Var(sqrt(2) g_j g_k / sqrt(d)) = 2/d.
  - All cross covariances vanish (odd moments).

  So Sigma = Sigma_3 (KS (12) with kappa = 3) = (2/d) Id, lambda := ||Sigma||_op = 2/d, and the G_i are
  the KS Gaussian features with the same covariance.
- **Objective (KS (15), (19)).** For Z = (Z_i)_{i<=n},

      F_Z(R,b;beta) = (1/(2n)) sum_i (b - <Z_i,R>)^2 + beta((2/d)||R||_F^2 + b^2),
      Phi_Z(D;beta) = inf_{R in D, b in R} F_Z(R,b;beta),
      Phi_Z(D,B;beta,gamma) = inf_{R in D, b} [F_Z(R,b;beta) + gamma B(R)].

  The domains are D = R_d^o = {R > 0, Tr R = d} and R_d = {R >= 0, Tr R = d}. The barrier is
  B = B_+ = -log det. Here kappa = 3, so the KS population scale is
  sigma^2_{R,b} = E(<Z,R> - b)^2 = (2/d)||R||_F^2 + b^2. This is exactly the ridge term.
- **Sample-size window.** The proof uses n in [d^2/5, 3d^2/10]. At n = m_+ = ceil((1+f)mu_d) with
  f -> 0, n/d^2 -> 1/4, so this holds for d >= d_0(K).

---

## 2. Cited inputs (exact form used)

**C1 (KS Theorem 2.9, (24)-(26); cited, statement and proof read).**
- *Hypotheses.* N, n >= 1 and beta, gamma > 0. W is a (K_feat, tau)-regular feature (Def. 2.5:
  (F1) ||<Z,theta>||_{L4}^2 <= K_feat^2 lambda ||theta||^2; (F2) Var(Z^T T Z) <= tau^2 ||T||_F^2) with
  covariance Sigma, and G is the centered Gaussian with the same Sigma. D is nonempty, bounded, convex
  and relatively open. B: D -> [0, inf) is a theta-self-concordant barrier with theta >= 1. There are
  constants C_KS and n_0 depending only on K_feat.
- *Conclusion.* If n gamma >= n_0, then

      |E Phi_W(D,B;beta,gamma) - E Phi_G(D,B;beta,gamma)| <= C_KS Lambda^2 [ (n gamma)^(-1/2) + sqrt(dim V_D)(tau/lambda + 1)/n ]   (25)
      Var Phi_W(D,B;beta,gamma) <= C_KS Lambda^2 / n                                                                              (26, W part)

  where Lambda = 1 + beta^(-1)(1 + inf_D {lambda ||theta||^2 + gamma B(theta)}).
- *Proof structure checked.* (35) is the Lindeberg telescoping. (36) gives 0 <= Delta_i <= r_i^2/(2n).
  Prop. 2.14 supplies (37)-(39); see the remark in Section 0 on (37). Lemma 4.2 is where n gamma >= n_0
  is used. Prop. 2.16 is covariance matching plus (F2). Efron-Stein gives (26).

**C2 (KS Proposition 2.6; cited, proof read).** For Gaussian x: tensorization holds with C = 1,
E x_j^8 = 105 and kappa = 3, so W is (K_feat, tau)-regular with K_feat <= C_reg and tau <= C_reg d^(-1/2),
where C_reg is absolute. (F1) can also be checked directly: <W,Theta> is a Gaussian chaos of degree 2,
so its L4 norm is at most 3 times its L2 norm. The Gaussian G satisfies (F1) with 3^(1/4) and (F2) with
tau = 2 lambda (KS (18)). From here on, K_feat := max(C_reg, 3), so C_KS and n_0 are absolute.

**C3 (small-ball event; KS Lemma 4.3 + Koltchinskii-Mendelson 2015 Thm 2.1, as used in the KS proof
of Lemma 2.12, p.53; cited).** There are absolute constants A >= 1, c_sb > 0, q_0 in (0,1] and d_R such
that, for all d >= d_R and n in [d^2/5, 3d^2/10],

    P(E_sb^c) <= 2 exp(-q_0^2 n / 8),
    E_sb := { for all R in R_d, b in R with s := (2/d)||R||_F^2 + b^2 >= A log d :
              (1/n) sum_i (<W_i,R> - b)^2 >= c_sb s }.

*Uniformity check.*
- Lemma 4.3 bounds E||n^-1 sum eps_i W_i||_op by C(sqrt(log d/n) + L_d log d/n) plus a tail term. With
  n >= d^2/5, this is at most C' sqrt(log d)/d uniformly over the window.
- The Rademacher complexity bound is C/sqrt(A) + n^(-1/2), using ||R||_* = d on R_d.
- Paley-Zygmund gives q_0 = 9/(16 C_4) with an absolute C_4, from (F1).
- KS's requirement "d large" is n^(-1/2) <= tau q_0/32, which holds for d >= d_R uniformly in the window.
- Only the W-array part of the event is used.

**C4 (Gordon escape, MW Lemma 2.4, (17); classical).** Let A' be an s x M standard Gaussian matrix and
T a nonempty compact subset of S^(M-1). Then for t > 0,
P(inf_{x in T} ||A'x|| <= E||g_s|| - w(T) - t) <= exp(-t^2/2). Also E||g_s|| >= sqrt(s-1) (MW (18)).

**C5 (width of the PSD cap, MW Lemma 2.1).**
w(S_+ cap S_F) <= E||Z_+||_F <= (E||Z_+||_F^2)^(1/2) = sqrt(D/2) = sqrt(mu_d), for Z Frobenius-standard.
Elementary proof: <Z,V> <= <Z_+,V> <= ||Z_+||_F for V >= 0 with ||V||_F = 1, and E||Z_+||^2 = D/2 by
the symmetry Z -> -Z.

---

## 3. Proof

### Lemma GAP_G (proved, modulo C4/C5)

*Statement.* Let d >= 5, 0 < f <= 1/2 and f d^2 >= 168, and let n be an integer with
(1+f)mu_d <= n <= d^2/2. (This holds at n = m_+ = ceil((1+f)mu_d) for d >= 5.) Then

    P_G( Phi_G(R_d) >= f^2/98 ) >= 1 - exp(-f^2 d^2/392),

and since R_d^o is a subset of R_d, Phi_G(R_d^o;beta) >= Phi_G(R_d^o) >= Phi_G(R_d).

*Proof.*
1. Minimizing over b gives Phi_G(R_d) = (1/(2n)) inf_{R in R_d} ||P_{1perp}(<G_i,R>)_i||^2
   = (1/(nd)) inf_R ||P_{1perp} A r||^2, where A is the n x D matrix with rows vec(Gamma_i) and r = vec R.
2. Choose a fixed orthogonal O whose first row is 1^T/sqrt(n). Then ||P_{1perp} x|| = ||(O x)_{2..n}||
   for every x. OA has i.i.d. N(0,1) entries, so A' := rows 2..n of OA is an (n-1) x D standard Gaussian
   matrix. Then ||P_{1perp} A r|| = ||A' r|| simultaneously for all r.
3. For R in R_d, ||R||_F >= Tr R/sqrt(d) = sqrt(d), and R/||R||_F lies in T := S_+ cap S_F, which is
   compact.
4. By C4 and C5 with s = n-1, E||g_{n-1}|| >= sqrt(n-2). Let x = (1+f)mu_d >= 2. Since
   sqrt(x-2) >= sqrt(x) - 2/sqrt(x), and using sqrt(1+f) - 1 >= f/3 (f <= 1/2) and sqrt(mu_d) >= d/2:

       sqrt(n-2) - sqrt(mu_d) >= sqrt(mu_d)(sqrt(1+f) - 1) - 2/sqrt(mu_d) >= f d/6 - 4/d >= f d/7.

   The last step is exactly f d^2 >= 168.
5. With t = f d/14, inf_T ||A'v|| >= f d/14 except with probability exp(-f^2 d^2/392).
6. On this event, inf_R ||A'r||^2 >= d (f d/14)^2, so Phi_G(R_d) >= f^2 d^2/(196 n) >= f^2/98, because
   n <= d^2/2.
7. Check of n <= d^2/2: m_+ <= 1.5 d(d+1)/4 + 1 <= d^2/2 holds for d >= 5. []

### Lemma BR (barrier removal with one competitor; proved, elementary)

*Statement.* Let Z be any features, beta >= 0, gamma >= 0, 0 < eps < 1, R in R_d (closed) and b in R. Then

    Phi_Z(R_d^o, B_+; beta, gamma) <= F_Z(R,b;beta) + eps F_Z(I,0;beta) + gamma d log(1/eps).

*Proof.* Set R_eps = (1-eps)R + eps I and b_eps = (1-eps) b.
- Tr R_eps = d and R_eps >= eps I > 0, so R_eps is in R_d^o and -log det R_eps <= d log(1/eps).
- F_Z(.,.;beta) is convex and nonnegative, so
  F_Z(R_eps,b_eps) <= (1-eps)F_Z(R,b) + eps F_Z(I,0) <= F_Z(R,b) + eps F_Z(I,0).
- Evaluate the infimum at (R_eps, b_eps). []

This is the R = (fit point) instance of KS Lemma 2.11/(28) with theta_ref = I, b_ref = 0, theta = d and B_+(I) = 0.

### Lemma FR (fit implies a small ridge value; proved, modulo C3)

*Statement.* On Fit_n intersected with E_sb, there is (R*, b*) in R_d x R with F_W(R*,b*;0) = 0 and
(2/d)||R*||_F^2 + b*^2 < A log d <= A L.

*Proof.*
1. Let S be a fit. Then g_1^T S g_1 = 1, so S is nonzero and Tr S > 0.
2. Put R* = d S/Tr S, which lies in R_d. Then g_i^T R* g_i = d/Tr S for every i, so
   <W_i,R*> = (d/Tr S - d)/sqrt(d) =: b* is the same for all i, and F_W(R*,b*;0) = 0.
3. If s* := (2/d)||R*||^2 + b*^2 >= A log d, then E_sb gives 0 = (1/n) sum(<W_i,R*> - b*)^2 >= c_sb s* > 0,
   a contradiction. []

### Parameters (proved, algebra)

Let beta > 0 satisfy **beta^7 d L^2 = 1**, that is beta = d^(-1/7) L^(-2/7). Set **gamma = beta/d**,
**h = beta L = d^(-1/7) L^(5/7)**, and eps = 1/n. Then beta <= 1, f_K^2 = K^2 h, and for
n in [d^2/5, d^2]:

    (a) n gamma >= d beta/5 = d^(6/7) L^(-2/7)/5            [-> infinity; >= n_0 for d >= d_0]
    (b) beta^-2 (n gamma)^(-1/2) <= sqrt5 beta^(-5/2) d^(-1/2) = sqrt5 h      [beta^-7 = d L^2]
    (c) beta^-2 d^(3/2)/n <= 5 beta^-2 d^(-1/2) <= 5h                      [beta^-6 <= beta^-7]
        (more precisely, beta^-2 d^(-1/2) = d^(-3/14) L^(4/7) = d^(-1/14) L^(-1/7) h = o(h))
    (d) gamma d log(1/eps) = beta log n <= 2 beta L = 2h                   [n <= d^2]
    (e) Lambda <= 1 + 3/beta <= 4/beta, since at R = I: (2/d)||I||^2 = 2 and B_+(I) = 0
    (f) sqrt(dim V) (tau/lambda + 1)/n <= d (C_reg d^(1/2)/2 + 1)/n <= 5(C_reg/2 + 1) d^(-1/2)
        [dim V = D - 1 <= d^2; tau <= C_reg d^(-1/2); lambda = 2/d]
    (g) E F_W(I,0;beta) = (1/2)E<W,I>^2 + beta (2/d) d = 1 + 2 beta <= 3
        [<W,I> = (||g||^2 - d)/sqrt(d), variance 2]

Then (25) together with (b), (e) and (f) gives

    |E Phi_W(D,B) - E Phi_G(D,B)| <= C_1 h,     C_1 := 16 C_KS (sqrt5 + 5(C_reg/2 + 1)).

### Events

- E_sb is from C3.
- E_anc := { eps F_W(I,0;beta) <= h }. By Markov and (g), P(E_anc^c) <= 3/(n h) <= 15 d^(-13/7) L^(-5/7).
- E_var := { Phi_W(D,B;beta,gamma) >= E Phi_W(D,B;beta,gamma) - h }. By Chebyshev, (26) and (e),
  P(E_var^c) <= 16 C_KS/(beta^2 n h^2) <= 80 C_KS d^(-2) beta^(-4) L^(-2) = 80 C_KS d^(-10/7) L^(-6/7).

All three events are functions of g only.

### Theorem U (proved, modulo C1-C5)

*Statement.* Set K_0 := (196 (A + 4 + C_1))^(1/2). For every K > K_0 there is d_0(K) such that for all
d >= d_0(K), with f = f_K(d) and n = m_+ = ceil((1+f) mu_d),

    P(Fit_n) <= 80 C_KS d^(-10/7) L^(-6/7) + 15 d^(-13/7) L^(-5/7) + 2 exp(-q_0^2 d^2/40).

*Proof.* Let d_0(K) be large enough that all of the following hold:
- f <= 1/2, f d^2 >= 168, f^2 d^2 >= 392 log 2 and d >= max(5, d_R);
- n in [d^2/5, 3d^2/10] and n gamma >= n_0.

These are eventual: f_K -> 0, f_K d^2 -> infinity, and (a).

**Step 1 (Gaussian side, deterministic).** Phi_G(D,B;beta,gamma) >= Phi_G(R_d) >= 0, since the barrier
and ridge terms are nonnegative and D is a subset of R_d. By GAP_G,
E Phi_G(D,B;beta,gamma) >= (f^2/98)(1 - exp(-f^2 d^2/392)) >= f^2/196.

**Step 2 (chain on the bad event).** Suppose g lies in Fit_n, E_sb, E_anc and E_var. Take (R*, b*) from
Lemma FR. Then F_W(R*,b*;beta) = beta s* < A beta L = A h. Lemma BR, (d) and E_anc give

    Phi_W(D,B) <= A h + h + 2h.

E_var and the mean comparison give

    f^2/196 <= E Phi_G(D,B) <= E Phi_W(D,B) + C_1 h <= Phi_W(D,B) + h + C_1 h <= (A + 4 + C_1) h.

Since f^2 = K^2 h, this gives K^2 <= 196 (A + 4 + C_1) = K_0^2, a contradiction.

**Step 3 (union bound).** Fit_n is contained in E_sb^c union E_anc^c union E_var^c. Subadditivity gives
the bound, using n >= d^2/5 in exp(-q_0^2 n/8). []

### Corollary U-seq (proved from Theorem U)

For K > K_0 and every n: N -> N with (1 + f_K(d)) mu_d <= n(d) eventually, fitProb d (n d) -> 0.

*Proof.* n(d) is an integer at least (1+f)mu_d, so n(d) >= m_+(d). fitProb is antitone in n
(model/monotone.lean: fitProb_antitone), and the bound in Theorem U tends to 0. []

**Compatibility with the lower side.** The lower side needs f >= K' d^(-1/14) L^(1/14). This is implied
by f_K eventually, since L^(5/14)/L^(1/14) -> infinity.

**Uniformity along the moving sequence (verified).**
- The only f-dependence is through n = m_+(d).
- C1 is non-asymptotic in (N, n), with constants depending only on K_feat (absolute).
- C3 is uniform over n in [d^2/5, 3d^2/10].
- GAP_G is explicit in f.
- The domain R_d^o, barrier B_+, theta = d and anchor (I,0) do not depend on f.
- KS Corollary 2.13 and KS Lemma 2.12 (both asymptotic, "probability tending to one") are **not** used
  as black boxes.

---

## 4. Audit of the handoff claims (joint_parameter_derivation.upper, GAP_G)

| Claim | Verdict |
|---|---|
| raw error C[beta^-2/(d sqrt gamma) + beta^-2 d^-1/2 + gamma d L + beta L] | verified; explicit form 16 C_KS beta^-2[sqrt5/(d sqrt gamma) + 5(C_reg/2+1) d^-1/2] + 3h + A beta L |
| Lambda_ref <= 3(1+beta^-1) <= 6/beta | verified; sharper Lambda <= 1 + 3/beta <= 4/beta |
| E F_Z(I,0;beta) = 1 + 2beta | verified for both W and G; only F_W is needed (Markov 3/(nh), not 6/(nh)) |
| theta <= 2d, B(I) = 0 | for the upper side theta = d (B_+); barrier removal is elementary (Lemma BR) |
| beta = d^-1/7 L^-2/7, gamma = beta/d, h = beta L and the four balances | verified (three equalities, plus beta^-2 d^-1/2 = d^-1/14 L^-1/7 h) |
| n gamma ~ d^6/7 L^-2/7 -> infinity | verified (n gamma >= d beta/5) |
| comparison failure C d^-10/7 L^-6/7 | verified (80 C_KS d^-10/7 L^-6/7) |
| anchor Markov C d^-13/7 L^-5/7 | verified (15 d^-13/7 L^-5/7) |
| ridge failure C d^-2 + C exp(-c d^2) | improved to 2 exp(-q_0^2 d^2/40); the d^-2 Chebyshev term of KS is unnecessary on the fit event |
| Gaussian escape exp(-c f^2 d^2) as a failure term | not needed as a failure term with the decoupled (25)+(26) route; it enters only as the factor (1 - exp(-f^2 d^2/392)) >= 1/2 |
| GAP_G Phi_G >= f^2/98 w.p. 1 - exp(-f^2 d^2/392) | verified; exact hypotheses d >= 5, 0 < f <= 1/2, f d^2 >= 168, (1+f)mu_d <= n <= d^2/2 |
| ridge-removal rate "must be audited from the proof" | done: KS Sec. 4.3 gives the KM event with probability >= 1 - 2exp(-q_0^2 n/8) and Chebyshev for B_I with 1 - O(1/n); only the former is used here |

---

## 5. Exact theorem interface for A05 and A06 (proposed Lean; NOT compiled)

**Probability normalization.**
- Use the project law gaussianSample d n on Fin n -> Fin d -> R, with values in ENNReal.
- Features are W_i(v) = (sqrt d)^-1 * (d * vecMulVec (v i) (v i) - 1), equivalently with g = sqrt(d) v.
- The Gaussian reference array lives on its own probability space
  (Measure.pi (fun _ : Fin n => frobGauss d), where frobGauss is the centered Gaussian on Sym_d with
  covariance (2/d) Id). It enters **only** through the real number E Phi_G.
- No coupling of W and G is needed.

**Measurability.**
- The fit event is measurable (model/invariance.lean: measurableSet_hasEllipsoidFit).
- The final union bound needs no measurability of E_sb, E_anc or E_var, because the Mathlib
  `measure_mono` and `measure_union_le` hold for arbitrary sets.
- Markov needs F_W(I,0;beta), a polynomial and hence measurable.
- Chebyshev needs Phi_W(D,B;beta,gamma) to be measurable and in L^2. It is an infimum of functions that
  are continuous in the sample, so it is upper semicontinuous and therefore Borel. Also
  0 <= Phi_W <= F_W(I,0;beta), which is in L^2.
- E Phi_G needs Phi_G measurable and nonnegative, by the same argument.

**Definitions (A06 owns them; suggested in tighter/features.lean and tighter/comparison.lean).**

    lossF (Z : Fin n → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (R) (b : ℝ) : ℝ :=
      (1/(2*n)) * ∑ i, (b - trace (Z i * R))^2 + β * ((2/d) * frobNormSq R + b^2)
    traceSimplexOpen d := {R | R.PosDef ∧ trace R = d}      -- R_d^o
    traceSimplex d     := {R | R.PosSemidef ∧ trace R = d}  -- R_d
    PhiB Z β γ := sInf ((fun p => lossF Z β p.1 p.2 - γ * log (det p.1)) '' (traceSimplexOpen d ×ˢ univ))
    Phi0closed Z := sInf ((fun p => lossF Z 0 p.1 p.2) '' (traceSimplex d ×ˢ univ))

**Named hypotheses for the conditional module (each discharged by a cited result).**

- H_mean (KS (25) specialized; owner A06): there are C_cmp and n_0 such that for all d >= 1, n >= 1,
  0 < β <= 1, γ > 0 with n γ >= n_0,
  |∫ PhiB (W v) β γ ∂gaussianSample d n - ∫ PhiB G β γ ∂frobGaussSample d n|
  <= C_cmp / β^2 * ((n γ)^(-1/2) + d^(3/2)/n).
- H_var (KS (26), W only; owner A06): variance (PhiB (W ·) β γ) (gaussianSample d n) <= C_var / (β^2 n)
  under the same hypotheses. It should also provide MemLp 2 and measurability.
- H_sb (C3; owner A06, ridge_removal): there are A, c_sb, q_0, d_R > 0 such that for d >= d_R and
  d^2/5 <= n <= 3d^2/10,
  gaussianSample d n {v | ¬ SmallBallGood A c_sb (W v)} <= 2 * exp(-q_0^2 n/8), where
  SmallBallGood A c Z := ∀ R ∈ traceSimplex d, ∀ b, (2/d)‖R‖_F^2 + b^2 >= A log d →
  (1/n) ∑ (trace(Z i R) - b)^2 >= c ((2/d)‖R‖_F^2 + b^2).
- H_gap (GAP_G; owner A04): for d >= 5, 0 < f <= 1/2, f d^2 >= 168 and (1+f)μ_d <= n <= d^2/2,
  frobGaussSample d n {G | f^2/98 <= Phi0closed G} >= 1 - exp(-f^2 d^2/392).

**Provable now (no analytic input; A06/A05).**
- barrier_removal_competitor (Lemma BR). It needs only R_eps >= eps I, so det R_eps >= eps^d, plus
  convexity of lossF.
- fit_imp_zero_loss and fit_ridge_small (Lemma FR, given SmallBallGood).
- markov_anchor: ∫ lossF (W v) β 1 0 = 1 + 2β.
- deterministic_contradiction: if f^2 = K^2 h, f^2/196 <= (A + 4 + C_1) h, h > 0 and
  K^2 > 196(A + 4 + C_1), then False.
- Scalars (A05): with β^7 d L^2 = 1, γ = β/d and h = βL, prove items (a)-(g) and the two probability
  exponents. Then prove f_K → 0, f_K d^2 → ∞, and that the m_+ window is eventual.

**Final upper interface (target for the coordinator).**

    theorem upper_quantitative_conditional (H_mean ...) (H_var ...) (H_sb ...) (H_gap ...) :
      ∃ K₀ C c : ℝ, 0 < K₀ ∧ ∀ K > K₀, ∃ d₀ : ℕ, ∀ d ≥ d₀,
        (fitProb d ⌈(1 + fK K d) * μ d⌉₊).toReal ≤
          C * (d^(-10/7:ℝ) * L d^(-6/7:ℝ) + d^(-13/7:ℝ) * L d^(-5/7:ℝ) + exp (-c * d^2))

    theorem upper_tendsto_zero_conditional (...) :
      ∃ K₀ > 0, ∀ K > K₀, ∀ n : ℕ → ℕ, (∀ᶠ d in atTop, (1 + fK K d) * μ d ≤ n d) →
        Tendsto (fun d => fitProb d (n d)) atTop (𝓝 0)

Here fK K d = K * d^(-1/14) * (log (e*d))^(5/14) and μ d = d(d+1)/4. These are conditional until
H_mean, H_var, H_sb and H_gap are proved in Lean.

---

## 6. Open items

- No Lean proof exists for C1 (the KS Lindeberg comparison and variance), C3 (the KM small-ball
  estimate and Lemma 4.3), or C4 (Gordon escape). Each is a separate formalization project.
- C1 was read rather than re-derived: Prop. 2.14 (38)-(39), Lemma 4.2 and Prop. 2.16 were checked
  step by step for logic, but not for every constant. C2's moment calculation was read, not re-derived.
- The KM15 Theorem 2.1 statement was taken from KS's usage (probability 1 - exp(-2t^2) with
  t = q_0 sqrt(n)/4, giving fraction >= q_0/2). The original paper was not re-opened.
