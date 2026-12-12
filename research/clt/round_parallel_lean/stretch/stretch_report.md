# A08 stretch report: hybrid leave-one-out localization

Status labels: **proved (prose)**, **cited** (a KS result used verbatim), **conditional**, **heuristic**, **open**.
No Lean code was written in this task (see Section 7).

Notation: the handoff's normalization. lambda = lambda_Sigma = 2/d. For (R,b), sigma^2(R,b) := (2/d)||R||_F^2 + b^2.
This equals E(<Z,R>-b)^2 for both Z=W and Z=G, and it equals S for the KS scale (S^(i) = sigma^2(theta^(i), b^(i))).
R_d = {R >= 0, Tr R = d}. n is in [d^2/5, 3d^2/10], and m = n-1. L = log(ed).

## 0. Summary

* **Proved (prose):** E[(S^(i))^2] <= C(1 + beta^(-2) d^(-2)), and E[S^(i)] satisfies the same bound. It holds uniformly over every hybrid pattern (any subset of rows are W rows, the rest G rows, all independent), every deleted row i, every convex domain D in R_d^o with I in D (this covers R_d^o and every spectral box {aI<R<bI, Tr R=d}), every barrier B >= 0 with B(I)=0, every gamma >= 0 and every beta > 0. For beta >= 1/d the bound is an absolute constant, which is stronger than the targeted C L^2. No log factor appears.
* The log d in KS Lemma 2.12 comes only from their generic matrix-Bernstein bound (73). For the actual Gaussian-point features the sharp covariance-estimation bound gives E||n^(-1) sum eps_j Z_j||_op <= C/d. The small-ball threshold is then an absolute constant A, not A log d.
* **Same input, ridge removal (proved, prose):** 0 <= Phi_W(R_d^o;beta) - Phi_W(R_d^o) <= C beta (no log d). It fails with probability at most exp(-c n) + C/n^2.
* **Conditional on the cited KS internals** (Props 2.14 (38),(39), 2.16, Lemma 4.2, Prop 2.6; see Section 3), the comparison of the barrier problems is:
  mean <= C[1/(d sqrt gamma) + 1/(beta sqrt d)], variance <= C/n, and tail P(> mean-bound + t) <= C/(n t^2).
  This is better than the handoff's conditional C[L^2/(d sqrt gamma) + L/(beta sqrt d)].
* **Window:**
  * UNSAT side: f = K d^(-1/8), with failure <= C d^(-3/2) + exp(-c d^(7/4)). This is conditional on the cited KS internals and on GAP_G.
  * SAT side: f = K d^(-1/8). This is conditional additionally on FIT_G, LOO_RESIDUAL and EXACT, with p_T unquantified exactly as in T1.
  * The sqrt(L) of the candidate d^(-1/8) sqrt(L) disappears.
* **Obstruction relocated, not removed:** the bottleneck is now beta^(-1) d^(-1/2) from Prop 2.16 (||Q^(i)||_op <= (2 beta lambda)^(-1)). This is exactly the kernel-direction inverse-Hessian (kernel-sensitivity) quantity that blocked our earlier route. KS do not control it. They pay beta^(-1) for it through Cauchy–Schwarz. Section 6 has details.

## 1. Deterministic anchor inequality (proved, prose)

Fix a hybrid array (Z_j)_{j != i}. Let F^(i) be the KS leave-one-out objective (33) on a convex D in R_d^o with I in D, a barrier B >= 0 with B(I) = 0, beta > 0 and gamma >= 0. Let (theta,b) be any point of the closure of D times R with F^(i)(theta,b) <= F^(i)(I,0). This includes the leave-one-out minimizer when gamma > 0, and closure minimizers when gamma = 0. Put
Y^(i) := (1/2n) sum_{j != i} <Z_j,I>^2 and S := sigma^2(theta,b). Since (2/d)||I||_F^2 = 2 and B(I) = 0,

  (1/2n) sum_{j!=i} (<Z_j,theta> - b)^2 + beta S + gamma B(theta) <= Y^(i) + 2 beta.

All terms are nonnegative, so:
* (A1) S <= 2 + Y^(i)/beta.
* (A2) (1/m) sum_{j!=i} (<Z_j,theta>-b)^2 <= (2n/m)(Y^(i) + 2 beta). For beta <= 1 and n >= 101 (so n/m <= 1.01) this is <= 2.1 Y^(i) + 5.

## 2. Hybrid small-ball localization (proved, prose)

**Moments (proved).** For Z ~ W, <Z,R> = (g^T R g - Tr R)/sqrt d is a degree-2 Gaussian chaos. For Z ~ G it is Gaussian. Both have variance (2/d)||R||_F^2. Gaussian hypercontractivity gives ||X||_q <= (q-1)||X||_2 for degree <= 2 chaos.
Set f_{R,b}(z) := (<z,R>-b)/sigma(R,b). Then:
* E f(Z)^2 = 1.
* ||<Z,R>-b||_4 <= 3 sqrt(2/d)||R||_F + |b| <= sqrt(10) sigma, so E f(Z)^4 <= 100.
* Paley–Zygmund gives P(|f(Z)| >= 1/2) >= (9/16)/100 =: q0. This holds for **each** row law separately.

**Lemma C (operator norm of signed hybrid sums, proved from standard results).**
Claim: for any hybrid (Z_j)_{j in J}, |J| = m >= d, E||sum_j eps_j Z_j||_op <= C1 sqrt(m).
Split J into a W part J_W and a G part J_G.
* G part: sum_{J_G} eps_j G_j has the law of sqrt(|J_G|) G. G = X/sqrt d with X a GOE-type matrix (diagonal N(0,2), off-diagonal N(0,1)), so E||G||_op <= C (Vershynin HDP Cor. 4.4.8).
* W part: the X_j = W_j are centered and independent, so E||sum eps_j W_j|| <= 2 E||sum W_j|| (Ledoux–Talagrand Lemma 6.3). Covariance estimation for Gaussian vectors (HDP Thm 4.7.1) gives E||sum_{J_W}(g g^T - I)|| <= C(sqrt(|J_W| d) + d). Dividing by sqrt d gives C(sqrt|J_W| + sqrt d).

Heuristic sanity check (not a proof): d·E||n^(-1) sum eps_j W_j||_op is approximately 4.0 for d = 20, 40, 80, 120 with n = d^2/4. There is no log growth.

**Lemma B (non-i.i.d. small ball, proved).**
Setting: independent rows Z_1..Z_m, each W- or G-distributed, with m >= d^2/6 and m >= m0. Let A be a large absolute constant.
Claim: with probability >= 1 - exp(-q0^2 m/8), every (R,b) in R_d x R with sigma^2(R,b) >= A satisfies
  (1/m) sum_j (<Z_j,R> - b)^2 >= c_sb sigma^2(R,b),  where c_sb = q0/32.

Proof:
1. Let phi be 0 on [-1/4,1/4], 1 off (-1/2,1/2), and linear in between. Then phi is 4-Lipschitz, phi(0) = 0 and t^2 >= phi(t)/16. So (1/m) sum f(Z_j)^2 >= (q0 - Psi)/16, where Psi := sup_f |(1/m) sum(phi(f(Z_j)) - E phi(f(Z_j)))|. Here E phi(f(Z_j)) >= q0 for every j.
2. The parameter set is separable and f is continuous in (R,b), so the sup can be taken over a countable set.
3. Bounded differences: changing one row changes Psi by at most 1/m. McDiarmid gives P(Psi >= E Psi + q0/4) <= exp(-q0^2 m/8).
4. Symmetrization for independent, non-identically distributed processes (van der Vaart–Wellner Lemma 2.3.1), followed by Ledoux–Talagrand contraction (Thm 4.12), gives E Psi <= 16 R_m.
5. Here R_m := E sup_f |(1/m) sum eps_j f(Z_j)|. Since ||R||_* = d on R_d and |b| <= sigma, Lemma C gives R_m <= (d/sqrt A)·C1/sqrt m + m^(-1/2) <= 3 C1/sqrt A + m^(-1/2).
6. Choose A with 48 C1/sqrt A <= q0/8, and m0 with 16 m0^(-1/2) <= q0/8. Then E Psi <= q0/4, and off the exceptional event Psi <= q0/2. ∎

Nothing in the proof uses identical distribution. Only the per-row Paley–Zygmund bound and the hybrid Lemma C enter.

**Anchor event (proved).** X_j := <Z_j,I>^2 has E X_j = 2 for both laws, and E X_j^4 <= 7^8·16. A fourth-moment expansion gives P((1/m) sum_{j!=i} X_j > 3) <= C/m^2. On this event Y^(i) <= 3m/(2n) <= 3/2.

**Main Lemma (hybrid scale moments, proved, prose).** Let d >= d0. Uniformly over all hybrid patterns, i, D, B, gamma >= 0 and beta > 0 as in Section 1, and every sublevel point (in particular the minimizer):
  on E_i := (small-ball event for rows j != i) ∩ (anchor event), S^(i) <= A' := max(A, 9/c_sb, 5);
  E[(S^(i))^2] <= A'^2 + C(1 + beta^(-2))/m <= C(1 + beta^(-2) d^(-2)), and E[S^(i)] <= the same.
Proof: suppose beta <= 1 and S >= A. Then Lemma B and (A2) give c_sb S <= 2.1·(3/2) + 5 < 9. Suppose beta > 1. Then (A1) gives S <= 2 + 3/2. Off E_i, use (A1): E[S^2 1_{E_i^c}] <= (E(2+Y/beta)^4)^(1/2) P(E_i^c)^(1/2) <= C(1+beta^(-2))·(e^(-cm) + C/m^2)^(1/2). ∎
The bad-event moment is explicit. For beta >= 1/d (the case we use) the bound is an absolute constant.

**Ridge removal (proved, prose).** Apply Lemma B and the anchor event to the full W array, with the unregularized closure minimizer (R*,b*) on R_d. Its loss is <= (1/n) sum <W_j,I>^2 <= 3, so sigma^2(R*,b*) <= max(A, 3/c_sb). Testing Phi_W(R_d^o;beta) at (R*,b*) (open = closure by continuity) gives 0 <= Phi_W(R_d^o;beta) - Phi_W(R_d^o) <= C_rr beta for all beta > 0. This fails with probability at most exp(-cn) + C/n^2. It is KS Lemma 2.12 without the log d, with an explicit rate.

**Leave-one-out byproduct (proved).** On the box with gamma = 0, every leave-one-out optimizer has ||R^(i)||_F^2 <= A' d/2 and |c^(i)| <= sqrt(A'). For all i simultaneously this fails with probability at most n e^(-cm) + C/n. Also, inserting a row cannot increase that row's residual: |<W_i,Rhat>-chat| <= |<W_i,R^(i)>-c^(i)|, by comparing optimal values. This supports LOO_RESIDUAL independently of the value of beta.

## 3. Rederived comparison (conditional on cited KS internals)

KS's proof of Theorem 2.9 uses Lambda_ref in exactly one place, (37), followed by the final absorption beta^(-1) E S <= Lambda_ref^2. Everything else is deterministic or conditional on F^(i):
* (38): needs only (F1) for the inserted row (for W, K = 3 by hypercontractivity).
* (39) and Lemma 4.2: need n gamma >= n0, universal.
* Prop 2.16: ||Q^(i)||_op <= (2 beta lambda)^(-1), and (F2) with tau <= C d^(-1/2) from Prop 2.6.
* (36): needs nothing further.
All of these hold verbatim for the Lindeberg hybrids Z^[i], and for the all-W / all-G arrays used in Efron–Stein. Write M_k := sup over hybrids and i of E(S^(i))^k. Then:

  |E Phi_W(D,B;beta,gamma) - E Phi_G(D,B;beta,gamma)| <= C[(n gamma)^(-1/2)(1 + M_2) + beta^(-1) n^(-1) sqrt(dim V)(tau/lambda + 1) M_1]
                                                     <= C[1/(d sqrt gamma) + 1/(beta sqrt d)],
  Var Phi_W + Var Phi_G <= C M_2/n <= C/n,
  P(|Phi_W - Phi_G| > C[1/(d sqrt gamma) + 1/(beta sqrt d)] + t) <= C/(n t^2).

These hold for beta >= 1/d and n gamma >= n0.

The step sqrt(dim V)(tau/lambda+1)/n <= C d·d^(1/2)/d^2 = C d^(-1/2) uses dim V = D-1 <= d^2, tau <= C d^(-1/2) and lambda = 2/d. Status: **proved given the cited KS propositions**. Those propositions are KS-proved, not re-audited line by line here, beyond the dependency check above.

## 4. Rate calculation and probability check

Parameters: beta = d^(-1/4), gamma = d^(-4/3) L^(-2/3), epsilon = 1/n, t = h := d^(-1/4).
* (n gamma)^(-1/2) <= C d^(-1/3) L^(1/3).
* gamma·(2d)·log n <= C d^(-1/3) L^(1/3).
* beta^(-1) d^(-1/2) = d^(-1/4).
* ridge C beta = C d^(-1/4).
* n gamma >= d^(2/3) L^(-2/3)/5 -> infinity, so n gamma >= n0 eventually, and beta >= 1/d.
Total value error: C* d^(-1/4).

**UNSAT** at n = ceil((1+f) mu_d). The chain is:

  Phi_W(R°) >= Phi_W(R°;beta) - C beta >= Phi_W(R°,B+;beta,gamma) - eps F_W(I,0;beta) - gamma d log n >= Phi_G(R°) - C* d^(-1/4).

It holds outside events of probability:
* comparison: C/(n h^2) <= C d^(-3/2);
* anchor Markov: 3/(n h) <= C d^(-7/4);
* ridge removal: e^(-cn) + C/n^2.

GAP_G (Phi_G(R°) >= f^2/98 except with probability exp(-f^2 d^2/392)) then gives Phi_W(R°) > 0, hence no fit, once f >= K d^(-1/8).
Total failure: C d^(-3/2) + exp(-c d^(7/4)).

The handoff's probability check also works. The generic variance beta^(-2)/n = O(d^(-3/2)) at threshold d^(-1/4) L costs O(d^(-1) L^(-2)). With the improved variance C/n the cost is O(d^(-3/2)). Either suffices.

**SAT** at n = floor((1-f) mu_d), on the box a = f/98, b = 2450/f with B_{a,b} (parameter 2d, B(I) = 0).
* The Main Lemma covers this domain.
* Phi_W(box;beta) <= Phi_G(box;beta) + C* d^(-1/4) <= 1250 beta + C* d^(-1/4) = C d^(-1/4). This uses the FIT_G witness strictly inside the box, with ||R_G||_F <= 25 sqrt d.
* Hence ||y||_2 <= C d sqrt(beta) = C d^(7/8).
* LOO_RESIDUAL: ||y||_inf <= C sqrt(L). This is beta-robust by Section 2.
* EXACT: ||Delta_y||_op <= C(d^(-1/8) + L^(9/2) d^(-1/2)) < f/196 once f >= K d^(-1/8).
Failure terms:
* C d^(-3/2) (comparison);
* C d^(-7/4) (anchor);
* FIT_G: 2 exp(-c f^2 d^2) + C e^(-cd);
* the Hanson–Wright and leave-one-out union bound;
* **p_T(d) -> 0, unquantified**.

Window claimed: **conditional** two-sided relative slack f = K d^(-1/8). The inputs are the cited KS internals of Thm 2.9, GAP_G and Section 2 (UNSAT side), plus FIT_G, LOO_RESIDUAL and EXACT (SAT side). These are exactly T1's external inputs, with Thm 2.9's (37) replaced by the Main Lemma, and Lemma 2.12 replaced by the log-free ridge removal.

## 5. Required-audit checklist

* Independent non-identically distributed rows: done (Lemma B, Lemma C).
* Barrier and row deletion uniform: done. Only B >= 0, B(I) = 0 and the sublevel property are used. The rows j != i are handled directly.
* Uniformity in beta and gamma: done, all beta > 0 and gamma >= 0. The bound is constant for beta >= 1/d.
* Bad-event moments: done, explicit: C(1+beta^(-2))/m.
* Spectral box on the SAT side: done, since the box is in R_d^o and contains I.

## 6. Prior obstruction

Our earlier route stalled on a signed leave-one-out / kernel-sensitivity estimate: inverse-Hessian control in near-kernel directions. KS's localization does **not** avoid this. It sidesteps it by the ridge: ||Q^(i)||_op <= (2 beta lambda)^(-1), together with Cauchy–Schwarz on E_i[r^2 |l - lbar|]. This produces the term beta^(-1) d^(-1/2), which after this work is the binding term (balanced against the ridge cost beta, giving d^(-1/4) and slack d^(-1/8)).

For n < dim V (both endpoints, n ≈ dim V / 2) the loss Hessian has a kernel of dimension about d^2/4. There Q^(i) ≈ (2 beta lambda + gamma·barrier)^(-1), so ||Q^(i)||_F is genuinely of order beta^(-1) lambda^(-1) d. The bound is tight for this method.

Going beyond d^(-1/8) needs a **signed** estimate of E_i[r^2 (l - lbar)]_W - E_i[r^2 (l - lbar)]_G. This is a fourth-order mixed moment of W versus G contracted against (theta^(i), Q^(i)). It is the same kernel-sensitivity gap as before. **Open.**

## 7. Recommendation on formalization

Do not divert T1. The d^(-1/8) route reuses T1's external inputs, but it needs a *modified* KS Theorem 2.9 (25'),(26'), which is not a printed statement. A formal contract would have to carry it as a new named hypothesis, or formalize the Lindeberg proof.

Lemmas B and C need symmetrization, contraction, McDiarmid, Gaussian covariance estimation and hypercontractivity, which are likely absent from Mathlib, so they are expensive.

Suggested order:
1. Independent mathematical review of Sections 2–3.
2. If the review accepts them, A06/A02 can adopt the log-free ridge removal (C beta) even inside T1's Lambda_ref-based chain. That removes the L-factor from T1's upper ridge term. The scalar rebalance is left to the scalar worker. With the Lambda-free comparison of Section 3, T1 itself is superseded.
3. The cheap Lean piece is the scalar algebra for beta = d^(-1/4), gamma = d^(-4/3) L^(-2/3).
