# Remarks on the paper

Carrying the paper's argument through a proof assistant requires every step to be stated and checked,
which exposed a few places where the written proof leaves a step implicit, states a hypothesis too
weakly or contains a typo. These remarks are offered as constructive comments on the paper
([arXiv:2608.12415](https://arxiv.org/abs/2608.12415)), whose authors' results this project builds on.
We found no evidence that either main theorem is false: each missing step looks fixable with tools
already in the paper, and numerically each needed statement holds with a comfortable margin.

Each point was checked twice, once against the text and once by redoing the mathematics (with
numerics where useful). Text inside `%` comments or `\begin{comment}` was not counted as the paper
addressing a point. Where a draft in a comment already contains the fix, we say so. Line numbers refer
to the source files. Section 1 collects missing steps in the rigorous argument, Section 2 missing
hypotheses and imprecisions, Section 3 typos, and Section 4 items that were flagged and then refuted.

> **Version.** The remarks below cite the TeX sources of the earlier version (file names and line numbers).
> The canonical text is now the November 3, 2026 version
> ([STOC 2027 #193](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/193.pdf)). The table
> "Status against the canonical version" records, item by item, what the new text does. Line numbers in the
> table are lines of the `pdftotext -layout` extraction of that PDF. The checks were made by reading the
> text; "resolved" means the specific step flagged is now stated and argued, not that every step of the
> new argument was verified.

## Status against the canonical version

| Item | Status | Where in the canonical text, and what is left |
|---|---|---|
| 1.1 `‖Π^⊥I‖_op` | RESOLVED at the paper's scale | Cor. B.4 / Lemma 5.11 (`o(δ)`, `δ = (loglog d)^(−a/2)`). Not sharp at the polynomial scale; see [Correspondence with the paper](paper-lean-map.md) and [Notes on the projection gap](projection-gap-attempt.md). |
| 1.2 `m×m` vs `d×d` truncation | RESOLVED, with caveats | `UpdateErr` is now the lifted `d×d` error (§5.2); Lemma A.1 splits at `L = C₀ log d` (crude bound above, charging bounds between `D` and `L`) and states that a scalar bound followed by a direct lift would not suffice. Several steps are asserted ("same gain by Lemmas 4.3 and 4.22"), and the final count is a sketch. |
| 1.2 minor point (`ε_A` rate; `ε_sp` used for `ε_A`) | STILL PRESENT, mostly moot | Lemma 2.17 still has `± o_d(1)`, §6.2 still `ε_A = o_d(1)`; the edge of `Q*` is still used for Lemma 6.8 (4410–4424). Lemma A.1 needs only a fixed thickening. |
| 1.3 `Q₀` not exactly feasible; residue | RESOLVED | `InitErr := Q₀ + C_F·R` carried through `IterErr`, the final witness and the dual (§5.2, Prop. 5.15, Lemma A.1, §A.2). The identity-part cancellation is explicit (exact trace identities, ~3249–3271). |
| 1.3 `s = 1 + o(1)` | RESOLVED | Lemma 4.14: `s = 1 − 2γ + o_d(1)`; Lemma B.3: `s = 1 − 2γ + O(κ_D)`. |
| 2.1 dual margin for `F` vs `F_δ` | RESOLVED | Wrap-up cites Lemma A.3, which redoes `c_R` for the shifted truncated dual and takes `γ_+ = 1/2 + Kδ`, `K` "sufficiently large" (needs `K > c/4` for `A_δ ≤ 1 + cδ`; never made explicit). The `4/(3π)` remark is outdated: the text no longer claims `γ_+ = 1/2 + Θ(δ)` for any constant. §3.2 Claim 3.6 keeps the `F`-only computation as a heuristic. |
| 2.2 final witness omits iteration error | RESOLVED | Lemma 6.9 and A.1: `DE := (correct(H^prop_{t*}) − IterErr_{t*})/C_F`, `Λ := F^{≤D}(Q_{t*})/C_F + DE`, with `‖DE‖ = o(δ)` by (14), (15). |
| 2.3 calibration of `γ` | MOSTLY RESOLVED | Claim 6.7 uses an intermediate-value argument in the multiplier `λ_D(γ)`. Lemma 6.3 now carries a `γ`-dependent error but has no proof. Claims 6.4 and 6.7 duplicate each other and 6.4 is still cited. Integer `m` is still not mentioned (presentational). |
| 2.4 monotonicity in `m` | STILL PRESENT | No coupling or monotonicity remark. Thm 1.1 is proved at `m = (1 − Θ(δ))d²/4`; the Thm 1.2 wrap-up never says which `m` it treats. |
| 2.5 outer truncation | PARTLY RESOLVED | Claim 6.5 has the interval `[−2−ϵ_sp, 2+ϵ_sp]`. The exponent is still `exp(D·ϵ_sp)` (should be `exp(O(D√ϵ_sp))`), and the claim has only "standard results" as proof (4128). The use at 4421–4423 is fine. |
| 2.6 Woodbury hypotheses | PARTLY RESOLVED | Fact 4.12 states the invertibility criterion; Fact 4.13 still omits `C⁻¹ + VA⁻¹U` invertible; Lemma 2.18 still has no "w.h.p., `A` invertible, `s² ≠ ru`" (supplied informally at 2372, Cor. 4.15). |
| 2.7 `γ^((t−1)/2)` factor in the error lemma | RESOLVED in substance | Lemma 4.22 carries `√γ^(t−1)` and the Lemma 4.10 proof uses it. Leftovers: the proof of Lemma 4.3 (2836) still says `O(poly(t)/√d)`; Claim 4.23 gives `4(t−1)√γ^(t−1)`, which vanishes at `t = 1`. |
| 2.8 `S_0` two roles | RESOLVED | 1597: "take `S_0 = γ/(1−γ)·C_F²`"; the `γ = 1/2` specialization is separate (1610). |
| Addendum (`spec(A)` edge rate) | NOT quantified | Lemma 2.17 still `± o_d(1)`; Lemma 4.10 is multiplicative, `‖Y‖ ≤ (1+o_d(1))2√γ`. The proof implies about `d^(−1/2+o(1))` in the moment bound. |

Section 3 (typos), same version:

| # | Status | Canonical text |
|---|---|---|
| 1 | FIXED | `IterErr_i` sums `s = 0..i−1` (3481); `Δ_{t*}` defined at 4704. |
| 2 | STILL PRESENT (cosmetic) | Prop. 2.3 says "For any `i ≥ 1`" (531); the proof starts at `i = 0` (547). |
| 3 | PARTLY FIXED | `√Var` is now there (4346–4349); the `c_corr(τ)·M_τ` slip is gone. |
| 4 | GONE | Replaced by the reference to Cor. B.4 (1811). Claim 6.14 item 1 still has `‖Π^⊥I‖_F² = Õ(√d)`, loose but true. |
| 5 | STILL PRESENT | Line 398: `R := L M⁻¹ η` (the `*` is missing; the notation list at 272 is correct). |
| 6 | PARTLY FIXED | `correct(τ)` at 510, 1316, 1630 now agrees; the `γ`-only flip is gone. Still present: "Let `η_τ := L(η_τ)`" (1653), and Lemma 5.1 (2875) defines `correct(τ)` with the opposite overall sign from 1630 (harmless for variance). |
| 7 | FIXED | Dual recurrence has `SW_0` with coefficient 1 (2013–2018). |
| 8 | STILL PRESENT | `P_0(A) = I_d` (2118) and `Error_1(A) = (1/d)I_d + M_D` (2141), where `I_m` is meant. |
| 9 | STILL PRESENT (conditional, true) | Claim 6.10 (4375): "`D = t* = (log d)^a`"; the parameter block (4362) has `(loglog d)^a`. |
| 10 | GONE | No `s = −(1−γ)`; the scalars read `u = −1 + γ + o(1)`. |
| 11 | STILL PRESENT | Final Woodbury display (2396–2397): `η·1_mᵀ + 1_mᵀ·η`; eq. (10) at 2331 is right. |
| 12 | STILL PRESENT | `M_{B⁻¹(ψ)}` for `M_{T⁻¹(ψ)}` (3133); `T⁻¹(τ)` cited where `B⁻¹(τ)` is meant (3142–3145). |

New slips seen while checking: Lemma 4.10's proof has `c_t(t)` where `c_t(2q)` is meant and mismatched sum
limits (2306); its proof targets `(1+o(1))` but ends with `O(1)·m·(2√γ)^(2q)` (2314), which is fine after the
`2q`-th root.

## How the formalization treats each item

The Lean proof is complete (no `sorry`; every project declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`; see [Building and checking](../../docs/building.md)). It does not follow the
paper's Marchenko–Pastur / Woodbury route, so most items below are bypassed or replaced by a proved
statement rather than repaired in place. Declaration names are in
[Correspondence with the paper](paper-lean-map.md); the paper's own text is unchanged by this table.

| Item | In the formalization |
|---|---|
| 1.1 no bound on `‖Π^⊥I‖_op` | Needed and proved. `proof/ridge/dual_gap.lean` bounds the projection gap of the actual dual witness at the refutation sample, with radius `d^(−1/14)`. |
| 1.2 MP truncation for `d×d` matrices | The deterministic inverse/window estimates and their transfer to `d×d` matrices are proved (`graph/mp/inverse`, `mp_inverse_matrix_transfer`, `mp_inverse_logarithmic_cutoff`); the probabilistic vertical correction is `OriginalGraphEstimates.vertical`, proved by `proof/` (steps 1–2). |
| 1.3 initialization residue `Q₀` vs `calR` | The seed estimate compares the raw seed expansion with the exact `calR` (`OriginalGraphEstimates.seed`), proved by steps 3–5 in `proof/`, including the diagonal and trace parts. |
| 2.1 dual margin, `F` vs `F_δ` | Avoided. `quantitative/scalars:cR_sq_sub_sq` and `quantitative/rounding_asymptotics:cR_relative_margin` are stated for a general coefficient mass `A`, so the margin is computed for the activation actually used (`positiveLocalizedActivation`), not for `F = 2x₊`. |
| 2.2 accumulated iteration error | There is no iteration. The witnesses are single matrices built from a hereditary truncation, and the constraints hold exactly (`linalg/duality:primalWitness_eq`, `constraintMap_primalWitness`); the error terms are explicit (`graph/size_witness:primalWitness_split`, `dualWitness_split`). |
| 2.3 calibration of `γ` | Replaced by explicit integer sample sizes `sampleMinus`, `samplePlus` with the stated bounds (`definitions:sharpenedSetup`, `quantitative/calibration`, `quantitative/rounding_asymptotics`); the rounding of `m` is handled there. |
| 2.4 monotonicity in `m` | Proved: `model/monotone:fitProb_antitone`, `noFitProb_monotone`, with `model/monotone:tendsto_one_of_antitone_single`. |
| 2.5 `clm:outer-truncation` | Replaced by the explicit floor of `positiveLocalizedActivation` on an enlarged interval (`quantitative/calibration:positiveLocalizedActivation_eventually_outer`, `quantitative/localized_positive`). |
| 2.6 Woodbury / `M⁻¹` hypotheses | `M` invertible is proved almost surely for `m ≤ d(d+1)/2` (`random_matrix/hermite_contractions:gaussianSample_gram_singular`), with no Woodbury step. |
| 2.7 `lem:mp-error-quant` too weak | Not used: the spectral-radius route is not formalized ([Correspondence with the paper](paper-lean-map.md) §6). |
| 2.8 `S_0` in the overview recursion | Not used: the recursion is replaced by scalar branching (`quantitative/size_recursion`). |
| 3 (typos) | Not formalized; no declaration refers to the mistyped formulas. Where a sign matters, the Lean definitions follow the correct form (`linalg/operators:corrPrimal`, `corrDual`). |

---

## 1. Possible genuine gaps

### 1.1 No operator-norm bound on Π^⊥I, which the dual PSD step needs

*(Addressed in the canonical version by Lemma 5.11 and Corollary B.4; the text below describes the earlier version.)*

**Issue.** The dual witness subtracts Π^⊥I in the live text:
- refutation_overview.tex:256: `Λ_R := (1/C_F)F(W) − Π^⊥ I_d`
- defer_constructon.tex:74: `(1/C_F)F^{≤D}(W) − Π^⊥ I`

This term is unavoidable. Λ_R must lie in S, and Π^⊥I is exactly the S^⊥-part of the leading identity term.

PSD-ness is concluded at verification-param.tex:268 ("Combining the above, we conclude that Λ_R ⪰ 0"). "The above" provides only two things:
- the spectral floor (δ/C_δ − o(δ))I of the F_δ part (verification-param.tex:160-162, truncation.tex:114);
- the o(δ) truncation, intersection and termination errors.

So the step needs λ_max(Π^⊥I) < δ/C_δ − o(δ), with δ = 1/poly(log log d). The paper bounds Π^⊥I only in Frobenius norm:
- clm:refutation-aux-bounds item 1 (verification-param.tex:305) states ‖Π^⊥I‖_F² = Õ(√d).
- Its proof (MP_appendix.tex:533-549) actually shows E‖·‖_F² = O(1).

That bound is used only for the objective value, and it gives only ‖Π^⊥I‖_op = O(1). A grep finds no spectral statement about Π^⊥I anywhere, including in comments.

Observation 1 (refutation_overview.tex:55) reads "‖Π^⊥I_d‖_Frob = Õ(1) = O(1/√d)", which contradicts itself. It carries the visible note `\jnote{check what condition on Π^⊥ I_d is most convenient}`. We suspect O(1/√d) was meant for the operator norm.

The bound does not follow from what is proved:
- Π^⊥ is a Frobenius-orthogonal projection, not an operator-norm contraction. So ‖I − (d/m)Σv_iv_iᵀ‖_op = O(d^{-1/2}) does not transfer to Π^⊥I.
- Writing Π^⊥I = (I − calR) − L*M^{-1}1 expresses it as a difference of two Θ(1)-norm matrices.

**Numerics** (d = 16–60):
- ‖Π^⊥I‖_op ≈ 2.7–2.9/√d at γ ≈ 0.52–0.55, with fitted exponent −0.48.
- ‖Π^⊥I‖_F² ≈ 2(1−γ)/γ.
- The top eigenvalue is positive and is the largest in absolute value, so the subtracted term does hurt PSD-ness.

So the bound is very likely true. It is missing, not false.

**Suggested fix.**
1. Add a lemma: w.h.p. ‖Π^⊥I‖_op ≤ d^{-1/2+o(1)}. Any o(δ) bound would do, and only λ_max is needed. One route:
   - Use the Woodbury form ΠI = (s·L*A^{-1}η − u·L*A^{-1}1)/(s² − ru), which we checked numerically to 1e-15.
   - Split Π^⊥I = (Tr(Π^⊥I)/d)·I + T. The identity part is O(1/d), because Tr Π^⊥I = ‖Π^⊥I‖_F² = O(1).
   - Bound the traceless part T with the MP/graph-matrix block-value bounds, after the identity terms cancel.
2. At verification-param.tex:268, state Λ_R ⪰ (δ/C_δ − o(δ) − λ_max(Π^⊥I))·I and cite the new lemma.
3. Rewrite Observation 1 as "‖Π^⊥I‖_F = O(1) (objective); ‖Π^⊥I‖_op = Õ(d^{-1/2}) (PSD-ness)", and drop the jnote.
4. Optionally tighten clm:refutation-aux-bounds item 1 to ‖Π^⊥I‖_F² = O(1).

See also 2.1. The live dual uses the unshifted F, whose λ_min ≈ 0, so even an operator-norm bound would not give PSD-ness without switching to F_δ.

### 1.2 The MP-truncation bound is proved for m×m matrices; the d×d bound actually used is never derived

**Issue.**
- lem:mp-inverse-edge-thickening (truncation.tex:862; proof at defer_truncation.tex:269-306) bounds the m×m quantity ‖A^{-1} − (A^{-1})_{≤D}‖_sp. Its proof is scalar functional calculus.
- The MP-truncation error that enters the witness is the d×d matrix UpdateErr(i) = corr^{≤D}_prop(H) − corr(H) (iterative_graph.tex:84-90). Its MP-tail part is essentially L*(M^{-1} − M^{-1}_{≤D})L(H), plus Woodbury pieces.
- iterative_graph.tex:7 and :112, and vertical.tex:32, defer this to sec:formal-truncation. That section contains only the m×m lemma.
- lem:error-vertical (defer_charging.tex:44-49) handles only degrees t ≤ D, through lem:mp-error-quant.
- verification-param.tex:130-147 then compares the m×m bound directly with the d×d floor δ: "the positive spectral floor δ dominates every truncation and termination error". MP_appendix.tex:567-568 makes the same assertion.

The transfer is not routine. The naive bound ‖L*‖·‖E‖·‖L(H)‖₂ loses a factor of about √d, since ‖L(H)‖₂ ≈ √(γ d Var H) (checked numerically). The gain available is only poly(D)·2^{-Θ(D)} with D = poly(log log d), which cannot absorb √d.

Numerically, for the actual smooth tail function the d×d/m×m ratio stays at about 1.5 for d = 30–110, so the statement is very likely true. A proof has to use the structure of f(A). The only text that claims "‖IterErr‖_sp = o(δ)" or "MP tail controlled by Lemma 6.8" is commented out (defer_constructon.tex:168-175 and 180-403).

**Minor companion point.** ε_A is never quantified. lem:spectral-radius-A gives only ±o_d(1) (overview.tex:2160), and truncation.tex:857 says only ε_A = o_d(1). verification-param.tex:121-131 then plugs in ε_sp, the spectral edge of Q*, in place of ε_A. The paper's own tools give the rate: the trace bound in Ainverse.tex:358-430 with q = log⁴ d, combined with cor:trace-to-norm-quant, yields ε_A = O(log^{-2} d). That rate suffices.

**Suggested fix.**
1. Add an explicit d×d lemma bounding ‖L*(M^{-1} − M^{-1}_{≤D})L(H)‖_op for the H that occur: H_i^prop, and η for the initialization. Possible routes:
   - Use A^{-1} − p_D(A) = (−1)^{D+1}A^{-1}(q_{D+1} + γq_D)(A)/(1−γ), and bound the resulting degree-(D+1) graph-matrix terms with the lem:mp-error-quant / LCP machinery.
   - Alternatively, handle D < t ≤ C log d by graph-matrix bounds and t > C log d by the crude poly(d)·γ^{t/2} bound.
   - In either case, treat the Woodbury rank-2 pieces separately.
2. Sum over the t* updates and the initialization, and state ‖Σ_s UpdateErr_MP(s)‖_op = o(δ) explicitly.
3. State ε_A = O(log^{-2} d) in lem:spectral-radius-A, and use ε_A instead of ε_sp at verification-param.tex:121-131.

### 1.3 Initialization: Q_0 = −C_F·Proper(calR) is not exactly feasible, the stated reason for dropping the rest is wrong, and the residue is never tracked

**Issue.**
- iterative_graph.tex:48-50 says Q_0 := −C_F·Proper(calR) "so that I + Q_0/C_F satisfies the affine constraints". That holds only if calR − Proper(calR) ∈ ker L, which is false. Numerically ‖L(diag calR)‖₂ ≈ 0.7–1.3.
- Proper keeps only the off-diagonal proper shapes of the first Woodbury term (Qapprox.tex:24-31). It drops two pieces, each Θ(1) in operator norm:
  - The second Woodbury term −(u+s)/(s²−ru)·L*A^{-1}1. Qapprox.tex:17 calls it "an o_d(1) error term". Numerically ‖·‖_op ≈ 0.4–0.9 at γ = 0.3 and 0.9–1.5 at γ = 0.45, essentially κ·I with no decay in d.
  - The diagonal of the first term. overview.tex:2687 calls it "negligible", but its identity part is ≈ −κ·I.

These two identity parts cancel, because Tr calR = d(s+u)/(s²−ru) = O(1). Numerically the combined residue decays like ≈ d^{-0.4}, so the conclusion "Q_0 = proper + o(1)" is plausibly right. But the paper neither states nor proves the cancellation, and it argues each piece is negligible on its own, which is false.

Further points:
- The authors appear aware: there is a hidden `\jnote` after overview.tex:2705 ("the rank-2 component for Q_0 is not by itself negligible …"). It is not rendered, since \showauthornotes=0.
- Deferring the η_∅ case to HKPX23 (defer_charging.tex:287) does not cover this. There γ = O(c), so a Θ(γ) term is harmless, but here γ ≈ 1/2.
- No initialization-error term appears anywhere:
  - IterErr and prop:concrete-iteration-invariant (iterative_graph.tex:93-111) have none.
  - truncation.tex:912 ("other than terms in the initial Q_0 …") and verification-param.tex:166-172 treat the initialization as exact.
- truncation.tex:76 instead uses the exact calR with the opposite sign, which is inconsistent with iterative_graph.tex:48.
- The exact choice Q_0 := −C_δ calR appears only in a comment (defer_constructon.tex:219).
- The dual side, W_0 = C_F c_R Proper(calR) (defer_constructon.tex:55), has the same omission, and Π^⊥Proper(calR) ≠ 0 there.

**Related, harmless.** lem:hyper-parameter-bounds (Ainverse.tex:515-530) states s = 1 + o_d(1), and scalar.tex:136 and defer_charging.tex:195 repeat it. Numerically s ≈ 1 − 2γ: about 0.3 at γ = 0.3 and about 0 at γ = 0.45, stable up to d = 200.
- Cause: M_D ≈ 2·diag(η) is aligned with η, so ηᵀM_D1/d ≈ 2γ. The proof in scalar.tex:82-107 bounds only fluctuations and misses this mean term.
- Effect: only |s| = O(1) is used downstream. The "s − 1 = o(1)" steps in clm:concentration-woodbury (scalar.tex:170-205) are rescued by a dropped prefactor 1/(s²−ru) = Θ(d/m).

**Suggested fix.**
1. Define E_0 := calR − Proper(calR). Prove ‖E_0‖_op = d^{-Ω(1)} jointly:
   - the identity parts cancel via Tr calR = O(1);
   - the traceless part of the Woodbury term is O(d^{-1/2}) after the Θ(d/m) scaling;
   - the diagonal fluctuations are Õ(d^{-1/2}).
2. Either add InitErr := C_F·E_0 to IterErr_i, or start from the exact −C_F calR and route E_0 into the error terms. Correct L(E_0) in the final witness, and do the same on the dual side with Π^⊥.
3. Remove "so that I + Q_0/C_F satisfies the affine constraints" (iterative_graph.tex:50), and make truncation.tex:76 consistent with iterative_graph.tex:48 in both the Proper-vs-exact choice and the sign.
4. Restate lem:hyper-parameter-bounds as s = 1 − 2γ + o(1), or just |s| = O(1). Restore the 1/(s²−ru) prefactor in clm:concentration-woodbury.

---

## 2. Missing hypotheses / imprecisions

### 2.1 The dual margin c_R − ρ = Θ(δ) is computed only for F, not for F_δ; the constant in γ_+ matters

**Issue.** The only computation of c_R (refutation_overview.tex:364-392) uses F = 2x₊ and Parseval in the form B(1) = 1 − C_F². It gives c_R² − ρ² = ρ(1−ρ)/C_F². The final proof (verification-param.tex:252-266) works at γ_+ = 1/2 + Θ(δ) and says "By \cref{sec:refutation}, c_R − ρ = Θ(δ)". PSD-ness, however, relies on the δ-floor of F_δ.

The live dual constructions use F, not F_δ:
- refutation_overview.tex:176 and :256;
- defer_constructon.tex:46-78.

The F_δ dual exists only inside `\begin{comment}` (defer_constructon.tex:180-403), and even there c_R is not recomputed.

**Redoing the fixed point with F_δ.** Write A_δ = C_δ² + Σ_{j≥2}(b_j^{(δ)})², which claim:A-delta-shift (truncation.tex:610-621) gives as 1 + Θ(δ). Then c_R² − ρ² = ρ(1 − ρA_δ)/C_δ². So the margin needs ρA_δ < 1, i.e. γ_+ > A_δ/(1+A_δ) = 1/2 + (4/(3π))δ + O(δ²). Both checks found this, with numerics converging to 4/(3π) ≈ 0.4244.

The δ-shift therefore works against the dual margin. "γ_+ = 1/2 + Θ(δ)" is correct only if the hidden constant exceeds 4/(3π). For example, γ_+ = 1/2 + 0.2δ gives c_R < ρ. The threshold (1+o(1))d²/4 is unaffected.

**Suggested fix.**
1. Promote the F_δ dual (defer_constructon.tex:330-402) to live text.
2. Redo the fixed point with A_δ, accounting for truncation through A_δ ± O(ε_{D,t*}).
3. Choose γ_+ = 1/2 + Kδ with K > 4/(3π), or more conservatively K > c'/4 where A_δ ≤ 1 + c'δ.
4. Cite this computation at verification-param.tex:264 instead of sec:refutation.

### 2.2 The final witness Λ = F_δ^{≤D}(Q*)/C_δ + D_E omits the accumulated iteration error

**Issue.** The concrete procedure says the output is obtained "by removing the aggregate discrepancy" (iterative_graph.tex:70-72), and the invariant carries IterErr. However:
- lem:early-termination-correction (truncation.tex:877-898) asserts that F_δ^{≤D}(Q*)/C_δ + D_E satisfies the constraints exactly, with ‖D_E‖ = O(√ε_{D,t*}).
- Its proof (truncation.tex:915) says "the only error term is incurred by the early termination". That contradicts the horizontal, vertical, MP-truncation and diagonal discards listed in iterative_graph.tex.
- The wrap-up (verification-param.tex:164-175) uses this Λ with no −IterErr term.

As written, the constraints fail by L(IterErr_{t*})/C_δ. No live statement bounds ‖IterErr_{t*}‖_sp = o(δ) summed over all t* = D iterations. The only such statements are commented out (defer_constructon.tex:168-177, 305-328). Items 1.2 and 1.3 feed into this aggregate.

**Suggested fix.**
1. Define Λ := (1/C_δ)(F_δ^{≤D}(Q*) − IterErr_{t*} − InitErr) + D_E with D_E := corr(H^prop_{t*})/C_δ.
2. Add a live lemma bounding ‖IterErr_{t*}‖_sp + ‖InitErr‖_sp = o(δ), citing lem:semicircle-shape-concatenation, lem:error-vertical and the d×d MP-tail lemma from 1.2 with explicit rates and the factor t*.
3. Delete the sentence at truncation.tex:915.

### 2.3 Calibration of γ: A_{δ,D,t*} depends on γ, and lem:truncated-var-damage is stated uniformly in γ

**Issue.** claim:pd-shift-threshold (truncation.tex:79-93 and 739-797) writes Var(calQ_{D,t*}(γ)) = (γ/(1−γ))·A_{δ,D,t*} and "chooses" γ = 1/(1+A_{δ,D,t*}) as if A were constant. Under the paper's own recursion (overview.tex ~3575), A_{δ,D,t*} = C_δ² + Σ_{j≤D}(b_j^{(δ)})²·S_{t*−1}(γ)^j depends strongly on γ. Numerically, at D = 100 and δ = 0.1 it goes from 1.016 at γ = 0.40 to 1.187 at γ_δ, so this is really an implicit equation.

lem:truncated-var-damage (truncation.tex:46-55, cited from PX Lemma D.11, which concerns F) gives an ε_{D,t*} that does not depend on γ. That cannot hold uniformly: below the threshold the deficit stays bounded away from 0 (0.17 at γ = 0.40). The only justification that the estimate carries over to F_δ is in commented text.

The conclusion is correct. The IVT root lies within 1e-5 to 1e-7 of γ_δ, and 1/2 − γ* ≈ 0.427δ.

**On integer m.** γ = 2m/d² lives on a grid, so "Var = 1 exactly" is generically unattainable. The two checks differ on how much this matters. On rechecking the source, we side with the milder reading: overview.tex:1742 already suppresses (1+o_d(1)) factors in γ, so this is presentational. Rounding m changes Var by about d^{-2+o(1)}, which ε_sp absorbs.

**Suggested fix.**
1. Replace the closed form with an IVT argument. g(γ) = S_{t*}(γ) is a polynomial in r = γ/(1−γ) with nonnegative coefficients, so it is continuous and increasing. We have g(γ_δ) ≤ 1 ≤ g(γ_δ + O(ε)). This gives γ* = 1/2 − Θ(δ) and γ* − γ_δ = O(ε_{D,t*}).
2. Restate lem:truncated-var-damage as holding at the calibrated parameter of the function actually used, and justify it for F_δ.
3. Add one sentence on rounding m, or tune δ continuously at fixed m. Optionally state thm:Q-norm and prop:sc-backtracking-residual for Var(K) ∈ [1−η, 1+η]; the proof at direct_trace_method_Q.tex:295 already allows this.

### 2.4 Monotonicity in m is never stated

**Issue.** Both proofs build a witness at a single m:
- Thm 1.1 at γ = 1/2 − Θ(δ) (verification-param.tex:149-181);
- Thm 1.2 at γ_+ = 1/2 + Θ(δ) (verification-param.tex:252-261).

The theorems, however, claim all m ≤ (1−o(1))d²/4 and all m ≥ (1+o(1))d²/4 (intro.tex:150-165). The only transfer sentence is verification-param.tex:333-337 ("both of our theorems hold with vanishing slack o_d(1)"). A grep finds nothing about monotonicity, coupling or subsets, live or commented.

For Thm 1.2 the step is indispensable. On (1+Θ(δ))d²/4 < m ≤ d(d+1)/2 the MP machinery assumes γ < 1 (Ainverse.tex:19, overview.tex:1755) and does not apply. The range m > binom(d+1,2) is covered separately, though informally, by the dimension-counting remark at intro.tex:42. The live Thm 1.2 wrap-up never says which m it proves; only the commented draft (verification-param.tex:226-229) did.

**Suggested fix.** Add a remark along these lines: "Couple the points as prefixes of one i.i.d. sequence. Any Λ fitting v_1..v_m also fits v_1..v_{m'} for m' ≤ m, so P[fit] is non-increasing in m. It therefore suffices to prove Thm 1.1 at m_- = ⌊(1−Θ(δ))d²/4⌋ and Thm 1.2 at m_+ = ⌈(1+Θ(δ))d²/4⌉, where γ_+ < 1 and M is invertible w.h.p." Also restore an explicit "infeasibility at m = (1+Θ(δ))d²/4" in the wrap-up.

### 2.5 clm:outer-truncation: wrong interval and wrong exponent

**Location.** truncation.tex:108-116.

**Issue.** The claim assumes spec(Q*) ⊆ [−2+ε_sp, 2+ε_sp], which assumes away the left edge, where the PSD danger lies. The hypothesis actually supplied (verification-param.tex:106-108) is [−2−ε_sp, 2+ε_sp].

The exponent is also off: the claim has e^{D·ε}, but near the edge |U_j(x/2)| grows like e^{j√ε}, so the correct factor is e^{O(D√ε)}, matching the MP analogue at truncation.tex:862. The claim has no written proof, only "standard results" at truncation.tex:105. Under the paper's parameters both versions are o(1), and verification-param.tex:110 and :126 already check D√ε_sp = o(1), so nothing downstream breaks.

**Fix.** Correct the interval and the exponent, and remove the stray `\cdot`.

### 2.6 Woodbury fact / lem:M-inverse omit invertibility hypotheses

**Location.** fact:woodbury (Ainverse.tex:466-471); lem:M-inverse (overview.tex:2195, restated at Ainverse.tex:457).

**Issue.** fact:woodbury omits the requirement that C^{-1} + VA^{-1}U be invertible; without it the fact is false. lem:M-inverse omits "w.h.p.: A invertible and s² ≠ ru". Both hypotheses are supplied nearby (Ainverse.tex:461-464, 491, 532-535), so no argument breaks.

**Fix.** Add the hypotheses to the statements, and cite lem:spectral-radius-A for the invertibility of A.

### 2.7 lem:mp-error-quant is stated too weakly for its use in the spectral-radius proof

**Location.** Ainverse.tex:43-53; proof at 2082-2089.

**Issue.** The lemma gives ‖Error_t‖ = poly(t)/√d with no γ^{(t−1)/2} factor. Without that factor, the trace-moment sum at Ainverse.tex:420-430 picks up ((1+γ)²/(4γ))^q/√d = (9/8)^q/√d relative to the main term at γ = 1/2, which diverges for q = log⁴ d. The display at line 424 silently inserts the factor from lem:LCP-bound (Ainverse.tex:1807-1810). The use at defer_charging.tex:48 is fine with the weak form.

**Fix.** Restate the lemma as poly(t,q)·γ^{(t−1)/2}/√d and keep the factor in its proof.

### 2.8 Overview recursion: S_0 has two roles

**Location.** overview.tex:3546-3575.

**Issue.** The text defines S_i := Var(Q_i), and Var(Q_0) = C_F²γ/(1−γ). It then says "take S_0 = C_F²" in S_{k+1} = (γ/(1−γ))(S_0 + Σ b_j² S_k^j). The two readings agree only at γ = 1/2, where the overview specializes. The formal version (truncation.tex ~545-552) is consistent.

**Fix.** Write C_F² inside the bracket instead of S_0.

---

## 3. Typos and small slips

| # | Location | Issue | Fix |
|---|---|---|---|
| 1 | iterative_graph.tex:95 | IterErr_i sums UpdateErr(s) over s = 0..i. Since Q_i contains only Δ_0..Δ_{i−1}, the invariant (prop:concrete-iteration-invariant) is then off by L(UpdateErr(i)). Checked in a toy model: residual 1e-15 with s < i, 0.09–0.30 with s ≤ i. Δ_{t*} is also undefined. | Use Σ_{s=0}^{i−1}, matching the dual at defer_constructon.tex:99-100. |
| 2 | overview.tex:886 (prop:invariant-primal) | States "i ≥ 1", but the proof's base case is i = 0 (overview.tex:918), and the one-line step F(Q_0) = C_F I + Q_0 + H_0 is commented out. The statement is true as written; this is cosmetic. | Write i ≥ 0 and un-comment the base-case step. |
| 3 | truncation.tex:942 (proof of lem:early-termination-correction) | "(2+o(1))·Var(…)" should be "(2+o(1))·√Var(…)". The next line already uses √. Also, c_{corr(τ)}·M_τ should be M_{corr(τ)}. | As stated. |
| 4 | refutation_overview.tex:55 | "Õ(1) = O(1/√d)" contradicts itself (see 1.1). The Frobenius norm is Θ(1). The item was flagged as being in intro.tex; it is here. | See 1.1. |
| 5 | overview.tex:556 | calR := L M^{-1}η should be L* M^{-1}η (correct at intro.tex:251). | Add the adjoint. |
| 6 | overview.tex:3591 (sec:cooking-correction); vertical.tex:13 | The definition of corr disagrees with the correct one at overview.tex:766 and Qanalysis.tex:10. vertical.tex:13 has the overall sign flipped, which is harmless for the variance lemma. overview.tex:3591 flips only the γ-term, giving L(corr τ) = −((1+γ)/(1−γ))L(τ). Also in that section: line 3594 vs 3633 (sign of corr_natural); lines 3597/3605/3630 say corr_alt where corr_natural is meant; line 3608 has "η_τ := L(η_τ)" where L(τ) is meant. | Align with overview.tex:766. |
| 7 | refutation_overview.tex:357 | The coefficient γ/(1−γ) on SW_0 should be 1; line 364 has it right. | As stated. |
| 8 | Ainverse.tex:39 | fp_0(A) = I_d should be I_m. | As stated. |
| 9 | verification-param.tex:43 (claim:shape-size-truncated-construction) | "D = t* = (log d)^a" conflicts with the parameter block D = (log log d)^a (lines 8, 123). The sentence is true but not admissible as a global choice. | Change to (log log d)^a. |
| 10 | Qapprox.tex:56 | "s = −(1−γ)" should be u = −(1−γ). | As stated. |
| 11 | Ainverse.tex:538 | "η·1ᵀ + 1ᵀ·η" should be η1ᵀ + 1ηᵀ. | As stated. |
| 12 | vertical.tex:242, :244 | :242 has M_{B^{-1}(ψ)} where M_{T^{-1}(ψ)} is meant. :244 cites T^{-1}(τ), but clm:linearized-property-vertical (vertical.tex:156) says τ arises via a B-intersection at t = 0. | Check and align. |

---

## 4. Flagged items that were checked and refuted (no action needed)

- **lem:proper-decomp-deviation-attach "missing 1/(1−γ)".** The factor is built into the definition of Proper L*(w_τ) (vertical.tex:164-171: "terms in the 3-way concatenation in (1/(1−γ))·L*(w_τ)"), and the proof, corr(τ) and the variance all agree. A clearer notation would prevent the misreading.
- **"c_R > ρ fails at γ = 1/2 / γ < 1 unstated".** The paper requires γ > 1/2 (refutation_overview.tex:375-392), says outright that c_R = ρ = 1 at γ = 1/2 (refutation_overview.tex:492-495), and fixes 0 < γ < 1 in the MP setup (Ainverse.tex:19). The real issue is the F vs F_δ constant; see 2.1.
- **prop:invariant-primal "i ≥ 1" as an error.** The statement is true, and nothing downstream needs i = 0. Listed as cosmetic in Section 3, #2.
- **Integer m as a substantive gap.** This is presentational, given the paper's stated (1+o_d(1)) convention for γ (overview.tex:1742). See 2.3.
- **"Monotonicity is essential for m > binom(d+1,2)".** Overstated: dimension counting (intro.tex:42) covers that range. Monotonicity is needed for the middle range and for Thm 1.1 below m_-. See 2.4.
- **clm:refutation-aux-bounds item 1 (‖Π^⊥I‖_F² = Õ(√d)).** True as stated, just loose (the truth is O(1)). The problem is that no operator-norm bound exists; see 1.1.
- **The earlier report's estimate that the m×m→d×d transfer loses "~d²".** Overstated: the best naive route loses about √d. That still cannot be absorbed, so 1.2 stands.

---

## Addendum: numerical remark on lem:spectral-radius-A (not an error)

We simulated A = Gram(vᵢvᵢᵀ − I/d), which equals (1+1/d)I + M_α + M_β + M_D exactly, at γ = 0.4. The finite-size effects at the spectral edges are large:

| d | 48 | 64 | 80 | 96 |
|---|---|---|---|---|
| λ_max(A) | 3.69 | 3.58 | 3.42 | 3.27 |
| λ_min(A) | 0.097 | 0.112 | 0.119 | 0.120 |

The MP edges are b = (1+√γ)² ≈ 2.66 and a = (1−√γ)² ≈ 0.135. The excursion λ_max − b decays roughly like 6.5/√d, consistent with the lemma.

Consequently, at accessible d, E Tr q_t(A)/m grows quickly in t, because q_t is evaluated at eigenvalues outside [a, b]. Low-order moments do decay at the claimed rate. E Tr q₁(A)/m = 1/d exactly; an earlier version of the formalization proved this (`integral_trace_mpPoly_one_centeredGram`). That Marchenko–Pastur development is not used by the main theorems and is no longer in the tree; it remains in the git history. For t = 2, 3, 4 the quantity √d·E Tr q_t(A)/(m·γ^{(t−1)/2}) decreases with d. Numerics near the edge at moderate d should therefore be read with this in mind.
