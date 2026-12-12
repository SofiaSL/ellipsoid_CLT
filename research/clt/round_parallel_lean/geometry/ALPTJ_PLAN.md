# Plan: formalizing ALPTJ Theorem 3.3 (arXiv:0904.4723), r = 1 (the `ALPTJ33` hypothesis)

Source: Adamczak–Litvak–Pajor–Tomczak-Jaegermann, *Restricted isometry property of matrices with
independent columns and neighborly polytopes by random sampling*, arXiv:0904.4723. Its Section 5
reuses Lemmas 5.2 and 5.3 from [1] = ALPT, *Quantitative estimates of the convergence of the
empirical covariance matrix in log-concave ensembles*, JAMS 23 (2010); there the proofs are given
for r = 1. Target: `EllipsoidFitting.TighterWindow.ALPTJ33`, defined in
`tighter/exact_upper_conditional.lean`. Every consumer (KS (44), (45), `KSFrobUpperHyp`) is already
compiled against it.

Notation (all real, `X : Fin N → Fin n → ℝ`, `‖·‖` the Euclidean norm on `Fin n → ℝ`, `z` m-sparse):
* `Am X m a` := ∀ z, |supp z| ≤ m → ∑ zᵢ² = 1 → ‖∑ zᵢ Xᵢ‖ ≤ a
* `Bm X m b` := ∀ z, |supp z| ≤ m → ∑ zᵢ² = 1 → |‖∑ zᵢ Xᵢ‖² − ∑ zᵢ²‖Xᵢ‖²| ≤ b²
* `Cm X c` := ∀ i, ‖Xᵢ‖ ≤ c
* Law: `Measure.pi ν`, `ν i` probability measures on `Fin n → ℝ`, with `Psi1Le (ν i) ⟪·, y⟫ ψ` for
  unit `y` (hypothesis H1). `Psi1Le` is in `tighter/exact_upper_psi1.lean`.

## Dependency chain (paper numbering)

Thm 3.3 ⇐ Thm 3.2 + ineq. (3.3)   (deterministic)
Thm 3.2 ⇐ Thm 5.1 (5.1)          (choice of K, deterministic algebra)
Thm 5.1 ⇐ (5.2) for the optimal level ℓ, where
(5.2) ⇐ the net M(θ) [approximation], Lemma 5.4 [decoupling], Lemma 5.2 [diagonal blocks],
        Lemma 5.3 [cross blocks], and the bootstrap A_m² ≤ B_m² + C_m².

## Lemmas

| id | statement (Lean shape) | source | proof sketch | size | owner |
|---|---|---|---|---|---|
| L0 | `alptj33_of_thm32 : ALPTJThm32 → ALPTJ33` | ALPTJ (3.3), Thm 3.3 | `|‖Az‖²/n − ‖z‖²| ≤ B_m²/n + ‖z‖² maxᵢ|‖Xᵢ‖²/n − 1|`; add the norm events | 150 | **A04** |
| L1 | `decouple_sum (x : Fin N → Fin n → ℝ) : ∑_{i≠j} ⟪xᵢ,xⱼ⟫ = 4·2^{-N} ∑_{E ⊆ univ} ∑_{i∈E} ∑_{j∉E} ⟪xᵢ,xⱼ⟫` | Lemma 5.4 | count the subsets containing i but not j: 2^{N−2} | 80 | **A04** |
| L2 | `exists_net (F) (ε α)` with `card ≤ (3/ε)^{|F|}`: an ε-net of `{z : supp z ⊆ F, ‖z‖ ≤ α}` | ALPT [1] §3, nets `N(F,ε,α)` | volumetric; reuse A07's `card_le_of_isSepSphere` (`tighter/small_ball_opnorm.lean`) | 250 | fresh worker W1 |
| L3 | ψ₁ tail: `Psi1Le μ Y ψ → μ{|Y| ≥ t} ≤ 2 exp(−t/ψ)`, and for a fixed vector `w`, the conditional law of `⟪w, Xᵢ⟫` | ALPTJ Def 2.1 / Lemma 2.3 | Markov on `exp(|Y|/ψ)` | 80 | W1 |
| L4 | Lemma 5.2: `P(sup_{|F|≤m} sup_{E⊆F} sup_{z∈N(F,ε,α)} ⟪∑_E zᵢXᵢ, ∑_{F∖E} zⱼXⱼ⟫ ≥ ψ α L Am) ≤ exp(−L m/2)` with `L ≥ m·2·log(12eN/(mε))` | ALPT [1] Lemma (r=1) / ALPTJ Lemma 5.2 | condition on `(Xᵢ)_{i∈E}`; `w = ∑_E zᵢXᵢ` has `‖w‖ ≤ α Am`; `⟪w, Xⱼ⟫` independent ψ₁ (Lemma 2.3 Bernstein for weighted sums); union bound over `F, E, N(F,ε,α)` | 600 | fresh worker W2 |
| L5 | Lemma 5.3, cross blocks: the same with `x ∈ B` (`card B = M`, `supp x ≤ m`, `‖x‖ ≤ β`) and `j ∉ F` | ALPT [1] / ALPTJ Lemma 5.3 | as L4; the extra factor is `M (6eN/(kε))^k` | 400 | W2 (after L4) |
| L6 | bootstrap (deterministic): `A_m² ≤ B_m² + C_m²`, and if `B_m² ≤ ψ A_m Λ` then `B_m² ≤ max(B², C_m B, 24θC_m²)` | ALPTJ §5 start, end of proof of Thm 5.1 | quadratic inequality in `A_m` | 120 | **A04** |
| L7 | approximation: every m-sparse unit z is within θ of a vector of `M(θ)`, with the dyadic split `aₖ = ⌊m2^{-k+1}⌋ − ⌊m2^{-k}⌋` into large/small coordinates; then `sup_{U_m} ≤ (1−θ)^{-2} sup_{M(θ)}` | ALPTJ proof of Thm 5.1 (construction of M(θ)), from [1] | sort the coordinates by magnitude; level k gets the next `aₖ` coordinates, with `‖x_k‖_∞ ≤ ‖x‖/√(m2^{-k})`; net per level | 500 | fresh worker W3 |
| L8 | (5.2): estimate `D'_x` with L1 + L4 per level and `D''_x` with L5 per pair of levels; sum over the levels; union bound | ALPTJ pp. 23–27 | assembly of L1–L7; the rate `ψ A_m K Σₖ (m/2ᵏ)^{1/2} log(12eN4ᵏ/(θm))` | 700 | W3 (after L2, L4, L5, L7) |
| L9 | `ALPTJThm32` from (5.2) at the optimal ℓ, then L6; the choice of K in Thm 3.2's proof | ALPTJ Thm 5.1 ⇒ Thm 3.2 (p. 21) | scalar algebra | 200 | **A04** |

Total ≈ 3000 Lean lines. Critical path: L2 → L4 → L5 → L8. W1, W2 and W3 can start in parallel
(W3 starts with L7, which is deterministic).

## Interface for the workers (exact)

```lean
-- in tighter/alptj_defs.lean (A04 creates it first, so everyone uses the same names)
def AmLe {n N : ℕ} (X : Fin N → Fin n → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∀ z : Fin N → ℝ, (Finset.univ.filter fun i => z i ≠ 0).card ≤ m → ∑ i, z i ^ 2 = 1 →
    Real.sqrt (∑ k, (∑ i, z i * X i k) ^ 2) ≤ a
def BmLe {n N : ℕ} (X : Fin N → Fin n → ℝ) (m : ℕ) (b : ℝ) : Prop :=
  ∀ z : Fin N → ℝ, (Finset.univ.filter fun i => z i ≠ 0).card ≤ m → ∑ i, z i ^ 2 = 1 →
    |∑ k, (∑ i, z i * X i k) ^ 2 - ∑ i, z i ^ 2 * ∑ k, X i k ^ 2| ≤ b ^ 2
def ALPTJThm32 : Prop :=  -- ALPTJ Theorem 3.2, r = 1
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] (ψ θ K K' : ℝ), 1 ≤ m → m ≤ N → 0 < θ → θ < 1/4 →
    1 ≤ K → 1 ≤ K' → (m : ℝ) * Real.log (2 * N / (θ * m)) ^ 2 ≤ θ ^ 2 * n →
    (∀ i y, ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
    Measure.pi ν {X | ¬ BmLe X m (Real.sqrt (C * (ψ * K + K') ^ 2 * θ * n))} ≤
      ENNReal.ofReal (Real.exp (-(c * K * Real.sqrt m * Real.log (2 * N / (θ * m))))) +
      Measure.pi ν {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)}
```

## Order of work for A04
1. Create `tighter/alptj_defs.lean` with the definitions above and build it. Then tell W1–W3.
2. L1 and L6 in `tighter/alptj_decouple.lean`.
3. L0 and L9 in `tighter/alptj_thm33.lean`. These reduce `ALPTJ33` to (5.2), which is stated
   as a Prop for W3.

## Status (A04)
- `tighter/alptj_defs.lean` is built and axiom-clean. It contains `AmLe`, `BmLe`, `ALPTJThm32`,
  L1 `decouple_sum`, and L6 `am_sq_le` + `bootstrap_sq`.
- L0 has a caveat. Thm 3.2 requires θ < 1/4 and `m log²(2N/(θm)) ≤ θ² n`. Deriving Thm 3.3 in the
  regime where `√(m/n)·log(eN/(m√(m/n)))` is not small needs a separate argument; the paper says
  "immediately", without detail. Our consumers use full order `m = min(N, n)`, where the rate is
  O(1) but not < 1/4. The L0 worker should either (a) prove Thm 3.3 in that regime, from (5.2)
  with ℓ = 0 and θ fixed, or (b) restate `ALPTJ33` for the small-rate regime and redo the
  consumers' full-order step by splitting into blocks of size ≤ θ²n/log².

## L0 decision analysis (A04, after the coordinator's instruction to prefer option (a))

**Finding: `ALPTJ33` as stated is probably false in the large-rate regime, so it must be replaced.**
The paper derives Thm 3.3 from Thm 3.2, which needs `m log²(2N/(θm)) ≤ θ²n` with θ < 1/4. That
derivation only covers rate `ρ := √(m/n) log(eN/(m√(m/n))) ≲ 1/4`. The paper notes the bound is
"meaningful only if" RHS < 1. Thm 5.1, the technical theorem actually proved, gives a bound
*quadratic* in the rate:
`B_m² ≤ max{B², C_m B, 24θC_m²}` with `B = C₀ψK√m log(2N/(θm))`.
For general ψ₁ vectors at m = n ≪ N, the truth can be `δ ≈ log²(N/n)`, for example spiky
ψ₁ vectors. The linear claim `δ ≲ log(eN/n)` of `ALPTJ33` is then false. A false universal
hypothesis would make the conditional theorems vacuous. **So `ALPTJ33` must be replaced** by
the paper's Theorem 5.1, inequality (5.1), r = 1:

```lean
def ALPTJ51 : Prop := ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ))
  [∀ i, IsProbabilityMeasure (ν i)] (ψ θ K : ℝ), 1 ≤ m → m ≤ N → 0 < θ → θ < 1/4 → 1 ≤ K →
  (∀ i y, ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
  ∀ c : ℝ, Measure.pi ν {X | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
      ¬ BmLe X m (Real.sqrt (max (B ^ 2) (max (c * B) (24 * θ * c ^ 2))))} ≤
    ENNReal.ofReal ((1 + 3 * Real.log m) * Real.exp (-(2 * K * Real.sqrt m * Real.log (2 * N / (θ * m)))))
  -- where B := C₀ * ψ * K * Real.sqrt m * Real.log (2 * N / (θ * m))
```

Option (a) under `ALPTJ51` (prose; the constants are absolute or depend only on A₀ or C₀):
1. **(45)/`KSFrobUpperHyp`** (n = p², m = min(N, n), N ≤ A₀n), with θ = 1/8, K = 1, c = 2√n
   from the norm event. Then `log(16N/m) ≤ log(16 max(1, A₀))`, so `B²/n, cB/n, 24θc²/n = O(1)`.
   Hence `B_m² ≤ C(A₀)·n` and `δ = O(1)`. Failure `≤ (1+3 log m) e^{-2√m}` plus the norm events,
   which → 0 since m → ∞ uniformly. **Works**, with the same conclusions as now.
2. **(44) Gram** (featVec, n = d², m = ⌊C₀ d log d⌋), with θ = θ_d = log d·√(log d/d) < 1/4 and
   `c = 2d`. Then `B²/n ≈ K²θ_d²`, `cB/n ≈ Kθ_d`, `24θc²/n ≈ θ_d`, so `δ = O(θ_d)` as needed.
   Failure → 0. **Works.**
3. **(44) ColBound** (Gaussian points, n = d), needed `‖X_I‖² ≤ C d log² d` for |I| ≤ C₀ d log d.
   Thm 5.1 with r = 1 gives `B² ≈ m log²(N/m) ≈ d log³ d`, which is **too weak by one log**.
   Replace it with a Gaussian-only proof needing no ALPTJ. For fixed I, |I| = s:
   `P(‖X_I‖ ≥ √s + √d + t) ≤ e^{-t²/2}`, using Slepian on nets (A04's `net_comparison` machinery,
   rectangular version) and TIS. A union bound over `N^s` sets with `t² = 4 s log N` gives
   `‖X_I‖² ≤ C s log N ≤ C' d log² d`. **A04 does this** (`colBound_gaussian`).

**Changes for the consumers** (statement-level):
- `ksUpperHyp_of_alptj`, `ksUpperUniform_of_alptj`, `ksFrobUpperHyp_of_alptj` and
  `ks44UniformLog2_of_alptj` keep their conclusions. Their hypothesis `ALPTJ33` becomes `ALPTJ51`;
  new names get the suffix `51`. The old ones stay but should not be used.
- `KSFrobUpperHyp` and `KS44GoodLog2` are unchanged, so A11's, A12's and A06's files are unaffected.
- A15's final theorems: replace the hypothesis `ALPTJ33` by `ALPTJ51`, if they use it.

**W1–W3**: L2–L5 and L7, L8 feed (5.2), hence (5.1); **their targets are unchanged.** L9 is now
just "(5.2) at the optimal ℓ ⇒ (5.1)". L0 is replaced by items 1–3 above, owned by A04.

## Status after A04's last session (hand-over to a fresh worker)
**Built** (`tighter/alptj51.lean`, axiom-clean):
- `ALPTJ51` (paper Thm 5.1, (5.1), r=1, per-`c` form)
- `ALPTJ33Bounded R C c` (the `ALPTJ33` conclusion for rates `ρ ≤ R`)
- `rip_of_bm` (B_m bound + norm concentration ⇒ `RIPLe` with δ = b²/n + θ').

**Remaining steps, in order:**
1. `alptj33Bounded_of_51 : ALPTJ51 → ∀ R ≥ 0, ∃ C c > 0, ALPTJ33Bounded R C c`.
   - Write L := alptjLog ≥ 1 (`alptjLog_ge_one`) and ρ := √(m/n)·L.
   - Take θ := ρ if ρ ≤ 1/8, else θ := 1/8, with c := K'√n.
   - Facts: θ ≤ ρ; ℓ := log(2N/(θm)) satisfies √(m/n)·ℓ ≤ 3ρ and ℓ ≥ L/8.
   - Computing ℓ: in case A, 2N/(θm) = 2e^L/(eL); in case B use n/m < 64L².
   - Then max(B², cB, 24θc²)/n ≤ (9C₀²R + 3C₀ + 24)(ψK+K')²ρ.
   - Failure: (1+3 log m)e^{-2K√m ℓ} ≤ 48·e^{-K√m L/8}, using 1+48x ≤ 48eˣ.
   - So C = max(48, 9C₀²R+3C₀+24) and c = 1/8.
   - Events: ¬RIP ⊆ {∃i, ‖Xᵢ‖ > K'√n} ∪ {∃i, θ'-bad} ∪ {all ‖Xᵢ‖ ≤ c ∧ ¬BmLe}; then apply `rip_of_bm`.
2. Re-derive `ksFrobUpperHyp_of_alptj51`. Copy `prob_not_rip_feat` / `ksFrobUpperHyp_of_alptj` (in `exact_upper_uniform_conditional.lean`) with `hALP : ALPTJ33Bounded (1 + log A1) C c`. The rate bound is exactly `rate_general_le`.
3. Gram part of (44): copy `prob_not_ks44` (in `exact_upper44_uniform_conditional.lean`). For the Gram ALPTJ call use `ALPTJ33Bounded 1`; the rate is ≤ 4√C₀θ_d ≤ 1 eventually. **Remove the Col ALPTJ call**, since its rate ~ log d is unbounded, and use step 4.
4. `colBound_gaussian`: ∀ C₀ > 0, ∃ C, eventually P(∃ I, |I| ≤ C₀ d log d, ¬ColBound v I (C² d log² d)) ≤ d^{-1}.
   - For a fixed I of size s = ⌈C₀ d log d⌉ (supersets suffice, since ColBound is monotone in I), use the Slepian rectangular net comparison: X_{(u,z)} = uᵀG z + γ against Y = ⟨g,u⟩ + ⟨h,z⟩, via A01's `gordon_comparison`, as in `net_comparison` in `gaussian_opnorm.lean`. This gives P(‖X_I‖ ≥ (√s + √d + t)/(1-2ε)) ≤ 3e^{-t²/4}.
   - Union over (N choose s) ≤ N^s sets with t² = 8 s log N.
5. `ks44UniformLog2_of_alptj51` from steps 3 and 4, with the same conclusion type as `ks44UniformLog2_of_alptj`.
