import Mathlib
import tighter.exactification_conditional
import tighter.residuals
import tighter.rate_asymptotics
import tighter.rounding
import tighter.window_predicate

/-!
# Lower (SAT) side at `f_K = K d^(-1/14) L^(5/14)`: conditional assembly (worker A03)

**Conditional module.** Prose proof: `round_parallel_lean/math/lower/lower_proof.md`. The four
analytic inputs enter only as explicit named `Prop` hypotheses; nothing here proves them.

* `KSBoxComparisonHyp` — KS Theorem 2.9 + Lemma 2.11 (+ anchor Markov) on the moving closed
  spectral box: `Φ_W(box; β) ≤ Φ_G(box; β) + C β` off an event of probability `→ 0`, under the
  product coupling `P_std ⊗ ν` of the actual sample with an independent reference-feature law `ν`
  (prose: `ν` = law of `n` iid Gaussian features `G_i = √(2/d) Γ_i`).
* `GaussianWitnessHyp` — FIT_G: `ν`-a.s. asymptotically there is `R_G ∈ box` with `⟨G_i, R_G⟩ = 0`
  for all `i` and `‖R_G‖_F² ≤ 625 d`.
* `LOOHansonWrightHyp` — conditional Hanson–Wright for every `ε`-approximate leave-one-out
  minimizer `R` with `‖R‖_F² ≤ A d`: `|⟨W_k, R⟩| ≤ M √L` (failure `→ 0`).
* `KSExactifierHyp` (A07, `tighter/exactification_conditional.lean`) — KS Theorem 1.9 with `p_T → 0`.
  It matches the prose `ExactifierBound` (sup-norm via an upper bound `B`, `L = log(e d)`, which
  dominates KS's `log d`).

Measurability: no event in this file is assumed measurable. All probability estimates use outer
measure monotonicity and subadditivity (`measure_mono`, `measure_union_le`), and the passage from the
product coupling to the sample marginal uses `Measure.prod_prod`, valid for arbitrary sets.
Approximate minimizers (`ε`-minimizers, chosen classically) replace exact minimizers, so no
measurable selection is needed; the hypotheses quantify over *all* `ε`-minimizers.

Main results: `lower_witness` (deterministic assembly), `lower_tendsto_one_generic`,
`lower_endpoint_tendsto_one_conditional`, and `lower_tendsto_one_conditional`: for every `K > 0`,
eventually `n(d) ≤ (1 - f_K(d)) μ_d` implies `fitProb d (n d) → 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-! ### The closed spectral box -/

/-- The closed spectral box `{a I ⪯ R ⪯ b I, Tr R = d}`. -/
def lowerBox (d : ℕ) (a b : ℝ) : Set (Mat d) :=
  {R | LoewnerLB R a ∧ LoewnerLB (b • (1 : Mat d) - R) 0 ∧ R.trace = d}

theorem one_mem_lowerBox {d : ℕ} {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) :
    (1 : Mat d) ∈ lowerBox d a b := by
  refine ⟨⟨isSymm_one, fun x => ?_⟩, ⟨(isSymm_one.smul b).sub isSymm_one, fun x => ?_⟩, ?_⟩
  · rw [one_mulVec]
    nlinarith [dot_self_nonneg x]
  · have : x ⬝ᵥ ((b • (1 : Mat d) - 1) *ᵥ x) = (b - 1) * (x ⬝ᵥ x) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [this]
    nlinarith [dot_self_nonneg x]
  · simp

/-! ### Objective identities and approximate minimizers -/

section Objective

variable {d n : ℕ}

/-- `F = F^(k) + (1/(2n)) (c − ⟨Z_k, R⟩)²`. -/
theorem phiObj_eq_LOO_add (Z : Fin n → Mat d) (β : ℝ) (k : Fin n) (R : Mat d) (c : ℝ) :
    phiObj Z β R c = phiObjLOO Z β k R c + (1 / (2 * n)) * (c - frobInner (Z k) R) ^ 2 := by
  unfold phiObj phiObjLOO
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  ring

theorem phiValLOO_le_phiObjLOO (Z : Fin n → Mat d) {β : ℝ} (hβ : 0 ≤ β) (k : Fin n)
    {D : Set (Mat d)} {R : Mat d} (hR : R ∈ D) (c : ℝ) :
    phiValLOO Z β k D ≤ phiObjLOO Z β k R c := by
  unfold phiValLOO
  have hb : BddBelow (Set.range fun p : D × ℝ => phiObjLOO Z β k p.1 p.2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact phiObjLOO_nonneg Z hβ k p.1 p.2
  exact ciInf_le hb ((⟨R, hR⟩ : D), c)

theorem exists_phiObj_le_phiVal_add (Z : Fin n → Mat d) (β : ℝ) {D : Set (Mat d)}
    (hD : D.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ∈ D, ∃ c : ℝ, phiObj Z β R c ≤ phiVal Z β D + ε := by
  have : Nonempty (D × ℝ) := ⟨(⟨hD.some, hD.some_mem⟩, 0)⟩
  have h : (⨅ p : D × ℝ, phiObj Z β p.1 p.2) < phiVal Z β D + ε := by
    unfold phiVal; linarith
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt h
  exact ⟨p.1, p.1.2, p.2, hp.le⟩

theorem exists_phiObjLOO_le_phiValLOO_add (Z : Fin n → Mat d) (β : ℝ) (k : Fin n)
    {D : Set (Mat d)} (hD : D.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ∈ D, ∃ c : ℝ, phiObjLOO Z β k R c ≤ phiValLOO Z β k D + ε := by
  have : Nonempty (D × ℝ) := ⟨(⟨hD.some, hD.some_mem⟩, 0)⟩
  have h : (⨅ p : D × ℝ, phiObjLOO Z β k p.1 p.2) < phiValLOO Z β k D + ε := by
    unfold phiValLOO; linarith
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt h
  exact ⟨p.1, p.1.2, p.2, hp.le⟩

/-- **Leave-one-out comparison for approximate minimizers** (prose Section 4, (L2)): if `(R, c)`
is an `ε`-minimizer of `F` and `(R', c')` an `ε`-minimizer of `F^(k)` over the same domain, then
`(c − ⟨Z_k,R⟩)² ≤ (c' − ⟨Z_k,R'⟩)² + 4 n ε`. No convexity is used. -/
theorem loo_sq_le (Z : Fin n → Mat d) {β ε : ℝ} (hβ : 0 ≤ β) (k : Fin n) {D : Set (Mat d)}
    {R R' : Mat d} {c c' : ℝ} (hR : R ∈ D) (hR' : R' ∈ D)
    (h1 : phiObj Z β R c ≤ phiVal Z β D + ε)
    (h2 : phiObjLOO Z β k R' c' ≤ phiValLOO Z β k D + ε) :
    (c - frobInner (Z k) R) ^ 2 ≤ (c' - frobInner (Z k) R') ^ 2 + 4 * n * ε := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
  have e1 := phiVal_le_phiObj Z hβ hR' c'
  have e2 := phiValLOO_le_phiObjLOO Z hβ k hR c
  rw [phiObj_eq_LOO_add Z β k R c] at h1
  rw [phiObj_eq_LOO_add Z β k R' c'] at e1
  have key : (1 / (2 * (n : ℝ))) * (c - frobInner (Z k) R) ^ 2 ≤
      (1 / (2 * (n : ℝ))) * (c' - frobInner (Z k) R') ^ 2 + 2 * ε := by linarith
  have h2n : (0 : ℝ) ≤ 2 * n := by positivity
  have hq : ∀ x : ℝ, 2 * (n : ℝ) * ((1 / (2 * n)) * x) = x := fun x => by field_simp
  have := mul_le_mul_of_nonneg_left key h2n
  rw [mul_add, hq, hq] at this
  linarith

/-- The squared loss is at most `2n` times the objective. -/
theorem sum_sq_le_two_mul_phiObj (Z : Fin n → Mat d) {β : ℝ} (hβ : 0 ≤ β) (R : Mat d) (c : ℝ) :
    ∑ i, (frobInner (Z i) R - c) ^ 2 ≤ 2 * n * phiObj Z β R c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ β * ((2 / d) * frobInner R R + c ^ 2) := mul_nonneg hβ (ridge_nonneg R c)
  have hs : ∑ i, (frobInner (Z i) R - c) ^ 2 = ∑ i, (c - frobInner (Z i) R) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  unfold phiObj
  rw [hs, mul_add]
  have : 2 * (n : ℝ) * (1 / (2 * n) * ∑ i, (c - frobInner (Z i) R) ^ 2) =
      ∑ i, (c - frobInner (Z i) R) ^ 2 := by field_simp
  rw [this]
  nlinarith

end Objective

/-! ### Named analytic hypotheses -/

/-- The good event of the leave-one-out Hanson–Wright step: every `ε`-approximate leave-one-out
minimizer over `D` with `‖R‖_F² ≤ ρ` has `|⟨W_k, R⟩| ≤ M`. -/
def LOOChaosGood {d m : ℕ} (β ε ρ M : ℝ) (D : Set (Mat d)) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ (k : Fin m) (R : Mat d) (c : ℝ), R ∈ D →
    phiObjLOO (features v) β k R c ≤ phiValLOO (features v) β k D + ε →
    frobInner R R ≤ ρ → |frobInner (features v k) R| ≤ M

/-- **Hypothesis (conditional Hanson–Wright, prose Section 4 (L3)).** For every `A > 0` there is
`M > 0` such that the leave-one-out chaos good event with `ρ = A d` and bound `M √L` fails with
standard-Gaussian (outer) probability `→ 0`. -/
def LOOHansonWrightHyp (m : ℕ → ℕ) (β ε : ℕ → ℝ) (box : (d : ℕ) → Set (Mat d)) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ M : ℝ, 0 < M ∧
    Tendsto (fun d => stdGaussianSample d (m d)
      {v | ¬ LOOChaosGood (β d) (ε d) (A * d) (M * Real.sqrt (logScale d)) (box d) v})
      atTop (𝓝 0)

/-- **Hypothesis (KS Theorem 2.9 + Lemma 2.11 on the moving box, prose Sections 2–3).** Under the
product coupling of the actual sample with a reference-feature law `ν d`, for some constant `C`,
`Φ_W(box; β) ≤ Φ_G(box; β) + C β` fails with (outer) probability `→ 0`. -/
def KSBoxComparisonHyp (m : ℕ → ℕ) (β : ℕ → ℝ) (box : (d : ℕ) → Set (Mat d))
    (ν : (d : ℕ) → Measure (Fin (m d) → Mat d)) : Prop :=
  ∃ C : ℝ, Tendsto (fun d => ((stdGaussianSample d (m d)).prod (ν d))
    {p | ¬ phiVal (features p.1) (β d) (box d) ≤ phiVal p.2 (β d) (box d) + C * β d})
    atTop (𝓝 0)

/-- **Hypothesis (FIT_G, prose Section 1).** Under `ν d`, a box witness `R_G` with
`⟨G_i, R_G⟩ = 0` for all `i` and `‖R_G‖_F² ≤ 625 d` exists with probability `→ 1`. -/
def GaussianWitnessHyp (m : ℕ → ℕ) (box : (d : ℕ) → Set (Mat d))
    (ν : (d : ℕ) → Measure (Fin (m d) → Mat d)) : Prop :=
  Tendsto (fun d => ν d
    {G | ¬ ∃ R ∈ box d, (∀ i, frobInner (G i) R = 0) ∧ frobInner R R ≤ 625 * d})
    atTop (𝓝 0)

/-! ### Value bound from comparison and witness -/

theorem phiVal_le_of_witness {d n : ℕ} (hd : 0 < d) (G : Fin n → Mat d) {β : ℝ} (hβ : 0 ≤ β)
    {D : Set (Mat d)} {R : Mat d} (hR : R ∈ D) (h0 : ∀ i, frobInner (G i) R = 0)
    (hF : frobInner R R ≤ 625 * d) : phiVal G β D ≤ 1250 * β := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine (phiVal_le_phiObj G hβ hR 0).trans ?_
  unfold phiObj
  simp only [h0, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, zero_add, add_zero]
  have : (2 / (d : ℝ)) * frobInner R R ≤ 1250 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd']; linarith
  nlinarith

/-- Marginal transfer (outer measure): the value-bound failure on the sample is bounded by the
comparison failure under the coupling plus the witness failure under `ν`. -/
theorem value_failure_le {d m : ℕ} (hd : 0 < d) (ν : Measure (Fin m → Mat d))
    [IsProbabilityMeasure ν] {β C : ℝ} (hβ : 0 ≤ β) (D : Set (Mat d)) :
    stdGaussianSample d m {v | ¬ phiVal (features v) β D ≤ (1250 + |C|) * β} ≤
      ((stdGaussianSample d m).prod ν)
        {p | ¬ phiVal (features p.1) β D ≤ phiVal p.2 β D + C * β} +
      ν {G | ¬ ∃ R ∈ D, (∀ i, frobInner (G i) R = 0) ∧ frobInner R R ≤ 625 * d} := by
  set s := {v : Fin m → Fin d → ℝ | ¬ phiVal (features v) β D ≤ (1250 + |C|) * β}
  set t := {G : Fin m → Mat d | ¬ ∃ R ∈ D, (∀ i, frobInner (G i) R = 0) ∧ frobInner R R ≤ 625 * d}
  set A := {p : (Fin m → Fin d → ℝ) × (Fin m → Mat d) |
    ¬ phiVal (features p.1) β D ≤ phiVal p.2 β D + C * β}
  have hsub : s ×ˢ (Set.univ : Set (Fin m → Mat d)) ⊆ A ∪ (Set.univ ×ˢ t) := by
    rintro ⟨v, G⟩ ⟨hv, -⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, not_or, not_not, A, t,
      Set.mem_ofPred_eq] at hc
    obtain ⟨hcmp, R, hR, h0, hF⟩ := hc
    have hG := phiVal_le_of_witness hd G hβ hR h0 hF
    have : C * β ≤ |C| * β := mul_le_mul_of_nonneg_right (le_abs_self C) hβ
    exact hv (by linarith)
  calc stdGaussianSample d m s = ((stdGaussianSample d m).prod ν) (s ×ˢ Set.univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ ((stdGaussianSample d m).prod ν) (A ∪ (Set.univ ×ˢ t)) := measure_mono hsub
    _ ≤ ((stdGaussianSample d m).prod ν) A + ((stdGaussianSample d m).prod ν) (Set.univ ×ˢ t) :=
        measure_union_le _ _
    _ = _ := by rw [Measure.prod_prod, measure_univ, one_mul]

/-! ### Deterministic assembly (prose Sections 3–4) -/

/-- On the value event and the leave-one-out chaos good event, the `ε`-minimizer `R̂` satisfies
`R̂ ⪰ a I`, `‖A_W R̂‖₂ ≤ √(2 m (C₁+1) β)` and `‖A_W R̂‖_∞ ≤ 2 (M + √(C₁+1) + 1)`. -/
theorem lower_witness {d m : ℕ} (hd : 0 < d) (v : Fin m → Fin d → ℝ) {a b β ε C1 M : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hεβ : ε ≤ β) (hεm : 4 * (m : ℝ) * ε ≤ 1) (ha : a ≤ 1)
    (hb : 1 ≤ b) (_hC1 : 0 ≤ C1) (hM : 0 ≤ M)
    (hval : phiVal (features v) β (lowerBox d a b) ≤ C1 * β)
    (hHW : LOOChaosGood β ε ((C1 + 1) / 2 * d) M (lowerBox d a b) v) :
    ∃ R : Mat d, LoewnerLB R a ∧
      Real.sqrt (∑ i, ((-centeredMap (features v) R) i) ^ 2) ≤
        Real.sqrt (2 * m * ((C1 + 1) * β)) ∧
      ∀ i, |(-centeredMap (features v) R) i| ≤ 2 * (M + Real.sqrt (C1 + 1) + 1) := by
  set D := lowerBox d a b
  set Z := features v
  have hD : D.Nonempty := ⟨1, one_mem_lowerBox ha hb⟩
  obtain ⟨R, hR, c, hRc⟩ := exists_phiObj_le_phiVal_add Z β hD hε
  have hFull : phiObj Z β R c ≤ (C1 + 1) * β := by nlinarith
  refine ⟨R, hR.1, ?_, ?_⟩
  · -- ℓ² bound
    apply Real.sqrt_le_sqrt
    refine (residual_sum_sq_le Z R c).trans ((sum_sq_le_two_mul_phiObj Z hβ.le R c).trans ?_)
    have : (0 : ℝ) ≤ 2 * m := by positivity
    exact mul_le_mul_of_nonneg_left hFull this
  · -- ℓ^∞ bound through leave-one-out
    set s := Real.sqrt (C1 + 1)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hloo : ∀ k, |frobInner (Z k) R - c| ≤ M + s + 1 := by
      intro k
      obtain ⟨R', hR', c', hR'c'⟩ := exists_phiObjLOO_le_phiValLOO_add Z β k hD hε
      have hV : phiObjLOO Z β k R' c' ≤ (C1 + 1) * β := by
        have := phiValLOO_le Z hβ.le k hD
        nlinarith
      have hridge := ridge_le_of_phiObjLOO_le Z hβ k hV
      rw [mul_div_assoc, div_self hβ.ne', mul_one] at hridge
      obtain ⟨hF', hc'⟩ := frob_sq_le_and_sq_le_of_ridge hd hridge
      have hF'' : frobInner R' R' ≤ (C1 + 1) / 2 * d := by linarith
      have hW := hHW k R' c' hR' hR'c' hF''
      have hc'abs : |c'| ≤ s := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hc'
      have hres' : |c' - frobInner (Z k) R'| ≤ M + s := by
        calc |c' - frobInner (Z k) R'| ≤ |c'| + |frobInner (Z k) R'| := abs_sub _ _
          _ ≤ s + M := add_le_add hc'abs hW
          _ = M + s := by ring
      have hsq := loo_sq_le Z hβ.le k hR hR' hRc hR'c'
      have hsq' : (c - frobInner (Z k) R) ^ 2 ≤ (M + s + 1) ^ 2 := by
        have h1 : (c' - frobInner (Z k) R') ^ 2 ≤ (M + s) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hres' 2
        have h2 : 4 * (m : ℝ) * ε ≤ 1 := hεm
        nlinarith
      rw [abs_sub_comm]
      have := (sq_le_sq.mp hsq')
      rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ M + s + 1)] at this
    exact residual_abs_le Z R c hloo

/-! ### Generic asymptotic theorem -/

/-- **Conditional SAT theorem, generic parameters.** -/
theorem lower_tendsto_one_generic {m : ℕ → ℕ} {β ε a b : ℕ → ℝ}
    (ν : (d : ℕ) → Measure (Fin (m d) → Mat d)) (hν : ∀ d, IsProbabilityMeasure (ν d))
    (hcmp : KSBoxComparisonHyp m β (fun d => lowerBox d (a d) (b d)) ν)
    (hwit : GaussianWitnessHyp m (fun d => lowerBox d (a d) (b d)) ν)
    (hHW : LOOHansonWrightHyp m β ε (fun d => lowerBox d (a d) (b d)))
    (hKS : KSExactifierHyp m)
    (hpar : ∀ᶠ d in atTop, 0 < β d ∧ 0 < ε d ∧ ε d ≤ β d ∧ 4 * (m d : ℝ) * ε d ≤ 1 ∧
      a d ≤ 1 ∧ 1 ≤ b d)
    (hrate : ∀ C A M : ℝ, 0 ≤ C → 0 ≤ A → 0 ≤ M → ∀ᶠ d in atTop,
      C * (Real.sqrt (2 * m d * (A * β d)) / d +
        logL d ^ 4 * (2 * (M * Real.sqrt (logScale d) + A)) / Real.sqrt d) < a d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := hcmp
  obtain ⟨M, hM, hMt⟩ := hHW ((1250 + |C| + 1) / 2) (by positivity)
  have hC1 : (0 : ℝ) ≤ 1250 + |C| := by positivity
  refine tendsto_fitProb_one_of_exactifier_conditional hKS a (fun d =>
    {v | phiVal (features v) (β d) (lowerBox d (a d) (b d)) ≤ (1250 + |C|) * β d} ∩
    {v | LOOChaosGood (β d) (ε d) ((1250 + |C| + 1) / 2 * d) (M * Real.sqrt (logScale d))
      (lowerBox d (a d) (b d)) v}) ?_ ?_
  · -- failure of the good event
    have hsum := (hC.add hwit).add hMt
    rw [add_zero, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hpar, eventually_gt_atTop 0] with d hd hd0
    have := hν d
    have hv1 := value_failure_le hd0 (ν d) (C := C) hd.1.le (lowerBox d (a d) (b d))
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add hv1 le_rfl))
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or] at hv
    rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro CT hCT
    set C1 : ℝ := 1250 + |C| with hC1def
    filter_upwards [hpar, eventually_gt_atTop 0,
      hrate CT (C1 + 2) M hCT.le (by positivity) hM.le] with d hd hd0 hr
    obtain ⟨hβ, hε, hεβ, hεm, ha, hb⟩ := hd
    rintro v ⟨hval, hHWv⟩
    obtain ⟨R, hR, h2, hinf⟩ := lower_witness hd0 v hβ hε hεβ hεm ha hb hC1
      (by positivity) hval hHWv
    set s := Real.sqrt (C1 + 1)
    set L := logScale d
    have hL : 1 ≤ L := one_le_logScale d
    have hsqL : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
    have hs : s ≤ C1 + 1 := by
      have : s ^ 2 = C1 + 1 := Real.sq_sqrt (by linarith)
      have h0 : 0 ≤ s := Real.sqrt_nonneg _
      nlinarith
    refine ⟨R, 2 * (M * Real.sqrt L + s + 1), hR, ?_, ?_⟩
    · intro i
      refine (hinf i).trans ?_
      nlinarith
    · refine lt_of_le_of_lt ?_ hr
      unfold exactifierRadius
      apply mul_le_mul_of_nonneg_left _ hCT.le
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
      have hl4 : 0 ≤ logL d ^ 4 := by positivity
      have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ hdpos.le
        refine h2.trans (Real.sqrt_le_sqrt ?_)
        have : (C1 + 1) * β d ≤ (C1 + 2) * β d := by nlinarith
        have h0 : (0 : ℝ) ≤ 2 * m d := by positivity
        exact mul_le_mul_of_nonneg_left this h0
      · apply div_le_div_of_nonneg_right _ hsd
        apply mul_le_mul_of_nonneg_left _ hl4
        nlinarith

/-! ### Specialization to `f_K` and `β^7 d = L` -/

/-- The moving box `{(f/98) I ⪯ R ⪯ (2450/f) I, Tr R = d}` at `f = f_K(d)`. -/
noncomputable def lowerBoxK (K : ℝ) (d : ℕ) : Set (Mat d) := lowerBox d (fK K d / 98) (2450 / fK K d)

/-- The approximate-minimizer tolerance `ε = β / (4 (m₋ + 1))`. -/
noncomputable def lowerEpsK (K : ℝ) (d : ℕ) : ℝ := betaL d / (4 * ((mMinus (fK K) d : ℝ) + 1))

theorem tendsto_logScale_atTop : Tendsto logScale atTop atTop := by
  have h : Tendsto (fun d : ℕ => 1 + Real.log d) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact (logScale_eq_one_add hd).symm

/-- `√β / f_K = (K L^(2/7))⁻¹ → 0`. -/
theorem tendsto_sqrt_betaL_div_fK {K : ℝ} (hK : 0 < K) :
    Tendsto (fun d => Real.sqrt (betaL d) / fK K d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => K * logScale d ^ (2 / 7 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 7)).comp
      tendsto_logScale_atTop).const_mul_atTop hK
  refine h1.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := logScale_pos d
  have hb : 0 < Real.sqrt (betaL d) := Real.sqrt_pos.mpr (betaL_pos hd)
  simp only [Pi.inv_apply]
  unfold fK
  rw [slack_eq_mul_sqrt_lowerBeta_mul K hd0 hL]
  unfold betaL at hb ⊢
  have : 0 < logScale d ^ (2 / 7 : ℝ) := Real.rpow_pos_of_pos hL _
  field_simp

/-- `L⁴ √L / √d = d^(-1/2) L^(9/2)`. -/
theorem logScale_pow_four_mul_sqrt {d : ℕ} (hd : 1 ≤ d) :
    logScale d ^ 4 * Real.sqrt (logScale d) / Real.sqrt d =
      (d : ℝ) ^ (-(1 / 2) : ℝ) * logScale d ^ (9 / 2 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := logScale_pos d
  have e1 : logScale d ^ (9 / 2 : ℝ) = logScale d ^ (4 : ℝ) * logScale d ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL]; norm_num
  rw [e1, Real.rpow_neg hd0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- The exactification rate (prose Section 5, Condition (P)) for every constant set, any `K > 0`. -/
theorem lower_rate {K : ℝ} (hK : 0 < K) (C A M : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (_hM : 0 ≤ M) :
    ∀ᶠ d in atTop,
      C * (Real.sqrt (2 * (mMinus (fK K) d : ℝ) * (A * betaL d)) / d +
        logL d ^ 4 * (2 * (M * Real.sqrt (logScale d) + A)) / Real.sqrt d) < fK K d / 98 := by
  have hu := tendsto_sqrt_betaL_div_fK hK
  have hw := tendsto_lower_correction_ratio
  have hg : Tendsto (fun d : ℕ => (C * Real.sqrt A + 2 * C * (M + A) *
      ((d : ℝ) ^ (-(1 / 2) : ℝ) * logScale d ^ (9 / 2 : ℝ) / Real.sqrt (betaL d))) *
      (Real.sqrt (betaL d) / fK K d)) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := C * Real.sqrt A)).add (hw.const_mul (2 * C * (M + A)))).mul hu
    simpa using this
  filter_upwards [hg.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 98),
    (eventually_mMinus_mem (tendsto_fK K)), eventually_ge_atTop 1] with d hgd hmem hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := one_le_logScale d
  have hf : 0 < fK K d := fK_pos hK hd
  have hb : 0 < betaL d := betaL_pos hd
  have hsb : 0 < Real.sqrt (betaL d) := Real.sqrt_pos.mpr hb
  have hsqL : 1 ≤ Real.sqrt (logScale d) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
  have hlogL : logL d = logScale d := (logScale_eq_log hd).symm
  set w := (d : ℝ) ^ (-(1 / 2) : ℝ) * logScale d ^ (9 / 2 : ℝ) with hwdef
  have hwe : w = logScale d ^ 4 * Real.sqrt (logScale d) / Real.sqrt d :=
    (logScale_pow_four_mul_sqrt hd).symm
  -- first term
  have t1 : Real.sqrt (2 * (mMinus (fK K) d : ℝ) * (A * betaL d)) / d ≤
      Real.sqrt A * Real.sqrt (betaL d) := by
    rw [div_le_iff₀ hd0, ← Real.sqrt_mul hA]
    have hm2 : 2 * (mMinus (fK K) d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [hmem.2]
    calc Real.sqrt (2 * (mMinus (fK K) d : ℝ) * (A * betaL d))
        ≤ Real.sqrt ((d : ℝ) ^ 2 * (A * betaL d)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm2 (by positivity))
      _ = Real.sqrt (A * betaL d) * d := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd0.le, mul_comm]
  -- second term
  have t2 : logL d ^ 4 * (2 * (M * Real.sqrt (logScale d) + A)) / Real.sqrt d ≤
      2 * (M + A) * w := by
    rw [hlogL, hwe]
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
    rw [div_le_iff₀ hsd]
    field_simp
    have hl4 : 0 ≤ logScale d ^ 4 := by positivity
    have : M * Real.sqrt (logScale d) + A ≤ (M + A) * Real.sqrt (logScale d) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hl4]
  have hprod : (C * Real.sqrt A + 2 * C * (M + A) * (w / Real.sqrt (betaL d))) *
      (Real.sqrt (betaL d) / fK K d) * fK K d =
      C * (Real.sqrt A * Real.sqrt (betaL d)) + C * (2 * (M + A) * w) := by
    field_simp
  have hlt : (C * Real.sqrt A + 2 * C * (M + A) * (w / Real.sqrt (betaL d))) *
      (Real.sqrt (betaL d) / fK K d) * fK K d < 1 / 98 * fK K d :=
    mul_lt_mul_of_pos_right hgd hf
  calc C * (Real.sqrt (2 * (mMinus (fK K) d : ℝ) * (A * betaL d)) / d +
        logL d ^ 4 * (2 * (M * Real.sqrt (logScale d) + A)) / Real.sqrt d)
      ≤ C * (Real.sqrt A * Real.sqrt (betaL d)) + C * (2 * (M + A) * w) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left t1 hC) (mul_le_mul_of_nonneg_left t2 hC)
    _ < 1 / 98 * fK K d := by rw [← hprod]; exact hlt
    _ = fK K d / 98 := by ring

/-- **Conditional SAT theorem at the endpoint `m₋ = ⌊(1 − f_K) μ_d⌋₊`, every `K > 0`.** -/
theorem lower_endpoint_tendsto_one_conditional {K : ℝ} (hK : 0 < K)
    (ν : (d : ℕ) → Measure (Fin (mMinus (fK K) d) → Mat d))
    (hν : ∀ d, IsProbabilityMeasure (ν d))
    (hcmp : KSBoxComparisonHyp (mMinus (fK K)) betaL (lowerBoxK K) ν)
    (hwit : GaussianWitnessHyp (mMinus (fK K)) (lowerBoxK K) ν)
    (hHW : LOOHansonWrightHyp (mMinus (fK K)) betaL (lowerEpsK K) (lowerBoxK K))
    (hKS : KSExactifierHyp (mMinus (fK K))) :
    Tendsto (fun d => fitProb d (mMinus (fK K) d)) atTop (𝓝 1) := by
  refine lower_tendsto_one_generic (β := betaL) (ε := lowerEpsK K)
    (a := fun d => fK K d / 98) (b := fun d => 2450 / fK K d) ν hν hcmp hwit hHW hKS ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, tendsto_betaL.eventually_le_const one_pos,
      eventually_fK_le K (show (0 : ℝ) < 1 by norm_num)] with d hd hb1 hf1
    have hb := betaL_pos hd
    have hf := fK_pos hK hd
    have hm : (0 : ℝ) ≤ mMinus (fK K) d := Nat.cast_nonneg _
    have hden : (0 : ℝ) < 4 * ((mMinus (fK K) d : ℝ) + 1) := by positivity
    refine ⟨hb, div_pos hb hden, ?_, ?_, by linarith, ?_⟩
    · rw [lowerEpsK, div_le_iff₀ hden]; nlinarith
    · rw [lowerEpsK, ← mul_div_assoc, div_le_one hden]; nlinarith
    · rw [le_div_iff₀ hf]; linarith
  · intro C A M hC hA hM
    exact lower_rate hK C A M hC hA hM

/-- **Lower side of `RelativeWindow (f_K)` (conditional), every `K > 0`.** Under the named analytic
hypotheses at the endpoint `m₋`, every sample-count sequence with eventually
`n(d) ≤ (1 − f_K(d)) μ_d` has `fitProb d (n d) → 1`. -/
theorem lower_tendsto_one_conditional {K : ℝ} (hK : 0 < K)
    (ν : (d : ℕ) → Measure (Fin (mMinus (fK K) d) → Mat d))
    (hν : ∀ d, IsProbabilityMeasure (ν d))
    (hcmp : KSBoxComparisonHyp (mMinus (fK K)) betaL (lowerBoxK K) ν)
    (hwit : GaussianWitnessHyp (mMinus (fK K)) (lowerBoxK K) ν)
    (hHW : LOOHansonWrightHyp (mMinus (fK K)) betaL (lowerEpsK K) (lowerBoxK K))
    (hKS : KSExactifierHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) := by
  refine tendsto_fitProb_one_of_eventually_le
    (lower_endpoint_tendsto_one_conditional hK ν hν hcmp hwit hHW hKS) ?_
  filter_upwards [hn] with d hd
  exact le_mMinus_of_le hd

end EllipsoidFitting.TighterWindow
