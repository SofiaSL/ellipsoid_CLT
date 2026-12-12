import Mathlib
import definitions
import tighter.barriers
import tighter.comparison
import tighter.comparison_lindeberg
import tighter.comparison_probability
import tighter.features
import tighter.ridge_removal

/-!
# Conditional KS comparison for the ellipsoid-fitting features (named analytic hypotheses)

CONDITIONAL MODULE. Every not-yet-formalized analytic input of the Koehler-Sohn comparison
(arXiv:2608.27372, Theorem 2.9, Proposition 2.6, Lemma 2.12) appears below as an explicit named
`Prop`, and enters the theorems only as an explicit hypothesis argument. Nothing here is an axiom,
a typeclass or a structure field.

Named hypotheses (definitions of `Prop`s):

* `RegularFeature` (KS Definition 2.5) and `KSFeatureRegularity` (KS Proposition 2.6) are recorded
  for the interface; the assembled theorems below do not consume them directly, because KS
  Theorem 2.9 is itself not formalized.
* `KSLindebergStep μ D B β γ W G e`: the per-row Lindeberg bound
  `|E Φ(Z^[i+1]) - E Φ(Z^[i])| ≤ e` (KS proof of Theorem 2.9 from Propositions 2.14 and 2.16;
  KS value `e = C Λ_ref² (γ^{-1/2} n^{-3/2} + n^{-2} √dim V (τ/λ + 1))`, see `ksStepError`).
* `KSVariance μ D B β γ W G V`: KS (26), `Var Φ_W(D,B;β,γ) + Var Φ_G(D,B;β,γ) ≤ V`
  (KS value `V = C Λ_ref²/n`).
* `ComparisonIntegrability`: integrability of the hybrid values, `L²` of the two barrier values,
  integrability of the anchor objective (measurability of the infimum is not proved here).
* `KSAnchorMean μ W G β M`: `E[F_W(I,0;β) + F_G(I,0;β)] ≤ M` (true value `2(1 + 2β)`).
* `KSRidgeSmallBall`, `KSRidgeAnchor`: the two events of KS Lemma 2.12 (KS (76) and the
  Chebyshev bound for `(1/n) ∑ ⟨Zᵢ, I⟩²`) with failure probabilities `p_sb`, `p_anc`.

Proved implications (no further assumptions):

* `ksMean_of_step`: telescoping turns `KSLindebergStep` into KS (25) with `n e`.
* `raw_comparison_conditional`: KS (27) + Lemma 2.11/(29) + anchor Markov, for any domain whose
  barrier satisfies the contraction bound with parameter `ϑ`.
* `raw_comparison_traceDomain_conditional` (`B₊`, `ϑ = d`, `ε = 1/n`) and
  `raw_comparison_boxDomain_conditional` (`B_{m,M}`, `ϑ = 2d`, uniformly in `0 < m < 1 < M`).
* `fit_prob_le_conditional`: the UNSAT-side assembly
  `P(fit) ≤ 4V/t² + M/(n h) + p_sb + p_anc + P(Φ_G(R_d°;0) ≤ err)`,
  `err = n e + t + h + 2γ d log n + β K T`.
* `fit_prob_le_decoupled_conditional` (A02 interface, `W` and `G` on separate spaces, named
  hypotheses `KSMeanBound`, `KSVarianceW`, `KSRidgeSmallBall` on `R_d`):
  `P(fit) ≤ p_sb + ε M/h' + V/h²` whenever `E Φ_G(R_d°, B₊; β, γ) > A + β T + h' + γ d log(1/ε) + h`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

/-! ### Feature regularity (recorded interface, KS Definition 2.5 / Proposition 2.6) -/

/-- KS Definition 2.5 for a random vector `Y` in `ℝ^N` (Euclidean coordinates; for `Sym_d` use an
isometric coordinate map), with covariance scale `λ = ‖Σ‖_op`:
(F1) `‖⟨Y, θ⟩‖_{L⁴}² ≤ K² λ ‖θ‖²`; (F2) `Var(Yᵀ T Y) ≤ τ² ‖T‖_F²` for symmetric `T`. -/
def RegularFeature {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} (Y : Ω → Fin N → ℝ)
    (K τ lam : ℝ) : Prop :=
  (∀ j, ∫ ω, Y ω j ∂μ = 0) ∧
  (∀ θ : Fin N → ℝ, ∫ ω, (∑ j, Y ω j * θ j) ^ 4 ∂μ ≤ (K ^ 2 * lam * ∑ j, θ j ^ 2) ^ 2) ∧
  (∀ T : Fin N → Fin N → ℝ, (∀ j k, T j k = T k j) →
    variance (fun ω => ∑ j, ∑ k, T j k * Y ω j * Y ω k) μ ≤ τ ^ 2 * ∑ j, ∑ k, T j k ^ 2)

/-- KS Proposition 2.6 at the Gaussian point model, as a named hypothesis: there is `C` such that,
for each `d ≥ 1`, the coordinates `Y_d` of `W = (g gᵀ - I)/√d` (`g ∼ N(0, I_d)`) form a
`(C, C d^{-1/2})`-regular feature with `λ = 2/d`. The coordinate map is a parameter. -/
def KSFeatureRegularity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ → ℕ) (Y : (d : ℕ) → Ω → Fin (N d) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → RegularFeature μ (Y d) C (C / Real.sqrt d) (2 / d)

/-! ### The comparison hypotheses for the matrix objective -/

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The barrier objective on hybrid arrays: `ω ↦ Φ_{Z^[i](ω)}(D, B; β, γ)`. -/
noncomputable def hybridValue (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ)
    (W G : Ω → Fin n → SqMat d) (i : ℕ) (ω : Ω) : ℝ :=
  barrierPhi D frobPair frobRidge B (hybrid (W ω) (G ω) i) β γ

/-- Named hypothesis (KS Theorem 2.9 proof, Propositions 2.14 + 2.16 + covariance matching):
the per-row Lindeberg bound. -/
def KSLindebergStep (μ : Measure Ω) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ)
    (W G : Ω → Fin n → SqMat d) (e : ℝ) : Prop :=
  ∀ i < n, |∫ ω, hybridValue D B β γ W G (i + 1) ω ∂μ - ∫ ω, hybridValue D B β γ W G i ω ∂μ| ≤ e

/-- Named hypothesis (KS (26)): the variance bound for the barrier objectives. -/
def KSVariance (μ : Measure Ω) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ)
    (W G : Ω → Fin n → SqMat d) (V : ℝ) : Prop :=
  variance (fun ω => barrierPhi D frobPair frobRidge B (W ω) β γ) μ +
    variance (fun ω => barrierPhi D frobPair frobRidge B (G ω) β γ) μ ≤ V

/-- Named hypothesis: integrability side conditions of the comparison. -/
def ComparisonIntegrability (μ : Measure Ω) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ)
    (W G : Ω → Fin n → SqMat d) : Prop :=
  (∀ i ≤ n, Integrable (hybridValue D B β γ W G i) μ) ∧
  MemLp (fun ω => barrierPhi D frobPair frobRidge B (W ω) β γ) 2 μ ∧
  MemLp (fun ω => barrierPhi D frobPair frobRidge B (G ω) β γ) 2 μ ∧
  Integrable (fun ω => objF frobPair frobRidge (W ω) β 1 0 + objF frobPair frobRidge (G ω) β 1 0) μ

/-- Named hypothesis: the anchor expectation `E[F_W(I,0;β) + F_G(I,0;β)] ≤ M`
(KS proof of Corollary 2.13: each expectation is `1 + 2β`). -/
def KSAnchorMean (μ : Measure Ω) (W G : Ω → Fin n → SqMat d) (β M : ℝ) : Prop :=
  ∫ ω, (objF frobPair frobRidge (W ω) β 1 0 + objF frobPair frobRidge (G ω) β 1 0) ∂μ ≤ M

/-- Named hypothesis (KS (76), Koltchinskii-Mendelson small ball with the Rademacher bound of KS
Lemma 4.3): the small-ball property at threshold `T` with constant `c` fails with probability at
most `p`. The population scale for `κ = 3` is `σ²_{R,b} = (2/d)‖R‖_F² + b²`. -/
def KSRidgeSmallBall (μ : Measure Ω) (D : Set (SqMat d)) (Z : Ω → Fin n → SqMat d)
    (c T : ℝ) (p : ℝ≥0∞) : Prop :=
  μ {ω | ¬ ∀ θ ∈ D, ∀ b, T ≤ frobRidge θ + b ^ 2 →
    c * (frobRidge θ + b ^ 2) ≤ (1 / n) * ∑ i, (b - frobPair (Z ω i) θ) ^ 2} ≤ p

/-- Named hypothesis (KS Lemma 2.12, Chebyshev): `(1/n) ∑ ⟨Zᵢ, I⟩² ≤ B₀` fails with probability
at most `p`. -/
def KSRidgeAnchor (μ : Measure Ω) (Z : Ω → Fin n → SqMat d) (B₀ : ℝ) (p : ℝ≥0∞) : Prop :=
  μ {ω | ¬ (1 / n) * ∑ i, ((0 : ℝ) - frobPair (Z ω i) 1) ^ 2 ≤ B₀} ≤ p

/-- KS per-row error `C Λ² (γ^{-1/2} n^{-3/2} + n^{-2} √dimV (τ/λ + 1))`. -/
noncomputable def ksStepError (C Λ γ dimV τ lam : ℝ) (n : ℕ) : ℝ :=
  C * Λ ^ 2 * (1 / (Real.sqrt γ * n * Real.sqrt n) + Real.sqrt dimV * (τ / lam + 1) / n ^ 2)

/-- `n · ksStepError = C Λ² ((nγ)^{-1/2} + √dimV (τ/λ+1)/n)`, the right side of KS (25). -/
theorem mul_ksStepError (C Λ γ dimV τ lam : ℝ) {n : ℕ} (hn : 0 < n) (hγ : 0 < γ) :
    n * ksStepError C Λ γ dimV τ lam n =
      C * Λ ^ 2 * (1 / Real.sqrt (n * γ) + Real.sqrt dimV * (τ / lam + 1) / n) := by
  unfold ksStepError
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (n * γ) = Real.sqrt n * Real.sqrt γ := Real.sqrt_mul hn'.le γ
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsg : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  rw [hs]
  field_simp

variable {μ : Measure Ω}

/-- Telescoping (proved): `KSLindebergStep` with error `e` gives KS (25) with `n e`. -/
theorem ksMean_of_step {D : Set (SqMat d)} {B : SqMat d → ℝ} {β γ e : ℝ}
    {W G : Ω → Fin n → SqMat d} (hint : ComparisonIntegrability μ D B β γ W G)
    (hstep : KSLindebergStep μ D B β γ W G e) :
    |∫ ω, barrierPhi D frobPair frobRidge B (W ω) β γ ∂μ -
      ∫ ω, barrierPhi D frobPair frobRidge B (G ω) β γ ∂μ| ≤ n * e :=
  abs_integral_sub_le_mul (fun Z => barrierPhi D frobPair frobRidge B Z β γ) W G hint.1 e hstep

/-- Raw comparison (conditional on the named hypotheses), any domain `D ∋ I` whose barrier `B`
is nonnegative and satisfies the contraction bound with parameter `ϑ`:
`P(n e + t + h + 2γ B(I) + 2γϑ log(1/ε) ≤ |Φ_W(D;β) - Φ_G(D;β)|) ≤ 4V/t² + εM/h`. -/
theorem raw_comparison_conditional [IsProbabilityMeasure μ] {D : Set (SqMat d)}
    (hI : (1 : SqMat d) ∈ D) {B : SqMat d → ℝ} (hB : ∀ R ∈ D, 0 ≤ B R) {ϑ ε β γ e V M t h : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmem : ∀ R ∈ D, (1 - ε) • R + ε • (1 : SqMat d) ∈ D)
    (hBc : ∀ R ∈ D, B ((1 - ε) • R + ε • (1 : SqMat d)) ≤ B 1 + ϑ * Real.log (1 / ε))
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : 0 < t) (hh : 0 < h) {W G : Ω → Fin n → SqMat d}
    (hint : ComparisonIntegrability μ D B β γ W G) (hstep : KSLindebergStep μ D B β γ W G e)
    (hvar : KSVariance μ D B β γ W G V) (hanc : KSAnchorMean μ W G β M) :
    μ {ω | n * e + t + h + (2 * γ * B 1 + 2 * γ * ϑ * Real.log (1 / ε)) ≤
        |ridgePhi D frobPair frobRidge (W ω) β - ridgePhi D frobPair frobRidge (G ω) β|} ≤
      ENNReal.ofReal (4 * V / t ^ 2) + ENNReal.ofReal (ε * M / h) := by
  obtain ⟨hhyb, hXW, hXG, hYi⟩ := hint
  have hmean := ksMean_of_step ⟨hhyb, hXW, hXG, hYi⟩ hstep
  have hpt : ∀ ω, |ridgePhi D frobPair frobRidge (W ω) β - ridgePhi D frobPair frobRidge (G ω) β| ≤
      |barrierPhi D frobPair frobRidge B (W ω) β γ - barrierPhi D frobPair frobRidge B (G ω) β γ| +
        ε * (objF frobPair frobRidge (W ω) β 1 0 + objF frobPair frobRidge (G ω) β 1 0) +
          (2 * γ * B 1 + 2 * γ * ϑ * Real.log (1 / ε)) := by
    intro ω
    have := abs_ridgePhi_sub_le (pair := frobPair) (ρ := frobRidge) ⟨1, hI⟩ hβ hγ
      frobRidge_nonneg hB hε0 hε1 0 hmem
      (fun R _ => frobRidge_segment_le R 1 hε0.le hε1.le) hBc (W ω) (G ω)
    linarith
  have hY0 : 0 ≤ᵐ[μ] fun ω =>
      ε * (objF frobPair frobRidge (W ω) β 1 0 + objF frobPair frobRidge (G ω) β 1 0) :=
    Filter.Eventually.of_forall fun ω => mul_nonneg hε0.le
      (add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _) (objF_nonneg hβ frobRidge_nonneg _ _))
  have hYi' := hYi.const_mul ε
  have hM : ∫ ω, ε * (objF frobPair frobRidge (W ω) β 1 0 + objF frobPair frobRidge (G ω) β 1 0) ∂μ
      ≤ ε * M := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hanc hε0.le
  have := prob_raw_comparison hXW hXG hmean ht hY0 hYi' hM hh hpt
  refine this.trans (add_le_add ?_ le_rfl)
  exact ENNReal.ofReal_le_ofReal (by
    have := mul_le_mul_of_nonneg_left hvar (by norm_num : (0 : ℝ) ≤ 4)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Specialization to `R_d°` with `B₊ = -log det`, `ϑ = d`, `B₊(I) = 0`, `ε = 1/n`:
`P(n e + t + h + 2γ d log n ≤ |Φ_W(R_d°;β) - Φ_G(R_d°;β)|) ≤ 4V/t² + M/(n h)`. -/
theorem raw_comparison_traceDomain_conditional [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    {β γ e V M t h : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : 0 < t) (hh : 0 < h)
    {W G : Ω → Fin n → SqMat d}
    (hint : ComparisonIntegrability μ (traceDomain d) logDetBarrier β γ W G)
    (hstep : KSLindebergStep μ (traceDomain d) logDetBarrier β γ W G e)
    (hvar : KSVariance μ (traceDomain d) logDetBarrier β γ W G V)
    (hanc : KSAnchorMean μ W G β M) :
    μ {ω | n * e + t + h + 2 * γ * d * Real.log n ≤
        |ridgePhi (traceDomain d) frobPair frobRidge (W ω) β -
          ridgePhi (traceDomain d) frobPair frobRidge (G ω) β|} ≤
      ENNReal.ofReal (4 * V / t ^ 2) + ENNReal.ofReal (M / (n * h)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε0 : (0 : ℝ) < 1 / n := by positivity
  have hε1 : (1 : ℝ) / n < 1 := by rw [div_lt_one (by linarith)]; linarith
  have := raw_comparison_conditional (μ := μ) one_mem_traceDomain
    (fun R hR => logDetBarrier_nonneg hR) hε0 hε1
    (fun R hR => contract_mem_traceDomain hR hε0 hε1)
    (fun R hR => logDetBarrier_contract_le hR hε0 hε1) hβ hγ ht hh hint hstep hvar hanc
  have e1 : n * e + t + h + (2 * γ * logDetBarrier (1 : SqMat d) +
      2 * γ * d * Real.log (1 / (1 / (n : ℝ)))) = n * e + t + h + 2 * γ * d * Real.log n := by
    simp
  have e2 : 1 / (n : ℝ) * M / h = M / (n * h) := by field_simp
  rw [e1, e2] at this
  exact this

/-- Specialization to the spectral box with `B_{m,M}`, `ϑ = 2d`, `B(I) = 0`, `ε = 1/n`, uniformly
in `0 < m < 1 < M`: `P(n e + t + h + 4γ d log n ≤ |Φ_W - Φ_G|) ≤ 4V/t² + M'/(n h)`. -/
theorem raw_comparison_boxDomain_conditional [IsProbabilityMeasure μ] {m M : ℝ} (hm : m < 1)
    (hM : 1 < M) (hn : 2 ≤ n) {β γ e V M' t h : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : 0 < t)
    (hh : 0 < h) {W G : Ω → Fin n → SqMat d}
    (hint : ComparisonIntegrability μ (boxDomain d m M) (boxBarrier m M) β γ W G)
    (hstep : KSLindebergStep μ (boxDomain d m M) (boxBarrier m M) β γ W G e)
    (hvar : KSVariance μ (boxDomain d m M) (boxBarrier m M) β γ W G V)
    (hanc : KSAnchorMean μ W G β M') :
    μ {ω | n * e + t + h + 4 * γ * d * Real.log n ≤
        |ridgePhi (boxDomain d m M) frobPair frobRidge (W ω) β -
          ridgePhi (boxDomain d m M) frobPair frobRidge (G ω) β|} ≤
      ENNReal.ofReal (4 * V / t ^ 2) + ENNReal.ofReal (M' / (n * h)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε0 : (0 : ℝ) < 1 / n := by positivity
  have hε1 : (1 : ℝ) / n < 1 := by rw [div_lt_one (by linarith)]; linarith
  have := raw_comparison_conditional (μ := μ) (one_mem_boxDomain hm hM)
    (fun R hR => boxBarrier_nonneg hm hM hR) hε0 hε1
    (fun R hR => contract_mem_boxDomain hm hM hR hε0 hε1)
    (fun R hR => boxBarrier_contract_le hm hM hR hε0 hε1) hβ hγ ht hh hint hstep hvar hanc
  have e1 : n * e + t + h + (2 * γ * boxBarrier m M (1 : SqMat d) +
      2 * γ * (2 * d) * Real.log (1 / (1 / (n : ℝ)))) =
        n * e + t + h + 4 * γ * d * Real.log n := by
    rw [boxBarrier_one hm hM, one_div_one_div]; ring
  have e2 : 1 / (n : ℝ) * M' / h = M' / (n * h) := by field_simp
  rw [e1, e2] at this
  exact this

/-- UNSAT-side assembly (conditional). Features `Wᵢ = (gᵢgᵢᵀ - I)/√d` of the actual points,
Gaussian reference array `G`. With `err = n e + t + h + 2γ d log n + β T`:
`P(g has a PSD fit) ≤ 4V/t² + M/(n h) + p_sb + p_anc + P(Φ_G(R_d°; 0) ≤ err)`.
Here `K = 1` because `σ²_{R,b} = (2/d)‖R‖_F² + b²` is exactly the ridge penalty for `κ = 3`. -/
theorem fit_prob_le_conditional [IsProbabilityMeasure μ] (hd : 0 < d) (hn : 2 ≤ n)
    {β γ e V M t h c T B₀ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : 0 < t) (hh : 0 < h)
    (hc : 0 ≤ c) (hgap : B₀ < c * T) {p_sb p_anc : ℝ≥0∞}
    (g : Ω → Fin n → Fin d → ℝ) {G : Ω → Fin n → SqMat d}
    (hint : ComparisonIntegrability μ (traceDomain d) logDetBarrier β γ
      (fun ω i => quadFeature (g ω i)) G)
    (hstep : KSLindebergStep μ (traceDomain d) logDetBarrier β γ
      (fun ω i => quadFeature (g ω i)) G e)
    (hvar : KSVariance μ (traceDomain d) logDetBarrier β γ (fun ω i => quadFeature (g ω i)) G V)
    (hanc : KSAnchorMean μ (fun ω i => quadFeature (g ω i)) G β M)
    (hsb : KSRidgeSmallBall μ (traceDomain d) (fun ω i => quadFeature (g ω i)) c T p_sb)
    (hra : KSRidgeAnchor μ (fun ω i => quadFeature (g ω i)) B₀ p_anc) :
    μ {ω | HasEllipsoidFit (g ω)} ≤
      ENNReal.ofReal (4 * V / t ^ 2) + ENNReal.ofReal (M / (n * h)) + (p_sb + p_anc) +
        μ {ω | ridgePhi (traceDomain d) frobPair frobRidge (G ω) 0 ≤
          n * e + t + h + 2 * γ * d * Real.log n + β * T} := by
  set Wf : Ω → Fin n → SqMat d := fun ω i => quadFeature (g ω i)
  set err₁ := n * e + t + h + 2 * γ * d * Real.log n
  have hcomp := raw_comparison_traceDomain_conditional (μ := μ) hn hβ hγ ht hh hint hstep hvar
    hanc
  have hridge := prob_ridge_removal (pair := frobPair) μ (D := traceDomain d) frobRidge_nonneg Wf
    (fun θ b => frobRidge θ + b ^ 2) hc zero_le_one one_mem_traceDomain 0 hgap
    (fun θ b => by linarith) p_sb p_anc hsb hra
  have hsub : {ω | HasEllipsoidFit (g ω)} ⊆
      ({ω | err₁ ≤ |ridgePhi (traceDomain d) frobPair frobRidge (Wf ω) β -
          ridgePhi (traceDomain d) frobPair frobRidge (G ω) β|} ∪
        {ω | ¬ ∀ β : ℝ, 0 ≤ β → ridgePhi (traceDomain d) frobPair frobRidge (Wf ω) β ≤
          ridgePhi (traceDomain d) frobPair frobRidge (Wf ω) 0 + β * 1 * T}) ∪
        {ω | ridgePhi (traceDomain d) frobPair frobRidge (G ω) 0 ≤ err₁ + β * T} := by
    intro ω hfit
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hfit ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have hW0 : ridgePhi (traceDomain d) frobPair frobRidge (Wf ω) 0 = 0 :=
      ridgePhi_eq_zero_of_hasEllipsoidFit hd hfit
    have hWβ := h2 β hβ
    have hGmono := ridgePhi_mono (pair := frobPair) (Z := G ω) ⟨1, one_mem_traceDomain⟩ le_rfl hβ
      frobRidge_nonneg
    have := (abs_lt.1 h1).2
    have := (abs_lt.1 h1).1
    linarith
  calc μ {ω | HasEllipsoidFit (g ω)}
      ≤ μ ({ω | err₁ ≤ |ridgePhi (traceDomain d) frobPair frobRidge (Wf ω) β -
          ridgePhi (traceDomain d) frobPair frobRidge (G ω) β|} ∪
        {ω | ¬ ∀ β : ℝ, 0 ≤ β → ridgePhi (traceDomain d) frobPair frobRidge (Wf ω) β ≤
          ridgePhi (traceDomain d) frobPair frobRidge (Wf ω) 0 + β * 1 * T}) +
        μ {ω | ridgePhi (traceDomain d) frobPair frobRidge (G ω) 0 ≤ err₁ + β * T} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (ENNReal.ofReal (4 * V / t ^ 2) + ENNReal.ofReal (M / (n * h)) + (p_sb + p_anc)) +
        μ {ω | ridgePhi (traceDomain d) frobPair frobRidge (G ω) 0 ≤ err₁ + β * T} := by
        gcongr
        exact (measure_union_le _ _).trans (add_le_add hcomp hridge)

/-! ### Decoupled UNSAT assembly (A02 interface: `W` and `G` on separate probability spaces) -/

/-- Named hypothesis (KS (25), decoupled form): the mean comparison between the laws of the actual
features (on `μ`) and of the Gaussian reference features (on `ν`). -/
def KSMeanBound {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ) (W : Ω → Fin n → SqMat d)
    (G : Ω' → Fin n → SqMat d) (A : ℝ) : Prop :=
  |∫ ω, barrierPhi D frobPair frobRidge B (W ω) β γ ∂μ -
    ∫ ω, barrierPhi D frobPair frobRidge B (G ω) β γ ∂ν| ≤ A

/-- Named hypothesis (KS (26), `W` part): `Var Φ_W(D, B; β, γ) ≤ V`. -/
def KSVarianceW (μ : Measure Ω) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ)
    (W : Ω → Fin n → SqMat d) (V : ℝ) : Prop :=
  variance (fun ω => barrierPhi D frobPair frobRidge B (W ω) β γ) μ ≤ V

/-- Decoupled UNSAT assembly (conditional on `KSMeanBound`, `KSVarianceW`, `KSRidgeSmallBall` on
the closed slice `R_d`; the anchor mean and the `L²`/integrability side conditions are explicit
hypotheses). If the Gaussian barrier mean exceeds `A + β T + h' + γ d log(1/ε) + h`, then
`P(g has a PSD fit) ≤ p_sb + ε M / h' + V / h²`. -/
theorem fit_prob_le_decoupled_conditional [IsProbabilityMeasure μ] {Ω' : Type*}
    [MeasurableSpace Ω'] (ν : Measure Ω') (hn : 0 < n) {β γ ε h h' c T A V M : ℝ} {p_sb : ℝ≥0∞}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hh : 0 < h) (hh' : 0 < h')
    (hc : 0 < c) (hT : 0 < T) (g : Ω → Fin n → Fin d → ℝ) (G : Ω' → Fin n → SqMat d)
    (hmean : KSMeanBound μ ν (traceDomain d) logDetBarrier β γ (fun ω i => quadFeature (g ω i)) G A)
    (hvar : KSVarianceW μ (traceDomain d) logDetBarrier β γ (fun ω i => quadFeature (g ω i)) V)
    (hL2 : MemLp (fun ω => barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier
      (fun i => quadFeature (g ω i)) β γ) 2 μ)
    (hFi : Integrable (fun ω => objF frobPair frobRidge (fun i => quadFeature (g ω i)) β 1 0) μ)
    (hFM : ∫ ω, objF frobPair frobRidge (fun i => quadFeature (g ω i)) β 1 0 ∂μ ≤ M)
    (hsb : KSRidgeSmallBall μ (psdTraceSet d) (fun ω i => quadFeature (g ω i)) c T p_sb)
    (hgap : A + β * T + h' + γ * (d * Real.log (1 / ε)) + h <
      ∫ ω, barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (G ω) β γ ∂ν) :
    μ {ω | HasEllipsoidFit (g ω)} ≤
      p_sb + ENNReal.ofReal (ε * M / h') + ENNReal.ofReal (V / h ^ 2) := by
  set W : Ω → Fin n → SqMat d := fun ω i => quadFeature (g ω i) with hW
  set X : Ω → ℝ := fun ω => barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (W ω) β γ
  set Y : Ω → ℝ := fun ω => ε * objF frobPair frobRidge (W ω) β 1 0
  have hsub : {ω | HasEllipsoidFit (g ω)} ⊆
      ({ω | ¬ ∀ θ ∈ psdTraceSet d, ∀ b, T ≤ frobRidge θ + b ^ 2 →
          c * (frobRidge θ + b ^ 2) ≤ (1 / n) * ∑ i, (b - frobPair (W ω i) θ) ^ 2} ∪
        {ω | h' ≤ Y ω}) ∪ {ω | h ≤ |X ω - μ[X]|} := by
    intro ω hfit
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hfit ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hsbω, hY⟩, hX⟩ := hcon
    obtain ⟨R, b, hR, hres⟩ := exists_zero_loss_of_hasEllipsoidFit hn hfit
    have hs : frobRidge R + b ^ 2 < T := by
      by_contra hge
      push Not at hge
      have := hsbω R hR b hge
      simp only [hW, hres, sub_self] at this
      norm_num at this
      nlinarith
    have hF : objF frobPair frobRidge (W ω) β R b ≤ β * T := by
      rw [objF_eq_of_const_residual hres]
      exact mul_le_mul_of_nonneg_left hs.le hβ
    have hBR := barrierPhi_le_of_psd (W ω) hβ hγ hε0 hε1 hR b
    have hXlt := (abs_lt.1 hX).1
    have hm := (abs_le.1 hmean).1
    simp only [X, Y] at *
    linarith
  calc μ {ω | HasEllipsoidFit (g ω)}
      ≤ (μ {ω | ¬ ∀ θ ∈ psdTraceSet d, ∀ b, T ≤ frobRidge θ + b ^ 2 →
          c * (frobRidge θ + b ^ 2) ≤ (1 / n) * ∑ i, (b - frobPair (W ω i) θ) ^ 2} +
        μ {ω | h' ≤ Y ω}) + μ {ω | h ≤ |X ω - μ[X]|} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (p_sb + ENNReal.ofReal (ε * M / h')) + ENNReal.ofReal (V / h ^ 2) := by
        gcongr
        · exact hsb
        · refine prob_ge_le_of_integral_le
            (Filter.Eventually.of_forall fun ω => mul_nonneg hε0.le
              (objF_nonneg hβ frobRidge_nonneg _ _)) (hFi.const_mul ε) ?_ hh'
          show ∫ ω, ε * objF frobPair frobRidge (W ω) β 1 0 ∂μ ≤ ε * M
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hFM hε0.le
        · exact (meas_ge_le_variance_div_sq hL2 hh).trans (ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_right hvar (by positivity)))

end EllipsoidFitting.TighterWindow
