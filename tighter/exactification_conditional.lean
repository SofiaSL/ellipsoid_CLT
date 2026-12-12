import Mathlib
import tighter.exactification
import tighter.probability

/-!
# Conditional exactifier interface (KS Theorem 1.9 / Theorem 2.3)

**Conditional module.** The exactifier bound of KS (Theorem 1.9, Theorem 2.3, Proposition 2.4,
Sections 3.2–3.5) is *not* proved in Lean. It enters only as the explicit named hypothesis
`KSExactifierHyp m` of the theorems below; nothing here discharges it.

Statement encoded (handoff item `EXACT`, standard points `gᵢ ∼ 𝒩(0, I_d)`,
`Wᵢ = (gᵢ gᵢᵀ − I)/√d`, `A_W(R) = P_{1⊥}(⟨Wᵢ, R⟩)ᵢ`, `L = log(e d)`): there is `C > 0` such that
with probability `→ 1`, for every `y ∈ Range(A_W)` and every `B ≥ ‖y‖_∞` there is a symmetric `Δ`
with `A_W Δ = y` and `‖Δ‖_op ≤ C(‖y‖₂/d + L⁴ B/√d)`. The operator norm bound is encoded as
`QFBound Δ r` (symmetric and `|xᵀ Δ x| ≤ r |x|²`). The `B ≥ ‖y‖_∞` form avoids a supremum
over a possibly empty index set and is equivalent to the `‖y‖_∞` form.

The trace of `Δ` is not controlled; the conclusion is a fit, not a trace-`d` matrix.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- `L(d) = log(e d)`. -/
noncomputable def logL (d : ℕ) : ℝ := Real.log (Real.exp 1 * d)

/-- The KS exactifier bound with constant `C` for one sample of standard points. -/
def ExactifierBound (C : ℝ) {d m : ℕ} (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ y ∈ LinearMap.range (centeredMap (features v)), ∀ B : ℝ, (∀ i, |y i| ≤ B) →
    ∃ Δ : Mat d, centeredMap (features v) Δ = y ∧
      QFBound Δ (C * (Real.sqrt (∑ i, y i ^ 2) / d + logL d ^ 4 * B / Real.sqrt d))

/-- **Hypothesis (KS Theorem 1.9 / 2.3, not proved in Lean).** Along the sample-count sequence
`m`, for some `C > 0` the exactifier bound fails with standard-Gaussian probability `→ 0`. -/
def KSExactifierHyp (m : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    Tendsto (fun d => stdGaussianSample d (m d) {v | ExactifierBound C v}ᶜ) atTop (𝓝 0)

/-- The required right-hand side for the residual `y = −A_W R̂`. -/
noncomputable def exactifierRadius (C : ℝ) {d m : ℕ} (v : Fin m → Fin d → ℝ) (R : Mat d)
    (B : ℝ) : ℝ :=
  C * (Real.sqrt (∑ i, ((-centeredMap (features v) R) i) ^ 2) / d + logL d ^ 4 * B / Real.sqrt d)

/-- Deterministic step: the exactifier bound at a sample, a positive `R̂ ⪰ a I` whose residual
radius is `< a`, and nonzero points give a fit. -/
theorem hasEllipsoidFit_of_exactifierBound {d m : ℕ} (hd : 0 < d) {C : ℝ}
    {v : Fin m → Fin d → ℝ} (hEx : ExactifierBound C v) (hv : ∀ i, v i ≠ 0) {R : Mat d}
    {a B : ℝ} (hR : LoewnerLB R a) (hB : ∀ i, |(-centeredMap (features v) R) i| ≤ B)
    (hrad : exactifierRadius C v R B < a) : HasEllipsoidFit v := by
  obtain ⟨Δ, hΔ, hQ⟩ := hEx _ (neg_centeredMap_mem_range _ R) B hB
  exact hasEllipsoidFit_of_exactified hd hR hQ hrad hΔ hv

/-- **Conditional SAT theorem.** Assume `KSExactifierHyp m`. Suppose there are good events
`Good d` of standard samples with `P_std((Good d)ᶜ) → 0`, and, for every `C > 0`, eventually every
good sample carries a matrix `R̂ ⪰ a_d I` and a sup-bound `B` of the residual `−A_W R̂` whose
exactifier radius is `< a_d`. Then the repository fit probability tends to `1`. -/
theorem tendsto_fitProb_one_of_exactifier_conditional {m : ℕ → ℕ}
    (hKS : KSExactifierHyp m) (a : ℕ → ℝ) (Good : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hGood : Tendsto (fun d => stdGaussianSample d (m d) (Good d)ᶜ) atTop (𝓝 0))
    (hwit : ∀ C : ℝ, 0 < C → ∀ᶠ d in atTop, ∀ v ∈ Good d, ∃ R : Mat d, ∃ B : ℝ,
      LoewnerLB R (a d) ∧ (∀ i, |(-centeredMap (features v) R) i| ≤ B) ∧
        exactifierRadius C v R B < a d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  obtain ⟨C, hC, hKSd⟩ := hKS
  set E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ) := fun d =>
    (Good d ∩ {v | ExactifierBound C v}) ∩ {v | ∀ i, v i ≠ 0} with hE
  refine tendsto_fitProb_one_of_std_subset E ?_ ?_
  · filter_upwards [hwit C hC, eventually_gt_atTop 0] with d hd hd0
    rintro v ⟨⟨hg, hex⟩, hv⟩
    obtain ⟨R, B, hR, hB, hrad⟩ := hd v hg
    exact hasEllipsoidFit_of_exactifierBound hd0 hex hv hR hB hrad
  · have hsum : Tendsto (fun d => stdGaussianSample d (m d) (Good d)ᶜ +
        stdGaussianSample d (m d) {v | ExactifierBound C v}ᶜ +
        stdGaussianSample d (m d) {v : Fin (m d) → Fin d → ℝ | ∀ i, v i ≠ 0}ᶜ) atTop (𝓝 0) := by
      have h3 : Tendsto (fun d => stdGaussianSample d (m d)
          {v : Fin (m d) → Fin d → ℝ | ∀ i, v i ≠ 0}ᶜ) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with d hd
        exact (stdGaussianSample_not_ne_zero hd _).symm
      simpa using (hGood.add hKSd).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun d => ?_)
    calc stdGaussianSample d (m d) (E d)ᶜ
        ≤ stdGaussianSample d (m d) (((Good d)ᶜ ∪ {v | ExactifierBound C v}ᶜ) ∪
            {v : Fin (m d) → Fin d → ℝ | ∀ i, v i ≠ 0}ᶜ) := by
          refine measure_mono fun v hv => ?_
          simp only [hE, Set.compl_inter, Set.mem_union] at hv ⊢
          tauto
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)

end EllipsoidFitting.TighterWindow
