import tighter.gaussian_gap_adapter_conditional
import tighter.gaussian_width_fit

/-!
# GAP_G and FIT_G with the width hypotheses discharged (conditional only on Gordon / op-norm)

* `gap_final_conditional`: GAP_G in the A06 `ridgePhi` format. Its **only** hypothesis beyond
  the parameters is `GordonEscapeStatement (MatE d)`; the PSD-cone width is proved
  (`gaussWidth_psdSphere_le`).
* `gap_barrier_expectation_conditional`: the expectation form requested by A06,
  `(f²/98)(1 - exp(-f² d²/392)) ≤ E barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier`,
  given integrability of the barrier objective.
* `fit_final_conditional`: FIT_G. Its hypotheses are `GordonMinMaxStatement (MatE d)` and the
  operator-norm tail `OpNormTail d` (`P(‖(X+Xᵀ)/2‖_op > 3√d) ≤ 1/(40 d²)`); the corrected width
  bound is proved (`fit_width_lower`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- **GAP_G, only Gordon's escape theorem assumed.** -/
theorem gap_final_conditional (hG : GordonEscapeStatement (MatE d)) {k : ℕ} {f β : ℝ}
    (hβ : 0 ≤ β) (hd : 5 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hn_lo : (1 + f) * muD d ≤ ((k + 1 : ℕ) : ℝ))
    (hn_hi : ((k + 1 : ℕ) : ℝ) ≤ (1 + f) * muD d + 1) :
    designMeasure (MatE d) (k + 1)
        {X | ridgePhi (traceDomain d) frobPair frobRidge (featG X) β < f ^ 2 / 98}
      ≤ ENNReal.ofReal (Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) :=
  gap_ridgePhi_conditional hG hβ hd hf0 hf1 hfd hn_lo hn_hi (gaussWidth_psdSphere_le (by omega))

/-- Expectation from a lower-tail bound: `a (1 - p) ≤ E φ` for `φ ≥ 0` integrable with
`P(φ < a) ≤ p`. -/
theorem le_integral_of_prob_lt_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {φ : Ω → ℝ} (hφ0 : ∀ ω, 0 ≤ φ ω) (hφi : Integrable φ ν)
    {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp : ν {ω | φ ω < a} ≤ ENNReal.ofReal p) :
    a * (1 - p) ≤ ∫ ω, φ ω ∂ν := by
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hφ0) hφi a
  have hcov : (Set.univ : Set Ω) = {ω | a ≤ φ ω} ∪ {ω | φ ω < a} := by
    ext ω; simp [le_or_gt]
  have h1 : (1 : ℝ) ≤ ν.real {ω | a ≤ φ ω} + ν.real {ω | φ ω < a} := by
    have := measureReal_union_le (μ := ν) {ω | a ≤ φ ω} {ω | φ ω < a}
    rw [← hcov, probReal_univ] at this
    exact this
  have h2 : ν.real {ω | φ ω < a} ≤ p := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hp0 hp
  have h3 : 1 - p ≤ ν.real {ω | a ≤ φ ω} := by linarith
  calc a * (1 - p) ≤ a * ν.real {ω | a ≤ φ ω} := mul_le_mul_of_nonneg_left h3 ha
    _ ≤ _ := hM

theorem ridgePhi_nonneg_traceDomain {n : ℕ} (G : Fin n → SqMat d) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ ridgePhi (traceDomain d) frobPair frobRidge G β :=
  le_ridgePhi_of_gapLoss G hβ fun R _ _ c => by
    unfold gapLoss
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem traceDomain_nonempty : (traceDomain d).Nonempty := ⟨1, PosDef.one, by simp [trace_one]⟩

/-- **GAP_G in expectation for the barrier objective (A06 decoupled route).** -/
theorem gap_barrier_expectation_conditional (hG : GordonEscapeStatement (MatE d)) {k : ℕ}
    {f β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hd : 5 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1 / 2)
    (hfd : 252 ≤ f * (d : ℝ) ^ 2)
    (hn_lo : (1 + f) * muD d ≤ ((k + 1 : ℕ) : ℝ))
    (hn_hi : ((k + 1 : ℕ) : ℝ) ≤ (1 + f) * muD d + 1)
    (hint : Integrable (fun X => barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier
      (featG X) β γ) (designMeasure (MatE d) (k + 1))) :
    f ^ 2 / 98 * (1 - Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 392))) ≤
      ∫ X, barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (featG X) β γ
        ∂(designMeasure (MatE d) (k + 1)) := by
  have hle : ∀ X : Fin (k + 1) → MatE d,
      ridgePhi (traceDomain d) frobPair frobRidge (featG X) β ≤
        barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (featG X) β γ :=
    fun X => ridgePhi_le_barrierPhi traceDomain_nonempty hβ hγ frobRidge_nonneg
      (fun _ hR => logDetBarrier_nonneg hR)
  refine le_integral_of_prob_lt_le (fun X => (ridgePhi_nonneg_traceDomain _ hβ).trans (hle X))
    hint (by positivity) (Real.exp_pos _).le ?_
  refine le_trans (measure_mono ?_) (gap_final_conditional hG hβ hd hf0 hf1 hfd hn_lo hn_hi)
  intro X hX
  exact lt_of_le_of_lt (hle X) hX

/-- The operator-norm tail `P(‖(X + Xᵀ)/2‖_op > 3√d) ≤ 1/(40 d²)`, stated as a hypothesis. -/
def OpNormTail (d : ℕ) : Prop :=
  stdGaussian (MatE d) {g | ¬ OpBound (symPart (toMat g)) (3 * Real.sqrt d)} ≤
    ENNReal.ofReal (1 / (40 * (d : ℝ) ^ 2))

/-- **FIT_G, assuming only Gordon's min-max theorem and the operator-norm tail.** -/
theorem fit_final_conditional (hG : GordonMinMaxStatement (MatE d)) (hop : OpNormTail d)
    {k : ℕ} {f : ℝ} (hd : 90000 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1) (hfd : 72 ≤ f * d)
    (hk : (k : ℝ) ≤ (1 - f) * muD d) :
    designMeasure (MatE d) k {X | ¬ HasWellConditionedFit d f X} ≤
      ENNReal.ofReal (2 * Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 1024))) :=
  fit_conditional' hG (by omega) hf0 hf1 hfd hk (fit_width_lower hd hf0 hf1 hop)

end EllipsoidFitting.TighterWindow
