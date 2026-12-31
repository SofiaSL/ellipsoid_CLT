import Ellipsoid.CLT.covariance_transport
import Ellipsoid.CLT.covariance_agreement
import Ellipsoid.CLT.adaptive

/-! # Covariance transport on the level-four pilot sample

The cone history is the actual sequence of pilot cuts. The diagonal
covariance bracket divided by d² agrees with the predictable variance
of the centered losses. The fresh drift on each active row is exactly
the one-cut covariance step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open CenteredLoss Covariance CovarianceCut
open private PilotError.same_prefix from Ellipsoid.CLT.adaptive
open private Covariance.bracketCov_update from Ellipsoid.CLT.covariance_transport

variable {d n : ℕ}

/-- The pilot history through each deterministic index of the sample. -/
def four : Covariance.History d n where
  cone k v := prefixCone v k
  level _ _ := 4
  past := PilotError.same_prefix
  known _ _ _ _ _ := rfl

private lemma four_row (g : Fin d → ℝ) :
    TighterWindow.ofMat (pilotRowDirection g) = Level.rowVector 4 g := rfl

/-! ## Predictable variance of the centered losses -/

private lemma stoppedV_scale (i : Fin n) (v : Sample d n) :
    stoppedV offset inBand i.val v =
      fresh (fun w => innovation offset inBand i.val w ^ 2) i.val v / (d:ℝ)^2 := by
  have h (w : Sample d n) :
      stoppedX offset inBand i.val w = innovation offset inBand i.val w / d := by
    by_cases hw : w ∈ inBand i.val <;> simp [stoppedX, innovation, hw]
  simp only [stoppedV, h, div_pow, fresh, dite_eq_left i.isLt, integral_div]

private lemma four_variance (hd : 0 < d) (i : Fin n) (v : Sample d n) (hv : v ∈ inBand i.val) :
    fresh (fun w => innovation offset inBand i.val w ^ 2) i.val v =
      covariance (dimensionLoss 4 (prefixCone v i.val))
        (dimensionLoss 4 (prefixCone v i.val)) (standardPointLaw d) := by
  have hm := dimensionLoss_lp (prefixCone v i.val) 4
  have h (g : Fin d → ℝ) : increment (prefixCone v i.val) g =
      1 - dimensionLoss 4 (prefixCone v i.val) g := by
    rw [increment, dimensionLoss, four_row]
    ring
  rw [fresh_innovation_variance adapted_band i hv, covariance_self hm.aemeasurable]
  simp_rw [fresh_increment hd, h]
  exact variance_const_sub hm.aestronglyMeasurable 1

private lemma four_bracket_term (hd : 0 < d) (i : Fin n) (v : Sample d n) :
    (inBand i.val).indicator (fun w => covariance (dimensionLoss 4 (prefixCone w i.val))
      (dimensionLoss 4 (prefixCone w i.val)) (standardPointLaw d)) v / (d:ℝ)^2 =
    stoppedV offset inBand i.val v := by
  by_cases hv : v ∈ inBand i.val
  · rw [indicator_of_mem hv, stoppedV_scale, four_variance hd i v hv]
  rw [indicator_of_notMem hv, zero_div]
  have hh (g : Fin d → ℝ) : Function.update v i g ∉ inBand i.val :=
    mt (adapted_band.pastA i.val v i le_rfl g).mp hv
  simp only [stoppedV, fresh, dite_eq_left i.isLt, stoppedX, indicator_of_notMem (hh _),
    zero_pow (by decide : (2:ℕ) ≠ 0), integral_zero]

/-- The covariance bracket is the variance bracket of the normalized
pilot losses after division by d², including paths that exit the band.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem four_bracket (hd : 0 < d) {k : ℕ} (hk : k ≤ n) (v : Sample d n) :
    Covariance.bracketCov four four inBand k v / (d:ℝ)^2 = bracket k v := by
  rw [bracketCov, sum_div, bracket, total]
  exact sum_congr rfl fun l hl => four_bracket_term hd ⟨l, (mem_range.mp hl).trans_le hk⟩ v

/-! ## Drift of the actual cone history on active rows -/

private lemma four_change (hd : 0 < d) (i : Fin n) {v : Sample d n}
    (hv : v ∈ inBand i.val) (g : Fin d → ℝ) :
    unscaled four four inBand 1 (i.val+1) (Function.update v i g) -
      unscaled four four inBand 1 i.val (Function.update v i g) =
    CovarianceCut.increment 1 4 4 (prefixCone v i.val) (prefixCone v i.val) g := by
  rw [unscaled, unscaled,
    Covariance.bracketCov_update four four adapted_band.pastA v i g le_rfl,
    Covariance.bracketCov_update four four adapted_band.pastA v i g (Nat.le_succ _),
    bracketCov, sum_range_succ, indicator_of_mem hv, bracketCov]
  simp only [four, prefixCone_succ hd, prefixCone_update, Function.update_self,
    CovarianceCut.increment, four_row]
  ring

/-- On active rows, only the next cut enters the fresh expectation.
The actual history may continue to evolve after leaving the band.
Paper: Companion Proposition 8.3, covariance identity. -/
theorem four_step (hd : 0 < d) (i : Fin n) {v : Sample d n} (hv : v ∈ inBand i.val) :
    drift (unscaled four four inBand 1) i.val v =
      CovarianceCut.step 1 4 4 (prefixCone v i.val) (prefixCone v i.val) := by
  rw [drift, fresh, dite_eq_left i.isLt]
  simp_rw [four_change hd i hv]
  exact integral_increment (by simp) _ _ _ _

/-- The scaled drift in the normalization of the transport process.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem four_transport_step (hd : 0 < d) (i : Fin n) {v : Sample d n}
    (hv : v ∈ inBand i.val) :
    (d:ℝ)^2 * drift (Covariance.transport four four inBand 1) i.val v =
      CovarianceCut.step 1 4 4 (prefixCone v i.val) (prefixCone v i.val) := by
  rw [← four_step hd i hv]
  simp only [drift, Covariance.transport, fresh, dite_eq_left i.isLt, ← sub_div, integral_div,
    mul_div_cancel₀ _ (by positivity : (d:ℝ)^2 ≠ 0)]

end EllipsoidFitting.CriticalCLT.PilotWidth
