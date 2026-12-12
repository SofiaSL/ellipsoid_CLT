import graph.coefficient_bounds
import quantitative.calibration
import quantitative.localized_positive

/-!
# Uniform cutoff

This module collects the following parts, each in its own section:

- `activation_coefficients`: Signed activation coefficients for the primal and dual proper recursions
- `uniform_cutoff`: A uniform cutoff for retained normalization and all omitted mass
-/

/-! ## `activation_coefficients` -/

section

/-!
# Signed activation coefficients for the primal and dual proper recursions

The primal correction in `linalg/defs.lean` has sign `(γ id - Π)/(1-γ)` and its initial
matrix is `-C 𝓡`. Thus every terminal attachment uses the negative nonlinear
activation coefficient (`primalActivationCoefficients`). The MP-path sign
remains `(-1)^l`. These signs do not alter the offspring law
(`primalActivationCoefficients_law`), the squared tree mass, or the coefficient
bounds.

For the dual recursion the constant attachment is adjusted by `cR` and positive
arities are multiplied by `ρ` (`dualActivationCoefficients`). This gives exact
critical normalization (`dualActivationCoefficients_mass`) and identifies the
induced offspring law with `dualOffspringLaw` (`dualActivationCoefficients_law`).
The truncation certificates for both coefficient vectors are proved in
`SharpenedTruncation`.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion

open Quantitative

/-- Negate the nonlinear coefficients, including the constant attachment. -/
noncomputable def primalActivationCoefficients (K j : ℕ) : ℝ :=
  -activationCoefficients K j

@[simp] theorem primalActivationCoefficients_one (K : ℕ) :
    primalActivationCoefficients K 1 = 0 := by
  simp [primalActivationCoefficients]

theorem primalActivationCoefficients_abs_le (K j : ℕ) :
    |primalActivationCoefficients K j| ≤ 5 :=
  (abs_neg _).trans_le (activationCoefficients_abs_le K j)

theorem primalActivationCoefficients_mass (K : ℕ) :
    (∑ j : Fin (12 * K + 2 + 1), primalActivationCoefficients K j.val ^ 2) =
      activationMass (fun x => (positiveLocalizedActivation K).eval x) := by
  simp only [primalActivationCoefficients, neg_sq]
  exact positiveLocalizedOffspringCoefficients_mass K

theorem primalActivationCoefficients_mass_pos (K : ℕ) :
    0 < ∑ j : Fin (12 * K + 2 + 1), primalActivationCoefficients K j.val ^ 2 := by
  rw [primalActivationCoefficients_mass]
  have h := positiveLocalizedActivation_gap_nonneg K
  linarith

/-- The signed primal coefficients induce exactly the constructed offspring law. -/
theorem primalActivationCoefficients_law (K : ℕ) :
    OffspringLaw.ofSquaredCoefficients
      (fun j : Fin (12 * K + 2 + 1) => primalActivationCoefficients K j.val)
      (primalActivationCoefficients_mass_pos K) = positiveLocalizedOffspringLaw K := by
  unfold OffspringLaw.ofSquaredCoefficients positiveLocalizedOffspringLaw
  congr 1
  funext j
  simp only [primalActivationCoefficients, neg_sq]
  rfl

/-- The dual coefficients: the constant attachment is adjusted by `cR` and
positive arities are multiplied by `ρ`. -/
noncomputable def dualActivationCoefficients (K : ℕ) (ρ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then dualOffspringCoefficients (positiveLocalizedOffspringCoefficients K) ρ 0
  else ρ * activationCoefficients K j

theorem dualActivationCoefficients_fin (K : ℕ) (ρ : ℝ) :
    (fun j : Fin (12 * K + 2 + 1) => dualActivationCoefficients K ρ j.val) =
      dualOffspringCoefficients (positiveLocalizedOffspringCoefficients K) ρ := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [dualActivationCoefficients]
  · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [dualActivationCoefficients, ite_eq_right hjv, dualOffspringCoefficients,
      ite_eq_right hj]
    rfl

@[simp] theorem dualActivationCoefficients_one (K : ℕ) (ρ : ℝ) :
    dualActivationCoefficients K ρ 1 = 0 := by simp [dualActivationCoefficients]

theorem dualActivationCoefficients_mass (K : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hA : ρ * (∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) ≤ 1)
    (hC : positiveLocalizedOffspringCoefficients K 0 ≠ 0) :
    (∑ j : Fin (12 * K + 2 + 1), dualActivationCoefficients K ρ j.val ^ 2) = ρ := by
  have he := dualActivationCoefficients_fin K ρ
  simp_rw [show ∀ j : Fin (12 * K + 2 + 1), dualActivationCoefficients K ρ j.val =
    dualOffspringCoefficients (positiveLocalizedOffspringCoefficients K) ρ j from congrFun he]
  exact dualOffspringCoefficients_mass _ ρ hρ hA hC

theorem dualActivationCoefficients_abs_le (K : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hA : ρ * (∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) ≤ 1)
    (hC : positiveLocalizedOffspringCoefficients K 0 ≠ 0) (j : ℕ) :
    |dualActivationCoefficients K ρ j| ≤ 5 := by
  have hB : 1 ≤ ∑ j, positiveLocalizedOffspringCoefficients K j ^ 2 := by
    rw [positiveLocalizedOffspringCoefficients_mass]
    linarith [positiveLocalizedActivation_gap_nonneg K]
  have hρ1 : ρ ≤ 1 := (le_mul_of_one_le_right hρ hB).trans hA
  by_cases hj : j = 0
  · subst j
    simp only [dualActivationCoefficients, ite_true]
    exact (dualOffspringCoefficients_abs_le_one _ ρ hρ hA hC hB 0).trans (by norm_num)
  · simp only [dualActivationCoefficients, ite_eq_right hj, abs_mul, abs_of_nonneg hρ]
    calc
      _ ≤ ρ * 5 := mul_le_mul_of_nonneg_left (activationCoefficients_abs_le K j) hρ
      _ ≤ 5 := by linarith

theorem dualActivationCoefficients_law (K : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (hA : ρ * (∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) ≤ 1)
    (hC : positiveLocalizedOffspringCoefficients K 0 ≠ 0) :
    OffspringLaw.ofSquaredCoefficients
      (fun j : Fin (12 * K + 2 + 1) => dualActivationCoefficients K ρ j.val)
      (by rw [dualActivationCoefficients_mass K ρ hρ.le hA hC]; exact hρ) =
        dualOffspringLaw (positiveLocalizedOffspringCoefficients K) ρ hρ hA hC := by
  unfold dualOffspringLaw
  congr 1
  exact dualActivationCoefficients_fin K ρ

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `uniform_cutoff` -/

section

/-!
# A uniform cutoff for retained normalization and all omitted mass

A geometric tail `r ^ (⌈C K⌉ + 1)` with `r < 1` is smaller than any inverse
power of `K` (`geometricSize_isLittleO_rpow`). Consequently the same cutoff
constant works for every offspring law with the established uniform moments.
This includes both the primal law and every admissible dual rescaling. The
finite path loss and extinction loss are exponentially small.
-/

open Filter Topology Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Quantitative

theorem geometricSize_isLittleO_rpow {r C : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hC : 0 < C) (M : ℝ) :
    (fun K : ℕ => r ^ (localizedSizeCutoff C K + 1)) =o[atTop]
      (fun K => (K : ℝ) ^ (-M)) := by
  let q := (r + 1) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hrq : r ≤ q := by dsimp [q]; linarith
  have hlog : Real.log q < 0 := Real.log_neg hq hq1
  have hc : 0 < -(Real.log q * C) := by nlinarith
  have he := (isLittleO_exp_neg_mul_rpow_atTop hc (-M)).comp_tendsto
    tendsto_natCast_atTop_atTop
  apply IsBigO.trans_isLittleO (g := fun K : ℕ =>
    Real.exp (-(-(Real.log q * C)) * (K : ℝ))) ?_ he
  apply IsBigO.of_norm_eventuallyLE
  apply Filter.Eventually.of_forall
  intro K
  dsimp only
  rw [Real.norm_of_nonneg (pow_nonneg hr _)]
  have hs := (localizedSizeCutoff_bounds hC.le K).1
  calc
    _ ≤ q ^ (localizedSizeCutoff C K + 1) := pow_le_pow_left₀ hr hrq _
    _ = Real.exp (Real.log q * (localizedSizeCutoff C K + 1 : ℕ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hq]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_le_mul_of_nonpos_left hs hlog.le]

/-- Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem uniform_offspring_cutoff_explicit {r₀ ρ M : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀ : r₀ < 1) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hM : 0 ≤ M) :
    let C := 448 * (M + 1) / ((1 - r₀) * (1 - ρ))
    0 < C ∧ ∀ᶠ K : ℕ in atTop,
      ∀ (D : ℕ) (p : OffspringLaw D), (D : ℝ) ≤ 14 * (K : ℝ) →
        p.mean ≤ ρ → p.secondMoment ≤ 32 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ r₀ →
        1 - (p.retainedSizePolynomial (geometricCost γ K) (localizedSizeCutoff C K)).eval 1 ≤
          3 * (K : ℝ) ^ (-M) ∧
        ∀ L n : ℕ,
          (∑ k ∈ (p.decoratedProgenyPolynomial (geometricCost γ L) n).support.filter
            (fun k => localizedSizeCutoff C K + 1 ≤ k),
            (p.decoratedProgenyPolynomial (geometricCost γ L) n).coeff k) ≤ (K : ℝ) ^ (-M) := by
  let C : ℝ := 448 * (M + 1) / ((1 - r₀) * (1 - ρ))
  have hrp : 0 < 1 - r₀ := sub_pos.mpr hr₀
  have hρp : 0 < 1 - ρ := sub_pos.mpr hρ
  have hC : 0 < C := by dsimp [C]; positivity
  have htail := OffspringLaw.eventually_geometricDecorated_linear_cutoff
    (r₀ := r₀) (ρ := ρ) (c := 14) (V := 32) (M := M)
    hr₀ hρ (by norm_num) (by norm_num)
  have hsize := (geometricSize_isLittleO_rpow hρ0 hρ hC M).def zero_lt_one
  have hpath0 : (fun K : ℕ => r₀ ^ (localizedSizeCutoff 1 K + 1) / (1 - ρ))
      =o[atTop] (fun K => (K : ℝ) ^ (-M)) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (geometricSize_isLittleO_rpow hr₀0 hr₀ zero_lt_one M).const_mul_left (1 - ρ)⁻¹
  refine ⟨hC, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually htail, hsize,
    hpath0.def zero_lt_one] with K ht hs hp
  intro D p hD hmean hsecond γ hγ hγr
  have hcut : 32 * 14 * (M + 1) * (K : ℝ) ≤
      ((localizedSizeCutoff C K + 1 : ℕ) : ℝ) * (1 - r₀) * (1 - ρ) := by
    have hceil := (localizedSizeCutoff_bounds hC.le K).1
    push_cast
    calc
      _ = C * (K : ℝ) * (1 - r₀) * (1 - ρ) := by
        dsimp [C]
        field_simp [hrp.ne', hρp.ne']
        ring
      _ ≤ _ := by gcongr; linarith
  have hall (L n : ℕ) := ht D p hD hmean hsecond γ hγ hγr L n
    (localizedSizeCutoff C K + 1) hcut
  refine ⟨?_, hall⟩
  have hγ1 : γ ≤ 1 := hγr.trans hr₀.le
  have hdef := p.retainedSize_mass_defect (geometricCost γ K) (localizedSizeCutoff C K)
    hmean hρ ((geometricCost_nonnegative hγ hγ1 K).eval_nonneg (by norm_num))
    (by rw [geometricCost_eval_one]; exact sub_le_self _ (pow_nonneg hγ _))
  rw [geometricCost_eval_one] at hdef
  rw [show 1 - (1 - γ ^ (K + 1)) = γ ^ (K + 1) by ring] at hdef
  have hpath : γ ^ (K + 1) / (1 - ρ) ≤ r₀ ^ (K + 1) / (1 - ρ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hγ hγr _) hρp.le
  have hcut1 : localizedSizeCutoff 1 K = K := by simp [localizedSizeCutoff]
  rw [Real.norm_of_nonneg (pow_nonneg hρ0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _), one_mul] at hs
  simp only [hcut1] at hp
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hr₀0 _) hρp.le),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _), one_mul] at hp
  have h := hall K (localizedSizeCutoff C K + 1)
  linarith

/-- Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem uniform_offspring_cutoff {r₀ ρ M : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀ : r₀ < 1) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop,
      ∀ (D : ℕ) (p : OffspringLaw D), (D : ℝ) ≤ 14 * (K : ℝ) →
        p.mean ≤ ρ → p.secondMoment ≤ 32 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ r₀ →
        1 - (p.retainedSizePolynomial (geometricCost γ K) (localizedSizeCutoff C K)).eval 1 ≤
          3 * (K : ℝ) ^ (-M) ∧
        ∀ L n : ℕ,
          (∑ k ∈ (p.decoratedProgenyPolynomial (geometricCost γ L) n).support.filter
            (fun k => localizedSizeCutoff C K + 1 ≤ k),
            (p.decoratedProgenyPolynomial (geometricCost γ L) n).coeff k) ≤ (K : ℝ) ^ (-M) := by
  exact ⟨_, uniform_offspring_cutoff_explicit hr₀0 hr₀ hρ0 hρ hM⟩

end EllipsoidFitting.Quantitative

end
