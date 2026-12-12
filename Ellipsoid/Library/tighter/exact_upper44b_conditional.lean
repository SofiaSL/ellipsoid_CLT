import Mathlib
import Ellipsoid.Library.tighter.exact_upper44_conditional

/-! # KS (44), with the `X_I` bound `C² d log² d`, from `ALPTJ33` (conditional only on ALPTJ Thm 3.3) -/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- KS (44) good event with the correct `X_I` constant `C² d (log d)²`. -/
def KS44GoodLog2 {m : ℕ} (C C0 : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ I : Finset (Fin m), (I.card : ℝ) ≤ C0 * d * Real.log d →
    GramRIP v I (C * Real.log d * Real.sqrt (Real.log d / d)) ∧
      ColBound v I (C ^ 2 * d * Real.log d ^ 2)

theorem featVec_norm_fine {θ : ℝ} (hd : 10 ≤ d) (hθ1 : θ ≤ 1) (hθd : 4 / (d : ℝ) ≤ θ)
    {g : Fin d → ℝ} (hg : |∑ a, g a ^ 2 - d| < θ * d / 4) :
    |(∑ k, featVec g k ^ 2) / ((d * d : ℕ) : ℝ) - 1| < θ := by
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθd
  rw [sum_sq_featVec]
  set u := ∑ a, g a ^ 2 - d
  have hs : ∑ a, g a ^ 2 = d + u := by simp [u]
  rw [hs]
  push_cast
  have hD : (0 : ℝ) < d * d := by positivity
  have e : ((d + u) ^ 2 - 2 * (d + u) + d) / (d * d) - 1 =
      2 * u / d + (u / d) ^ 2 - 1 / d - 2 * u / (d * d) := by field_simp; ring
  rw [e]
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hg
  have hud : |u / d| < θ / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d), div_lt_iff₀ (by positivity)]
    linarith [abs_lt.mpr ⟨hu1, hu2⟩]
  have hud' := abs_lt.mp hud
  have h1d : 1 / (d : ℝ) ≤ θ / 4 := by
    rw [div_le_iff₀ (by positivity)] at hθd ⊢; linarith
  have h2 : |2 * u / (d * d)| ≤ θ / 20 := by
    rw [show 2 * u / (d * d) = 2 * (u / d) * (1 / d) by field_simp]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity :
      (0:ℝ) < 1 / d)]
    have : 1 / (d : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [abs_nonneg (u / d)]
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨hud1, hud2⟩ := hud'
  have hsq : (u / d) ^ 2 ≤ θ ^ 2 / 16 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hud.le 2
    rw [sq_abs] at this; nlinarith
  have hθθ : θ ^ 2 ≤ θ := by nlinarith
  have h1d0 : 0 ≤ 1 / (d : ℝ) := by positivity
  rw [abs_lt]
  constructor
  · have : 0 ≤ (u / d) ^ 2 := sq_nonneg _
    have : 2 * u / d = 2 * (u / d) := by ring
    nlinarith
  · have : 2 * u / d = 2 * (u / d) := by ring
    nlinarith

theorem prob_chiSq_fine {θ : ℝ} (hd : 1 ≤ d) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    stdGaussianPoint d {g | θ * d / 4 ≤ |∑ a, g a ^ 2 - d|} ≤
      ENNReal.ofReal (2 * Real.exp (-(θ ^ 2 * d / 256))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set x := θ ^ 2 * d / 256
  have hx : 0 ≤ x := by positivity
  have hsx : √((d : ℝ) * x) = θ * d / 16 := by
    rw [show (d : ℝ) * x = (θ * d / 16) ^ 2 by simp only [x]; ring, Real.sqrt_sq (by positivity)]
  have hsub : {g : Fin d → ℝ | θ * d / 4 ≤ |∑ a, g a ^ 2 - d|} ⊆
      {g | (d : ℝ) + 2 * √(d * x) + 2 * x ≤ chiSq d g} ∪
        {g | chiSq d g ≤ (d : ℝ) - 2 * √(d * x)} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hg ⊢
    rw [hsx]
    unfold chiSq
    have hxle : 2 * x ≤ θ * d / 8 := by
      simp only [x]
      have := mul_le_mul_of_nonneg_right hθ1 (by positivity : (0 : ℝ) ≤ θ * d)
      nlinarith
    rcases le_abs'.mp hg with h | h
    · right; nlinarith
    · left; nlinarith
  have hγ : stdGaussianPoint d = stdGaussianPi d := rfl
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hγ, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have h1 := chiSq_upper_tail d hx
  have h2 := chiSq_lower_tail (k := d) (by omega) hx
  linarith

end EllipsoidFitting.TighterWindow
