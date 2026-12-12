import Mathlib
import tighter.exact_covering
import tighter.exact_tower_conditional

/-!
# A12's `NucCoveringHyp` (KS Lemma 3.10) holds unconditionally (worker A13)

`nucCoveringHyp_holds : NucCoveringHyp`, with `Ccov = exp(6600 / c₀²)`, from
`ltNuclearCovering_ratio` (`ρ = d`) and `(p+q) d ≤ 2 d² ≤ 2 p q / c₀²`.
-/

namespace EllipsoidFitting.TighterWindow

open Real Matrix

/-- **KS Lemma 3.10 in A12's form.** -/
theorem nucCoveringHyp_holds : NucCoveringHyp := by
  intro c0 hc0
  refine ⟨exp (6600 / c0 ^ 2), one_le_exp (by positivity), ?_⟩
  intro d p q hp hq hpd hqd γ hγ
  rcases Nat.eq_zero_or_pos (p * q) with h0 | hpos
  · refine ⟨{0}, by simp [h0], fun A _ => ⟨0, Finset.mem_singleton_self _, fun j => ?_⟩⟩
    rcases Nat.mul_eq_zero.mp h0 with hp0 | hq0
    · subst hp0
      simp [dotProduct]
      positivity
    · subst hq0; exact j.elim0
  · have hp1 : 1 ≤ p := Nat.pos_of_mul_pos_right hpos
    have hq1 : 1 ≤ q := Nat.pos_of_mul_pos_left hpos
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (hp1.trans hpd)
    have h := ltNuclearCovering_ratio p q (by omega) hγ (ρ := (d : ℝ)) hd1
    refine h.mono (Nat.floor_le_floor ?_)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hpd' : (p : ℝ) ≤ d := by exact_mod_cast hpd
    have hqd' : (q : ℝ) ≤ d := by exact_mod_cast hqd
    have hcd : 0 ≤ c0 * d := by positivity
    have h1 : (c0 * d) ^ 2 ≤ (p : ℝ) * q := by
      rw [sq]; exact mul_le_mul hp hq hcd (Nat.cast_nonneg _)
    have h2 : (d : ℝ) ^ 2 ≤ (p : ℝ) * q / c0 ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : 3300 * ((p : ℝ) + q) * d ≤ 6600 * (d : ℝ) ^ 2 := by nlinarith
    have e : ((p * q : ℕ) : ℝ) * (6600 / c0 ^ 2) = 6600 * ((p : ℝ) * q / c0 ^ 2) := by
      push_cast; ring
    rw [e]
    linarith

end EllipsoidFitting.TighterWindow
