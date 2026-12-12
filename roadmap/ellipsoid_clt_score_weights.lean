import roadmap.ellipsoid_clt_score_iid

/-!
# Normalization of the independent random direction
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral SupportAlignment
variable {d m : ℕ} {u : Fin m → ℝ}

def size (u : Fin m → ℝ) := √(∑ i, u i^2)
def direction (u : Fin m → ℝ) (i : Fin m) := -u i / size u

theorem size_sq (u : Fin m → ℝ) : size u ^ 2 = ∑ i, u i^2 := sq_sqrt (by positivity)
theorem size_nonneg (u : Fin m → ℝ) : 0 ≤ size u := sqrt_nonneg _

theorem Large.slack_dim (h : Large d) : slack d ≤ d :=
  div_le_self (Nat.cast_nonneg _) (one_le_pow₀ h.one)

theorem Large.slack_log (h : Large d) : slack d ≤ (d:ℝ)/log d :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) h.pos (le_self_pow₀ h.one (by decide))

attribute [local irreducible] size slack
variable (h : Large d) (hm : m = lastBlockSize d) (hu : Good d u)
include h hm hu

theorem size_bounds :
    √d ≤ size u ∧ √d*log d^500 ≤ 4*size u ∧ size u ≤ 2*√(lastBlockSize d) ∧
      |size u - √(lastBlockSize d)| *√(lastBlockSize d) ≤ slack d := by
  have hm' : 100*(d:ℝ) ≤ lastBlockSize d := by exact_mod_cast h.many
  have h1 := hu.1
  rw [← size_sq,show (m:ℝ) = (lastBlockSize d:ℝ) by exact_mod_cast hm] at h1
  have h2 := abs_le.mp h1
  have hr := size_nonneg u
  have he : |size u - √(lastBlockSize d)| *(size u+√(lastBlockSize d)) ≤ slack d := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ size u+√(lastBlockSize d)),
      ← abs_mul,mul_comm,← sq_sub_sq,sq_sqrt (by positivity)]
    exact h1
  refine ⟨sqrt_le_iff.mpr ⟨hr,?_⟩,?_,?_,(mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left hr) (abs_nonneg _)).trans he⟩
  · linarith only [h2.1,hm',h.slack_dim,Nat.cast_nonneg (α:=ℝ) d]
  · refine h.root_lower.trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    linarith only [h2.1,hm',h.slack_dim,Nat.cast_nonneg (α:=ℝ) d]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [h2.2,hm',h.slack_dim,Nat.cast_nonneg (α:=ℝ) d]

theorem size_pos : 0 < size u :=
  (Real.sqrt_pos.mpr (by exact_mod_cast h.hd : (0:ℝ) < d)).trans_le (size_bounds h hm hu).1

theorem normalized_max (i : Fin m) : |√d*direction u i| ≤ (log d^490)⁻¹ := by
  have hp := h.pos
  have hs := size_pos h hm hu
  rw [direction,abs_mul,abs_div,abs_neg,abs_of_pos hs,abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (hu.2.2 i) hs.le) (sqrt_nonneg _)).trans ?_
  have hc : 4 ≤ log d^9 := by
    linarith only [h.big,le_self_pow₀ h.one (show (9:ℕ) ≠ 0 by decide)]
  have hl : √d * (log d * log d^490) * 4 ≤ √d*log d^500 := by
    rw [mul_assoc,← pow_succ',show 500=(490+1)+9 by decide,pow_add _ (490+1) 9]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (sqrt_nonneg _)
  rw [← mul_div_assoc,div_le_iff₀ hs,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [hl,(size_bounds h hm hu).2.1]

theorem normalized_third : |cubic (√d) (direction u)| ≤ (log d^980)⁻¹ := by
  have hp := h.pos
  have hs := size_pos h hm hu
  have hd := h.hd
  have he : cubic (√d) (direction u) = -(√d * ∑ i, u i ^ 3) / size u ^3 := by
    rw [cubic,mul_sum,← sum_neg_distrib,sum_div]
    exact sum_congr rfl fun i _ => by rw [direction]; ring
  rw [he,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < size u^3),
    abs_of_nonneg (sqrt_nonneg _)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2.1
    (sqrt_nonneg _)) (by positivity : 0 ≤ size u ^ 3)).trans ?_
  refine (div_le_div_of_nonneg_left (mul_nonneg (sqrt_nonneg _) h.slack_pos.le)
    (show 0 < √d^3 by positivity) (pow_le_pow_left₀ (sqrt_nonneg _)
      (size_bounds h hm hu).1 3)).trans ?_
  rw [pow_succ,sq_sqrt (by positivity)]
  have hf : slack d = (d:ℝ)/log d^1000 := by rw [slack]
  rw [hf,show √d*((d:ℝ)/log d^1000)/(d*√d) = (log d^1000)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h.one (by decide))

theorem regular : Regular d (direction u) := by
  have hp := h.pos
  have hs := size_pos h hm hu
  have hc := normalized_max h hm hu
  have he : ∑ i, direction u i^2 = 1 := by
    simp only [direction,div_pow,neg_sq,← sum_div,← size_sq]
    exact div_self (by positivity)
  refine ⟨he,fun i => (hc i).trans ?_,normalized_third h hm hu,?_⟩
  · exact (inv_anti₀ (by positivity : 0 < log d^400) (pow_le_pow_right₀ h.one
      (show (400:ℕ) ≤ 490 by decide))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · refine (light_moments he hc).2.2.trans_eq ?_
    rw [inv_pow,← pow_mul]

end EllipsoidFitting.CriticalCLT.Offset.Score
