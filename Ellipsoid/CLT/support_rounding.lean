import Ellipsoid.CLT.support_jensen
import Ellipsoid.CLT.support_uniform

/-!
# Stability of the support loss under rounding and averaging

The signed third moment is retained by working with the squared distance
of the normalized directions. This only requires a coarse mesh for bin labels.
-/
noncomputable section
open Real Finset MeasureTheory
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow
open private SupportAlignment.pointwise from Ellipsoid.CLT.support_alignment
variable {m : ℕ}

lemma loss_neg (a h R : ℝ) (x : Fin m → ℝ) :
    loss a h R (-x) = loss a h R x := by
  simp only [loss,cubic,fourth,Pi.neg_apply,show ∀ z : ℝ, (-z)^3 = -z^3 from fun z => by ring,
    show ∀ z : ℝ, (-z)^4 = z^4 from fun z => by ring,mul_neg,sum_neg_distrib,abs_neg,neg_sq]

lemma length_neg (x : Fin m → ℝ) : length (-x) = length x := by
  simp [length]

lemma direction_neg (x : Fin m → ℝ) : direction (-x) = -direction x := by
  ext i; simp [direction,length_neg,neg_div]

private lemma polar (x y : Fin m → ℝ) (hx : 0 < length x) (hy : 0 < length y) :
    gap x y = (length x - length y)^2 +
      length x * length y * gap (direction x) (direction y) := by
  have he (a b : Fin m → ℝ) : gap a b = ∑ i,b i^2 + ∑ i,a i^2 - 2*∑ i,b i*a i := by
    rw [gap,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,he,normed _ hx,normed _ hy,← length_sq,← length_sq]
  simp only [direction,div_mul_div_comm,← sum_div]
  field_simp
  ring

lemma length_change (x y : Fin m → ℝ) : |length x - length y|^2 ≤ gap x y := by
  let V := fun x : Fin m → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))
  have hn (z) : ‖V z‖ = length z := by
    rw [← sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [V,length]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (V y) (V x)) 2
  rw [hn,hn,abs_sub_comm,EuclideanSpace.norm_sq_eq] at h
  simpa [V,gap] using h

private theorem loss_scalar {a h u v p q : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 4*a)
    (hc : |v| ≤ |u| + 2*p + 5*h^2) (hq : q ≤ 2*p + 8*h^2) :
    a*(|v|+q) + 2*a*q + v^2 + h^2 ≤
      128*(a*(|u|+p) + 2*a*p + u^2 + h^2) := by
  have hv := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hv
  have hv' : v^2 ≤ 3*u^2 + 12*p^2 + 75*(h^2)^2 := by
    nlinarith only [hv,sq_abs u,sq_nonneg (|u|-2*p),sq_nonneg (|u|-5*h^2),sq_nonneg (2*p-5*h^2)]
  have h4 : (h^2)^2 ≤ h^2 := by
    rw [sq (h^2)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hh hh')
  nlinarith only [hv',h4,mul_le_mul_of_nonneg_left hc ha,mul_le_mul_of_nonneg_left hq ha,
    mul_le_mul_of_nonneg_left hp' hp,mul_le_mul_of_nonneg_right ha' (sq_nonneg h),
    mul_nonneg ha (abs_nonneg u),mul_nonneg ha hp,sq_nonneg u,sq_nonneg h]

theorem loss_close {a h R : ℝ} {x y : Fin m → ℝ} (ha : 0 ≤ a) (ha' : 4*a ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hn : ∑ i, x i ^ 2 = 1)
    (hx : ∀ i, |R*x i| ≤ 2*a) (hy : ∀ i, |R*y i| ≤ 4*a) (hg : gap x y ≤ h^2) :
    loss a h R y ≤ 128 * loss a h R x := by
  have he (i) := SupportAlignment.pointwise ((hx i).trans (by linarith)) ((hy i).trans ha')
  have hp : fourth R x ≤ 4*a := by
    calc
      _ ≤ ∑ i, 4*a*x i^2 := by
        apply sum_le_sum
        intro i _
        rw [show R ^ 2 * x i ^ 4 = |R*x i|^2 * x i^2 by rw [sq_abs]; ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith [hx i,abs_nonneg (R*x i)]) (sq_nonneg _)
      _ = _ := by rw [← mul_sum,hn,mul_one]
  apply loss_scalar ha (by linarith) hh hh' (by unfold fourth; positivity) hp
  · have hb : |cubic R y - cubic R x| ≤ 2*fourth R x + 5*gap x y := by
      unfold cubic fourth gap
      rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (he i).1)
    linarith [abs_sub_abs_le_abs_sub (cubic R y) (cubic R x)]
  · have hb : fourth R y ≤ 2*fourth R x + 8*gap x y := by
      unfold fourth gap
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun i _ => (he i).2
    linarith

theorem change_direction {a R h e : ℝ} {x y : Fin m → ℝ}
    (ha : 0 ≤ a) (ha' : 8*a ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hx : ∀ i, |R*x i| ≤ a) (hy : ∀ i, |R*y i| ≤ a)
    (hl : 1/4 ≤ length x) (he : 0 ≤ e) (he' : 8*e ≤ h) (hg : gap x y ≤ e^2) :
    1/8 ≤ length y ∧ |length x - length y| ≤ e ∧
      (∀ i, |R*direction y i| ≤ 8*a) ∧
      loss (2*a) h R (direction y) ≤ 128 * loss (2*a) h R (direction x) := by
  have hc := le_of_sq_le_sq ((length_change x y).trans hg) he
  have hly : 1/8 ≤ length y := by linarith [(abs_le.mp hc).2]
  have hlx : 0 < length x := by linarith
  have hly' : 0 < length y := by linarith
  have h₁ (i) : |R * direction x i| ≤ 2*(2*a) := by
    rw [direction,← mul_div_assoc,abs_div,abs_of_pos hlx,div_le_iff₀ hlx]
    nlinarith [hx i]
  have h₂ (i) : |R * direction y i| ≤ 8*a := by
    rw [direction,← mul_div_assoc,abs_div,abs_of_pos hly',div_le_iff₀ hly']
    nlinarith [hy i]
  refine ⟨hly,hc,h₂,loss_close (by positivity) (by linarith) hh hh' (normed x hlx)
    h₁ (fun i => (h₂ i).trans (by linarith)) ?_⟩
  have hlen : 1/32 ≤ length x * length y := by nlinarith
  apply le_of_mul_le_mul_left _ (mul_pos hlx hly')
  rw [polar x y hlx hly'] at hg
  nlinarith only [hg,sq_nonneg (length x-length y),pow_le_pow_left₀ (by positivity) he' 2,
    mul_le_mul_of_nonneg_right hlen (sq_nonneg h),sq_nonneg h]

lemma sparse_gap {s : Finset (Fin m)} {x y : Fin m → ℝ} {t : ℝ}
    (hx : ∀ i ∉ s, x i = 0) (hy : ∀ i ∉ s, y i = 0) (he : ∀ i, |y i - x i| ≤ t) :
    gap x y ≤ (√s.card * t)^2 := by
  unfold gap
  rw [← sum_subset (subset_univ s) (fun i _ hi => by rw [hx i hi,hy i hi];simp)]
  calc
    _ ≤ ∑ _i ∈ s, t^2 := sum_le_sum fun i _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (he i) _
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_pow,sq_sqrt (by positivity)]

end EllipsoidFitting.CriticalCLT.Spectral
