import Ellipsoid.CLT.covariance_ray_tail
import Ellipsoid.CLT.covariance_sixth
import Ellipsoid.CLT.covariance_ray_lp
import Ellipsoid.CLT.covariance_row_sixth
import Ellipsoid.CLT.level_exception

/-! # A uniform second moment for each original ray

The speed decreases along the ray. The quadratic bound on the old energy
then reduces the second moment of their product to three sixth moments.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open private Level.slope_le from Ellipsoid.CLT.level_exception
open private statistic_six from Ellipsoid.CLT.covariance_ray_lp
open private first_preserving from Ellipsoid.CLT.covariance_cut

variable {d : ℕ} {K M : SectionCone (MatE d)} {r a b c t σ : ℝ}

private lemma change_le (M : SectionCone (MatE d)) (x A : MatE d) {s : ℝ} (hs : |s| ≤ t) :
    |M.energy x - M.energy (x - s • A)| ≤ 2*t*|⟪A,M.proj x⟫| + t^2*‖A‖^2 := by
  have he := M.energy_error x (-(s • A))
  rw [← sub_eq_add_neg, inner_neg_right, real_inner_smul_right, real_inner_comm,
    norm_neg, norm_smul, mul_pow, Real.norm_eq_abs] at he
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs 2)
    (sq_nonneg ‖A‖)
  have hp := abs_le.mp (show |s * ⟪A,M.proj x⟫| ≤ t*|⟪A,M.proj x⟫| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  rw [abs_le]
  constructor <;> linarith only [he.1, he.2, hp.1, hp.2, hb,
    mul_nonneg (sq_nonneg t) (sq_nonneg ‖A‖)]

private lemma product_sq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    (x * (2*t*y + t^2*z^2))^2 ≤ (3*(1+t^2))^2 * (1+x^6+y^6+z^6) := by
  let w := max (max (max 1 x) y) z
  have hw : 1 ≤ w := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hx' : x ≤ w := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hy' : y ≤ w := le_max_of_le_left (le_max_right _ _)
  have hz' : z ≤ w := le_max_right _ _
  have h₆ : w^6 ≤ 1 + x^6 + y^6 + z^6 := by
    have he : w = 1 ∨ w = x ∨ w = y ∨ w = z := by unfold w; grind
    rcases he with he|he|he|he <;> rw [he] <;>
      linarith only [show 0 ≤ x^6 by positivity, show 0 ≤ y^6 by positivity, show 0 ≤ z^6 by positivity]
  have hh : 2*t*y ≤ 2*(1+t^2)*w^2 := mul_le_mul
    (by nlinarith [sq_nonneg (t-1)]) (hy'.trans (by nlinarith)) hy (by positivity)
  have hi : t^2*z^2 ≤ (1+t^2)*w^2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hz hz' _) (sq_nonneg _) (by positivity)
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hx' (add_le_add hh hi) (by positivity) (by linarith)) 2).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₆ (sq_nonneg (3*(1+t^2))))

private def raw (a : ℝ) (K : SectionCone (MatE d)) (U : Probe d → MatE d) (p : Joint d) :=
  |⟪Level.rowVector a p.1, K.proj (U p.2)⟫|

private lemma raw_sixth (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K)
    {U : Probe d → MatE d} (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    Integrable (fun p => raw a K U p ^ 6) (jointLaw d) ∧
    (∫ p, raw a K U p ^ 6 ∂jointLaw d) ≤ 3000000000 := by
  have hp : 0 < radius K := by unfold radius; have := hx.dim; positivity
  have he (p) : raw a K U p ^ 6 = radius K ^ 6 * |statistic a K U p|^6 := by
    rw [← mul_pow, statistic, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
    rfl
  simp_rw [he]
  have hi := (statistic_six a K hu).integrable_norm_pow (p := 6) (by decide)
  simp only [Real.norm_eq_abs] at hi
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (stat_sixth hd hr hx hu)
    (by positivity : 0 ≤ radius K ^ 6)).trans_eq (mul_div_cancel₀ _ (by positivity))

private lemma difference_point (a : ℝ) (K M : SectionCone (MatE d)) (hc : c ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hs : σ = 1 ∨ σ = -1) (p : Joint d) :
    rayDifference c a K M p σ t ^ 2 ≤
      (3*(1+t^2))^2 * (1 + raw a K Prod.fst p ^ 6 + raw a M (mix c) p ^ 6 +
        ‖Level.rowVector a p.1‖^6) := by
  have hσ : σ^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hb : |σ*c*t| ≤ t := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hc.1]
    rcases hs with rfl|rfl <;> simpa using mul_le_of_le_one_left ht hc.2
  refine le_trans ?_ (product_sq (x := raw a K Prod.fst p) (y := raw a M (mix c) p)
    (z := ‖Level.rowVector a p.1‖) (abs_nonneg _) (abs_nonneg _) (norm_nonneg _) ht)
  rw [← sq_abs, rayDifference, abs_mul, abs_of_nonneg (le_max_right _ _)]
  exact pow_le_pow_left₀ (mul_nonneg (le_max_right _ _) (abs_nonneg _))
    (mul_le_mul (Level.slope_le a K p.1 p.2.1 ht hσ) (change_le M _ _ hb)
      (abs_nonneg _) (abs_nonneg _)) _

open private row_memLp from Ellipsoid.CLT.covariance_ray_tail

/-- Bounding the row norm in L⁶ is enough for the quadratic energy
remainder. The projection factors use the same fresh row in both terms.
Paper: Companion Lemma 8.2. -/
theorem rayDifference_second_of_row (hd : 0 < d) (hr : r ≤ 1)
    (hx : Regular r a K) (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1)
    (hrow : (∫ g, ‖Level.rowVector a g‖^6 ∂standardPointLaw d) ≤ 1000000000)
    (ht : 0 ≤ t) (hs : σ = 1 ∨ σ = -1) :
    (∫ p, rayDifference c a K M p σ t ^ 2 ∂jointLaw d) ≤ (300000*(1+t^2))^2 := by
  have hy' : Regular r a M := {hy with shift := hx.shift}
  obtain ⟨hi,h₁⟩ := raw_sixth hd hr hx first_preserving
  obtain ⟨hj,h₂⟩ := raw_sixth hd hr hy' (mix_preserving hc)
  have hk : Integrable (fun p : Joint d => ‖Level.rowVector a p.1‖^6) (jointLaw d) :=
    (((row_memLp (d := d) a).mono_exponent (by norm_num : (6:ENNReal) ≤ 8)).integrable_norm_pow (p := 6) (by decide)).comp_fst _
  have h₃ : (∫ p : Joint d, ‖Level.rowVector a p.1‖^6 ∂jointLaw d) ≤ 1000000000 := by
    rw [integral_fun_fst (fun g => ‖Level.rowVector a g‖^6), probReal_univ, one_smul]
    exact hrow
  have hl := (integrable_const (1:ℝ)).fun_add hi
  have hu := (hl.fun_add hj).fun_add hk
  refine (integral_mono (rayDifference_lp hc a K M σ t).integrable_sq
    (hu.const_mul ((3*(1+t^2))^2)) (difference_point a K M hc ht hs)).trans ?_
  rw [integral_const_mul, integral_add (hl.fun_add hj) hk, integral_add hl hj,
    integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₃) (sq_nonneg _)) ?_
  nlinarith only [sq_nonneg (1+t^2)]

/-- Uniform second moment for either sign of the original ray. The
normalizations of the two row statistics cancel their sixth-moment
denominators, so no lower bound on either radius appears.
Paper: Companion Lemma 8.2. -/
theorem rayDifference_second (hd : 0 < d) (hr : r ≤ 1)
    (hx : Regular r a K) (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hs : σ = 1 ∨ σ = -1) :
    (∫ p, rayDifference c a K M p σ t ^ 2 ∂jointLaw d) ≤ (300000*(1+t^2))^2 :=
  rayDifference_second_of_row hd hr hx hy hc (row_six hd (hx.shift.trans hr)) ht hs

end EllipsoidFitting.CriticalCLT.CovarianceCut
