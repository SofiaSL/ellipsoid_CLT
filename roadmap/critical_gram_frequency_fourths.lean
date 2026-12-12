import roadmap.critical_gram_frame_score
import roadmap.critical_gram_collision_approximation
import roadmap.critical_clipped_score_weight

/-! # Clipped nonlinear activation from quadratic growth of the fourth traces -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof

/-- The approximating alternating fourth trace may grow like `j²`. Errors
in Frobenius norm use a second moment on the chosen Gaussian submeasure. -/
theorem clipped_gram_of_frequency_fourths {d m K : ℕ} (hd : 0< d) (f : DerivationTree →₀ ℝ)
    {μ : Measure (Fin m → Fin d → ℝ)} [IsFiniteMeasure μ] (hμ : μ≤ gaussianSample d m)
    (k : ℕ) {r q : ℝ} (hr : 0< r) (hq : 0≤ q) (hq' : q≤1/2)
    (price : 4*(((2^k*(2*(12*K+2)):ℕ):ℝ))^3*r≤ q)
    (levels : ∀j, 1≤ j → j≤2^k*(2*(12*K+2)) → (∫v,frobInner (horizontalRecurrenceLevel f j v)
      (horizontalRecurrenceLevel f j v) ∂gaussianSample d m) ≤ 2*d)
    (A : ℕ → (Fin m → Fin d → ℝ) → Mat d) (pA : ∀j i l, IsPolyFn (fun v => A j v i l))
    (fourth : ∀j, 1≤ j → j≤2^k*(2*(12*K+2)) →
      (d:ℝ)*(∫v, ((A j v*(A j v).transpose)^2).trace ∂gaussianSample d m) ≤ ((j:ℝ)*d*r^2/4)^2)
    (error : ∀j, 1≤ j → j≤2^k*(2*(12*K+2)) → (∫v,frobInner (semicircleCollision f j v-A j v)
      (semicircleCollision f j v-A j v) ∂μ) ≤ (j:ℝ)*d*r^3/4) :
    (∫v,min ((quadraticDefect f v K)^2) ((d:ℝ)^2) ∂μ) ≤
      (d:ℝ)^2 * (max (2*q^k) ((1+20*(weightBound K)^2)*r))^2 := by
  let Q := fun v : Fin m → Fin d → ℝ => quadraticDefect f v K
  have pQ : IsPolyFn Q := score_poly f K .nonlinear
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  let M := max (2*q^k) ((1+20*(weightBound K)^2)*r)
  have hM : 0≤ M := (mul_nonneg (by norm_num : 0≤(2:ℝ)) (pow_nonneg hq k)).trans (le_max_left ..)
  apply clipped_score_of_weighted_first pQ.continuous.measurable
    ((memLp_two_iff_integrable_sq pQ.continuous.aestronglyMeasurable).mpr ((pQ.pow 2).integrable.mono_measure hμ)) hd0 hM
  intro y ym yL bounded s hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr' : r ≤ s := le_trans (by nlinarith only [mul_nonneg (sq_nonneg (weightBound K)) hr.le] :
    r≤(1+20*(weightBound K)^2)*r) ((le_max_right _ _).trans hs.le)
  let ν := scoreMeasure μ y
  letI : IsFiniteMeasure ν := ⟨(bounded Set.univ).trans_lt (measure_lt_top μ _)⟩
  have hν : ν≤ gaussianSample d m := bounded.trans hμ
  have prob : (∫ _ : Fin m → Fin d → ℝ, (1:ℝ)^2 ∂μ) ≤ 1^2 := by
    apply (integral_mono_measure hμ (ae_of_all _ fun _ => sq_nonneg (1:ℝ)) (integrable_const _)).trans_eq
    simp
  have mass := (first_on_scoreMeasure (F:=fun _ => (1:ℝ)) ym yL (memLp_const 1) zero_le_one prob).2
  have hm : ν.real Set.univ ≤ s := by simpa only [abs_one,integral_const,smul_eq_mul,mul_one] using mass
  have absr : q^k*(2*(d:ℝ)) ≤ (d:ℝ)*s := by
    have h := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hs.le : 2*q^k ≤ s) hd0.le
    convert h using 1 <;> ring
  have bound := frequency_weighted_gram_score f hν hr hq hq' (mul_nonneg hd0.le hs0) (by positivity : 0≤2*(d:ℝ))
    (mul_le_mul_of_nonneg_left hm hd0.le) k absr price (levelSumBound_of_ordinary f hν levels) (by
      intro j hj hl
      have h := tilted_collision_approximation hμ ym yL bounded (semicircleCollision f j) (A j)
        (semicircleCollision_isPolyFn f j) (pA j) (by positivity) (fourth j hj hl) (error j hj hl)
      change (∫v, frobInner (semicircleCollision f j v) (semicircleCollision f j v) ∂ν) ≤
        2*s*((j:ℝ)*d*r^2/4)+2*((j:ℝ)*d*r^3/4) at h
      apply h.trans
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hd0.le) (sq_nonneg r)) (sub_nonneg.mpr hr')])
  apply bound.trans
  have small : 20*(weightBound K)^2*r ≤ M :=
    (by linarith only [hr] : 20*(weightBound K)^2*r≤(1+20*(weightBound K)^2)*r).trans (le_max_right _ _)
  convert mul_le_mul_of_nonneg_left small (mul_nonneg hd0.le hs0) using 1 <;> ring

end EllipsoidFitting.Roadmap.CriticalGram
