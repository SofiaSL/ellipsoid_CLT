import Mathlib

/-! # Decay of the original-ray tail bound

Split the square root of the escape bound into a decaying exponential
and a constant remainder. The exponential is integrable on the half-line.
The remainder costs at most the cutoff plus its cube, times the square
root of the exceptional probability.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.CovarianceCut

/-- Integrated tail bound for the two signs of the original ray.
Paper: Companion Lemma 8.2, equation (8.5). -/
def tailIntegral (C u δ R T : ℝ) :=
  ∫ t in Ioc R T, 4*C*(1+t^2)*Real.sqrt (Real.exp (-u*t) + δ^2)

private lemma sqrt_escape (u δ t : ℝ) :
    √(exp (-u*t) + δ^2) ≤ exp (-(u/2)*t) + |δ| := by
  rw [show -(u/2)*t = -u*t/2 by ring, exp_half, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, sq_sqrt (exp_pos _).le, sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

private def decay (C u t : ℝ) := 4*C*((1+t^2)*exp (-(u/2)*t))

private lemma decay_integrable (C : ℝ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (decay C u) (Ioi 0) := by
  have hp : 0 < u/2 := by positivity
  have h₀ := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (-1:ℝ) < 0) zero_lt_one hp
  have h₂ := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (-1:ℝ) < 2) zero_lt_one hp
  simp only [rpow_zero, rpow_one, rpow_two, one_mul, IntegrableOn] at h₀ h₂
  unfold decay
  simp only [IntegrableOn, add_mul, one_mul]
  exact (h₀.fun_add h₂).const_mul _

private lemma tail_split {C u δ R T : ℝ} (hC : 0 ≤ C) (hu : 0 < u) (hR : 0 ≤ R) :
    tailIntegral C u δ R T ≤ (∫ t in Ioi R, decay C u t) + 4*C*(|δ| * |T + T^3|) := by
  rcases le_total T R with hT|hT
  · rw [tailIntegral, Ioc_eq_empty hT.not_gt, setIntegral_empty]
    exact add_nonneg (integral_nonneg fun _ => by unfold decay; positivity) (by positivity)
  have h₀ := hR.trans hT
  let B := 4*C*(1+T^2)*|δ|
  have hb (t : ℝ) (ht : t ∈ Ioc R T) :
      4*C*(1+t^2)*√(exp (-u*t) + δ^2) ≤ decay C u t + B := by
    have ht₀ := hR.trans ht.1.le
    refine (mul_le_mul_of_nonneg_left (sqrt_escape u δ t) (by positivity)).trans ?_
    rw [mul_add, mul_assoc (4*C) (1+t^2) (exp _)]
    unfold decay B
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (pow_le_pow_left₀ ht₀ ht.2 2) _)
        (by positivity)) (abs_nonneg _)) _
  have hi := (decay_integrable C hu).mono_set (Ioi_subset_Ioi hR)
  have hj : IntegrableOn (decay C u) (Ioc R T) := hi.mono_set Ioc_subset_Ioi_self
  have hk : IntegrableOn (fun _ => B) (Ioc R T) := integrableOn_const measure_Ioc_lt_top.ne
  unfold tailIntegral
  refine (setIntegral_mono_of_nonneg (fun _ _ => by positivity) hb (hj.fun_add hk)).trans ?_
  rw [integral_add hj hk, setIntegral_const, volume_real_Ioc, max_eq_left (sub_nonneg.mpr hT),
    smul_eq_mul]
  refine add_le_add (setIntegral_mono_set hi (.of_forall fun _ => by unfold decay; positivity)
    (.of_forall fun _ h => h.1)) ?_
  refine (mul_le_mul_of_nonneg_right (sub_le_self T hR) (by unfold B; positivity)).trans_eq ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ T + T^3)]
  unfold B
  ring

/-- First take the dimension large with a fixed lower time R, then take
R large. The upper time T may depend on the dimension.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem tailIntegral_small {C u : ℝ} {T δ : ℕ → ℝ} (hC : 0 ≤ C) (hu : 0 < u)
    (h : Tendsto (fun d => |δ d| * (T d + (T d)^3)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ d in atTop, tailIntegral C u (δ d) R (T d) < ε := by
  have h₁ : Tendsto (fun R => ∫ t in Ioi R, decay C u t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have h₂ : Tendsto (fun d => 4*C*(|δ d| * |T d + (T d)^3|)) atTop (𝓝 0) := by
    simpa only [abs_mul, abs_abs, abs_zero, mul_zero] using h.abs.const_mul (4*C)
  filter_upwards [eventually_ge_atTop 0, h₁.eventually_lt_const (half_pos hε)] with R hR h₁R
  filter_upwards [h₂.eventually_lt_const (half_pos hε)] with d h₂d
  exact (tail_split hC hu hR).trans_lt ((add_lt_add h₁R h₂d).trans_eq (add_halves ε))

end EllipsoidFitting.CriticalCLT.CovarianceCut
