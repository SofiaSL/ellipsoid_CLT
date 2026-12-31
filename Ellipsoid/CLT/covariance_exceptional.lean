import Ellipsoid.CLT.covariance_mixed

/-! # Exceptional probes for the translated ray integral

Fix the probe used by the ray transform and integrate out the independent
Gaussian in the other probe. The resulting weight depends only on the
first probe and the dimension. A single exceptional-set estimate therefore
works simultaneously for all correlations and all comparison cones.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open PilotWidth.Radial (noise)

variable {d : ℕ} {c a T ε : ℝ} {K : SectionCone (MatE d)}

/-! ## Integrating out the second probe -/

private lemma mix_norm_le (hc : c ∈ Icc (0:ℝ) 1) (x y : MatE d) :
    ‖mix c (x,y)‖ ≤ ‖x‖ + ‖y‖ := by
  unfold mix
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.1,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc.2)
    (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))))

private lemma centered_energy_bound (hc : c ∈ Icc (0:ℝ) 1)
    (M : SectionCone (MatE d)) (x y : MatE d) :
    |M.energy (mix c (x,y)) - M.dimension| ≤ 2*‖x‖^2 + 2*‖y‖^2 + (d:ℝ)^2 := by
  have hd : 0 ≤ M.dimension := integral_nonneg M.energy_nonneg
  have hm := pow_le_pow_left₀ (Real.sqrt_nonneg M.dimension) (sqrt_dimension_le M) 2
  rw [Real.sq_sqrt hd] at hm
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (M.energy_nonneg _), abs_of_nonneg hd]
  refine add_le_add ((M.energy_le _).trans ?_) hm
  refine (pow_le_pow_left₀ (norm_nonneg _) (mix_norm_le hc x y) 2).trans ?_
  linarith only [sq_nonneg (‖x‖ - ‖y‖)]

private lemma conditional_bound (hc : c ∈ Icc (0:ℝ) 1)
    (M : SectionCone (MatE d)) (x : MatE d) (w : ℝ) :
    (∫ y, |w * (M.energy (mix c (x,y)) - M.dimension)| ∂stdGaussian (MatE d)) ≤
      |w| * (2*‖x‖^2 + 3*(d:ℝ)^2) := by
  have hi := (integrable_norm_sq_matE (d := d)).const_mul 2
  have hj := (integrable_const (2*‖x‖^2)).fun_add hi
  have hk := hj.fun_add (integrable_const ((d:ℝ)^2))
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hk.const_mul |w|)
    (.of_forall fun y => ?_)).trans_eq ?_
  · dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (centered_energy_bound hc M x y) (abs_nonneg _)
  rw [integral_const_mul, integral_add hj (integrable_const _),
    integral_add (integrable_const _) hi, integral_const, integral_const_mul, integral_norm_sq_matE]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- A single-probe bound suffices for the exceptional part of the
translated pairing, including the endpoint correlations.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem badPair_le (hc : c ∈ Icc (0:ℝ) 1) (K M : SectionCone (MatE d))
    {F : MatE d → ℝ} {m : ℝ} {S : Set (MatE d)}
    (hi : IntegrableOn (fun x => |F x - radialApprox K m x| *
      (2*‖x‖^2 + 3*(d:ℝ)^2)) Sᶜ (stdGaussian (MatE d))) :
    badPair c K M F m S ≤ ∫ x in Sᶜ,
      |F x - radialApprox K m x| * (2*‖x‖^2 + 3*(d:ℝ)^2) ∂stdGaussian (MatE d) := by
  let f (z : Probe d) :=
    |(F z.1 - radialApprox K m z.1) * (M.energy (mix c z) - M.dimension)|
  let γ := stdGaussian (MatE d)
  have he : (Prod.fst ⁻¹' S : Set (Probe d))ᶜ = Sᶜ ×ˢ univ := by ext; simp
  change (∫ z in (Prod.fst ⁻¹' S)ᶜ, f z ∂γ.prod γ) ≤ _
  rw [he, ← Measure.restrict_prod_eq_prod_univ]
  by_cases hf : Integrable f ((γ.restrict Sᶜ).prod γ)
  · rw [integral_prod f hf]
    exact integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
      hi (.of_forall fun x => conditional_bound hc M x (F x - radialApprox K m x))
  rw [integral_undef hf]
  exact integral_nonneg fun _ => by positivity

/-! ## A ray expansion independent of the comparison system -/

/-- The interior expansion with a weighted exceptional-set bound for one
probe. Both the good set and the constant are independent of the correlation
and the comparison cone.
Paper: Companion Section 8.1, equation (8.2). -/
def SingleRayWindow (a T ε : ℝ) (K : SectionCone (MatE d)) : Prop :=
  ∃ (S : Set (MatE d)) (m : ℝ), MeasurableSet S ∧
    (∀ x ∈ S, K.dimension / 2 ≤ K.energy x) ∧
    (∀ x ∈ S, |noise x| ≤ ε * (d:ℝ)^2) ∧
    (∀ x ∈ S, |2 * rayJ a K T x - m - noise x / (4 * K.energy x)| ≤ ε / d) ∧
    IntegrableOn (fun x => |2 * rayJ a K T x - radialApprox K m x| *
      (2*‖x‖^2 + 3*(d:ℝ)^2)) Sᶜ (stdGaussian (MatE d)) ∧
    (∫ x in Sᶜ, |2 * rayJ a K T x - radialApprox K m x| *
      (2*‖x‖^2 + 3*(d:ℝ)^2) ∂stdGaussian (MatE d)) ≤ ε

theorem SingleRayWindow.rayWindow (h : SingleRayWindow a T ε K)
    (hc : c ∈ Icc (0:ℝ) 1) (M : SectionCone (MatE d)) : RayWindow c a T ε K M := by
  obtain ⟨S,m,hS,hq,hn,hj,hi,hb⟩ := h
  exact ⟨S,m,hS,hq,hn,hj,(badPair_le (F := fun x => 2 * rayJ a K T x) hc K M hi).trans hb⟩

end EllipsoidFitting.CriticalCLT.CovarianceCut
