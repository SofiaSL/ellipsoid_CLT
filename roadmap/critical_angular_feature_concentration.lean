import roadmap.gaussian_rotation
import proof.polynomial.dual.inverse_trace
import proof.ridge.diagonal_moment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import linalg.projection_variation
import roadmap.critical_angular_distance_transfer

/-! # Concentration of the fresh-row Schur distance

Regularize the centered angular statistic with a radial multiplier. Gaussian concentration
controls the resulting smooth function, and independence recovers the spherical probability. -/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators InnerProductSpace Classical ENNReal

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph RemainingScaffold CompressedLiftGram
open private fullRowFeature_unitDir_norm_le from proof.polynomial.dual.inverse_trace

variable {d : ℕ}

private theorem feature_inner (x y : Fin d → ℝ) :
    inner ℝ (fullRowFeature x) (fullRowFeature y) = (x ⬝ᵥ y)^2 := by
  let v : Fin 2 → Fin d → ℝ := ![x,y]
  exact congrFun (congrFun (gram_fullRowFeature v) 0) 1

private theorem feature_smul (r : ℝ) (x : Fin d → ℝ) :
    fullRowFeature (r • x) = r^2 • fullRowFeature x := by
  apply (WithLp.ext_iff 2).mpr
  funext ij
  change (r*x ij.1)*(r*x ij.2) = r^2*(x ij.1*x ij.2)
  ring

private theorem feature_smooth :
    ContDiff ℝ 1 (fullRowFeature : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d × Fin d)) := by
  apply (contDiff_piLp 2).mpr
  intro ij
  change ContDiff ℝ 1 (fun x : Fin d → ℝ => x ij.1 * x ij.2)
  fun_prop

private noncomputable def regularFeature (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d × Fin d) :=
  (1 + x ⬝ᵥ x)⁻¹ • fullRowFeature x

private theorem regularFeature_smooth :
    ContDiff ℝ 1 (regularFeature : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d × Fin d)) := by
  have hp (x : Fin d → ℝ) : 0 < 1 + x ⬝ᵥ x := by
    have h : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    linarith
  have hs : ContDiff ℝ 1 (fun x : Fin d → ℝ => (1+x ⬝ᵥ x)⁻¹) := by
    apply ContDiff.inv _ (fun x => (hp x).ne')
    unfold dotProduct
    fun_prop
  exact hs.smul feature_smooth

private abbrev FeatureSpace (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

private noncomputable def regularSchur (S : Submodule ℝ (FeatureSpace d)) (μ : ℝ)
    (x : Fin d → ℝ) := ‖S.starProjection (regularFeature x)‖^2 - μ*‖regularFeature x‖^2

private theorem regularSchur_smooth (S : Submodule ℝ (FeatureSpace d)) (μ : ℝ) :
    ContDiff ℝ 1 (regularSchur S μ) := by
  exact ((contDiff_norm_sq ℝ).comp (S.starProjection.contDiff.comp regularFeature_smooth)).sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp regularFeature_smooth))

private theorem regularSchur_lipschitz (S : Submodule ℝ (FeatureSpace d)) {μ : ℝ} (hμ : |μ| ≤ 1)
    (x y : Fin d → ℝ) : |regularSchur S μ x - regularSchur S μ y| ≤
      8*‖(WithLp.toLp 2 (x-y) : EuclideanSpace ℝ (Fin d))‖ := by
  let K (z : EuclideanSpace ℝ (Fin d)) := fullRowFeature z.ofLp
  have hK (u v : EuclideanSpace ℝ (Fin d)) : inner ℝ (K u) (K v) = (inner ℝ u v)^2 := by
    rw [show inner ℝ (K u) (K v) = _ from feature_inner _ _]
    change _ = (inner ℝ (WithLp.toLp 2 u.ofLp) (WithLp.toLp 2 v.ofLp))^2
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hreg (z : Fin d → ℝ) : K ((Real.sqrt (1+‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖^2))⁻¹ • WithLp.toLp 2 z) = regularFeature z := by
    change fullRowFeature (_ • z) = _
    rw [feature_smul, inv_pow, Real.sq_sqrt (by positivity)]
    have he : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖^2 = z ⬝ᵥ z := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]
    rw [he]
    rfl
  have h := regularized_quadratic_projection_lipschitz K hK S hμ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  dsimp only at h
  simpa only [hreg, regularSchur, WithLp.toLp_sub] using h

private theorem coordinate_fderiv_le_of_euclidean_lipschitz {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L*‖(WithLp.toLp 2 (x-y) : EuclideanSpace ℝ (Fin d))‖)
    (z v : Fin d → ℝ) : |fderiv ℝ f z v| ≤ L*‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  let h (t : ℝ) : Fin d → ℝ := z + t • v
  let C : NNReal := ⟨L*‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖, mul_nonneg hL (norm_nonneg _)⟩
  have hh : HasDerivAt h v 0 := by
    have h' : HasDerivAt h (0 + (1:ℝ) • v) 0 :=
      (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    simpa only [one_smul, zero_add] using h'
  have h0 : h 0 = z := by simp [h]
  have hd : HasDerivAt (f ∘ h) (fderiv ℝ f z v) 0 := by
    rw [←h0]
    exact ((hf.differentiable (by norm_num) (h 0)).hasFDerivAt).comp_hasDerivAt 0 hh
  have hLip : LipschitzWith C (f ∘ h) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    have e : h s - h t = (s-t) • v := by simp only [h, sub_smul]; abel
    calc
      |(f ∘ h) s - (f ∘ h) t| ≤ L*‖(WithLp.toLp 2 (h s-h t) : EuclideanSpace ℝ (Fin d))‖ := hlip _ _
      _ = (C : ℝ)*|s-t| := by rw [e, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]; change _ = (L*‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖)*_; ring
  have hd' := norm_deriv_le_of_lipschitz (x₀ := 0) hLip
  rwa [hd.deriv, Real.norm_eq_abs] at hd'


private theorem gaussianPoint_lipschitz_tail (hd : 0 < d) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x y, |f x - f y| ≤ L*‖(WithLp.toLp 2 (x-y) : EuclideanSpace ℝ (Fin d))‖)
    {t : ℝ} (ht : 0 ≤ t) :
    (gaussianPoint d).real {x | t ≤ f x - ∫ y, f y ∂gaussianPoint d} ≤
      Real.exp (-2*t^2/(Real.pi^2*(L*(Real.sqrt d)⁻¹)^2)) := by
  let c : ℝ := (Real.sqrt d)⁻¹
  let g (z : Fin d → ℝ) := f (c • z)
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hd))
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const_smul c)
  have hgrad (z v : Fin d → ℝ) : |fderiv ℝ g z v| ≤ (L*c)*Real.sqrt (∑ i,v i^2) := by
    rw [sqrt_sum_sq_eq_norm]
    apply coordinate_fderiv_le_of_euclidean_lipschitz hg (by positivity) _ z v
    intro x y
    have h := hLip (c • x) (c • y)
    rw [←smul_sub, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h
    calc |g x-g y| ≤ _ := h
         _ = _ := by ring
  have h := gaussian_lipschitz_tail hg (by positivity : 0 < L*c) hgrad t ht
  rw [gaussianPoint_eq_map_smul, map_measureReal_apply (by fun_prop) (measurableSet_le measurable_const (hf.continuous.measurable.sub_const _)),
    integral_map (by fun_prop) hf.continuous.measurable.aestronglyMeasurable]
  exact h

private noncomputable def angularScore (S : Submodule ℝ (FeatureSpace d)) (θ : Fin d → ℝ) :=
  ‖S.starProjection (fullRowFeature θ)‖^2

private noncomputable def radiusMultiplier (s : ℝ) := (s/(1+s))^2

private theorem regularSchur_factor (S : Submodule ℝ (FeatureSpace d)) (μ : ℝ) (x : Fin d → ℝ) :
    regularSchur S μ x = (angularScore S (unitDir x) - μ) * radiusMultiplier (x ⬝ᵥ x) := by
  by_cases hx : x = 0
  · subst x
    have he : fullRowFeature (0 : Fin d → ℝ) = 0 := by
      apply (WithLp.ext_iff 2).mpr
      funext ij
      change (0:ℝ)*0=0
      ring
    simp [regularSchur, regularFeature, he, radiusMultiplier]
  let t := x ⬝ᵥ x
  have ht : 0 < t := lt_of_le_of_ne (by simpa [t] using dotProduct_star_self_nonneg x)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  have hR : regularFeature x = (t / (1+t)) • fullRowFeature (unitDir x) := by
    simp only [regularFeature, unitDir, feature_smul, inv_pow, smul_smul]
    rw [show Real.sqrt (x ⬝ᵥ x)^2 = t from Real.sq_sqrt ht.le]
    change (1+t)⁻¹ • _ = ((t/(1+t))*t⁻¹) • _
    congr 1
    field_simp [ht.ne', (show 0 < 1+t by linarith).ne']
  have hθ : ‖fullRowFeature (unitDir x)‖^2 = 1 := by
    have h := feature_inner (unitDir x) (unitDir x)
    rwa [real_inner_self_eq_norm_sq, unitDir_dot_self_of_ne_zero hx, one_pow] at h
  simp only [regularSchur, hR, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ t/(1+t)), mul_pow, hθ, mul_one, radiusMultiplier, angularScore]
  change _ = _ * (t/(1+t))^2
  ring

private theorem angularScore_unit_le (S : Submodule ℝ (FeatureSpace d)) (g : Fin d → ℝ) :
    angularScore S (unitDir g) ≤ 1 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2).trans
    (fullRowFeature_unitDir_norm_le g)

private theorem angularScore_measurable (S : Submodule ℝ (FeatureSpace d)) :
    Measurable (angularScore S) :=
  ((S.starProjection.continuous.comp feature_smooth.continuous).norm.pow 2).measurable

private theorem angularScore_integrable (S : Submodule ℝ (FeatureSpace d)) :
    Integrable (fun x => angularScore S (unitDir x)) (gaussianPoint d) :=
  Integrable.of_bound ((angularScore_measurable S).comp measurable_unitDir).aestronglyMeasurable 1
    (.of_forall fun x => by
      change |angularScore S (unitDir x)| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _)]
      exact angularScore_unit_le S x)

private theorem regularSchur_mean (hd : 0 < d) (S : Submodule ℝ (FeatureSpace d)) :
    let μ := ∫ x, angularScore S (unitDir x) ∂gaussianPoint d
    (∫ x, regularSchur S μ x ∂gaussianPoint d) = 0 := by
  intro μ
  have hi := angularScore_integrable S
  have hs : Measurable (fun x : Fin d → ℝ => x ⬝ᵥ x) := (continuous_id.dotProduct continuous_id).measurable
  have hr : Measurable radiusMultiplier := by unfold radiusMultiplier; fun_prop
  have h := (indepFun_unitDir_sqNorm hd).integral_fun_comp_mul_comp
    measurable_unitDir.aemeasurable hs.aemeasurable
    ((angularScore_measurable S).sub_const μ).aestronglyMeasurable hr.aestronglyMeasurable
  change (∫ x, (angularScore S (unitDir x)-μ)*radiusMultiplier (x ⬝ᵥ x) ∂gaussianPoint d) =
    (∫ x, angularScore S (unitDir x)-μ ∂gaussianPoint d) *
    (∫ x, radiusMultiplier (x ⬝ᵥ x) ∂gaussianPoint d) at h
  simp_rw [regularSchur_factor]
  rw [h, integral_sub hi (integrable_const μ), integral_const]
  simp [μ]

/-- Exponential concentration of the angular Schur distance, with the
probability of a Gaussian radius at least `1/√2` kept explicit. The estimate
is uniform over subspaces of the full quadratic feature space. -/
theorem angular_projected_feature_tail (hd : 0 < d) (S : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)))
    {t : ℝ} (ht : 0 ≤ t) :
    let D (g : Fin d → ℝ) := ‖S.starProjection (fullRowFeature (unitDir g))‖^2
    let μ := ∫ g, D g ∂gaussianPoint d
    (gaussianPoint d).real {g | t ≤ |D g-μ|} *
      (gaussianPoint d).real {g | (1/2 : ℝ) ≤ g ⬝ᵥ g} ≤
      2 * Real.exp (-2*(t/9)^2/(Real.pi^2*(8*(Real.sqrt d)⁻¹)^2)) := by
  intro D μ
  let F := regularSchur S μ
  have hμ0 : 0 ≤ μ := integral_nonneg (fun _ => sq_nonneg _)
  have hμ : |μ| ≤ 1 := by
    rw [abs_of_nonneg hμ0]
    have hle := integral_mono (angularScore_integrable S) (integrable_const 1) (angularScore_unit_le S)
    simpa only [μ,D,angularScore,integral_const,probReal_univ,one_smul] using hle
  have hF0 : (∫ x, F x ∂gaussianPoint d) = 0 := regularSchur_mean hd S
  have hsm : ContDiff ℝ 1 F := regularSchur_smooth S μ
  have hL := regularSchur_lipschitz S hμ
  have hp := gaussianPoint_lipschitz_tail hd F hsm (by norm_num : (0:ℝ)<8) hL (by positivity : 0≤ t/9)
  have hn := gaussianPoint_lipschitz_tail hd (fun x => -F x) hsm.neg (by norm_num : (0:ℝ)<8)
    (fun x y => by simpa only [neg_sub_neg, abs_sub_comm (F y) (F x)] using hL x y) (by positivity : 0≤ t/9)
  simp only [hF0, integral_neg, neg_zero, sub_zero] at hp hn
  have htail : (gaussianPoint d).real {x | t/9 ≤ |F x|} ≤
      2 * Real.exp (-2*(t/9)^2/(Real.pi^2*(8*(Real.sqrt d)⁻¹)^2)) := by
    have hs : {x | t/9 ≤ |F x|} ⊆ {x | t/9 ≤ F x} ∪ {x | t/9 ≤ -F x} := by
      intro x hx
      change t/9 ≤ |F x| at hx
      by_cases hv : 0 ≤ F x
      · exact Or.inl (by rwa [abs_of_nonneg hv] at hx)
      · exact Or.inr (by rwa [abs_of_neg (lt_of_not_ge hv)] at hx)
    apply (measureReal_mono hs).trans
    exact (measureReal_union_le _ _).trans ((add_le_add hp hn).trans_eq (by ring))
  have hw (s : ℝ) (hs : 1/2 ≤ s) : 1/9 ≤ radiusMultiplier s := by
    have hdiv : (1/3 : ℝ) ≤ s/(1+s) := by
      apply (le_div_iff₀ (by linarith : 0 < 1+s)).mpr
      linarith
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/3:ℝ)) hdiv 2
    simpa only [radiusMultiplier, show (1/3:ℝ)^2 = 1/9 by norm_num] using h
  have h := angular_tail_mul_radius_probability_le (gaussianPoint d) unitDir
    (fun x : Fin d → ℝ => x ⬝ᵥ x) (indepFun_unitDir_sqNorm hd)
    (angularScore S) (angularScore_measurable S) F radiusMultiplier
    (μ:=μ) (t:=t) (by norm_num : (0:ℝ) ≤ 1/9) hw (regularSchur_factor S μ)
  calc
    _ ≤ (gaussianPoint d).real {x | t/9 ≤ |F x|} := by
      simpa only [angularScore,D,one_div,div_eq_mul_inv,one_mul] using h
    _ ≤ _ := htail


end EllipsoidFitting.Roadmap.VerticalPolynomial

namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Graph RemainingScaffold

/-- Uniform concentration of the squared projected length of a spherical
rank-one feature about its own mean, for an arbitrary fixed subspace. -/
theorem angular_projected_feature_tail_of_sixteen_le {d : ℕ} (h16 : 16 ≤ d)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d))) {t : ℝ} (ht : 0 ≤ t) :
    let D (g : Fin d → ℝ) := ‖S.starProjection (fullRowFeature (unitDir g))‖^2
    (gaussianPoint d).real {g | t ≤ |D g - ∫ x, D x ∂gaussianPoint d|} ≤
      4*Real.exp (-(d:ℝ)*t^2/(2592*Real.pi^2)) := by
  intro D
  have hd : 0 < d := by omega
  have h := angular_projected_feature_tail hd S ht
  change (gaussianPoint d).real {g | t ≤ |D g - ∫ x, D x ∂gaussianPoint d|} *
    (gaussianPoint d).real {g | (1/2 : ℝ) ≤ g ⬝ᵥ g} ≤ _ at h
  have hrad := gaussianPoint_radial_half_mass_of_sixteen_le h16
  have he : -2*(t/9)^2/(Real.pi^2*(8*(Real.sqrt d)⁻¹)^2) =
      -(d:ℝ)*t^2/(2592*Real.pi^2) := by
    rw [mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
    field_simp [Real.pi_ne_zero,(Nat.cast_pos.mpr hd : 0 < (d:ℝ)).ne'] <;> ring
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left hrad
    (measureReal_nonneg (μ:=gaussianPoint d) (s:={g | t ≤ |D g - ∫ x, D x ∂gaussianPoint d|}))
  linarith only [h,hm]

end EllipsoidFitting.Roadmap.VerticalPolynomial
