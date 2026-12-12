import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Variation of the squared length of a projected unit vector. -/

open scoped InnerProductSpace

namespace EllipsoidFitting

/-- The change of squared projected length between two unit vectors is
controlled by the sine of the angle between their lines. The estimate
holds for every subspace and does not depend on its dimension. -/
theorem projected_norm_sq_variation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (‖S.starProjection u‖ ^ 2 - ‖S.starProjection v‖ ^ 2) ^ 2 ≤
      1 - ⟪u, v⟫_ℝ ^ 2 := by
  have diag (z : E) : ⟪S.starProjection z, z⟫_ℝ = ‖S.starProjection z‖ ^ 2 := by
    have h := S.starProjection_inner_eq_zero z _ (S.starProjection_apply_mem z)
    rw [inner_sub_left] at h
    rw [real_inner_comm z, ← real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp h
  have cross : ⟪S.starProjection v, u⟫_ℝ = ⟪S.starProjection u, v⟫_ℝ :=
    (S.inner_starProjection_left_eq_right v u).trans (real_inner_comm _ _)
  have diff : ⟪S.reflection (u+v), u-v⟫_ℝ =
      2 * (‖S.starProjection u‖ ^ 2 - ‖S.starProjection v‖ ^ 2) := by
    simp only [Submodule.reflection_apply, two_nsmul, map_add, inner_sub_left, inner_sub_right,
      inner_add_left, diag, cross, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm u v]
    ring
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (S.reflection (u+v)) (u-v)) 2
  simp only [sq_abs, diff, mul_pow, LinearIsometryEquiv.norm_map, norm_add_sq_real, norm_sub_sq_real,
    hu, hv] at cs
  nlinarith only [cs]

private noncomputable def angularRegularize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x

private theorem angularRegularize_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ‖angularRegularize x‖ ≤ 1 := by
  let a := Real.sqrt (1 + ‖x‖ ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  change ‖a⁻¹ • x‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]
  apply (div_le_one ha).mpr
  nlinarith only [ha2, norm_nonneg x, ha]

private theorem angularRegularize_dist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖angularRegularize x - angularRegularize y‖ ≤ ‖x-y‖ := by
  let a := Real.sqrt (1 + ‖x‖ ^ 2)
  let b := Real.sqrt (1 + ‖y‖ ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : ‖x‖ ^ 2 = a ^ 2 - 1 := by
    have h : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
    linarith
  have hb2 : ‖y‖ ^ 2 = b ^ 2 - 1 := by
    have h : b ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
    linarith
  have ha1 : 1 ≤ a := by nlinarith only [ha2, sq_nonneg ‖x‖, ha]
  have hb1 : 1 ≤ b := by nlinarith only [hb2, sq_nonneg ‖y‖, hb]
  have hdiff : ‖x-y‖ ^ 2 - a*b * ‖angularRegularize x-angularRegularize y‖ ^ 2 =
      (a-b)^2 * (1+1/(a*b)) := by
    change ‖x-y‖ ^ 2 - a*b * ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 = _
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      abs_of_pos (inv_pos.mpr hb), mul_pow, real_inner_smul_left, real_inner_smul_right, ha2, hb2]
    field_simp [ha.ne', hb.ne']
    ring
  have hmul : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha1 hb1
  have hpos : 0 ≤ (a-b)^2 * (1+1/(a*b)) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith only [hdiff, hpos, mul_nonneg (sub_nonneg.mpr hmul) (sq_nonneg ‖angularRegularize x-angularRegularize y‖)]

private theorem quadratic_feature_norm_sq {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : E → V)
    (hK : ∀ x y, ⟪K x, K y⟫_ℝ = ⟪x,y⟫_ℝ ^ 2) (x : E) : ‖K x‖^2 = ‖x‖^4 := by
  have h := hK x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith only [h]

private theorem quadratic_feature_dist {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : E → V)
    (hK : ∀ x y, ⟪K x, K y⟫_ℝ = ⟪x,y⟫_ℝ ^ 2) (x y : E) :
    ‖K x - K y‖ ≤ (‖x‖ + ‖y‖)*‖x-y‖ := by
  have hc := sub_nonneg.mpr (real_inner_le_norm x y)
  have ht := mul_nonneg hc (add_nonneg (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)) hc)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, quadratic_feature_norm_sq K hK, quadratic_feature_norm_sq K hK,
    hK, mul_pow, norm_sub_sq_real]
  nlinarith only [ht]

private theorem norm_sq_lipschitz_on_ball {E : Type*} [NormedAddCommGroup E]
    (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |‖x‖^2 - ‖y‖^2| ≤ 2 * ‖x-y‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    (‖x‖ + ‖y‖) * |‖x‖-‖y‖| ≤ (‖x‖ + ‖y‖) * ‖x-y‖ :=
      mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
    _ ≤ 2 * ‖x-y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- A smooth radial regularization of a centered squared projection has a
uniform Euclidean Lipschitz bound for quadratic feature maps. -/
theorem regularized_quadratic_projection_lipschitz {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : E → V) (hK : ∀ x y, ⟪K x,K y⟫_ℝ = ⟪x,y⟫_ℝ^2)
    (S : Submodule ℝ V) [S.HasOrthogonalProjection] {μ : ℝ} (hμ : |μ| ≤ 1) (x y : E) :
    let A := fun z : E => K ((Real.sqrt (1+‖z‖^2))⁻¹ • z)
    let F := fun z : E => ‖S.starProjection (A z)‖^2 - μ*‖A z‖^2
    |F x - F y| ≤ 8*‖x-y‖ := by
  intro A F
  have hA (z : E) : ‖A z‖ ≤ 1 := by
    have h := quadratic_feature_norm_sq K hK (angularRegularize z)
    have h' := pow_le_pow_left₀ (norm_nonneg _) (angularRegularize_norm_le z) 4
    change ‖A z‖^2 = _ at h
    nlinarith only [h, h', norm_nonneg (A z)]
  have hp (z : E) : ‖S.starProjection (A z)‖ ≤ 1 :=
    (Submodule.norm_starProjection_apply_le _ _).trans (hA z)
  have hxy : ‖A x-A y‖ ≤ 2*‖x-y‖ := by
    apply (quadratic_feature_dist K hK (angularRegularize x) (angularRegularize y)).trans
    apply mul_le_mul _ (angularRegularize_dist_le x y) (norm_nonneg _) (by norm_num)
    linarith only [angularRegularize_norm_le x, angularRegularize_norm_le y]
  have hpxy : ‖S.starProjection (A x) - S.starProjection (A y)‖ ≤ ‖A x - A y‖ := by
    rw [←map_sub]
    exact Submodule.norm_starProjection_apply_le _ _
  have hpΔ := (norm_sq_lipschitz_on_ball _ _ (hp x) (hp y)).trans (mul_le_mul_of_nonneg_left hpxy (by norm_num))
  have hΔ := mul_le_mul hμ (norm_sq_lipschitz_on_ball _ _ (hA x) (hA y)) (abs_nonneg _) (by norm_num)
  have hF : F x - F y = (‖S.starProjection (A x)‖^2-‖S.starProjection (A y)‖^2) -
      μ*(‖A x‖^2 - ‖A y‖^2) := by dsimp only [F]; ring
  rw [hF]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [hpΔ, hΔ, hxy]

end EllipsoidFitting
