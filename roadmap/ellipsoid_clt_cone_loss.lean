import roadmap.ellipsoid_clt_row_variation

/-!
# Exponential loss for a hyperplane section of a closed convex cone

The projection is constructed in a real Hilbert space and characterized by
a polar residual. Its squared norm has a quadratic linearization error.
Integrating along the two descending rays gives the exact change of any
exponential test, also when no finite point realizes the line infimum.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT

/-- Closed convex cone on a real inner product space. -/
structure SectionCone (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  carrier : Set E
  zero_mem : 0 ∈ carrier
  closed : IsClosed carrier
  convex : Convex ℝ carrier
  smul_mem : ∀ x ∈ carrier, ∀ r : ℝ, 0 ≤ r → r • x ∈ carrier

namespace SectionCone

open private RowVariation.split_cone RowVariation.integral_descending
  from roadmap.ellipsoid_clt_row_variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (K : SectionCone E)

instance : SetLike (SectionCone E) E where
  coe := carrier
  coe_injective K L h := by cases K; cases L; congr

/-- Intersect the current cone with one homogeneous equation. -/
def cut (a : E) : SectionCone E where
  carrier := {x | x ∈ K ∧ ⟪a,x⟫ = 0}
  zero_mem := ⟨K.zero_mem, inner_zero_right _⟩
  closed := K.closed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  convex := by
    intro x hx y hy b c hb hc hbc
    refine ⟨K.convex hx.1 hy.1 hb hc hbc, ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hy.2]
    ring
  smul_mem := by
    intro x hx r hr
    refine ⟨K.smul_mem x hx.1 r hr, ?_⟩
    rw [real_inner_smul_right, hx.2, mul_zero]

@[simp] theorem mem_cut (a x : E) : x ∈ K.cut a ↔ x ∈ K ∧ ⟪a,x⟫ = 0 := Iff.rfl

theorem double_mem (x : E) (hx : x ∈ K) : x+x ∈ K := by
  change x+x ∈ K.carrier
  simpa only [two_smul] using K.smul_mem x hx 2 (by norm_num)

/-- Variational squared projection norm. -/
def energy (g : E) := RowVariation.energy K.carrier g

variable [CompleteSpace E]

/-! ## Projection and its polar residual -/

private theorem split (g : E) :
    ∃ p ∈ K, ⟪g-p,p⟫ = 0 ∧ ∀ x ∈ K, ⟪g-p,x⟫ ≤ 0 :=
  RowVariation.split_cone K.zero_mem K.closed K.convex K.double_mem g

/-- Hilbert projection onto the cone. -/
def proj (g : E) := (K.split g).choose

theorem proj_mem (g : E) : K.proj g ∈ K := (K.split g).choose_spec.1

theorem proj_orthogonal (g : E) : ⟪g-K.proj g,K.proj g⟫ = 0 :=
  (K.split g).choose_spec.2.1

theorem proj_polar (g : E) (x : E) (hx : x ∈ K) : ⟪g-K.proj g,x⟫ ≤ 0 :=
  (K.split g).choose_spec.2.2 x hx

theorem inner_proj (g : E) : ⟪g,K.proj g⟫ = ‖K.proj g‖^2 := by
  have h := K.proj_orthogonal g
  rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h

omit [CompleteSpace E] in
private theorem gap {g p : E} (hp : ∀ x ∈ K, ⟪g-p,x⟫ ≤ 0) {x : E} (hx : x ∈ K) :
    2*⟪g,x⟫ - ‖x‖^2 + ‖x-p‖^2 ≤ ‖p‖^2 := by
  have h := hp x hx
  rw [inner_sub_left] at h
  rw [norm_sub_sq_real, real_inner_comm p x]
  linarith

theorem proj_eq {g p : E} (hm : p ∈ K) (ho : ⟪g-p,p⟫ = 0)
    (hp : ∀ x ∈ K, ⟪g-p,x⟫ ≤ 0) : K.proj g = p := by
  have h := K.gap hp (K.proj_mem g)
  have k := K.gap (K.proj_polar g) hm
  rw [K.inner_proj] at h
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at ho
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (K.proj g-p), sq_nonneg ‖p-K.proj g‖]

theorem proj_smul (g : E) {r : ℝ} (hr : 0 ≤ r) : K.proj (r • g) = r • K.proj g := by
  refine K.proj_eq (K.smul_mem _ (K.proj_mem _) r hr) ?_ ?_
  · rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, K.proj_orthogonal,
      mul_zero, mul_zero]
  · intro x hx
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr (K.proj_polar _ _ hx)

@[simp] theorem proj_zero : K.proj 0 = 0 := by simpa using K.proj_smul 0 (le_refl (0:ℝ))

theorem proj_lipschitz : LipschitzWith 1 K.proj := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h : ‖K.proj x - K.proj y‖ ^ 2 ≤ ⟪x-y,K.proj x - K.proj y⟫ := by
    have hx := K.proj_polar x _ (K.proj_mem y)
    have hy := K.proj_polar y _ (K.proj_mem x)
    rw [inner_sub_left] at hx
    rw [inner_sub_left, real_inner_comm (K.proj x) (K.proj y)] at hy
    rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right,
      K.inner_proj, K.inner_proj]
    linarith
  have h' := h.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  nlinarith [norm_nonneg (x-y), norm_nonneg (K.proj x - K.proj y)]

theorem continuous_proj : Continuous K.proj := K.proj_lipschitz.continuous

theorem proj_norm_le (g : E) : ‖K.proj g‖ ≤ ‖g‖ := by
  simpa using K.proj_lipschitz.dist_le_mul g 0

theorem energy_eq (g : E) : K.energy g = ‖K.proj g‖^2 := by
  unfold energy RowVariation.energy
  apply IsGreatest.csSup_eq
  refine ⟨⟨K.proj g, K.proj_mem g, ?_⟩, ?_⟩
  · rw [K.inner_proj]; ring
  · rintro _ ⟨x,hx,rfl⟩
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (K.gap (K.proj_polar g) hx)

theorem energy_nonneg (g : E) : 0 ≤ K.energy g := by rw [energy_eq]; positivity

theorem energy_le (g : E) : K.energy g ≤ ‖g‖^2 := by
  rw [energy_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (K.proj_norm_le g) _

theorem continuous_energy : Continuous K.energy := by
  rw [show K.energy = _ from funext K.energy_eq]
  exact K.continuous_proj.norm.pow 2

theorem energy_smul (g : E) {r : ℝ} (hr : 0 ≤ r) : K.energy (r • g) = r^2 * K.energy g := by
  rw [energy_eq, proj_smul K g hr, norm_smul, Real.norm_of_nonneg hr, mul_pow, energy_eq]

theorem energy_cut (g a : E) : (K.cut a).energy g = ⨅ t : ℝ, K.energy (g + t • a) :=
  RowVariation.energy_inter K.zero_mem K.closed K.convex K.double_mem g a

/-- Density factor times the positive part of the pairing for one sign. -/
def ray (c : ℝ) (g a : E) (t : ℝ) :=
  Real.exp (-c * K.energy (g - t • a)) * max ⟪a,K.proj (g - t • a)⟫ 0

theorem proj_eq_zero_iff (g : E) : K.proj g = 0 ↔ ∀ x ∈ K, ⟪g,x⟫ ≤ 0 := by
  constructor
  · intro h x hx
    simpa only [h, sub_zero] using K.proj_polar g x hx
  · intro h
    exact K.proj_eq K.zero_mem (inner_zero_right _) (by simpa using h)

theorem proj_norm_sq (g : E) : ‖K.proj g‖^2 = K.energy g := (K.energy_eq g).symm

/-! ## Differential of the squared projection norm -/

theorem energy_error (g h : E) :
    K.energy (g+h) - K.energy g - 2 * ⟪K.proj g,h⟫ ∈ Icc 0 (‖h‖^2) := by
  have hlo := K.gap (K.proj_polar (g+h)) (K.proj_mem g)
  rw [inner_add_left, K.inner_proj, real_inner_comm (K.proj g) h] at hlo
  have hhi := K.gap (K.proj_polar g) (K.proj_mem (g+h))
  have he := K.inner_proj (g+h)
  rw [inner_add_left, real_inner_comm (K.proj (g+h)) h] at he
  have hs := sq_nonneg ‖K.proj (g+h) - K.proj g - h‖
  rw [norm_sub_sq_real _ h, inner_sub_left] at hs
  rw [energy_eq, energy_eq]
  constructor <;> linarith [sq_nonneg ‖K.proj g - K.proj (g+h)‖]

theorem energy_hasFDeriv (g : E) :
    HasFDerivAt K.energy ((2:ℝ) • innerSL ℝ (K.proj g)) g := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have he := K.energy_error g h
  change ‖K.energy (g+h) - K.energy g - 2 * ⟪K.proj g,h⟫‖ ≤ _
  rw [Real.norm_of_nonneg he.1]
  exact he.2.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))

theorem energy_deriv (g a : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => K.energy (g+s • a)) (2 * ⟪a,K.proj (g+t • a)⟫) t := by
  have h : HasDerivAt (fun s : ℝ => g + s • a) a t := by
    simpa using ((hasDerivAt_id' t).smul_const a).const_add g
  rw [real_inner_comm]
  exact (K.energy_hasFDeriv _).comp_hasDerivAt t h

theorem energy_tangent (g a : E) (x y : ℝ) :
    2 * ⟪a,K.proj (g+x • a)⟫ * (y-x) ≤ K.energy (g+y • a) - K.energy (g+x • a) := by
  have h := (K.energy_error (g+x • a) ((y-x) • a)).1
  rw [add_assoc, ← add_smul, add_sub_cancel, real_inner_smul_right, real_inner_comm] at h
  linarith

/-! ## Unbounded rays and exponential tests -/

theorem continuous_ray (c : ℝ) (g a : E) : Continuous (K.ray c g a) := by
  have h := K.continuous_energy
  have h' := K.continuous_proj
  unfold ray
  fun_prop

theorem ray_nonneg (c : ℝ) (g a : E) (t : ℝ) : 0 ≤ K.ray c g a t :=
  mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

private def primitive (c x : ℝ) := if c = 0 then x/2 else -Real.exp (-c*x)/(2*c)

private theorem primitive_deriv (c x : ℝ) :
    HasDerivAt (primitive c) (Real.exp (-c*x)/2) x := by
  unfold primitive
  by_cases hc : c = 0
  · simp only [hc, ite_true, neg_zero, zero_mul, Real.exp_zero]
    exact (hasDerivAt_id' x).div_const _
  · simp only [ite_eq_right hc]
    convert (((hasDerivAt_id' x).const_mul (-c)).exp.neg.div_const (2*c)) using 1
    field_simp

private theorem primitive_loss (c : ℝ) (g a : E) :
    Tendsto (fun T => (∫ t in (0:ℝ)..T, K.ray c g (-a) t) +
      (∫ t in (0:ℝ)..T, K.ray c g a t)) atTop
      (𝓝 (primitive c (K.energy g) - primitive c ((K.cut a).energy g))) := by
  have hb : BddBelow (Set.range fun t : ℝ => K.energy (g+t • a)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact K.energy_nonneg _
  have h := RowVariation.integral_loss (K.energy_deriv g a) (K.energy_tangent g a)
    hb (primitive_deriv c) (by fun_prop)
  have hm (x y : ℝ) : max (2*x) 0 * (y/2) = y * max x 0 := by
    rw [show max (2*x) 0 = 2 * max x 0 by rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]]
    ring
  rw [energy_cut]
  simpa only [RowVariation.descending, ray, smul_eq_mul, neg_neg, ← mul_neg, hm,
    zero_smul, add_zero, inner_neg_left, smul_neg, neg_smul, sub_eq_add_neg] using h

theorem ray_integrable (c : ℝ) (g a : E) : IntegrableOn (K.ray c g a) (Ioi 0) := by
  let B := primitive c (K.energy g) - primitive c ((K.cut a).energy g) + 1
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := id) (l := atTop)
    B 0 (fun t => (K.continuous_ray c g a).integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id ?_
  have h := (K.primitive_loss c g a).eventually (gt_mem_nhds
    (show primitive c (K.energy g) - primitive c ((K.cut a).energy g) < B by
      unfold B; linarith))
  filter_upwards [eventually_ge_atTop (0:ℝ), h] with t ht hb
  simp_rw [Real.norm_of_nonneg (K.ray_nonneg c g a _)]
  have hn : 0 ≤ ∫ s in (0:ℝ)..t, K.ray c g (-a) s := by
    rw [intervalIntegral.integral_of_le ht]
    exact integral_nonneg (K.ray_nonneg _ _ _)
  exact (le_add_of_nonneg_left hn).trans hb.le

/-- Exact exponential loss including both orientations and no transversality
hypothesis. The integrals exist for every real parameter c.
Paper: Successive sections, Section 1, before translating the probe in (3). -/
theorem loss_integral (c : ℝ) (g a : E) :
    Real.exp (-c * (K.cut a).energy g) - Real.exp (-c * K.energy g) =
      2*c*((∫ t in Ioi (0:ℝ), K.ray c g a t) + ∫ t in Ioi (0:ℝ), K.ray c g (-a) t) := by
  have ht (b : E) := intervalIntegral_tendsto_integral_Ioi (b := id) (l := atTop)
    0 (K.ray_integrable c g b) tendsto_id
  have he := tendsto_nhds_unique (K.primitive_loss c g a) ((ht (-a)).add (ht a))
  rw [add_comm (∫ t in Ioi (0:ℝ), K.ray c g a t), ← he]
  by_cases hc : c = 0
  · simp [hc]
  · simp only [primitive, ite_eq_right hc]
    field_simp
    ring

end SectionCone
end EllipsoidFitting.CriticalCLT
