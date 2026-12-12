import roadmap.ellipsoid_clt_pilot
import roadmap.gaussian_poincare

/-!
# Differential of the pilot projection energy

The variational formula can use the full Gaussian array in place of its
symmetrization because every feasible matrix is symmetric. In Euclidean
coordinates the maximizing point is the projection onto a closed convex
cone. Its variational inequality gives a quadratic error bound for the
energy and shows that the gradient is twice this projection.
-/

noncomputable section

open Matrix RealInnerProductSpace

namespace EllipsoidFitting.CriticalCLT

variable {d m : ℕ}

/-- Pilot energy as a function of the independent Gaussian entries. -/
def arrayEnergy (v : Fin m → Fin d → ℝ) (g : Fin d → Fin d → ℝ) : ℝ :=
  pilotEnergy v (canonicalGaussian g)

namespace PilotProjection

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

private def coords (d : ℕ) : (Fin d → Fin d → ℝ) →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => WithLp.toLp 2 (fun ij => g ij.1 ij.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def mat (d : ℕ) : E d →L[ℝ] Mat d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Matrix.of fun i j => x (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem inner_eq_frob (x y : E d) :
    ⟪x, y⟫ = frobInner (mat d x) (mat d y) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, frobInner_eq_sum]
  change (∑ i, ∑ j, y (i,j) * x (i,j)) = ∑ i, ∑ j, x (i,j) * y (i,j)
  simp only [mul_comm]

private theorem symm_probe (g : Fin d → Fin d → ℝ) (X : Mat d) (h : X.PosSemidef) :
    frobInner (canonicalGaussian g) X = frobInner (Matrix.of g) X := by
  have ht : frobInner (Matrix.of g)ᵀ X = frobInner (Matrix.of g) X := by
    rw [frobInner, frobInner, transpose_transpose, ← Matrix.trace_transpose (Matrix.of g * X),
      transpose_mul, h.isHermitian.isSymm.eq, Matrix.trace_mul_comm]
  rw [canonicalGaussian, frobInner_smul_left, frobInner_add_left, ht]
  ring

variable (v : Fin m → Fin d → ℝ)

private def cone : Set (E d) :=
  {x | InSectionCone v (m - lastBlockSize d) (mat d x)}

private theorem closed_cone : IsClosed (cone v) := by
  simp only [cone, InSectionCone, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_setOfPred_posSemidef.preimage (mat d).continuous).inter
    ((isClosed_setOfPred_posSemidef.preimage (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ (by fun_prop)))
  exact continuous_const.dotProduct ((mat d).continuous.matrix_mulVec continuous_const)

private theorem zero_mem : 0 ∈ cone v := by
  simp [cone, InSectionCone, PosSemidef.zero]

private theorem add_mem {x y : E d} (hx : x ∈ cone v) (hy : y ∈ cone v) :
    x + y ∈ cone v := by
  simp only [cone, Set.mem_ofPred, InSectionCone, map_add] at *
  refine ⟨hx.1.add hy.1, ?_, fun i hi => ?_⟩
  · rw [Matrix.trace_add, mul_add, add_smul, smul_add, add_sub_add_comm]
    exact hx.2.1.add hy.2.1
  · rw [add_mulVec, dotProduct_add, hx.2.2 i hi, hy.2.2 i hi, Matrix.trace_add, mul_add]

private theorem smul_mem {x : E d} (hx : x ∈ cone v) {a : ℝ} (ha : 0 ≤ a) :
    a • x ∈ cone v := by
  simp only [cone, Set.mem_ofPred, InSectionCone, map_smul] at *
  refine ⟨hx.1.smul ha, ?_, fun i hi => ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, mul_left_comm, ← smul_smul,
      smul_comm (d : ℝ) a, ← smul_sub]
    exact hx.2.1.smul ha
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hx.2.2 i hi, Matrix.trace_smul,
      smul_eq_mul, mul_left_comm]

private theorem convex_cone : Convex ℝ (cone v) :=
  fun _ hx _ hy _ _ ha hb _ => add_mem v (smul_mem v hx ha) (smul_mem v hy hb)

private theorem exists_proj (u : E d) :
    ∃ p ∈ cone v, ∀ z ∈ cone v, ⟪u - p, z - p⟫ ≤ 0 := by
  obtain ⟨p, hp, he⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, zero_mem v⟩
    (closed_cone v).isComplete (convex_cone v) u
  exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero (convex_cone v) hp).mp he⟩

private def proj (u : E d) := (exists_proj v u).choose

private theorem proj_mem (u : E d) : proj v u ∈ cone v := (exists_proj v u).choose_spec.1

private theorem proj_le (u : E d) {z : E d} (hz : z ∈ cone v) :
    ⟪u - proj v u, z - proj v u⟫ ≤ 0 :=
  (exists_proj v u).choose_spec.2 z hz

private theorem proj_inner (u : E d) : ⟪u, proj v u⟫ = ‖proj v u‖ ^ 2 := by
  have h₁ := proj_le v u (zero_mem v)
  have h₂ := proj_le v u (add_mem v (proj_mem v u) (proj_mem v u))
  rw [zero_sub, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at h₁
  rw [add_sub_cancel_right, inner_sub_left, real_inner_self_eq_norm_sq] at h₂
  linarith

private theorem proj_continuous : Continuous (proj v) := by
  suffices LipschitzWith 1 (proj v) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hx := proj_le v x (proj_mem v y)
  have hy := proj_le v y (proj_mem v x)
  rw [← neg_sub (proj v x) (proj v y), inner_neg_right, inner_sub_left] at hx
  rw [inner_sub_left] at hy
  have h : ‖proj v x - proj v y‖ ^ 2 ≤ ⟪x - y, proj v x - proj v y⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left]
    linarith
  have h' := h.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  nlinarith [norm_nonneg (x - y), norm_nonneg (proj v x - proj v y)]

private def energy (u : E d) : ℝ := ‖proj v u‖ ^ 2

private theorem gap (u : E d) {z : E d} (hz : z ∈ cone v) :
    2 * ⟪u,z⟫ - ‖z‖ ^ 2 + ‖z - proj v u‖ ^ 2 ≤ energy v u := by
  have h := proj_le v u hz
  rw [inner_sub_left, inner_sub_right, inner_sub_right, proj_inner,
    real_inner_self_eq_norm_sq, real_inner_comm z (proj v u)] at h
  rw [energy, norm_sub_sq_real]
  linarith

private theorem attained (u : E d) : 2 * ⟪u,proj v u⟫ - ‖proj v u‖ ^ 2 = energy v u := by
  rw [proj_inner, energy]
  ring

private theorem energy_eq (g : Fin d → Fin d → ℝ) : arrayEnergy v g = energy v (coords d g) := by
  let u := coords d g
  have hval (z : E d) (hz : z ∈ cone v) :
      2 * frobInner (canonicalGaussian g) (mat d z) - frobInner (mat d z) (mat d z) =
        2 * ⟪u,z⟫ - ‖z‖ ^ 2 := by
    rw [symm_probe g _ hz.1, ← real_inner_self_eq_norm_sq, inner_eq_frob, inner_eq_frob]
    rfl
  unfold arrayEnergy pilotEnergy prefixEnergy
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨mat d (proj v u), proj_mem v u,
      ((hval _ (proj_mem v u)).trans (attained v u)).symm⟩
  · rintro q ⟨X, hX, rfl⟩
    let z := coords d (fun i j => X i j)
    have hz : z ∈ cone v := hX
    exact (hval z hz).trans_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (gap v u hz))

private theorem energy_error (u h : E d) :
    ‖energy v (u + h) - energy v u - 2 * ⟪proj v u, h⟫‖ ≤ ‖h‖ ^ 2 := by
  have hlo := gap v (u + h) (proj_mem v u)
  rw [inner_add_left, real_inner_comm (proj v u) h] at hlo
  have hhi := gap v u (proj_mem v (u + h))
  have he := attained v (u + h)
  rw [inner_add_left, real_inner_comm (proj v (u+h)) h] at he
  have hs := sq_nonneg ‖proj v (u + h) - proj v u - h‖
  rw [norm_sub_sq_real _ h, inner_sub_left] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · linarith
  · linarith [attained v u, sq_nonneg ‖proj v u - proj v (u + h)‖]

private theorem hasFDeriv (u : E d) :
    HasFDerivAt (energy v) ((2 : ℝ) • innerSL ℝ (proj v u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  exact (energy_error v u h).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))

private theorem energy_contDiff : ContDiff ℝ 1 (energy v) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u => (hasFDeriv v u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (energy v) = fun u => (2 : ℝ) • innerSL ℝ (proj v u)
    from funext fun u => (hasFDeriv v u).fderiv]
  exact (continuous_const (y := (2 : ℝ))).smul ((innerSL ℝ).continuous.comp (proj_continuous v))

private theorem inner_basis (z : E d) (i j : Fin d) :
    ⟪z, coords d (Pi.single i (Pi.single j (1 : ℝ)))⟫ = z (i,j) := by
  rw [inner_eq_frob, frobInner_eq_sum]
  change ∑ k, ∑ l, z (k,l) * (Pi.single i (Pi.single j (1 : ℝ)) : Fin d → Fin d → ℝ) k l = _
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

private theorem square_sum (z : E d) : (∑ i, ∑ j, (2 * z (i,j)) ^ 2) = 4 * ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_frob, frobInner_eq_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (2 * z (i,j)) ^ 2 = 4 * (z (i,j) * z (i,j))
  ring

end PilotProjection

open PilotProjection

/-- Squared projection length is continuously differentiable in the full raw array. -/
theorem arrayEnergy_contDiff (v : Fin m → Fin d → ℝ) : ContDiff ℝ 1 (arrayEnergy v) := by
  rw [show arrayEnergy v = energy v ∘ coords d from funext (energy_eq v)]
  exact (energy_contDiff v).comp (coords d).contDiff

/-- Each partial derivative is twice the matching entry of the projection. -/
theorem arrayEnergy_gradient (v : Fin m → Fin d → ℝ) (g : Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, (fderiv ℝ (arrayEnergy v) g (Pi.single i (Pi.single j (1:ℝ))))^2) ≤
      4 * arrayEnergy v g := by
  let z := proj v (coords d g)
  have hF := (hasFDeriv v (coords d g)).comp g (coords d).hasFDerivAt
  have he (i j : Fin d) :
      fderiv ℝ (arrayEnergy v) g (Pi.single i (Pi.single j (1:ℝ))) = 2 * z (i,j) := by
    rw [show arrayEnergy v = energy v ∘ coords d from funext (energy_eq v), hF.fderiv]
    exact congrArg (fun r : ℝ => 2 * r) (inner_basis z i j)
  simp_rw [he]
  rw [square_sum, energy_eq]
  exact le_rfl

end EllipsoidFitting.CriticalCLT
