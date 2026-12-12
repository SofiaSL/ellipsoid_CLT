import linalg.duality

/-! # The alternative for centered ellipsoid fitting

For a fixed sample, the cone of quadratic values from positive semidefinite
matrices is closed. Write a quadratic form as a squared norm. The possible
tuples of linear images of the sampled vectors form a closed subspace, and
taking the squared norm in each coordinate is a proper map. Separation of the
all-ones vector from this cone gives the dual weights for every infeasible
sample. The sample may be linearly dependent or contained in a proper subspace.
-/

open Matrix Filter Topology
open scoped BigOperators Classical

namespace EllipsoidFitting

private noncomputable def sampleImages {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    Mat d →ₗ[ℝ] (Fin m → EuclideanSpace ℝ (Fin d)) where
  toFun A i := WithLp.toLp 2 (A *ᵥ v i)
  map_add' A B := by
    ext i j
    simp [Matrix.add_mulVec]
  map_smul' a A := by
    ext i j
    simp [Matrix.smul_mulVec]

private theorem image_norm_sq {d m : ℕ} (v : Fin m → Fin d → ℝ) (A : Mat d) (i : Fin m) :
    ‖sampleImages v A i‖^2 = constraintMap v (Aᵀ*A) i := by
  rw [EuclideanSpace.real_norm_sq_eq, constraintMap_apply, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [sampleImages, dotProduct, pow_two]

/-- For any fixed sample, including one contained in a proper subspace, the
vectors of values attained by positive semidefinite quadratic forms form a closed set. -/
theorem isClosed_quadratic_values {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    IsClosed (constraintMap v '' {A : Mat d | A.PosSemidef}) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g := fun (p : Fin m → E) i => ‖p i‖^2
  have hg : IsProperMap g := by
    apply IsProperMap.pi_map (f := fun (_ : Fin m) (x : E) => ‖x‖^2)
    intro i
    have hnorm : IsProperMap (fun x : E => ‖x‖) := by
      have heq : (fun x : E => ‖x‖) = dist (0 : E) := funext fun x => (dist_zero_left x).symm
      rw [heq]
      exact isProperMap_dist _
    have hsq : IsProperMap (fun t : ℝ => t^2) := by
      have heq : (fun t : ℝ => t^2) = (Polynomial.X^2 : Polynomial ℝ).eval := by
        funext t
        simp only [Polynomial.eval_pow,Polynomial.eval_X]
      rw [heq]
      exact Polynomial.isProperMap_eval _ (by rw [Polynomial.degree_X_pow]; norm_num)
    exact hsq.comp hnorm
  have he : constraintMap v '' {A : Mat d | A.PosSemidef} =
      g '' (LinearMap.range (sampleImages v) : Set (Fin m → E)) := by
    ext b
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      open scoped MatrixOrder in
      obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
      refine ⟨sampleImages v A,⟨A,rfl⟩,?_⟩
      funext i
      simpa [g,hA,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using image_norm_sq v A i
    · rintro ⟨p,⟨A,rfl⟩,rfl⟩
      refine ⟨Aᵀ*A,?_,funext fun i => (image_norm_sq v A i).symm⟩
      change (Aᵀ*A).PosSemidef
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  rw [he]
  exact hg.isClosedMap _ (LinearMap.range (sampleImages v)).closed_of_finiteDimensional

/-- Exactly one of the primal fitting condition and the strict dual
separation condition holds, for every finite real sample. -/
theorem not_hasEllipsoidFit_iff_exists_separating_weights {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    ¬ HasEllipsoidFit v ↔ ∃ y : Fin m → ℝ, (liftMap v y).PosSemidef ∧ ∑ i, y i < 0 := by
  classical
  refine ⟨?_,fun ⟨y,hy,hs⟩ => not_hasEllipsoidFit_of_certificate v y hy hs⟩
  intro hno
  let C := constraintMap v '' {Q : Mat d | Q.PosSemidef}
  have hcv : Convex ℝ C := by
    rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ a b ha hb _
    exact ⟨a • A + b • B,(hA.smul ha).add (hB.smul hb),by simp⟩
  have hn : (1 : Fin m → ℝ) ∉ C := by
    rintro ⟨Q,hQ,h⟩
    exact hno ⟨Q,hQ,fun i => congrFun h i⟩
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed hcv (isClosed_quadratic_values v) hn
  have hu0 : u < 0 := by
    simpa using hf 0 ⟨0,Matrix.PosSemidef.zero,by simp⟩
  have hnon (Q : Mat d) (hQ : Q.PosSemidef) : 0 ≤ f (constraintMap v Q) := by
    by_contra! hn
    let a := (u-1) / f (constraintMap v Q)
    have ha : 0 ≤ a := div_nonneg_of_nonpos (by linarith) hn.le
    have h := hf (a • constraintMap v Q) ⟨a • Q,hQ.smul ha,by simp⟩
    rw [map_smul, smul_eq_mul] at h
    dsimp only [a] at h
    rw [div_mul_cancel₀ _ hn.ne] at h
    linarith
  let y := fun i : Fin m => f (Pi.single i 1)
  have hy (b : Fin m → ℝ) : f b = y ⬝ᵥ b := by
    have hb : b = ∑ i, b i • Pi.single i (1 : ℝ) := by ext i; simp [Pi.single_apply]
    calc f b = f (∑ i, b i • Pi.single i (1 : ℝ)) := congrArg f hb
         _ = y ⬝ᵥ b := by simp [map_sum, dotProduct, y,mul_comm]
  refine ⟨y,posSemidef_iff_real.mpr ⟨?_,?_⟩,?_⟩
  · ext i j
    simp [liftMap_apply, Matrix.sum_apply, transpose_apply, vecMulVec_apply, mul_comm]
  · intro x
    have hx : (vecMulVec x x).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star x
    have h := hnon _ hx
    rw [hy, ← frobInner_liftMap_left] at h
    have hquad (A : Mat d) : frobInner A (vecMulVec x x) = x ⬝ᵥ (A *ᵥ x) := by
      simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rwa [hquad] at h
  · rw [hy] at hu
    simpa [dotProduct] using hu.trans hu0


/-- With any solution of the interpolation equations, infeasibility is
equivalent to strict separation by a positive semidefinite matrix in the
span of the sample outer products.

Paper: the dual characterization in the refutation SDP. -/
theorem not_hasEllipsoidFit_iff_exists_separating_matrix {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (X₀ : Mat d) (hX₀ : constraintMap v X₀ = 1) :
    ¬ HasEllipsoidFit v ↔ ∃ Y : Mat d, Y ∈ rankOneSpan v ∧ Y.PosSemidef ∧ frobInner Y X₀ < 0 := by
  constructor
  · intro h
    obtain ⟨y,hy,hs⟩ := (not_hasEllipsoidFit_iff_exists_separating_weights v).mp h
    exact ⟨liftMap v y,(mem_rankOneSpan_iff v).mpr ⟨y,rfl⟩,hy,
      (frobInner_liftMap_of_constraint v hX₀ y).trans_lt hs⟩
  · rintro ⟨Y,hY,hP,hF⟩
    exact not_hasEllipsoidFit_of_dual v Y X₀ hY hP hX₀ hF

end EllipsoidFitting
