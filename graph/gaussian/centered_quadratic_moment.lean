import graph.projected.identity
import model.invariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import graph.product_gaussian_polynomial_ibp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.ConjExponents

/-!
# Centered quadratic moment

This module collects the following parts, each in its own section:

- `sample_orthogonal_invariance`: Orthogonal invariance of the actual variance-1/d Gaussian sample.
- `linear_square_lp`: Exact row-linear Gaussian law and the positive-square Lp estimate.
- `centered_quadratic_moment`: A dimension-free even moment bound for the actual centered quadratic form. The proof differentiates the original polynomial and uses scalar Gaussian integration by parts, finite Minkowski, and Holder.
-/

/-! ## `sample_orthogonal_invariance` -/

section

/-! Orthogonal invariance of the actual variance-1/d Gaussian sample.

The proof first transports the product variance-one law through Euclidean
space, then uses the existing exact normalized-sample scaling identity.
No lower bound on d, and no invertibility event, is needed for this law.
-/
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Classical ENNReal

namespace EllipsoidFitting.Graph.ProjectedIdentityRotation

variable {d m : ℕ}

/-- The Euclidean isometry given by the same concrete orthogonal matrix. -/
noncomputable def euclideanRotation (U : Rotation d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := fun x => WithLp.toLp 2 (rotatePoint U x.ofLp)
      invFun := fun x => WithLp.toLp 2 ((U : Mat d)ᵀ *ᵥ x.ofLp)
      left_inv := fun x => by
        apply (WithLp.ext_iff 2).mpr
        change (U : Mat d)ᵀ *ᵥ ((U : Mat d) *ᵥ x.ofLp) = x.ofLp
        rw [Matrix.mulVec_mulVec, rotation_transpose_mul, Matrix.one_mulVec]
      right_inv := fun x => by
        apply (WithLp.ext_iff 2).mpr
        change (U : Mat d) *ᵥ ((U : Mat d)ᵀ *ᵥ x.ofLp) = x.ofLp
        rw [Matrix.mulVec_mulVec, rotation_mul_transpose, Matrix.one_mulVec]
      map_add' := fun x y => by
        apply (WithLp.ext_iff 2).mpr
        exact Matrix.mulVec_add (U : Mat d) x.ofLp y.ofLp
      map_smul' := fun c x => by
        apply (WithLp.ext_iff 2).mpr
        exact Matrix.mulVec_smul (U : Mat d) c x.ofLp }
  norm_map' := fun x => by
    change ‖(WithLp.toLp 2 (rotatePoint U x.ofLp) : EuclideanSpace ℝ (Fin d))‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa only [dotProduct, pow_two] using rotatePoint_dotProduct U x.ofLp x.ofLp

@[simp] theorem euclideanRotation_toLp (U : Rotation d) (x : Fin d  →  ℝ) :
    euclideanRotation U (WithLp.toLp 2 x) = WithLp.toLp 2 (rotatePoint U x) := rfl

/-- Every Euclidean isometry has an actual orthogonal matrix in the original coordinates. -/
noncomputable def ofEuclideanIsometry
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Rotation d :=
  ⟨e.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, by
    apply (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr
    have h := Matrix.mem_unitaryGroup_iff.mp
      (e.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin d) ℝ)
        (EuclideanSpace.basisFun (Fin d) ℝ))
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h⟩

theorem rotatePoint_ofEuclideanIsometry
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin d  →  ℝ) :
    rotatePoint (ofEuclideanIsometry e) x = (e (WithLp.toLp 2 x)).ofLp := by
  have h := LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    e.toLinearEquiv.toLinearMap (WithLp.toLp 2 x)
  have hx :
      ⇑((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr (WithLp.toLp 2 x)) = x := by
    funext j
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [hx] at h
  have he : e.toLinearEquiv.toLinearMap (WithLp.toLp 2 x) = e (WithLp.toLp 2 x) := rfl
  rw [he] at h
  ext i
  simpa only [rotatePoint, ofEuclideanIsometry,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using congrFun h i

noncomputable def pointRotationMeasurableEquiv (U : Rotation d) :
    (Fin d  →  ℝ) ≃ᵐ (Fin d  →  ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin d  →  ℝ)).trans
    (euclideanRotation U).toHomeomorph.toMeasurableEquiv).trans
      (MeasurableEquiv.toLp 2 (Fin d  →  ℝ)).symm

@[simp] theorem pointRotationMeasurableEquiv_apply (U : Rotation d) (x : Fin d  →  ℝ) :
    pointRotationMeasurableEquiv U x = rotatePoint U x := rfl

theorem measurable_rotatePoint (U : Rotation d) : Measurable (rotatePoint U) :=
  (pointRotationMeasurableEquiv U).measurable

/-- First prove the variance-one law by the genuine Euclidean Gaussian theorem. -/
theorem standardPoint_map_rotate (U : Rotation d) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (rotatePoint U) =
      Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  apply MeasurableEquiv.map_measurableEquiv_injective (MeasurableEquiv.toLp 2 (Fin d  →  ℝ))
  change ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (rotatePoint U)).map
      (WithLp.toLp 2) =
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (WithLp.toLp 2)
  calc
    _ = ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (WithLp.toLp 2)).map
        (euclideanRotation U) := by
      rw [Measure.map_map (WithLp.measurable_toLp 2 (Fin d  →  ℝ))
        (measurable_rotatePoint U),
        Measure.map_map (euclideanRotation U).continuous.measurable
          (WithLp.measurable_toLp 2 (Fin d  →  ℝ))]
      rfl
    _ = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (euclideanRotation U) := by
      rw [ProbabilityTheory.map_pi_eq_stdGaussian]
    _ = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
      ProbabilityTheory.stdGaussian_map (euclideanRotation U)
    _ = _ := ProbabilityTheory.map_pi_eq_stdGaussian.symm

/-- The covariance is the literal d-inverse covariance of gaussianPoint. -/
theorem gaussianPoint_map_rotate (U : Rotation d) :
    (gaussianPoint d).map (rotatePoint U) = gaussianPoint d := by
  simp only [gaussianPoint_eq_map_smul]
  calc
    _ = ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (rotatePoint U)).map
        (fun x : Fin d  →  ℝ => (Real.sqrt d)⁻¹ • x) := by
      rw [Measure.map_map (measurable_rotatePoint U) (by fun_prop),
        Measure.map_map (by fun_prop) (measurable_rotatePoint U)]
      congr 1
      funext x
      exact Matrix.mulVec_smul (U : Mat d) (Real.sqrt d)⁻¹ x
    _ = _ := by rw [standardPoint_map_rotate]

theorem gaussianPoint_measurePreserving_rotate (U : Rotation d) :
    MeasurePreserving (rotatePoint U) (gaussianPoint d) (gaussianPoint d) :=
  ⟨measurable_rotatePoint U, gaussianPoint_map_rotate U⟩

noncomputable def sampleRotationMeasurableEquiv (U : Rotation d) :
    (Fin m  →  Fin d  →  ℝ) ≃ᵐ (Fin m  →  Fin d  →  ℝ) :=
  MeasurableEquiv.piCongrRight fun _ : Fin m => pointRotationMeasurableEquiv U

@[simp] theorem sampleRotationMeasurableEquiv_apply (U : Rotation d)
    (v : Fin m  →  Fin d  →  ℝ) :
    sampleRotationMeasurableEquiv U v = rotateSample U v := rfl

theorem gaussianSample_measurePreserving_rotate (U : Rotation d) :
    MeasurePreserving (rotateSample U) (gaussianSample d m) (gaussianSample d m) := by
  exact measurePreserving_pi (fun _ : Fin m => gaussianPoint d)
    (fun _ : Fin m => gaussianPoint d) (fun _ => gaussianPoint_measurePreserving_rotate U)

theorem gaussianSample_map_rotate (U : Rotation d) :
    (gaussianSample d m).map (rotateSample U) = gaussianSample d m :=
  (gaussianSample_measurePreserving_rotate U).map_eq

/-- No regularity or integrability premise on f is hidden in the equivalence change of variables. -/
theorem integral_rotateSample (U : Rotation d) (f : (Fin m  →  Fin d  →  ℝ)  →  ℝ) :
    (∫ v, f (rotateSample U v) ∂gaussianSample d m) =
      ∫ v, f v ∂gaussianSample d m := by
  have h : MeasurePreserving (sampleRotationMeasurableEquiv (m := m) U)
      (gaussianSample d m) (gaussianSample d m) :=
    gaussianSample_measurePreserving_rotate U
  exact h.integral_comp' f

theorem gaussianSample_preimage_rotate (U : Rotation d)
    (s : Set (Fin m  →  Fin d  →  ℝ)) :
    gaussianSample d m (rotateSample U ⁻¹' s) = gaussianSample d m s := by
  have h : MeasurePreserving (sampleRotationMeasurableEquiv (m := m) U)
      (gaussianSample d m) (gaussianSample d m) :=
    gaussianSample_measurePreserving_rotate U
  calc
    _ = ((gaussianSample d m).map (sampleRotationMeasurableEquiv U)) s :=
      (MeasurableEquiv.map_apply (sampleRotationMeasurableEquiv U) s).symm
    _ = _ := by rw [h.map_eq]

end EllipsoidFitting.Graph.ProjectedIdentityRotation

end

/-! ## `linear_square_lp` -/

section

/-! Exact row-linear Gaussian law and the positive-square Lp estimate. -/
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianQuadratic

variable {d : ℕ}

noncomputable def linearPolynomial (a : Fin d  →  ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i

theorem eval_linearPolynomial (a z : Fin d  →  ℝ) :
    MvPolynomial.eval z (linearPolynomial a) = a ⬝ᵥ z := by
  simp only [linearPolynomial, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct]

noncomputable def linearVariance (a : Fin d  →  ℝ) : ℝ≥0 := (a ⬝ᵥ a).toNNReal

theorem linearVariance_coe (a : Fin d  →  ℝ) : (linearVariance a : ℝ) = a ⬝ᵥ a := by
  apply Real.coe_toNNReal
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))

/-- The variance is exactly the sum of squares of the actual original row. -/
theorem linearGaussian_map (a : Fin d  →  ℝ) :
    (standardGaussian d).map (fun z => a ⬝ᵥ z) = gaussianReal 0 (linearVariance a) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ (WithLp.toLp 2 a)
  have hf : (fun z : Fin d  →  ℝ => a ⬝ᵥ z) = L ∘ WithLp.toLp 2 := by
    funext z
    change a ⬝ᵥ z = inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 z)
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hv : ‖L‖ ^ 2 = a ⬝ᵥ a := by
    dsimp only [L]
    rw [innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  rw [hf, ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 (Fin d  →  ℝ))]
  change ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (WithLp.toLp 2)).map L = _
  rw [ProbabilityTheory.map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal,
    ProbabilityTheory.integral_strongDual_stdGaussian,
    ProbabilityTheory.variance_dual_stdGaussian, hv]
  rfl

theorem integral_abs_linear_pow_even_le (a : Fin d  →  ℝ) (q : ℕ) :
    (∫ z, |a ⬝ᵥ z| ^ (2 * q) ∂standardGaussian d)  ≤ 
      (2 * (q : ℝ) * (a ⬝ᵥ a)) ^ q := by
  have he :
      (∫ z, |a ⬝ᵥ z| ^ (2 * q) ∂standardGaussian d) =
        (∏ i ∈ Finset.range q, (2 * i + 1 : ℝ)) * (a ⬝ᵥ a) ^ q := by
    calc
      _ = ∫ x : ℝ, |x| ^ (2 * q) ∂gaussianReal 0 (linearVariance a) := by
        rw [← linearGaussian_map a, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by
        simp_rw [pow_abs_two_mul]
        rw [integral_gaussian_pow_eq_moment, centeredGaussianMoment_even, linearVariance_coe]
  have hp : (∏ i ∈ Finset.range q, (2 * i + 1 : ℝ))  ≤  (2 * (q : ℝ)) ^ q := by
    calc
      _  ≤  ∏ _i ∈ Finset.range q, 2 * (q : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          positivity
        · intro i hi
          have h : 2 * i + 1  ≤  2 * q := by
            have hi' := Finset.mem_range.mp hi
            omega
          exact_mod_cast h
      _ = _ := by simp
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right hp (pow_nonneg
    (Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))) q)

theorem integral_linear_square (a : Fin d  →  ℝ) :
    (∫ z, (a ⬝ᵥ z) ^ 2 ∂standardGaussian d) = a ⬝ᵥ a := by
  calc
    _ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (linearVariance a) := by
      rw [← linearGaussian_map a, integral_map (by fun_prop) (by fun_prop)]
    _ = _ := by rw [gaussian_moment_two, linearVariance_coe]

theorem linear_square_memLp (a : Fin d  →  ℝ) (q : ℕ) :
    MemLp (fun z => (a ⬝ᵥ z) ^ 2) (q : ℝ≥0∞) (standardGaussian d) := by
  have heq : (fun z : Fin d → ℝ => MvPolynomial.eval z ((linearPolynomial a) ^ 2)) =
      (fun z => (a ⬝ᵥ z) ^ 2) := by
    funext z
    rw [MvPolynomial.eval_pow, eval_linearPolynomial]
  rw [← heq]
  exact memLp_polynomial_eval_nat ((linearPolynomial a) ^ 2) q

/-- A genuine moment bound, not a premise about the row distribution. -/
theorem lpNorm_linear_square_le (a : Fin d  →  ℝ) (q : ℕ) (hq : 0 < q) :
    lpNorm (fun z => (a ⬝ᵥ z) ^ 2) (q : ℝ≥0∞) (standardGaussian d)  ≤ 
      2 * (q : ℝ) * (a ⬝ᵥ a) := by
  have hm := (linear_square_memLp a q).aestronglyMeasurable
  have he :
      (∫ z : Fin d  →  ℝ, ‖(a ⬝ᵥ z) ^ 2‖ ^ ((q : ℝ≥0∞).toReal) ∂standardGaussian d) =
        ∫ z, |a ⬝ᵥ z| ^ (2 * q) ∂standardGaussian d := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, norm_pow, Real.norm_eq_abs, ← pow_mul]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hq.ne') (by simp) hm, he,
    ENNReal.toReal_natCast]
  have hM : 0  ≤  ∫ z, |a ⬝ᵥ z| ^ (2 * q) ∂standardGaussian d :=
    integral_nonneg (fun z => by positivity)
  calc
    _  ≤  ((2 * (q : ℝ) * (a ⬝ᵥ a)) ^ q) ^ ((q : ℝ)⁻¹) :=
      Real.rpow_le_rpow hM (integral_abs_linear_pow_even_le a q) (by positivity)
    _ = _ := Real.pow_rpow_inv_natCast (by
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i)))) hq.ne'

end EllipsoidFitting.Graph.GaussianQuadratic

end

/-! ## `centered_quadratic_moment` -/

section

/-! A dimension-free even moment bound for the actual centered quadratic form.
The proof differentiates the original polynomial and uses scalar Gaussian
integration by parts, finite Minkowski, and Holder. No spectral basis occurs.
-/
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianQuadratic

variable {d : ℕ}

def centeredQuadratic (A : Mat d) (z : Fin d  →  ℝ) : ℝ :=
  z ⬝ᵥ (A *ᵥ z) - A.trace

def squareGradient (A : Mat d) (z : Fin d  →  ℝ) : ℝ :=
  ∑ i, (A i ⬝ᵥ z) ^ 2

noncomputable def centeredQuadraticPolynomial (A : Mat d) : MvPolynomial (Fin d) ℝ :=
  (∑ i, MvPolynomial.X i * linearPolynomial (A i)) - MvPolynomial.C A.trace

noncomputable def squareGradientPolynomial (A : Mat d) : MvPolynomial (Fin d) ℝ :=
  ∑ i, linearPolynomial (A i) ^ 2

theorem eval_centeredQuadraticPolynomial (A : Mat d) (z : Fin d  →  ℝ) :
    MvPolynomial.eval z (centeredQuadraticPolynomial A) = centeredQuadratic A z := by
  simp only [centeredQuadraticPolynomial, map_sub, map_sum, map_mul, MvPolynomial.eval_X,
    eval_linearPolynomial, MvPolynomial.eval_C, centeredQuadratic, dotProduct, Matrix.mulVec]

theorem eval_squareGradientPolynomial (A : Mat d) (z : Fin d  →  ℝ) :
    MvPolynomial.eval z (squareGradientPolynomial A) = squareGradient A z := by
  simp only [squareGradientPolynomial, map_sum, map_pow, eval_linearPolynomial, squareGradient]

theorem squareGradient_nonneg (A : Mat d) (z : Fin d  →  ℝ) : 0  ≤  squareGradient A z :=
  Finset.sum_nonneg (fun _i _ => sq_nonneg _)

theorem memLp_centeredQuadratic_nat (A : Mat d) (n : ℕ) :
    MemLp (centeredQuadratic A) (n : ℝ≥0∞) (standardGaussian d) := by
  simpa only [eval_centeredQuadraticPolynomial] using
    memLp_polynomial_eval_nat (centeredQuadraticPolynomial A) n

theorem memLp_squareGradient_nat (A : Mat d) (n : ℕ) :
    MemLp (squareGradient A) (n : ℝ≥0∞) (standardGaussian d) := by
  simpa only [eval_squareGradientPolynomial] using
    memLp_polynomial_eval_nat (squareGradientPolynomial A) n

theorem integrable_centeredQuadratic_pow (A : Mat d) (n : ℕ) :
    Integrable (fun z => centeredQuadratic A z ^ n) (standardGaussian d) := by
  simpa only [map_pow, eval_centeredQuadraticPolynomial] using
    integrable_polynomial_eval ((centeredQuadraticPolynomial A) ^ n)

theorem pderiv_linearPolynomial (a : Fin d  →  ℝ) (i : Fin d) :
    MvPolynomial.pderiv i (linearPolynomial a) = MvPolynomial.C (a i) := by
  simp [linearPolynomial , MvPolynomial.pderiv_X, Pi.single_apply]

theorem pderiv_centeredQuadraticPolynomial (A : Mat d) (hA : A.IsSymm) (i : Fin d) :
    MvPolynomial.pderiv i (centeredQuadraticPolynomial A) =
      MvPolynomial.C 2 * linearPolynomial (A i) := by
  rw [centeredQuadraticPolynomial, map_sub, map_sum, MvPolynomial.pderiv_C, sub_zero]
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, pderiv_linearPolynomial,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
  have hs : (∑ j : Fin d, if j = i then linearPolynomial (A j) else 0) =
      linearPolynomial (A i) := by simp
  rw [hs]
  have ht : (∑ j : Fin d, MvPolynomial.X j * MvPolynomial.C (A j i)) =
      linearPolynomial (A i) := by
    unfold linearPolynomial
    apply Finset.sum_congr rfl
    intro j hj
    rw [hA.apply i j]
    ring
  rw [ht]
  simp only [map_ofNat]
  ring

theorem lpNorm_squareGradient_le (A : Mat d) (q : ℕ) (hq : 0 < q) :
    lpNorm (squareGradient A) (q : ℝ≥0∞) (standardGaussian d)  ≤ 
      2 * (q : ℝ) * frobInner A A := by
  have he : squareGradient A = ∑ i : Fin d, (fun z : Fin d  →  ℝ => (A i ⬝ᵥ z) ^ 2) := by
    funext z
    simp only [squareGradient, Finset.sum_apply]
  rw [he]
  calc
    _  ≤  ∑ i : Fin d, lpNorm (fun z => (A i ⬝ᵥ z) ^ 2) (q : ℝ≥0∞) (standardGaussian d) :=
      lpNorm_sum_le (fun i _ => linear_square_memLp (A i) q) (by exact_mod_cast hq)
    _  ≤  ∑ i : Fin d, 2 * (q : ℝ) * (A i ⬝ᵥ A i) :=
      Finset.sum_le_sum (fun i _ => lpNorm_linear_square_le (A i) q hq)
    _ = _ := by simp only [frobInner_eq_sum, dotProduct, Finset.mul_sum]

theorem integral_squareGradient (A : Mat d) :
    (∫ z, squareGradient A z ∂standardGaussian d) = frobInner A A := by
  change (∫ z : Fin d → ℝ, ∑ i : Fin d, (A i ⬝ᵥ z) ^ 2 ∂standardGaussian d) = _
  rw [integral_finsetSum Finset.univ (fun i _ => (linear_square_memLp (A i) 1).integrable (by norm_num))]
  calc
    _ = ∑ i : Fin d, A i ⬝ᵥ A i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact integral_linear_square (A i)
    _ = _ := by simp only [frobInner_eq_sum, dotProduct]

/-- The exact IBP recurrence uses the same original symmetric matrix. -/
theorem centeredQuadratic_moment_recurrence (A : Mat d) (hA : A.IsSymm) (n : ℕ) :
    (∫ z, centeredQuadratic A z ^ (2 * (n + 1)) ∂standardGaussian d) =
      (2 * (2 * (n : ℝ) + 1)) *
        ∫ z, centeredQuadratic A z ^ (2 * n) * squareGradient A z ∂standardGaussian d := by
  let Q := centeredQuadraticPolynomial A
  have hQ : ∀ z, MvPolynomial.eval z Q = centeredQuadratic A z :=
    eval_centeredQuadraticPolynomial A
  have hterm (i : Fin d) :
      (∫ z, z i * (A i ⬝ᵥ z) * centeredQuadratic A z ^ (2 * n + 1) ∂standardGaussian d) =
        A i i * (∫ z, centeredQuadratic A z ^ (2 * n + 1) ∂standardGaussian d) +
          (2 * (2 * (n : ℝ) + 1)) *
            ∫ z, (A i ⬝ᵥ z) ^ 2 * centeredQuadratic A z ^ (2 * n) ∂standardGaussian d := by
    have hd : MvPolynomial.pderiv i (linearPolynomial (A i) * Q ^ (2 * n + 1)) =
        MvPolynomial.C (A i i) * Q ^ (2 * n + 1) +
          MvPolynomial.C (2 * (2 * (n : ℝ) + 1)) *
            (linearPolynomial (A i) ^ 2 * Q ^ (2 * n)) := by
      rw [MvPolynomial.pderiv_mul, pderiv_linearPolynomial, MvPolynomial.pderiv_pow,
        show 2 * n + 1 - 1 = 2 * n by omega]
      dsimp only [Q]
      rw [pderiv_centeredQuadraticPolynomial A hA]
      push_cast
      simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
      ring
    have h := integral_coordinate_mul_eval i (linearPolynomial (A i) * Q ^ (2 * n + 1))
    rw [hd] at h
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      MvPolynomial.eval_C, eval_linearPolynomial, hQ] at h
    have hi : Integrable (fun z => (A i ⬝ᵥ z) ^ 2 * centeredQuadratic A z ^ (2 * n))
        (standardGaussian d) := by
      apply (integrable_polynomial_eval (linearPolynomial (A i) ^ 2 * Q ^ (2 * n))).congr
      exact ae_of_all _ fun z => by
        change MvPolynomial.eval z (linearPolynomial (A i) ^ 2 * Q ^ (2 * n)) =
          (A i ⬝ᵥ z) ^ 2 * centeredQuadratic A z ^ (2 * n)
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
          eval_linearPolynomial, hQ]
    rw [integral_add ((integrable_centeredQuadratic_pow A (2 * n + 1)).const_mul _)
        (hi.const_mul _), integral_const_mul, integral_const_mul] at h
    simpa only [mul_assoc] using h
  have hleft (z : Fin d  →  ℝ) :
      (∑ i : Fin d, z i * (A i ⬝ᵥ z) * centeredQuadratic A z ^ (2 * n + 1)) =
        centeredQuadratic A z ^ (2 * (n + 1)) +
          A.trace * centeredQuadratic A z ^ (2 * n + 1) := by
    rw [← Finset.sum_mul]
    change (z ⬝ᵥ (A *ᵥ z)) * centeredQuadratic A z ^ (2 * n + 1) = _
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
    dsimp only [centeredQuadratic]
    ring
  have hs := congrArg (fun f : Fin d  →  ℝ => ∑ i, f i) (funext hterm)
  have hi (i : Fin d) : Integrable
      (fun z => z i * (A i ⬝ᵥ z) * centeredQuadratic A z ^ (2 * n + 1))
      (standardGaussian d) := by
    apply (integrable_polynomial_eval
      (MvPolynomial.X i * linearPolynomial (A i) * Q ^ (2 * n + 1))).congr
    exact ae_of_all _ fun z => by
      change MvPolynomial.eval z
        (MvPolynomial.X i * linearPolynomial (A i) * Q ^ (2 * n + 1)) =
          z i * (A i ⬝ᵥ z) * centeredQuadratic A z ^ (2 * n + 1)
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_pow, eval_linearPolynomial, hQ]
  have hj (i : Fin d) : Integrable
      (fun z => (A i ⬝ᵥ z) ^ 2 * centeredQuadratic A z ^ (2 * n))
      (standardGaussian d) := by
    apply (integrable_polynomial_eval (linearPolynomial (A i) ^ 2 * Q ^ (2 * n))).congr
    exact ae_of_all _ fun z => by
      change MvPolynomial.eval z (linearPolynomial (A i) ^ 2 * Q ^ (2 * n)) =
        (A i ⬝ᵥ z) ^ 2 * centeredQuadratic A z ^ (2 * n)
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
        eval_linearPolynomial, hQ]
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)] at hs
  simp only [hleft] at hs
  rw [integral_add (integrable_centeredQuadratic_pow A (2 * (n + 1)))
      ((integrable_centeredQuadratic_pow A (2 * n + 1)).const_mul _), integral_const_mul] at hs
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.trace,
    Matrix.diag] at hs
  rw [← integral_finsetSum Finset.univ (fun i _ => hj i)] at hs
  have hw (z : Fin d  →  ℝ) :
      (∑ i : Fin d, (A i ⬝ᵥ z) ^ 2 * centeredQuadratic A z ^ (2 * n)) =
        centeredQuadratic A z ^ (2 * n) * squareGradient A z := by
    simp only [squareGradient, Finset.mul_sum, mul_comm]
  simp only [hw] at hs
  linarith

private theorem power_moment_cancel (q : ℕ) (hq : 0 < q) (M C : ℝ)
    (hM : 0  ≤  M) (hC : 0  ≤  C) (h : M  ≤  C * M ^ (1 - (q : ℝ)⁻¹)) :
    M  ≤  C ^ q := by
  by_cases hz : M = 0
  · rw [hz]
    exact pow_nonneg hC q
  have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
  have hd : 0 < M ^ (1 - (q : ℝ)⁻¹) := Real.rpow_pos_of_pos hp _
  have hb : M ^ ((q : ℝ)⁻¹)  ≤  C := by
    have hh := (div_le_iff₀ hd).mpr h
    have hquot : M / M ^ (1 - (q : ℝ)⁻¹) = M ^ ((q : ℝ)⁻¹) := by
      calc
        _ = M ^ (1 : ℝ) / M ^ (1 - (q : ℝ)⁻¹) :=
          congrArg (fun x : ℝ => x / M ^ (1 - (q : ℝ)⁻¹)) (Real.rpow_one M).symm
        _ = M ^ ((1 : ℝ) - (1 - (q : ℝ)⁻¹)) := (Real.rpow_sub hp _ _).symm
        _ = _ := by congr 1; ring
    rwa [hquot] at hh
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hM _) hb q
  rwa [Real.rpow_inv_natCast_pow hM hq.ne'] at hh

private theorem quadratic_holder (A : Mat d) (n : ℕ) (hn : 0 < n) :
    (∫ z, centeredQuadratic A z ^ (2 * n) * squareGradient A z ∂standardGaussian d)  ≤ 
      (∫ z, centeredQuadratic A z ^ (2 * (n + 1)) ∂standardGaussian d) ^
        ((n : ℝ) / (n + 1 : ℝ)) *
          lpNorm (squareGradient A) ((n + 1 : ℕ) : ℝ≥0∞) (standardGaussian d) := by
  let p : ℝ := (n + 1 : ℝ) / (n : ℝ)
  have hn0 : (n : ℝ)  ≠  0 := by exact_mod_cast hn.ne'
  have hN0 : (n + 1 : ℝ)  ≠  0 := by positivity
  have hp : 0 < p := by dsimp only [p]; positivity
  have hpq : p.HolderConjugate (n + 1 : ℝ) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h := (Real.HolderConjugate.conjExponent (show (1 : ℝ) < n + 1 by linarith)).symm
    simpa only [Real.conjExponent, add_sub_cancel_right] using h
  have hpos (z : Fin d  →  ℝ) : 0  ≤  centeredQuadratic A z ^ (2 * n) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) n
  have he (z : Fin d  →  ℝ) :
      ‖centeredQuadratic A z ^ (2 * n)‖ ^ p = centeredQuadratic A z ^ (2 * (n + 1)) := by
    rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast _ (2 * n),
      ← Real.rpow_mul (abs_nonneg _)]
    have hexp : (2 * n : ℕ) * p = ((2 * (n + 1) : ℕ) : ℝ) := by
      dsimp only [p]
      push_cast
      field_simp [hn0]
    rw [hexp, Real.rpow_natCast, pow_abs_two_mul]
  have hf : MemLp (fun z => centeredQuadratic A z ^ (2 * n)) (ENNReal.ofReal p)
      (standardGaussian d) := by
    apply (integrable_norm_rpow_iff
      (integrable_centeredQuadratic_pow A (2 * n)).aestronglyMeasurable
      (by positivity) (by simp)).mp
    simpa only [ENNReal.toReal_ofReal hp.le, he] using
      integrable_centeredQuadratic_pow A (2 * (n + 1))
  have hg : MemLp (squareGradient A) (ENNReal.ofReal (n + 1 : ℝ))
      (standardGaussian d) := by
    have hcast : ENNReal.ofReal (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ≥0∞) := by
      simpa only [Nat.cast_add, Nat.cast_one] using ENNReal.ofReal_natCast (n + 1)
    rw [hcast]
    exact memLp_squareGradient_nat A (n + 1)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hpos)
    (ae_of_all _ (squareGradient_nonneg A)) hf hg
  have he' (z : Fin d  →  ℝ) :
      (centeredQuadratic A z ^ (2 * n)) ^ p = centeredQuadratic A z ^ (2 * (n + 1)) := by
    simpa only [Real.norm_of_nonneg (hpos z)] using he z
  simp only [he'] at h
  have hpinv : 1 / p = (n : ℝ) / (n + 1 : ℝ) := by
    dsimp only [p]
    field_simp [hn0, hN0]
  rw [hpinv] at h
  have hnorm : lpNorm (squareGradient A) ((n + 1 : ℕ) : ℝ≥0∞) (standardGaussian d) =
      (∫ z, squareGradient A z ^ (n + 1 : ℝ) ∂standardGaussian d) ^ (1 / (n + 1 : ℝ)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
      (memLp_squareGradient_nat A (n + 1)).aestronglyMeasurable]
    have hto : (((n + 1 : ℕ) : ℝ≥0∞).toReal) = (n + 1 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using ENNReal.toReal_natCast (n + 1)
    rw [hto]
    simp only [Real.norm_of_nonneg (squareGradient_nonneg A _), one_div]
  rwa [← hnorm] at h

/-- The full even moment, including zero, is bounded with no dimension factor. -/
theorem integral_abs_centeredQuadratic_pow_even_le (A : Mat d) (hA : A.IsSymm) (q : ℕ) :
    (∫ z, |centeredQuadratic A z| ^ (2 * q) ∂standardGaussian d)  ≤ 
      (4 * (q : ℝ)) ^ (2 * q) * (frobInner A A) ^ q := by
  cases q with
  | zero => simp
  | succ n =>
    simp only [pow_abs_two_mul]
    by_cases hn : n = 0
    · subst n
      have hr := centeredQuadratic_moment_recurrence A hA 0
      simp only [ pow_zero, one_mul, Nat.cast_zero, mul_zero,
        zero_add, mul_one] at hr
      rw [integral_squareGradient] at hr
      norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, pow_one]
      rw [hr]
      nlinarith [frobInner_self_nonneg A]
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let M : ℝ := ∫ z, centeredQuadratic A z ^ (2 * (n + 1)) ∂standardGaussian d
    let C : ℝ := (2 * (2 * (n : ℝ) + 1)) * (2 * (n + 1 : ℝ) * frobInner A A)
    have hM : 0  ≤  M := integral_nonneg (fun z => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) (n + 1))
    have hC : 0  ≤  C := by
      dsimp only [C]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (frobInner_self_nonneg A))
    have hh : M  ≤  C * M ^ (1 - ((n + 1 : ℕ) : ℝ)⁻¹) := by
      have hr := centeredQuadratic_moment_recurrence A hA n
      have hb := quadratic_holder A n hnpos
      have hl := lpNorm_squareGradient_le A (n + 1) (by omega)
      have he : (n : ℝ) / (n + 1 : ℝ) = 1 - ((n + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp
        ring
      rw [he] at hb
      calc
        M = (2 * (2 * (n : ℝ) + 1)) *
            ∫ z, centeredQuadratic A z ^ (2 * n) * squareGradient A z ∂standardGaussian d := hr
        _ ≤ (2 * (2 * (n : ℝ) + 1)) *
            (M ^ (1 - ((n + 1 : ℕ) : ℝ)⁻¹) *
              lpNorm (squareGradient A) ((n + 1 : ℕ) : ℝ≥0∞) (standardGaussian d)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ C * M ^ (1 - ((n + 1 : ℕ) : ℝ)⁻¹) := by
          have hpow := Real.rpow_nonneg hM (1 - ((n + 1 : ℕ) : ℝ)⁻¹)
          have hmul := mul_le_mul_of_nonneg_left hl
            (mul_nonneg (by positivity : 0 ≤ 2 * (2 * (n : ℝ) + 1)) hpow)
          simpa only [C, Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hm := power_moment_cancel (n + 1) (by omega) M C hM hC hh
    have hc : C  ≤  (4 * (n + 1 : ℝ)) ^ 2 * frobInner A A := by
      have hcoef : (2 * (2 * (n : ℝ) + 1)) * (2 * (n + 1 : ℝ))  ≤ 
          (4 * (n + 1 : ℝ)) ^ 2 := by
        have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [sq_nonneg (n : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right hcoef (frobInner_self_nonneg A)
      dsimp only [C]
      convert hmul using 1
      ring
    calc
      _ = M := rfl
      _  ≤  C ^ (n + 1) := hm
      _  ≤  ((4 * (n + 1 : ℝ)) ^ 2 * frobInner A A) ^ (n + 1) :=
        pow_le_pow_left₀ hC hc (n + 1)
      _ = _ := by rw [mul_pow, ← pow_mul]; norm_cast

end EllipsoidFitting.Graph.GaussianQuadratic

end
