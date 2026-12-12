import graph.projected.identity
import graph.gaussian.centered_quadratic_moment
import graph.coarse.completion
import graph.polynomial.matrix_norm_moments
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.MeanInequalities
import graph.horizontal.source
import graph.offdiag.schur.original.source

/-!
# Identity source feedback probability

This module collects the following parts, each in its own section:

- `identity_truncation_moments`: Measurability and genuine finite moments of the actual truncated matrix.
- `identity_diagonal_probe_moment`: A Gaussian probe gives the actual trace-free identity diagonal its dimension factor. Joint integrability, the radial lower bound, and the pointwise choice of an orthogonal reflection are proved explic
- `identity_diagonal_energy`: The actual diagonal vector is controlled as one vector. Its energy moment uses the proved diagonal moments and a finite power-mean inequality; there is no union over coordinates.
- `identity_diagonal_energy_probability`: A vector-energy Markov estimate under the original Gaussian sample law. The invariant truncation is removed only on its proved original Gram and Wishart gates, and its additional failure keeps an inve
- `identity_source_feedback_probability`: The actual polynomial source feedback at the original graph budget. The MP/H2 gates stay in the failure set; no MP failure is charged twice.
-/

/-! ## `identity_truncation_moments` -/

section

/-! Measurability and genuine finite moments of the actual truncated matrix.

All inverse-dependent entries are measurable even at singular samples.
The uniform bound is proved in the parent, rather than assumed here.
-/
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical ENNReal

namespace EllipsoidFitting.Graph.ProjectedIdentityRotation

variable {d m : ℕ}

theorem measurableSet_identityTruncationGood :
    MeasurableSet {v : Fin m  →  Fin d  →  ℝ | identityTruncationGood v} := by
  have hdet : MeasurableSet {v : Fin m  →  Fin d  →  ℝ | (gramMatrix v).det  ≠  0} :=
    ((measurableSet_singleton (0 : ℝ)).preimage
      (OriginalEstimatesProof.continuous_gramMatrix d m).matrix_det.measurable).compl
  have hstat : MeasurableSet {v : Fin m  →  Fin d  →  ℝ |
      WishartProjection.wishartStatistic v  ≤  4096} :=
    measurableSet_le WishartProjection.wishartStatistic_isPolyFn.continuous.measurable
      measurable_const
  have he : {v : Fin m → Fin d → ℝ | identityTruncationGood v} =
      {v | (gramMatrix v).det ≠ 0} ∩ {v | WishartProjection.wishartStatistic v ≤ 4096} := by
    ext v
    simp only [identityTruncationGood, Set.mem_inter_iff, Set.mem_ofPred_eq, isUnit_iff_ne_zero]
  rw [he]
  exact hdet.inter hstat

@[fun_prop] theorem measurable_projectedIdentity_entry (a b : Fin d) :
    Measurable (fun v : Fin m  →  Fin d  →  ℝ => projPerp v (1 : Mat d) a b) := by
  simpa only [projPerp_apply, Matrix.sub_apply] using
    measurable_const.fun_sub (OriginalEstimatesProof.measurable_projS_entry (1 : Mat d) a b)

@[fun_prop] theorem measurable_projectedIdentity_trace :
    Measurable (fun v : Fin m  →  Fin d  →  ℝ => (projPerp v (1 : Mat d)).trace) := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_fun_sum _ (fun a _ => measurable_projectedIdentity_entry a a)

@[fun_prop] theorem measurable_traceFreeIdentity_entry (a b : Fin d) :
    Measurable (fun v : Fin m  →  Fin d  →  ℝ => traceFreeIdentity v a b) := by
  simp only [traceFreeIdentity, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (measurable_projectedIdentity_entry a b).fun_sub
    ((measurable_projectedIdentity_trace.div_const (d : ℝ)).fun_mul measurable_const)

@[fun_prop] theorem measurable_truncatedTraceFreeIdentity_entry (a b : Fin d) :
    Measurable (fun v : Fin m  →  Fin d  →  ℝ => truncatedTraceFreeIdentity v a b) := by
  have h : Measurable (fun v : Fin m → Fin d → ℝ =>
      if identityTruncationGood v then traceFreeIdentity v a b else (0 : ℝ)) :=
    Measurable.ite (measurableSet_identityTruncationGood (d := d) (m := m))
      (measurable_traceFreeIdentity_entry (m := m) a b) measurable_const
  have he : (fun v : Fin m → Fin d → ℝ => truncatedTraceFreeIdentity v a b) =
      (fun v => if identityTruncationGood v then traceFreeIdentity v a b else (0 : ℝ)) := by
    funext v
    by_cases hg : identityTruncationGood v <;> simp [truncatedTraceFreeIdentity, hg]
  rw [he]
  exact h

/-- Every exponent, including infinity, is available without inverse moments. -/
theorem memLp_truncatedTraceFreeIdentity_entry (a b : Fin d) (p : ℝ≥0∞) :
    MemLp (fun v : Fin m  →  Fin d  →  ℝ => truncatedTraceFreeIdentity v a b)
      p (gaussianSample d m) := by
  apply MemLp.of_bound (measurable_truncatedTraceFreeIdentity_entry a b).aestronglyMeasurable 64
  exact Filter.Eventually.of_forall fun v => by
    simpa only [Real.norm_eq_abs] using truncatedTraceFreeIdentity_entry_abs_le v a b

theorem integrable_truncatedTraceFreeIdentity_entry_pow (a b : Fin d) (k : ℕ) :
    Integrable (fun v : Fin m  →  Fin d  →  ℝ => (truncatedTraceFreeIdentity v a b)^k)
      (gaussianSample d m) := by
  apply (integrable_const ((64 : ℝ)^k)).mono'
    ((measurable_truncatedTraceFreeIdentity_entry a b).pow_const k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v => by
    simpa only [Real.norm_eq_abs, abs_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (truncatedTraceFreeIdentity_entry_abs_le v a b) k

/-- The probe uses the original matrix and the original coordinate vector. -/
noncomputable def truncatedIdentityQuadratic
    (v : Fin m  →  Fin d  →  ℝ) (z : Fin d  →  ℝ) : ℝ :=
  z ⬝ᵥ (truncatedTraceFreeIdentity v *ᵥ z)

theorem truncatedIdentityQuadratic_abs_le (v : Fin m  →  Fin d  →  ℝ) (z : Fin d  →  ℝ) :
    |truncatedIdentityQuadratic v z|  ≤  64*(z ⬝ᵥ z) :=
  truncatedTraceFreeIdentity_quadratic_abs_le v z

@[fun_prop] theorem measurable_truncatedIdentityQuadratic_joint :
    Measurable (fun x : (Fin m  →  Fin d  →  ℝ) × (Fin d  →  ℝ) =>
      truncatedIdentityQuadratic x.1 x.2) := by
  simp only [truncatedIdentityQuadratic, Matrix.mulVec, dotProduct]
  apply Finset.measurable_fun_sum
  intro a _
  apply Measurable.fun_mul
  · fun_prop
  · apply Finset.measurable_fun_sum
    intro b _
    exact ((measurable_truncatedTraceFreeIdentity_entry a b).comp measurable_fst).fun_mul
      (by fun_prop)

@[fun_prop] theorem measurable_truncatedIdentityQuadratic (z : Fin d  →  ℝ) :
    Measurable (fun v : Fin m  →  Fin d  →  ℝ => truncatedIdentityQuadratic v z) :=
  measurable_truncatedIdentityQuadratic_joint.comp (f := fun v : Fin m → Fin d → ℝ => (v,z))
    (measurable_id.prodMk measurable_const)

theorem memLp_truncatedIdentityQuadratic (z : Fin d  →  ℝ) (p : ℝ≥0∞) :
    MemLp (fun v : Fin m  →  Fin d  →  ℝ => truncatedIdentityQuadratic v z)
      p (gaussianSample d m) := by
  apply MemLp.of_bound (measurable_truncatedIdentityQuadratic z).aestronglyMeasurable
    (64*(z ⬝ᵥ z))
  exact Filter.Eventually.of_forall fun v => by
    simpa only [Real.norm_eq_abs] using truncatedIdentityQuadratic_abs_le v z

theorem integrable_truncatedIdentityQuadratic_pow (z : Fin d  →  ℝ) (k : ℕ) :
    Integrable (fun v : Fin m  →  Fin d  →  ℝ => (truncatedIdentityQuadratic v z)^k)
      (gaussianSample d m) := by
  apply (integrable_const ((64*(z ⬝ᵥ z))^k)).mono'
    ((measurable_truncatedIdentityQuadratic z).pow_const k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v => by
    simpa only [Real.norm_eq_abs, abs_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (truncatedIdentityQuadratic_abs_le v z) k

theorem truncatedIdentityQuadratic_rotate (U : Rotation d)
    (v : Fin m  →  Fin d  →  ℝ) (z : Fin d  →  ℝ) :
    truncatedIdentityQuadratic (rotateSample U v) (rotatePoint U z) =
      truncatedIdentityQuadratic v z := by
  simp only [truncatedIdentityQuadratic, truncatedTraceFreeIdentity_rotate,
    conjugate_mulVec_rotatePoint, rotatePoint_dotProduct]

/-- Exact rotation of each fixed probe. A random eigenbasis, conditional
isotropy, and measurability of a vector-dependent rotation are unnecessary. -/
theorem integral_truncatedIdentityQuadratic_rotate (U : Rotation d)
    (z : Fin d  →  ℝ) (k : ℕ) :
    (∫ v : Fin m  →  Fin d  →  ℝ,
      (truncatedIdentityQuadratic v (rotatePoint U z))^k ∂gaussianSample d m) =
      ∫ v : Fin m  →  Fin d  →  ℝ,
        (truncatedIdentityQuadratic v z)^k ∂gaussianSample d m := by
  calc
    _ = ∫ v : Fin m  →  Fin d  →  ℝ,
        (truncatedIdentityQuadratic (rotateSample U v) (rotatePoint U z))^k
          ∂gaussianSample d m :=
      (integral_rotateSample U (fun v => (truncatedIdentityQuadratic v (rotatePoint U z))^k)).symm
    _ = _ := by simp only [truncatedIdentityQuadratic_rotate]

/-- Recover the actual matrix on precisely the invariant event used by
the averaging argument; no MP event is silently included in this gate. -/
theorem truncatedTraceFreeIdentity_eq_of_good (v : Fin m  →  Fin d  →  ℝ)
    (hg : identityTruncationGood v) :
    truncatedTraceFreeIdentity v = traceFreeIdentity v := by
  simp only [truncatedTraceFreeIdentity, ite_eq_left hg]

end EllipsoidFitting.Graph.ProjectedIdentityRotation

end

/-! ## `identity_diagonal_probe_moment` -/

section

/-! A Gaussian probe gives the actual trace-free identity diagonal its
dimension factor. Joint integrability, the radial lower bound, and the
pointwise choice of an orthogonal reflection are proved explicitly.
-/
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Classical ENNReal

namespace EllipsoidFitting.Graph.ProjectedIdentityRotation
open GaussianQuadratic

variable {d m : ℕ}

private noncomputable def probeSquaredNormPolynomial (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑a : Fin d, (MvPolynomial.X a)^2

private theorem eval_probeSquaredNormPolynomial (z : Fin d  →  ℝ) :
    MvPolynomial.eval z (probeSquaredNormPolynomial d) = z ⬝ᵥ z := by
  simp only [probeSquaredNormPolynomial, map_sum, map_mul, MvPolynomial.eval_X,
    dotProduct, pow_two]

theorem integrable_probe_squaredNorm_pow (k : ℕ) :
    Integrable (fun z : Fin d  →  ℝ => (z ⬝ᵥ z)^k) (standardGaussian d) := by
  simpa only [MvPolynomial.eval_pow, eval_probeSquaredNormPolynomial] using
    integrable_polynomial_eval ((probeSquaredNormPolynomial d)^k)

private theorem integral_standard_coordinate_square (a : Fin d) :
    (∫z : Fin d  →  ℝ, (z a)^2 ∂standardGaussian d) = 1 := by
  have hmp : MeasurePreserving (Function.eval a) (standardGaussian d) (gaussianReal 0 1) :=
    measurePreserving_eval (μ := fun _ : Fin d => gaussianReal 0 1) a
  have he := integral_map_of_stronglyMeasurable (μ := standardGaussian d) hmp.measurable
    (show StronglyMeasurable (fun x : ℝ => x^2) by fun_prop)
  rw [hmp.map_eq] at he
  rw [←he]
  simpa using gaussian_moment_two (1 : NNReal)

theorem integral_probe_squaredNorm :
    (∫z : Fin d  →  ℝ, z ⬝ᵥ z ∂standardGaussian d) = (d : ℝ) := by
  have hi (a : Fin d) : Integrable (fun z : Fin d  →  ℝ => (z a)^2)
      (standardGaussian d) := by
    have heq : (fun z : Fin d → ℝ => MvPolynomial.eval z ((MvPolynomial.X a)^2)) =
        (fun z => (z a)^2) := by
      funext z
      rw [MvPolynomial.eval_pow, MvPolynomial.eval_X]
    rw [←heq]
    exact integrable_polynomial_eval ((MvPolynomial.X a)^2)
  simp only [dotProduct, ←pow_two]
  rw [integral_finsetSum _ (fun a _ => hi a)]
  simp only [integral_standard_coordinate_square, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The radial denominator has its actual dimension size, obtained by
Jensen under the genuine standard probability law. -/
theorem dimension_pow_le_integral_probe_squaredNorm_pow (k : ℕ) :
    (d : ℝ)^k  ≤  ∫z : Fin d  →  ℝ, (z ⬝ᵥ z)^k ∂standardGaussian d := by
  have hi : Integrable (fun z : Fin d  →  ℝ => z ⬝ᵥ z) (standardGaussian d) := by
    simpa only [pow_one] using integrable_probe_squaredNorm_pow (d := d) 1
  have hpow := integrable_probe_squaredNorm_pow (d := d) k
  have hJ := (convexOn_pow (𝕜 := ℝ) k).map_integral_le
    (show Continuous (fun x : ℝ => x^k) by fun_prop).continuousOn
    isClosed_Ici
    (Filter.Eventually.of_forall fun z : Fin d  →  ℝ => by
      change 0  ≤  z ⬝ᵥ z
      simpa using dotProduct_star_self_nonneg z)
    hi hpow
  simpa only [integral_probe_squaredNorm] using hJ

/-- A concrete Householder reflection sends a radial coordinate vector
to any fixed probe. No measurable choice depending on the probe is used. -/
theorem exists_rotation_radial_coordinate (a : Fin d) (z : Fin d  →  ℝ) :
    ∃U : Rotation d, rotatePoint U
      (‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ • Pi.single a (1 : ℝ)) = z := by
  let zE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  let eA : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
  let r : ℝ := ‖zE‖
  have ha : ‖eA‖ = 1 := by
    change ‖(PiLp.single 2 a (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1
    simp only [PiLp.norm_single, norm_one]
  have hn : ‖r • eA‖ = ‖zE‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg zE), ha, mul_one]
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Submodule.reflection (ℝ ∙ (r • eA-zE))ᗮ
  have he : e (r • eA) = zE := Submodule.reflection_sub hn
  refine ⟨ofEuclideanIsometry e, ?_⟩
  rw [rotatePoint_ofEuclideanIsometry]
  exact congrArg WithLp.ofLp he

private theorem truncatedIdentityQuadratic_smul (v : Fin m  →  Fin d  →  ℝ)
    (z : Fin d  →  ℝ) (r : ℝ) :
    truncatedIdentityQuadratic v (r • z) = r^2*truncatedIdentityQuadratic v z := by
  simp only [truncatedIdentityQuadratic, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

private theorem truncatedIdentityQuadratic_single (v : Fin m  →  Fin d  →  ℝ) (a : Fin d) :
    truncatedIdentityQuadratic v (Pi.single a (1 : ℝ)) = truncatedTraceFreeIdentity v a a := by
  simp [truncatedIdentityQuadratic, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem integral_truncatedIdentityQuadratic_eq_radial_diagonal
    (a : Fin d) (z : Fin d  →  ℝ) (q : ℕ) :
    (∫v : Fin m  →  Fin d  →  ℝ, (truncatedIdentityQuadratic v z)^(2*q)
      ∂gaussianSample d m) =
        (z ⬝ᵥ z)^(2*q) *
          ∫v : Fin m  →  Fin d  →  ℝ, (truncatedTraceFreeIdentity v a a)^(2*q)
            ∂gaussianSample d m := by
  let r : ℝ := ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖
  obtain ⟨U,hU⟩ := exists_rotation_radial_coordinate a z
  have hr : r^2 = z ⬝ᵥ z := by
    change ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖^2 = _
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  calc
    _ = ∫v : Fin m  →  Fin d  →  ℝ,
        (truncatedIdentityQuadratic v (r • Pi.single a (1 : ℝ)))^(2*q)
          ∂gaussianSample d m := by
      rw [←hU]
      exact integral_truncatedIdentityQuadratic_rotate U _ _
    _ = _ := by
      simp only [truncatedIdentityQuadratic_smul, truncatedIdentityQuadratic_single,
        mul_pow, hr, integral_const_mul]

/-- The product integral is dominated by an explicit Gaussian polynomial.
This proves Fubini's hypothesis on the actual inverse-dependent matrix. -/
theorem integrable_truncatedIdentityQuadratic_joint_pow (k : ℕ) :
    Integrable (fun x : (Fin m  →  Fin d  →  ℝ) × (Fin d  →  ℝ) =>
      (truncatedIdentityQuadratic x.1 x.2)^k)
      ((gaussianSample d m).prod (standardGaussian d)) := by
  have hg := (integrable_const ((64 : ℝ)^k) :
    Integrable (fun _ : Fin m  →  Fin d  →  ℝ => (64 : ℝ)^k) (gaussianSample d m)).mul_prod
      (integrable_probe_squaredNorm_pow (d := d) k)
  apply hg.mono' (measurable_truncatedIdentityQuadratic_joint.pow_const k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_pow, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (truncatedIdentityQuadratic_abs_le x.1 x.2) k

private theorem integral_truncatedIdentityQuadratic_gaussian_le
    (v : Fin m  →  Fin d  →  ℝ) (q : ℕ) :
    (∫z : Fin d  →  ℝ, (truncatedIdentityQuadratic v z)^(2*q)
      ∂standardGaussian d)  ≤  (256*(q : ℝ))^(2*q) := by
  have h := integral_abs_centeredQuadratic_pow_even_le (truncatedTraceFreeIdentity v)
    (truncatedTraceFreeIdentity_isSymm v) q
  have h' : (∫z : Fin d  →  ℝ, (truncatedIdentityQuadratic v z)^(2*q)
      ∂standardGaussian d)  ≤ 
        (4*(q : ℝ))^(2*q)*(frobInner (truncatedTraceFreeIdentity v)
          (truncatedTraceFreeIdentity v))^q := by
    simpa only [centeredQuadratic, truncatedTraceFreeIdentity_trace, sub_zero,
      pow_mul, sq_abs, truncatedIdentityQuadratic] using h
  calc
    _  ≤  (4*(q : ℝ))^(2*q)*(4096 : ℝ)^q := h'.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (frobInner_self_nonneg _) (truncatedTraceFreeIdentity_frob_le v) q)
        (pow_nonneg (by positivity) _))
    _ = (4*(q : ℝ))^(2*q)*(64 : ℝ)^(2*q) := by
      rw [pow_mul (64 : ℝ) 2 q]
      norm_num
    _ = ((4*(q : ℝ))*64)^(2*q) := (mul_pow _ _ _).symm
    _ = _ := by congr 1; ring

/-- The diagonal of the actual invariantly truncated projected identity
has the dimension-normalized Gaussian-chaos moment, with no isotropy premise. -/
theorem integral_truncatedTraceFreeIdentity_diagonal_pow_even_le (a : Fin d) (q : ℕ) :
    (∫v : Fin m  →  Fin d  →  ℝ, (truncatedTraceFreeIdentity v a a)^(2*q)
      ∂gaussianSample d m)  ≤  ((256*(q : ℝ))/(d : ℝ))^(2*q) := by
  let D : ℝ := ∫v : Fin m  →  Fin d  →  ℝ,
    (truncatedTraceFreeIdentity v a a)^(2*q) ∂gaussianSample d m
  let R : ℝ := ∫z : Fin d  →  ℝ, (z ⬝ᵥ z)^(2*q) ∂standardGaussian d
  have hD : 0  ≤  D := integral_nonneg fun v => by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hd : (0 : ℝ) < d := by exact_mod_cast (Fin.pos a)
  have hJ := dimension_pow_le_integral_probe_squaredNorm_pow (d := d) (2*q)
  have hF := integrable_truncatedIdentityQuadratic_joint_pow (d := d) (m := m) (2*q)
  have heq : (∫v : Fin m  →  Fin d  →  ℝ,
      (∫z : Fin d  →  ℝ, (truncatedIdentityQuadratic v z)^(2*q) ∂standardGaussian d)
        ∂gaussianSample d m) = R*D := by
    rw [integral_integral_swap hF]
    simp only [integral_truncatedIdentityQuadratic_eq_radial_diagonal a,
      integral_mul_const]
    rfl
  have hupper : R*D  ≤  (256*(q : ℝ))^(2*q) := by
    rw [←heq]
    calc
      _  ≤  ∫_v : Fin m  →  Fin d  →  ℝ, (256*(q : ℝ))^(2*q) ∂gaussianSample d m :=
        integral_mono hF.integral_prod_left (integrable_const _)
          (fun v => integral_truncatedIdentityQuadratic_gaussian_le v q)
      _ = _ := by simp
  change D  ≤  ((256*(q : ℝ))/(d : ℝ))^(2*q)
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hd _)).mpr
  calc
    D*(d : ℝ)^(2*q) = (d : ℝ)^(2*q)*D := mul_comm _ _
    _  ≤  R*D := mul_le_mul_of_nonneg_right hJ hD
    _  ≤  _ := hupper

end EllipsoidFitting.Graph.ProjectedIdentityRotation

end

/-! ## `identity_diagonal_energy` -/

section

/-! The actual diagonal vector is controlled as one vector. Its energy
moment uses the proved diagonal moments and a finite power-mean inequality;
there is no union over coordinates. -/
open MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace EllipsoidFitting.Graph.ProjectedIdentityRotation
variable {d m : ℕ}

noncomputable def truncatedIdentityDiagonalEnergy (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ a : Fin d, (truncatedTraceFreeIdentity v a a)^2

theorem truncatedIdentityDiagonalEnergy_nonneg (v : Fin m → Fin d → ℝ) :
    0  ≤  truncatedIdentityDiagonalEnergy v :=
  Finset.sum_nonneg (fun _a _ => sq_nonneg _)

@[fun_prop] theorem measurable_truncatedIdentityDiagonalEnergy :
    Measurable (truncatedIdentityDiagonalEnergy : (Fin m → Fin d → ℝ) → ℝ) := by
  unfold truncatedIdentityDiagonalEnergy
  exact Finset.measurable_sum _ (fun a _ =>
    (measurable_truncatedTraceFreeIdentity_entry a a).pow_const 2)

theorem truncatedIdentityDiagonalEnergy_le (v : Fin m → Fin d → ℝ) :
    truncatedIdentityDiagonalEnergy v  ≤  (d : ℝ)*4096 := by
  calc
    _  ≤  ∑ _a : Fin d, (4096 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      have h := pow_le_pow_left₀ (abs_nonneg (truncatedTraceFreeIdentity v a a))
        (truncatedTraceFreeIdentity_entry_abs_le v a a) 2
      simpa only [sq_abs, show (64 : ℝ)^2 = 4096 by norm_num] using h
    _ = _ := by simp

theorem integrable_truncatedIdentityDiagonalEnergy_pow (q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => (truncatedIdentityDiagonalEnergy v)^q)
      (gaussianSample d m) := by
  apply (integrable_const (((d : ℝ)*4096)^q)).mono'
    (measurable_truncatedIdentityDiagonalEnergy.pow_const q).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v => by
    simpa only [Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (truncatedIdentityDiagonalEnergy_nonneg v)] using
      pow_le_pow_left₀ (truncatedIdentityDiagonalEnergy_nonneg v)
        (truncatedIdentityDiagonalEnergy_le v) q

theorem truncatedIdentityDiagonalEnergy_pow_le (v : Fin m → Fin d → ℝ)
    (q : ℕ) (hq : 1  ≤  q) :
    (truncatedIdentityDiagonalEnergy v)^q  ≤ 
      (d : ℝ)^(q-1) * ∑ a : Fin d, (truncatedTraceFreeIdentity v a a)^(2*q) := by
  have hqR : (1 : ℝ)  ≤  q := by exact_mod_cast hq
  have he : (q : ℝ)-1 = ((q-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun a : Fin d => (truncatedTraceFreeIdentity v a a)^2)
    hqR (fun a _ => sq_nonneg _)
  rw [he] at h
  simpa only [Real.rpow_natCast, Finset.card_univ, Fintype.card_fin,
    ←pow_mul, truncatedIdentityDiagonalEnergy] using h

/-- The full diagonal energy has dimension-normalized moments under the
original Gaussian sample law, including the zeroth moment. -/
theorem integral_truncatedIdentityDiagonalEnergy_pow_le (hd : 0 < d) (q : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, (truncatedIdentityDiagonalEnergy v)^q
      ∂gaussianSample d m)  ≤  (((256*(q : ℝ))^2)/(d : ℝ))^q := by
  by_cases hq : q = 0
  · subst q
    simp
  have hq1 : 1  ≤  q := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : Integrable (fun v : Fin m → Fin d → ℝ =>
      (d : ℝ)^(q-1)*∑ a : Fin d, (truncatedTraceFreeIdentity v a a)^(2*q))
        (gaussianSample d m) :=
    (integrable_finsetSum _ (fun a _ =>
      integrable_truncatedTraceFreeIdentity_entry_pow a a (2*q))).const_mul _
  calc
    _  ≤  ∫ v : Fin m → Fin d → ℝ,
        (d : ℝ)^(q-1)*∑ a : Fin d, (truncatedTraceFreeIdentity v a a)^(2*q)
          ∂gaussianSample d m :=
      integral_mono (integrable_truncatedIdentityDiagonalEnergy_pow q) hi
        (fun v => truncatedIdentityDiagonalEnergy_pow_le v q hq1)
    _ = (d : ℝ)^(q-1)*∑ a : Fin d,
        ∫ v : Fin m → Fin d → ℝ, (truncatedTraceFreeIdentity v a a)^(2*q)
          ∂gaussianSample d m := by
      rw [integral_const_mul, integral_finsetSum Finset.univ
        (fun a _ => integrable_truncatedTraceFreeIdentity_entry_pow a a (2*q))]
    _  ≤  (d : ℝ)^(q-1)*∑ _a : Fin d, ((256*(q : ℝ))/(d : ℝ))^(2*q) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hdR.le _)
      exact Finset.sum_le_sum (fun a _ =>
        integral_truncatedTraceFreeIdentity_diagonal_pow_even_le a q)
    _ = (((256*(q : ℝ))^2)/(d : ℝ))^q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [←mul_assoc, ←pow_succ, Nat.sub_add_cancel hq1, div_pow, div_pow]
      have he : (d : ℝ)^(2*q) = ((d : ℝ)^q)^2 := by
        rw [←pow_mul]
        congr 1
        omega
      rw [pow_mul (256*(q : ℝ)) 2 q, he]
      field_simp [pow_ne_zero q hdR.ne']

theorem truncatedIdentityDiagonalEnergy_eq_of_good (v : Fin m → Fin d → ℝ)
    (hg : identityTruncationGood v) :
    truncatedIdentityDiagonalEnergy v = ∑ a : Fin d, (traceFreeIdentity v a a)^2 := by
  simp only [truncatedIdentityDiagonalEnergy, truncatedTraceFreeIdentity_eq_of_good v hg]

theorem truncatedIdentityDiagonalEnergy_eq_norm_sq (v : Fin m → Fin d → ℝ) :
    truncatedIdentityDiagonalEnergy v =
      ‖(WithLp.toLp 2 (fun a => truncatedTraceFreeIdentity v a a) :
        EuclideanSpace ℝ (Fin d))‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

end EllipsoidFitting.Graph.ProjectedIdentityRotation

end

/-! ## `identity_diagonal_energy_probability` -/

section

/-! A vector-energy Markov estimate under the original Gaussian sample law.
The invariant truncation is removed only on its proved original Gram and
Wishart gates, and its additional failure keeps an inverse-square budget. -/
open MeasureTheory Matrix Filter
open scoped BigOperators Classical ENNReal

namespace EllipsoidFitting.Graph.ProjectedIdentityRotation
open CompressedLiftGram GramRankOne MPInverse HorizontalSourceMoments Quantitative OriginalEstimatesProof
variable {d m : ℕ}

/-- One vector moment gives a tail of 16^(-q), without a coordinate union. -/
theorem truncatedIdentityDiagonalEnergy_failure_le (hd : 0 < d) (q : ℕ) (hq : 0 < q) :
    gaussianSample d m {v | ((1024*(q : ℝ))^2)/(d : ℝ) <
      truncatedIdentityDiagonalEnergy v}  ≤  ENNReal.ofReal ((1 : ℝ)/16^q) := by
  let R : ℝ := (256*(q : ℝ))^2/(d : ℝ)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hR : 0 < R := by dsimp only [R]; positivity
  have hden : 0 < (16*R)^q := pow_pos (by positivity) _
  have hthreshold : ((1024*(q : ℝ))^2)/(d : ℝ) = 16*R := by
    dsimp only [R]
    ring
  rw [hthreshold]
  have hsub (v : Fin m → Fin d → ℝ) (hv : 16*R < truncatedIdentityDiagonalEnergy v) :
      1  ≤  (truncatedIdentityDiagonalEnergy v)^q/(16*R)^q := by
    apply (le_div_iff₀ hden).mpr
    simpa only [one_mul] using pow_le_pow_left₀ (by positivity : (0 : ℝ)  ≤  16*R) hv.le q
  calc
    _  ≤  ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ,
        (truncatedIdentityDiagonalEnergy v)^q/(16*R)^q ∂gaussianSample d m) :=
      ((integrable_truncatedIdentityDiagonalEnergy_pow q).div_const _).measure_le_integral
        (Eventually.of_forall (fun v => div_nonneg
          (pow_nonneg (truncatedIdentityDiagonalEnergy_nonneg v) q) hden.le)) hsub
    _  ≤  ENNReal.ofReal (R^q/(16*R)^q) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      exact div_le_div_of_nonneg_right (integral_truncatedIdentityDiagonalEnergy_pow_le hd q)
        hden.le
    _ = _ := by
      congr 1
      rw [mul_pow]
      field_simp [pow_ne_zero q hR.ne']

/-- The same energy estimate for the actual, untruncated projected identity.
Only the actual MP-window and Wishart failures are added. -/
theorem identityDiagonalEnergy_failure_le (hd : 0 < d)
    (hcal : (d : ℝ)^2/8  ≤  (m : ℝ)) (q : ℕ) (hq : 0 < q)
    {γ : ℝ} (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) :
    gaussianSample d m {v | ((1024*(q : ℝ))^2)/(d : ℝ) <
      ∑ a : Fin d, (traceFreeIdentity v a a)^2}  ≤ 
        gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ))} +
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) + ENNReal.ofReal ((1 : ℝ)/16^q) := by
  have hsub : {v : Fin m → Fin d → ℝ | ((1024*(q : ℝ))^2)/(d : ℝ) <
      ∑ a : Fin d, (traceFreeIdentity v a a)^2} ⊆
      {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪
      ({v | 4096 < WishartProjection.wishartStatistic v} ∪
        {v | ((1024*(q : ℝ))^2)/(d : ℝ) < truncatedIdentityDiagonalEnergy v}) := by
    intro v hv
    by_cases hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))
    · apply Or.inr
      by_cases hstat : WishartProjection.wishartStatistic v  ≤  4096
      · apply Or.inr
        have hg : identityTruncationGood v :=
          ⟨(gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).1, hstat⟩
        simpa only [Set.mem_ofPred_eq, truncatedIdentityDiagonalEnergy_eq_of_good v hg] using hv
      · exact Or.inl (lt_of_not_ge hstat)
    · exact Or.inl hG
  calc
    _  ≤  _ := (measure_mono hsub).trans (measure_union_le _ _)
    _  ≤  gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} +
        (ENNReal.ofReal (1/(128*(d : ℝ)^2)) + ENNReal.ofReal ((1 : ℝ)/16^q)) :=
      add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add
        (WishartProjection.wishartStatistic_tail_le hd hcal)
        (truncatedIdentityDiagonalEnergy_failure_le hd q hq)))
    _ = _ := (add_assoc _ _ _).symm

theorem eventually_identityDiagonalEnergy_Markov_ratio (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, (1 : ℝ)/16^(sharpenedTraceOrder ε d)  ≤ 
      1/(128*(d : ℝ)^2) := by
  filter_upwards [eventually_sharpened_source_Markov_ratio ε,
    eventually_ge_atTop (16 : ℕ)] with d hr hd
  have hd16 : (16 : ℝ)  ≤  d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpow : 0 < (16 : ℝ)^(sharpenedTraceOrder ε d) := pow_pos (by norm_num) _
  have he : (4 : ℝ)^(2*sharpenedTraceOrder ε d) =
      (16 : ℝ)^(sharpenedTraceOrder ε d) := by
    rw [pow_mul]
    norm_num
  rw [he] at hr
  have hh := (div_le_div_iff₀ hpow
    (by positivity : (0 : ℝ) < 8*(d : ℝ)^2)).mp hr
  have hdim : 128*(d : ℝ)^2  ≤  (d : ℝ)*(8*(d : ℝ)^2) := by
    have h := mul_le_mul_of_nonneg_right hd16 (by positivity : (0 : ℝ)  ≤  8*(d : ℝ)^2)
    nlinarith
  apply (div_le_div_iff₀ hpow (by positivity : (0 : ℝ) < 128*(d : ℝ)^2)).mpr
  simpa only [one_mul] using hdim.trans hh

/-- At the prescribed trace order the additional identity-diagonal failure
beyond the original MP window is at most 1/(64*d^2). -/
theorem eventually_identityDiagonalEnergy_failure_le (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (d : ℝ)^2/8  ≤  (m : ℝ) → 1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | ((1024*(sharpenedTraceOrder ε d : ℝ))^2)/(d : ℝ) <
        ∑ a : Fin d, (traceFreeIdentity v a a)^2}  ≤ 
          gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
            (2*Real.sqrt γ*(1001/1000 : ℝ))} + ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
  filter_upwards [eventually_identityDiagonalEnergy_Markov_ratio ε,
    eventually_sharpenedTraceOrder ε, eventually_ge_atTop (1 : ℕ)] with d hr ho hd
  intro m γ hcal hγ hγ1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hp := identityDiagonalEnergy_failure_le (by omega : 0 < d) hcal
    (sharpenedTraceOrder ε d) ho.2.1 hγ hγ1
  apply hp.trans
  calc
    _  ≤  gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} +
        (ENNReal.ofReal (1/(128*(d : ℝ)^2)) + ENNReal.ofReal (1/(128*(d : ℝ)^2))) := by
      rw [←add_assoc]
      exact add_le_add_right (ENNReal.ofReal_le_ofReal hr) _
    _ = _ := by
      rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ)  ≤  1/(128*(d : ℝ)^2))
        (by positivity)]
      congr 2
      field_simp [hd0.ne']
      ring

end EllipsoidFitting.Graph.ProjectedIdentityRotation

end

/-! ## `identity_source_feedback_probability` -/

section

/-! The actual polynomial source feedback at the original graph budget.
The MP/H2 gates stay in the failure set; no MP failure is charged twice. -/
open Matrix Polynomial MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.ProjectedIdentityFeedback
open GramRankOne CompressedLiftGram MPInverse ProjectedIdentityRotation
open ProperRecursion OriginalEstimatesProof Quantitative SourceSchurBudget
open SourceEnergy.Probability SourceEnergy.Combination
open VerticalRootPairGramWick.FreeInterval
variable {d m : ℕ}

noncomputable def originalIdentityFeedbackConstant : ℝ :=
  (3*120801*1024 : ℝ)*SourceEnergy.FourthScalar.sourceRadiusConstant

theorem originalIdentityFeedbackConstant_pos : 0 < originalIdentityFeedbackConstant := by
  unfold originalIdentityFeedbackConstant SourceEnergy.FourthScalar.sourceRadiusConstant
  positivity

/-- The source energy has no trace-order factor. Its one factor of q is
absorbed by the original q-squared budget, without increasing N or Dv. -/
theorem identityFeedbackScalarRadius_le_original_noise
    (d N Dv q : ℕ) (hq : 0 < q) {A : ℝ} (hA : 0  ≤  A) :
    identityFeedbackScalarRadius d q (originalSourceEnergyRadius A Dv)  ≤ 
      originalIdentityFeedbackConstant*rawRootPairOriginalNoise d q N Dv A := by
  have hqR : (1 : ℝ)  ≤  q := by exact_mod_cast (by omega : 1  ≤  q)
  have hqq : (q : ℝ)  ≤  (q : ℝ)^2 := by nlinarith
  have hc : 0  ≤  SourceEnergy.FourthScalar.sourceRadiusConstant := by
    unfold SourceEnergy.FourthScalar.sourceRadiusConstant
    positivity
  have hs : 0  ≤  (d : ℝ)^(-1/2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  calc
    _  ≤  (3*120801*1024 : ℝ)*(q : ℝ)*(d : ℝ)^(-1/2 : ℝ)*
        (SourceEnergy.FourthScalar.sourceRadiusConstant*originalSourceBase A Dv) :=
      mul_le_mul_of_nonneg_left (originalSourceEnergyRadius_le_sourceBase hA Dv)
        (by positivity)
    _ = originalIdentityFeedbackConstant*((q : ℝ)*(d : ℝ)^(-1/2 : ℝ)*originalSourceBase A Dv) := by
      unfold originalIdentityFeedbackConstant
      ring
    _  ≤  originalIdentityFeedbackConstant*((q : ℝ)^2*(d : ℝ)^(-1/2 : ℝ)*originalSourceBase A Dv) := by
      apply mul_le_mul_of_nonneg_left _ originalIdentityFeedbackConstant_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqq hs)
        (originalSourceBase_nonneg hA Dv)
    _  ≤  _ := mul_le_mul_of_nonneg_left
      (originalSourceBase_q_square_dimension_le_target d N Dv q hA)
      originalIdentityFeedbackConstant_pos.le

/-- Conditional-on-window diagonal failure pays only the Wishart and
invariant-truncation tails. The actual full inverse is supplied by that window. -/
theorem identityDiagonalEnergy_failure_on_window_le (hd : 0 < d)
    (hcal : (d : ℝ)^2/8  ≤  (m : ℝ)) (q : ℕ) (hq : 0 < q)
    {γ : ℝ} (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) :
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      (1024*(q : ℝ))^2/(d : ℝ) < traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v}  ≤ 
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) + ENNReal.ofReal ((1 : ℝ)/16^q) := by
  have hsub : {v : Fin m → Fin d → ℝ |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      (1024*(q : ℝ))^2/(d : ℝ) < traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v} ⊆
      {v | 4096 < WishartProjection.wishartStatistic v} ∪
      {v | (1024*(q : ℝ))^2/(d : ℝ) < truncatedIdentityDiagonalEnergy v} := by
    intro v hv
    by_cases hstat : WishartProjection.wishartStatistic v  ≤  4096
    · apply Or.inr
      have hg : identityTruncationGood v :=
        ⟨(gramMatrix_inverse_of_offdiag_window v hγ hγ1 hv.1).1, hstat⟩
      change (1024*(q : ℝ))^2/(d : ℝ) < truncatedIdentityDiagonalEnergy v
      rw [truncatedIdentityDiagonalEnergy_eq_of_good v hg]
      simpa only [traceFreeIdentityDiagonal, dotProduct, ←pow_two] using hv.2
    · exact Or.inl (lt_of_not_ge hstat)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    (WishartProjection.wishartStatistic_tail_le hd hcal)
    (truncatedIdentityDiagonalEnergy_failure_le hd q hq)))

/-- Every true shorter inverse cap is allowed, in particular the literal
T-2 needed by the comparison. The original source, all coefficients and the
actual coupled feedback scalar are retained in the measured event. -/
theorem eventually_originalSource_identityFeedback_failure_le (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀ τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ) →
      M  ≤  mpLongInverseCap κ d N →
      ∀ (m : ℕ) (γ : ℝ), 0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧ ‖H2Covariance.h2Gram v‖  ≤  2 ∧
        originalIdentityFeedbackConstant*rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A <
          |identityFeedbackScalar v (combinationVector H (mpInversePolynomial γ M) v)|}  ≤ 
            ENNReal.ofReal (1/(32*(d : ℝ)^2)) := by
  filter_upwards [eventually_combination_inverseEnergy_failure_le κ hκ,
    eventually_identityDiagonalEnergy_Markov_ratio ε, eventually_sharpenedTraceOrder ε,
    eventually_ge_atTop (2 : ℕ)] with d hevent hratio ho hd H N Dv M A hH hsize hL1 hbudget hM
  intro m γ hm hcal hγ hγ1
  let q := sharpenedTraceOrder ε d
  let p := mpInversePolynomial γ M
  let B := originalSourceEnergyRadius A Dv
  have hA : 0  ≤  A := (finiteCoefficientL1_nonneg H).trans hL1
  have hB : 0  ≤  B := originalSourceEnergyRadius_nonneg hA Dv
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ)  ≠  0 := hdpos.ne'
  have hq : 0 < q := ho.2.1
  have hmBound : m  ≤  d^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2  ≤  1 := by linarith only [hcal,hγ1]
    have hh := (div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    have hmr : (m : ℝ)  ≤  (d : ℝ)^2 := by simpa only [one_mul] using hh
    exact_mod_cast hmr
  have hmLower : (d : ℝ)^2/8  ≤  (m : ℝ) := by
    have hr : (1/8 : ℝ)  ≤  (m : ℝ)/(d : ℝ)^2 := by linarith only [hcal,hγ]
    have hh := (le_div_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    linarith
  have henergy := hevent H N Dv M A hH hsize hL1 hbudget hM m γ hm hcal hγ hγ1
  have hdiag := identityDiagonalEnergy_failure_on_window_le (by omega : 0 < d)
    hmLower q hq hγ hγ1
  have hsub : {v : Fin m → Fin d → ℝ |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖  ≤  2 ∧
      originalIdentityFeedbackConstant*rawRootPairOriginalNoise d q N Dv A <
        |identityFeedbackScalar v (combinationVector H p v)|} ⊆
      {v | 9*B^2 < combinationEnergy H p v} ∪
      {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        (1024*(q : ℝ))^2/(d : ℝ) < traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v} := by
    intro v hv
    by_cases he : 9*B^2 < combinationEnergy H p v
    · exact Or.inl he
    · apply Or.inr
      refine ⟨hv.1, ?_⟩
      apply lt_of_not_ge
      intro hy
      have hu : combinationVector H p v ⬝ᵥ combinationVector H p v  ≤  9*B^2 := le_of_not_gt he
      have hs := identityFeedbackScalar_abs_le_of_diagonal_energy (by omega : 1  ≤  d)
        hmBound v hγ hγ1 hv.1 hv.2.1 q (combinationVector H p v) hB hy hu
      exact (not_lt_of_ge (hs.trans
        (identityFeedbackScalarRadius_le_original_noise d N Dv q hq hA))) hv.2.2
  calc
    _  ≤  _ := (measure_mono hsub).trans (measure_union_le _ _)
    _  ≤  ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096) +
        (ENNReal.ofReal (1/(128*(d : ℝ)^2)) + ENNReal.ofReal ((1 : ℝ)/16^q)) :=
      add_le_add henergy hdiag
    _  ≤  ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096) +
        (ENNReal.ofReal (1/(128*(d : ℝ)^2)) + ENNReal.ofReal (1/(128*(d : ℝ)^2))) := by
      exact add_le_add le_rfl (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hratio))
    _  ≤  _ := by
      rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ)  ≤  1/(128*(d : ℝ)^2)) (by positivity),
        ←ENNReal.ofReal_add (by positivity : (0 : ℝ)  ≤  (d : ℝ)^(-2 : ℤ)/4096) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [_root_.zpow_neg, _root_.zpow_ofNat]
      field_simp [hd0]
      norm_num

end EllipsoidFitting.Graph.ProjectedIdentityFeedback

end
