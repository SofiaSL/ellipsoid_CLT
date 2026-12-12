import graph.vertical.raw_evaluation
import graph.product_gaussian_polynomial_ibp
import linalg.psd
import random_matrix.gaussian

/-!
# Lifted inverse energy event

This module collects the following parts, each in its own section:

- `raw_symmetry`: Symmetry of raw Marchenko--Pastur corrections
- `lifted_inverse_transfer`: Deterministic inverse approximation after the actual constraint lift
- `lifted_inverse_energy_event`: An explicit Gaussian event for the actual lift amplification
-/

/-! ## `raw_symmetry` -/

section

/-!
# Symmetry of raw Marchenko--Pastur corrections

The outer leaves of a wrapped shape have equal incidences, so raw vertical
outputs are symmetric even when the framed input has no symmetry. The inverse
correction preserves symmetry because the lift is a sum of rank-one matrices.
These statements include singular Gram matrices and exceptional dimensions.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting

variable {d m : ℕ}

theorem liftMap_isSymm (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (liftMap v w).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem projS_isSymm (v : Fin m → Fin d → ℝ) (X : Mat d) :
    (projS v X).IsSymm := by
  rw [projS_apply]
  exact liftMap_isSymm _ _

theorem calR_isSymm (v : Fin m → Fin d → ℝ) : (calR v).IsSymm :=
  liftMap_isSymm _ _

theorem corrPrimal_isSymm (v : Fin m → Fin d → ℝ) (z : ℝ) {X : Mat d}
    (hX : X.IsSymm) : (corrPrimal v z X).IsSymm := by
  change (((1 - z)⁻¹ : ℝ) • (z • X - projS v X)).IsSymm
  exact ((hX.smul z).sub (projS_isSymm _ _)).smul _

namespace Graph

namespace FramedShape

theorem matrix_isSymm {τ : FramedShape} (hτ : τ.BoundarySymmetric)
    (v : Fin m → Fin d → ℝ) : (τ.toShape.matrix v).IsSymm :=
  BipartiteShape.matrix_isSymm _ (τ.transposeIso hτ) v

theorem stem_wrap_matrix_isSymm (l : ℕ) (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : ((stem l (wrap τ)).toShape.matrix v).IsSymm :=
  matrix_isSymm (stem_boundarySymmetric l (wrap_boundarySymmetric τ)) v

theorem stem_leaf_matrix_isSymm (l : ℕ) (v : Fin m → Fin d → ℝ) :
    ((stem l leaf).toShape.matrix v).IsSymm :=
  matrix_isSymm (stem_boundarySymmetric l leaf_boundarySymmetric) v

end FramedShape

namespace VerticalRawEvaluation

open ProperRecursion

theorem verticalLevel_isSymm (v : Fin m → Fin d → ℝ) (l : ℕ)
    (H : FramedCombination) : (verticalLevel v l H).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [verticalLevel, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [(FramedShape.stem_wrap_matrix_isSymm l τ v).apply]

theorem rawVerticalLeading_isSymm (v : Fin m → Fin d → ℝ) (z : ℝ) (N : ℕ)
    (H : FramedCombination) : (rawVerticalLeading v z N H).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [rawVerticalLeading, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [(verticalLevel_isSymm v l H).apply]

theorem verticalLevel_isPolyFn (H : FramedCombination) (l : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => verticalLevel v l H i j) := by
  simp only [verticalLevel, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply IsPolyFn.sum
  intro τ _
  exact (((FramedShape.stem l (FramedShape.wrap τ)).toShape.matrix_isPolyFn i j).smul
    ((-1 : ℝ) ^ l)).smul (H τ)

theorem rawVerticalLeading_isPolyFn (H : FramedCombination) (z : ℝ) (N : ℕ)
    (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => rawVerticalLeading v z N H i j) := by
  simp only [rawVerticalLeading, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply IsPolyFn.sum
  intro l _
  exact (verticalLevel_isPolyFn H l i j).smul _

theorem seedLevel_isSymm (v : Fin m → Fin d → ℝ) (l : ℕ) :
    (seedLevel v l).IsSymm :=
  (FramedShape.stem_leaf_matrix_isSymm l v).smul _

theorem rawSeedLeading_isSymm (v : Fin m → Fin d → ℝ) (z : ℝ) (N : ℕ) :
    (rawSeedLeading v z N).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [rawSeedLeading, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [(seedLevel_isSymm v l).apply]

theorem rawSeedLeading_isPolyFn (z : ℝ) (N : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => rawSeedLeading v z N i j) := by
  simp only [rawSeedLeading, seedLevel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply IsPolyFn.sum
  intro l _
  exact (((FramedShape.stem l FramedShape.leaf).toShape.matrix_isPolyFn i j).smul
    ((-1 : ℝ) ^ l)).smul _

end VerticalRawEvaluation
end Graph
end EllipsoidFitting

end

/-! ## `lifted_inverse_transfer` -/

section

/-! # Deterministic inverse approximation after the actual constraint lift

An entrywise error in the sample-space inverse is amplified by at most the
square of the total sample energy. This deliberately coarse polynomial loss
is sufficient for a logarithmic inverse cap: an inverse error of order d^-6
and total sample energy O(d²) give a lifted error of order d^-2.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalInverse

variable {d m : ℕ}

private theorem dot_self_nonneg (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

noncomputable def sampleSquaredNormSum (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ i, v i ⬝ᵥ v i

theorem sampleSquaredNormSum_nonneg (v : Fin m → Fin d → ℝ) :
    0 ≤ sampleSquaredNormSum v :=
  Finset.sum_nonneg (fun _ _ => dot_self_nonneg _)

private theorem rankOne_quadratic (a x : Fin d → ℝ) :
    x ⬝ᵥ (vecMulVec a a *ᵥ x)=(a ⬝ᵥ x)^2 := by
  rw [vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,
    dotProduct_comm x a,sq]

/-- A single actual rank-one form has its exact Euclidean energy radius. -/
theorem rankOne_qfBound (a : Fin d → ℝ) : QFBound (vecMulVec a a) (a ⬝ᵥ a) := by
  refine ⟨Matrix.IsSymm.ext (fun i j => by simp [vecMulVec,mul_comm]),fun x => ?_⟩
  rw [rankOne_quadratic,abs_of_nonneg (sq_nonneg _)]
  simpa only [dotProduct,pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) a x

/-- Every lift has an explicit weighted sample-energy bound. -/
theorem liftMap_qfBound (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    QFBound (liftMap v w) (∑ i,|w i| *(v i ⬝ᵥ v i)) := by
  exact QFBound.sum Finset.univ (fun i _ => (rankOne_qfBound (v i)).smul (w i))

theorem liftMap_qfBound_of_abs_le (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ)
    {B : ℝ} (hw : ∀ i,|w i|≤ B) :
    QFBound (liftMap v w) (B*sampleSquaredNormSum v) := by
  apply (liftMap_qfBound v w).mono
  calc
    _ ≤ ∑ i,B*(v i ⬝ᵥ v i) := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_right (hw i) (dot_self_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Control an inverse error only after both the actual constraint map and
its actual lift have been applied. No invertibility or probabilistic premise
is needed for this finite deterministic transfer. -/
theorem lifted_matrix_error_qfBound (v : Fin m → Fin d → ℝ) {H : Mat d}
    {R η : ℝ} (hH : QFBound H R) (_hR : 0 ≤ R) (hη : 0 ≤ η)
    (E : Mat m) (hE : ∀ i j,|E i j|≤η) :
    QFBound (liftMap v (E *ᵥ constraintMap v H))
      (η*R*(sampleSquaredNormSum v)^2) := by
  have hw (i : Fin m) : |(E *ᵥ constraintMap v H) i|≤η*R*sampleSquaredNormSum v := by
    change |∑ j,E i j*constraintMap v H j|≤_
    calc
      _ ≤ ∑ j,|E i j*constraintMap v H j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j,|E i j| *|constraintMap v H j| := by simp only [abs_mul]
      _ ≤ ∑ j,η*(R*(v j ⬝ᵥ v j)) := Finset.sum_le_sum (fun j _ =>
        mul_le_mul (hE i j) (hH.2 (v j)) (abs_nonneg _) hη)
      _ = _ := by simp only [← Finset.mul_sum,sampleSquaredNormSum];ring
  convert liftMap_qfBound_of_abs_le v (E *ᵥ constraintMap v H) hw using 1
  ring

/-- Each matrix entry is bounded by its true Euclidean operator norm. -/
theorem abs_entry_le_l2_opNorm (E : Mat m) (i j : Fin m) : |E i j|≤‖E‖ := by
  let z : EuclideanSpace ℝ (Fin m) := PiLp.single 2 j (1 : ℝ)
  have hM := E.l2_opNorm_mulVec z
  have hc := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin m) ℝ).symm (E *ᵥ z)) i
  have hz : ‖z‖=1 := by simp [z]
  have heq : ((EuclideanSpace.equiv (Fin m) ℝ).symm (E *ᵥ z)) i=E i j := by
    change (E *ᵥ Pi.single j (1 : ℝ)) i=E i j
    rw [Matrix.mulVec_single_one]
    rfl
  calc
    _ = ‖((EuclideanSpace.equiv (Fin m) ℝ).symm (E *ᵥ z)) i‖ := by rw [heq,Real.norm_eq_abs]
    _ ≤ _ := hc
    _ ≤ ‖E‖ := hM.trans_eq (by rw [hz,mul_one])

/-- Replacing the sample-space inverse by K constructs the genuine primal
inverse approximant; its sign matches the vertical correction. -/
noncomputable def primalInverseApproximation (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (K : Mat m) : Mat d →ₗ[ℝ] Mat d :=
  (1-γ)⁻¹ • (liftMap v ∘ₗ Matrix.mulVecLin K ∘ₗ constraintMap v-γ • LinearMap.id)

/-- Exact cancellation with corrPrimal isolates only the lifted inverse error. -/
theorem primalInverseApproximation_add_corrPrimal (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (K : Mat m) (H : Mat d) :
    primalInverseApproximation v γ K H+corrPrimal v γ H=
      (1-γ)⁻¹ • liftMap v ((K-(gramMatrix v)⁻¹) *ᵥ constraintMap v H) := by
  change (1-γ)⁻¹ • (liftMap v (K *ᵥ constraintMap v H)-γ • H)+
    (1-γ)⁻¹ • (γ • H-liftMap v ((gramMatrix v)⁻¹ *ᵥ constraintMap v H))=_
  rw [← smul_add]
  congr 1
  rw [Matrix.sub_mulVec,map_sub]
  abel

/-- A deterministic approximation of the sample-space inverse gives an
actual d-by-d correction bound, including the amplification from the lift. -/
theorem primalInverseApproximation_qfBound (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (K : Mat m) {H : Mat d} {R η : ℝ} (hH : QFBound H R) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hK : ∀ i j,|(K-(gramMatrix v)⁻¹) i j|≤η) :
    QFBound (primalInverseApproximation v γ K H+corrPrimal v γ H)
      (|(1-γ)⁻¹| *(η*R*(sampleSquaredNormSum v)^2)) := by
  rw [primalInverseApproximation_add_corrPrimal]
  exact (lifted_matrix_error_qfBound v hH hR hη _ hK).smul _

/-- Spectral operator-norm inverse error can be passed directly to the
actual lifted primal correction. -/
theorem primalInverseApproximation_qfBound_of_opNorm
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (K : Mat m) {H : Mat d} {R η : ℝ}
    (hH : QFBound H R) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hK : ‖K-(gramMatrix v)⁻¹‖≤η) :
    QFBound (primalInverseApproximation v γ K H+corrPrimal v γ H)
      (|(1-γ)⁻¹| *(η*R*(sampleSquaredNormSum v)^2)) :=
  primalInverseApproximation_qfBound v γ K hH hR hη
    (fun i j => (abs_entry_le_l2_opNorm _ i j).trans hK)

/-- The admissible aspect window costs only the uniform scalar factor four. -/
theorem primalInverseApproximation_qfBound_aspect_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : γ ≤ 3/4)
    (K : Mat m) {H : Mat d} {R η : ℝ} (hH : QFBound H R) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hK : ∀ i j,|(K-(gramMatrix v)⁻¹) i j|≤η) :
    QFBound (primalInverseApproximation v γ K H+corrPrimal v γ H)
      (4*η*R*(sampleSquaredNormSum v)^2) := by
  have hpos : 0 < 1-γ := by linarith
  have hc : |(1-γ)⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    have hh : (1 : ℝ)/(1-γ)≤4 := (div_le_iff₀ hpos).mpr (by linarith)
    simpa only [one_div] using hh
  apply (primalInverseApproximation_qfBound v γ K hH hR hη hK).mono
  exact (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (mul_nonneg hη hR) (sq_nonneg _))).trans_eq (by ring)

/-- A sixth-power inverse approximation survives the actual lift with the
second-power dimension loss required by the long-cap comparison. -/
theorem primalInverseApproximation_qfBound_dimension_spent
    (v : Fin m → Fin d → ℝ) (hd : 0 < d) {γ B : ℝ} (hγ : γ ≤ 3/4)
    (K : Mat m) {H : Mat d} {R η : ℝ} (hH : QFBound H R) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hK : ∀ i j,|(K-(gramMatrix v)⁻¹) i j|≤η)
    (hηd : η≤1/(d : ℝ)^6) (henergy : sampleSquaredNormSum v≤ B*(d : ℝ)^2) :
    QFBound (primalInverseApproximation v γ K H+corrPrimal v γ H)
      (4*B^2*R/(d : ℝ)^2) := by
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hsq := pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) henergy 2
  apply (primalInverseApproximation_qfBound_aspect_window v hγ K hH hR hη hK).mono
  calc
    _ ≤ (4*(1/(d : ℝ)^6)*R)*(B*(d : ℝ)^2)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hηd (by norm_num : (0 : ℝ)≤4)) hR)
        hsq (sq_nonneg _) (by positivity)
    _ = _ := by field_simp [hd0]

end EllipsoidFitting.Graph.VerticalInverse

end

/-! ## `lifted_inverse_energy_event` -/

section

/-! # An explicit Gaussian event for the actual lift amplification

Only the first moment of the total sample energy is needed. A coarse fourth
power dimension threshold leaves ample polynomial room in a logarithmic MP
inverse approximation and has failure at most one eighth of d^-2.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical NNReal ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalInverse

variable {d m : ℕ}

theorem sampleSquaredNormSum_isPolyFn :
    IsPolyFn (sampleSquaredNormSum : (Fin m → Fin d → ℝ) → ℝ) := by
  unfold sampleSquaredNormSum dotProduct
  exact IsPolyFn.sum Finset.univ (fun i _ => IsPolyFn.sum Finset.univ
    (fun j _ => (IsPolyFn.coord i j).mul (IsPolyFn.coord i j)))

/-- A single actual sample coordinate has variance 1/d. -/
theorem integral_sample_coordinate_sq (i : Fin m) (j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,v i j^2 ∂gaussianSample d m)=1/(d : ℝ) := by
  rw [← gaussianSample_eq_map_curry,integral_map_equiv]
  change (∫ v : Fin m × Fin d → ℝ,v (i,j)^2
    ∂Measure.pi (fun _ => gaussianReal 0 (d : ℝ≥0)⁻¹))=1/(d : ℝ)
  calc
    _ = ∫ x : ℝ,x^2 ∂gaussianReal 0 (d : ℝ≥0)⁻¹ :=
      integral_comp_eval (X := fun _ : Fin m × Fin d => ℝ)
        (μ := fun _ => gaussianReal 0 (d : ℝ≥0)⁻¹) (i := (i,j)) (f := fun x : ℝ => x^2)
        (gaussian_pow_integrable (d : ℝ≥0)⁻¹ 2).aestronglyMeasurable
    _ = _ := by rw [gaussian_moment_two];simp only [NNReal.coe_inv,NNReal.coe_natCast,one_div]

/-- The actual total squared sample norm has expectation exactly m. -/
theorem integral_sampleSquaredNormSum (hd : 0 < d) :
    (∫ v : Fin m → Fin d → ℝ,sampleSquaredNormSum v ∂gaussianSample d m)=(m : ℝ) := by
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hc (i : Fin m) (j : Fin d) : Integrable (fun v : Fin m → Fin d → ℝ => v i j^2)
      (gaussianSample d m) := ((IsPolyFn.coord i j).pow 2).integrable
  have hr (i : Fin m) : Integrable (fun v : Fin m → Fin d → ℝ => ∑ j,v i j^2)
      (gaussianSample d m) := integrable_finsetSum _ (fun j _ => hc i j)
  calc
    _ = ∫ v : Fin m → Fin d → ℝ,∑ i,∑ j,v i j^2 ∂gaussianSample d m := by
      congr 1
      funext v
      simp only [sampleSquaredNormSum,dotProduct,pow_two]
    _ = ∑ i,∫ v : Fin m → Fin d → ℝ,∑ j,v i j^2 ∂gaussianSample d m :=
      integral_finsetSum _ (fun i _ => hr i)
    _ = ∑ i,∑ j,∫ v : Fin m → Fin d → ℝ,v i j^2 ∂gaussianSample d m := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => hc i j)
    _ = _ := by simp only [integral_sample_coordinate_sq,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul];field_simp [hd0]

/-- Markov's inequality on the genuine sample energy, with no quantile or
unproved random-matrix estimate as an input. -/
theorem sampleSquaredNormSum_tail_le (hd : 0 < d) {T : ℝ} (hT : 0 < T) :
    gaussianSample d m {v | T< sampleSquaredNormSum v}≤ ENNReal.ofReal ((m : ℝ)/T) := by
  have hint := (sampleSquaredNormSum_isPolyFn (d := d) (m := m)).integrable.div_const T
  have hpos : 0 ≤ᵐ[gaussianSample d m] (fun v => sampleSquaredNormSum v/T) :=
    Filter.Eventually.of_forall (fun v => div_nonneg (sampleSquaredNormSum_nonneg v) hT.le)
  calc
    _ ≤ ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ,sampleSquaredNormSum v/T ∂gaussianSample d m) :=
      hint.measure_le_integral hpos (fun v hv => (le_div_iff₀ hT).mpr (by simpa using hv.le))
    _ = _ := by rw [integral_div,integral_sampleSquaredNormSum hd]

/-- The deliberately coarse event already spends only an eighth of the
available inverse-square failure probability. -/
theorem sampleSquaredNormSum_tail_four_dimension_four (hd : 0 < d)
    (hm : (m : ℝ)≤(d : ℝ)^2/2) :
    gaussianSample d m {v | 4*(d : ℝ)^4< sampleSquaredNormSum v}≤
      ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hd0 : (d : ℝ)≠0 := hdR.ne'
  apply (sampleSquaredNormSum_tail_le hd (by positivity : 0<4*(d : ℝ)^4)).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((d : ℝ)^2/2)/(4*(d : ℝ)^4) := div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp [hd0]; ring

/-- On the explicit event, a tenth-power inverse error yields the target
second-power error after the actual lift. -/
theorem primalInverseApproximation_qfBound_on_energy_event
    (v : Fin m → Fin d → ℝ) (hd : 0 < d) {γ : ℝ} (hγ : γ≤3/4)
    (K : Mat m) {H : Mat d} {R η : ℝ} (hH : QFBound H R) (hR : 0≤ R) (hη : 0≤η)
    (hK : ∀ i j,|(K-(gramMatrix v)⁻¹) i j|≤η) (hηd : η≤1/(d : ℝ)^10)
    (henergy : sampleSquaredNormSum v≤4*(d : ℝ)^4) :
    QFBound (primalInverseApproximation v γ K H+corrPrimal v γ H)
      (64*R/(d : ℝ)^2) := by
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hsq := pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) henergy 2
  apply (primalInverseApproximation_qfBound_aspect_window v hγ K hH hR hη hK).mono
  calc
    _ ≤ (4*(1/(d : ℝ)^10)*R)*(4*(d : ℝ)^4)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hηd (by norm_num : (0 : ℝ)≤4)) hR)
        hsq (sq_nonneg _) (by positivity)
    _ = _ := by field_simp [hd0]; ring

/-- The inverse approximation is the only further bad event needed for
the lifted correction; the sample-energy failure has an explicit Gaussian
bound independent of the input graph expansion. -/
theorem primalInverseApproximation_failure_le (hd : 0 < d)
    (hm : (m : ℝ)≤(d : ℝ)^2/2) {γ R : ℝ} (hγ : γ≤3/4) (hR : 0≤ R)
    (K : (Fin m → Fin d → ℝ) → Mat m) (H : (Fin m → Fin d → ℝ) → Mat d) :
    gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
      (primalInverseApproximation v γ (K v) (H v)+corrPrimal v γ (H v))
      (64*(1+R)/(d : ℝ)^2)}≤
      gaussianSample d m {v | ¬‖K v-(gramMatrix v)⁻¹‖≤1/(d : ℝ)^10}+
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  have hsub : {v | QFBound (H v) R ∧ ¬QFBound
      (primalInverseApproximation v γ (K v) (H v)+corrPrimal v γ (H v))
      (64*(1+R)/(d : ℝ)^2)} ⊆
      {v | ¬‖K v-(gramMatrix v)⁻¹‖≤1/(d : ℝ)^10} ∪
        {v | 4*(d : ℝ)^4< sampleSquaredNormSum v} := by
    intro v hv
    by_cases hK : ‖K v-(gramMatrix v)⁻¹‖≤1/(d : ℝ)^10
    · by_cases he : 4*(d : ℝ)^4< sampleSquaredNormSum v
      · exact Or.inr he
      · exfalso
        apply hv.2
        apply (primalInverseApproximation_qfBound_on_energy_event v hd hγ (K v) hv.1 hR
          (by positivity : (0 : ℝ)≤1/(d : ℝ)^10)
          (fun i j => (abs_entry_le_l2_opNorm _ i j).trans hK) le_rfl (le_of_not_gt he)).mono
        exact div_le_div_of_nonneg_right (by linarith : 64*R≤64*(1+R)) (sq_nonneg _)
    · exact Or.inl hK
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (sampleSquaredNormSum_tail_four_dimension_four hd hm)))

end EllipsoidFitting.Graph.VerticalInverse

end
