import proof.vertical.fresh_split
import graph.offdiag.lift
import graph.middle.tail_envelope
import graph.radial.gaussian_concrete_stein

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling MPInsertion.GaussianIBP
  CompressedLiftGram ProperRecursion VerticalLongFiniteCoefficients
  OriginalEstimatesProof RadialGaussianStein
variable {d m : ℕ}

/-- The literal receiver sum is a single inverse lift, with the signs of
all scalar coefficients preserved. -/
theorem sum_smul_inverseCoordinateReceiver_eq_lift (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) :
    (∑ r, w r • inverseCoordinateReceiver v r) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ w) := by
  simp only [inverseCoordinateReceiver, Finset.smul_sum, smul_smul,
    offdiagLift_eq_sum, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm]

/-- A scalar supremum bound controls the whole signed inverse lift on the
original MP event. Only the elementary row-count bound is needed. -/
theorem norm_sum_smul_inverseCoordinateReceiver_le (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) {γ J : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hJ : 0 ≤ J) (hw : ∀ r, |w r| ≤ J) :
    ‖∑ r, w r • inverseCoordinateReceiver v r‖ ≤ 200*(d : ℝ)*J := by
  have hdot : w ⬝ᵥ w ≤ ((d : ℝ)*J)^2 := by
    calc
      _ = ∑ r, (w r)^2 := by simp only [dotProduct, pow_two]
      _ ≤ ∑ _r : Fin m, J^2 := Finset.sum_le_sum (fun r _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w r)) (hw r) 2)
      _ = (m : ℝ)*J^2 := by simp
      _ ≤ (d : ℝ)^2*J^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg J)
      _ = ((d : ℝ)*J)^2 := (mul_pow _ _ _).symm
  have hb := offdiagLift_mulVec_qfBound_of_mp_window v hγ hγ1 hG
    (offdiagGram v)⁻¹ w (C := 100) (r := (d : ℝ)*J)
    (by norm_num) (by positivity)
    (MPInverse.norm_inverse_le_of_mp_window hγ hγ1 hG) hdot
  rw [sum_smul_inverseCoordinateReceiver_eq_lift]
  calc
    _ ≤ 2*100*((d : ℝ)*J) := MiddleTailSourceVariance.norm_le_of_qfBound hb (by positivity)
    _ = _ := by ring

/-- The initial split inherits the inverse-lift bound for arbitrary bounded
multipliers. No cancellation or independence is assumed here. -/
theorem norm_initialSplit_weighted_sum_le (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (w : Fin m → ℝ)
    {γ B J : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hB : 0 ≤ B) (hJ : 0 ≤ J) (hw : ∀ r, |w r| ≤ B)
    (hq : ∀ r, |maskedInitialFreshCoefficient H b v r| ≤ J) :
    ‖∑ r, w r • splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖ ≤
      200*B*(d : ℝ)*J := by
  simp only [splitInitialCoefficient_eq_masked_scalar, smul_smul]
  calc
    _ ≤ 200*(d : ℝ)*(B*J) :=
      norm_sum_smul_inverseCoordinateReceiver_le v _ hγ hγ1 hm hG
        (mul_nonneg hB hJ) (fun r => by
          rw [abs_mul]
          exact mul_le_mul (hw r) (hq r) (abs_nonneg _) hB)
    _ = _ := by ring

/-- The finite scalar maximum is expressed by its usual real Pi norm, also
covering the empty sample. -/
theorem norm_initialSplit_weighted_sum_le_pi_norm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (w : Fin m → ℝ)
    {γ B : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hB : 0 ≤ B) (hw : ∀ r, |w r| ≤ B) :
    ‖∑ r, w r • splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖ ≤
      200*B*(d : ℝ)*‖fun r => maskedInitialFreshCoefficient H b v r‖ := by
  exact norm_initialSplit_weighted_sum_le H v b w hγ hγ1 hm hG hB (norm_nonneg _) hw
    (fun r => by simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (fun r => maskedInitialFreshCoefficient H b v r) r)

/-- On MP, failure of the split variance gate forces a large literal scalar
coefficient. The implication is not asserted away from MP. -/
theorem exists_masked_coefficient_gt_of_bad_splitVariance (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) {γ J : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (hJ : 0 ≤ J)
    (hbad : ¬ QFBound
      (∑ r, (splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r)^2)
      (40000*(d : ℝ)*J^2)) :
    ∃ r, J < |maskedInitialFreshCoefficient H b v r| := by
  by_contra h
  push Not at h
  apply hbad
  simpa only [splitInitialCoefficient_eq_masked_scalar] using
    weighted_inverseCoordinateReceiver_square_qfBound v
      (fun r => maskedInitialFreshCoefficient H b v r) hγ hγ1 hG hJ h

/-- A useful maximum-norm form of the bad-variance implication. -/
theorem pi_norm_masked_coefficient_gt_of_bad_splitVariance (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) {γ J : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (hJ : 0 ≤ J)
    (hbad : ¬ QFBound
      (∑ r, (splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r)^2)
      (40000*(d : ℝ)*J^2)) :
    J < ‖fun r => maskedInitialFreshCoefficient H b v r‖ := by
  obtain ⟨r,hr⟩ := exists_masked_coefficient_gt_of_bad_splitVariance H v b hγ hγ1 hG hJ hbad
  have hn : |maskedInitialFreshCoefficient H b v r| ≤
      ‖fun r => maskedInitialFreshCoefficient H b v r‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (fun r => maskedInitialFreshCoefficient H b v r) r
  exact hr.trans_le hn

/-- On the bad variance part of MP, the first norm moment is dominated by
one scalar 128th moment divided by the threshold to power127. -/
theorem norm_initialSplit_weighted_bad_sum_le_scalar128 (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (w : Fin m → ℝ)
    {γ B J : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hB : 0 ≤ B) (hJ : 0 < J) (hw : ∀ r, |w r| ≤ B)
    (hbad : ¬ QFBound
      (∑ r, (splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r)^2)
      (40000*(d : ℝ)*J^2)) :
    ‖∑ r, w r • splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖ ≤
      200*B*(d : ℝ)*‖fun r => maskedInitialFreshCoefficient H b v r‖^128/J^127 := by
  let Q : ℝ := ‖fun r => maskedInitialFreshCoefficient H b v r‖
  have hQ0 : 0 ≤ Q := norm_nonneg _
  have hQ : J < Q :=
    pi_norm_masked_coefficient_gt_of_bad_splitVariance H v b hγ hγ1 hG hJ.le hbad
  have hpow : J^127 ≤ Q^127 := pow_le_pow_left₀ hJ.le hQ.le 127
  have hscalar : Q ≤ Q^128/J^127 := by
    apply (le_div_iff₀ (pow_pos hJ _)).mpr
    calc
      _ ≤ Q*Q^127 := mul_le_mul_of_nonneg_left hpow hQ0
      _ = Q^128 := (pow_succ' Q 127).symm
  calc
    _ ≤ 200*B*(d : ℝ)*Q :=
      norm_initialSplit_weighted_sum_le_pi_norm H v b w hγ hγ1 hm hG hB hw
    _ ≤ 200*B*(d : ℝ)*(Q^128/J^127) :=
      mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ = _ := by dsimp [Q];ring

/-- The bounded concrete radial split has a deterministic linear scalar-maximum
bound on MP, uniformly in dimension and mask. -/
theorem exists_initialSplit_concrete_radial_norm_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (d m : ℕ), 0 < d → ∀ (H : FramedCombination)
      (v : Fin m → Fin d → ℝ) (b : Fin m → Bool),
      ∀ γ : ℝ, 1/4 ≤ γ → γ ≤ 3/4 → (m : ℝ) ≤ (d : ℝ)^2 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖∑ r, concreteRadialZeta d (v r) •
        splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r‖ ≤
        200*B*(d : ℝ)*‖fun r => maskedInitialFreshCoefficient H b v r‖ := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_concreteRadialStein_uniform_bounds
  refine ⟨B,hB,?_⟩
  intro d m hd H v b γ hγ hγ1 hm hG
  exact norm_initialSplit_weighted_sum_le_pi_norm H v b _ hγ hγ1 hm hG hB.le
    (fun r => (hbound d (by omega) (v r)).1)

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
