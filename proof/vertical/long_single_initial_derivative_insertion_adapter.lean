import proof.radial.conditional_matrix_moment
import proof.vertical.long_single_initial_split_mp_norm
import proof.vertical.long_single_initial_split_decay
import proof.vertical.long_single_initial
import proof.jacobi_kernel_events
import graph.radial.gaussian
import graph.vertical.tail_variance
import proof.vertical.long_single_initial_used_source_moment
import proof.vertical.long_single_initial_angular_adapter
import proof.assembly

/-!
# Long single initial derivative insertion adapter

This module collects the following parts, each in its own section:

- `fresh_split_radial_moment`
- `long_single_initial_split_bad_comparison`
- `long_single_initial_split_good_moment`
- `long_single_initial_average_bounded_tail`
- `long_single_initial_average_radial_tail`
- `long_single_initial_radial_correction_adapter`
- `long_single_initial_used_tail`
- `long_single_initial_derivative_insertion_adapter`
-/

/-! ## `fresh_split_radial_moment` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open RadialGaussianStein RadialRowDecoupling ProperRecursion
  EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {d m : ℕ}

/-- Literal actual split, with bounded radial multipliers, restricted to its
own receiver-variance gate. This gate depends only on the frozen variables. -/
noncomputable def actualSplitVarianceGatedRadialSeries (H : FramedCombination)
    (b : Fin m → Bool) (ν : ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if QFBound (∑i,(splitFreshInverseRootCoefficient H v b i)^2) ν then
    ∑i,concreteRadialZeta d (v i) • splitFreshInverseRootCoefficient H v b i else 0

theorem measurableSet_actualSplitVarianceGate (H : FramedCombination)
    (b : Fin m → Bool) (ν : ℝ) :
    MeasurableSet {v : Fin m → Fin d → ℝ |
      QFBound (∑i,(splitFreshInverseRootCoefficient H v b i)^2) ν} := by
  apply measurableSet_qfBound
  apply Finset.measurable_sum
  intro i _
  apply measurable_pi_iff.mpr
  intro a
  apply measurable_pi_iff.mpr
  intro c
  simp only [pow_two,Matrix.mul_apply]
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_splitFreshInverseRootCoefficient H b i).eval_matrix (i:=a) (j:=j)).mul
    ((measurable_splitFreshInverseRootCoefficient H b i).eval_matrix (i:=j) (j:=c))

theorem measurable_actualSplitBoundedRadialSeries (H : FramedCombination)
    (b : Fin m → Bool) :
    Measurable (fun v : Fin m → Fin d → ℝ=>
      ∑i,concreteRadialZeta d (v i) • splitFreshInverseRootCoefficient H v b i) := by
  apply Finset.measurable_sum
  intro i _
  exact ((concreteRadialZeta_measurable d).comp (measurable_pi_apply i)).smul
    (measurable_splitFreshInverseRootCoefficient H b i)

@[fun_prop] theorem measurable_actualSplitVarianceGatedRadialSeries (H : FramedCombination)
    (b : Fin m → Bool) (ν : ℝ) :
    Measurable (actualSplitVarianceGatedRadialSeries (d:=d) H b ν) :=
  (measurable_actualSplitBoundedRadialSeries H b).ite
    (measurableSet_actualSplitVarianceGate H b ν) measurable_const

theorem actualSplitVarianceGatedRadialSeries_eq_frozen (H : FramedCombination)
    (b : Fin m → Bool) (ν : ℝ) (v : Fin m → Fin d → ℝ) :
    actualSplitVarianceGatedRadialSeries H b ν v=
      varianceGatedRadialSeries (frozenSplitCoefficient H b) (frozenRadialData b) ν v := by
  simp only [actualSplitVarianceGatedRadialSeries,varianceGatedRadialSeries,
    concreteRadialMatrixSeries,matrixSeries,splitFreshInverseRootCoefficient_eq_frozen]

/-- Every even norm moment of the actual gated split has the fixed-matrix
bound. The sample-dependent coefficient bridge is discharged, rather than
assumed; the resulting integrability permits Jensen averaging over masks. -/
theorem exists_actualSplit_radial_norm_moment_bound :
    ∃K : ℝ, 0< K ∧ ∀(d m : ℕ), 0< d → ∀(H : FramedCombination) (b : Fin m → Bool),
      ∀ν : ℝ, 0≤ν → ∀q : ℕ, 0< q →
      Integrable (fun v=>‖actualSplitVarianceGatedRadialSeries H b ν v‖^(2*q))
        (gaussianSample d m) ∧
      (∫v,‖actualSplitVarianceGatedRadialSeries H b ν v‖^(2*q) ∂gaussianSample d m) ≤
        (d : ℝ)*(((2*q : ℕ) : ℝ)*(K/(d : ℝ))*ν)^q := by
  obtain ⟨K,hK,hbound⟩ := exists_frozen_coefficient_radial_norm_moment_bound
  refine ⟨K,hK,?_⟩
  intro d m hd H b ν hν q hq
  have ht := hbound d m d hd b (frozenSplitCoefficient H b)
    (measurable_frozenSplitCoefficient H b)
    (fun z i=>splitFreshInverseRootCoefficient_isSymm H _ b i)
    (fun z i hi=>splitFreshInverseRootCoefficient_eq_zero_of_passive H _ b i hi)
    ν hν q hq
  simpa only [←actualSplitVarianceGatedRadialSeries_eq_frozen] using ht

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_split_bad_comparison` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling ProperRecursion
  CompressedLiftGram RadialGaussianStein
variable {d m : ℕ}

/-- A norm bound for a symmetric real matrix gives the original quadratic-form
bound, including the empty matrix convention. -/
theorem qfBound_of_symmetric_operatorNorm {n : ℕ} {M : Mat n} {R : ℝ}
    (hM : M.IsSymm) (hR : ‖M‖ ≤ R) : QFBound M R := by
  by_cases hn : n = 0
  · subst n
    refine ⟨hM,?_⟩
    intro x
    simp
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hsa : IsSelfAdjoint M := (isHermitian_iff_isSymm.mpr hM).isSelfAdjoint
  have h : QFBound (cfc (id : ℝ → ℝ) M) R := QFBound_cfc hM fun x hx => by
    simpa only [id_eq,Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans hR
  simpa only [cfc_id ℝ M hsa] using h

/-- The difference between the full bounded split and its own variance-gated
part is controlled pointwise by the scalar128 majorant on the MP event. -/
theorem initialSplit_bad_radial_comparison (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) {γ B J : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hB : 0 ≤ B) (hJ : 0 < J)
    (hw : ∀ r, |concreteRadialZeta d (v r)| ≤ B) :
    ‖(∑ r, concreteRadialZeta d (v r) •
        splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r) -
      actualSplitVarianceGatedRadialSeries (initialRootWeightedSource d H) b
        (40000*(d : ℝ)*J^2) v‖ ≤
      200*B*(d : ℝ)*‖fun r => maskedInitialFreshCoefficient H b v r‖^128/J^127 := by
  by_cases hV : QFBound
      (∑ r, (splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r)^2)
      (40000*(d : ℝ)*J^2)
  · simp only [actualSplitVarianceGatedRadialSeries, hV, ite_true, sub_self, norm_zero]
    positivity
  · simp only [actualSplitVarianceGatedRadialSeries, hV, ite_false, sub_zero]
    exact norm_initialSplit_weighted_bad_sum_le_scalar128 H v b _ hγ hγ1 hm hG hB hJ hw hV

/-- A single dimension-independent constant controls the full-minus-good
bounded radial split by the scalar128 majorant on the original MP event. -/
theorem exists_initialSplit_bad_radial_comparison :
    ∃ B : ℝ, 0 < B ∧ ∀ (d m : ℕ), 0 < d → ∀ (H : FramedCombination)
      (v : Fin m → Fin d → ℝ) (b : Fin m → Bool),
      ∀ (J γ : ℝ), 0 < J → 1/4 ≤ γ → γ ≤ 3/4 → (m : ℝ) ≤ (d : ℝ)^2 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖(∑ r, concreteRadialZeta d (v r) •
          splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r) -
        actualSplitVarianceGatedRadialSeries (initialRootWeightedSource d H) b
          (40000*(d : ℝ)*J^2) v‖ ≤
        200*B*(d : ℝ)*‖fun r => maskedInitialFreshCoefficient H b v r‖^128/J^127 := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_concreteRadialStein_uniform_bounds
  refine ⟨B,hB,?_⟩
  intro d m hd H v b J γ hJ hγ hγ1 hm hG
  exact initialSplit_bad_radial_comparison H v b hγ hγ1 hm hG hB.le hJ
    (fun r => (hbound d (by omega) (v r)).1)

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_split_good_moment` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate ProperRecursion

/-- The fixed-mask good-part64th moment has twenty-seven inverse dimension powers. -/
theorem radial_order32_moment_le {d F U K C : ℝ}
    (hd : 0< d) (hK : 0≤ K) (hU0 : 0≤ U)
    (hU : U≤ C*F^2*d^(-7/8 : ℝ)) :
    d*(64*K*U)^32 ≤ (64*K*C)^32*F^64/d^27 := by
  have hh : 64*K*U≤(64*K*C)*F^2*d^(-7/8 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hU (show 0≤64*K by positivity)
    nlinarith
  have hp28 : (d^(-7/8 : ℝ))^32=(d^28)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hd.le]
    norm_num only [show (-7/8 : ℝ)*(32 : ℕ)= -(28 : ℕ) by norm_num]
    simp only [Real.rpow_neg hd.le,Real.rpow_ofNat]
  calc
    _ ≤ d*((64*K*C)*F^2*d^(-7/8 : ℝ))^32 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 32) hd.le
    _ = (64*K*C)^32*F^64/d^27 := by
      rw [mul_pow,mul_pow,hp28,←pow_mul]
      norm_num only [show 2*32=64 by norm_num]
      field_simp [hd.ne']

/-- The chosen receiver-variance gate is exactly the scalar cutoff used in
its MP complement estimate. -/
theorem initialSplitVarianceRadius_mul_dimension (d Dv : ℕ) (A : ℝ) :
    (d : ℝ)*initialSplitVarianceRadius d Dv A=
      40000*(d : ℝ)*(8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)*(d : ℝ)^(-7/16 : ℝ))^2 := by
  have hp : ((d : ℝ)^(-7/16 : ℝ))^2=(d : ℝ)^(-7/8 : ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg d : (0 : ℝ)≤ d)]
    norm_num
  rw [mul_pow,hp]
  unfold initialSplitVarianceRadius
  ring

/-- Absorbing the binary cost in the coarser source degree preserves the
full inverse-seven-eighths dimension decay of the variance. -/
theorem initialSplitVarianceRadius_le_coarse (d Dv : ℕ) (A : ℝ) (hA : 0≤ A) :
    initialSplitVarianceRadius d Dv A≤
      (40000*32768^2)*(A*8^Dv)^2*(d : ℝ)^(-7/8 : ℝ) := by
  have hsize := binaryInitialSourceSize_le Dv A hA
  have hscale : 8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)≤32768*(A*8^Dv) := by
    nlinarith
  have hsquare := pow_le_pow_left₀
    (show 0≤8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv) by positivity) hscale 2
  unfold initialSplitVarianceRadius
  calc
    _ ≤ 40000*(32768*(A*8^Dv))^2*(d : ℝ)^(-7/8 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (by norm_num))
        (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    _ = _ := by ring

/-- The actual gated split has the64th moment required at the paper's radius.
The coarser degree factor absorbs binary decoupling without a log-budget cost. -/
theorem exists_initialSplit_good_norm64_bound_without_budget :
    ∃C : ℝ, 0< C ∧ ∀(d m : ℕ), 0< d →
      ∀(H : FramedCombination) (Dv : ℕ) (A : ℝ), 0≤ A → ∀b : Fin m → Bool,
      Integrable (fun v=>‖actualSplitVarianceGatedRadialSeries
        (initialRootWeightedSource d H) b ((d : ℝ)*initialSplitVarianceRadius d Dv A) v‖^64)
        (gaussianSample d m) ∧
      (∫v,‖actualSplitVarianceGatedRadialSeries (initialRootWeightedSource d H) b
        ((d : ℝ)*initialSplitVarianceRadius d Dv A) v‖^64 ∂gaussianSample d m) ≤
        C*(A*8^Dv)^64/(d : ℝ)^27 := by
  obtain ⟨K,hK,hbound⟩ := exists_actualSplit_radial_norm_moment_bound
  refine ⟨(64*K*(40000*32768^2))^32,by positivity,?_⟩
  intro d m hd H Dv A hA b
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hU : 0 ≤ initialSplitVarianceRadius d Dv A := by
    unfold initialSplitVarianceRadius
    positivity
  have hUbound := initialSplitVarianceRadius_le_coarse d Dv A hA
  have ht := hbound d m hd (initialRootWeightedSource d H) b
    ((d : ℝ)*initialSplitVarianceRadius d Dv A) (by positivity) 32 (by norm_num)
  have he : (64 : ℝ)*(K/(d : ℝ))*((d : ℝ)*initialSplitVarianceRadius d Dv A)=
      64*K*initialSplitVarianceRadius d Dv A := by field_simp
  simp only [show 2*32=64 by norm_num,Nat.cast_ofNat,he] at ht
  exact ⟨ht.1,ht.2.trans (radial_order32_moment_le hdR hK.le hU hUbound)⟩

/-- Compatibility wrapper with the original source-budget interface. -/
theorem exists_initialSplit_good_norm64_bound :
    ∃C : ℝ, 0< C ∧ ∀(d m : ℕ), 0< d →
      ∀(H : FramedCombination) (N Dv : ℕ) (A : ℝ), 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) → ∀b : Fin m → Bool,
      Integrable (fun v=>‖actualSplitVarianceGatedRadialSeries
        (initialRootWeightedSource d H) b ((d : ℝ)*initialSplitVarianceRadius d Dv A) v‖^64)
        (gaussianSample d m) ∧
      (∫v,‖actualSplitVarianceGatedRadialSeries (initialRootWeightedSource d H) b
        ((d : ℝ)*initialSplitVarianceRadius d Dv A) v‖^64 ∂gaussianSample d m) ≤
        C*(A*8^Dv)^64/(d : ℝ)^27 := by
  obtain ⟨C,hC,hbound⟩ := exists_initialSplit_good_norm64_bound_without_budget
  refine ⟨C,hC,?_⟩
  intro d m hd H _N Dv A hA _hbudget b
  exact hbound d m hd H Dv A hA b

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_average_bounded_tail` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling RadialGaussianStein ProperRecursion
  CompressedLiftGram OriginalEstimatesProof VerticalLongFiniteCoefficients
  HorizontalSourceMoments MPInsertion.GaussianIBP

/-- The complete averaged initial radial field, with bounded Stein multipliers,
has dimension-decaying size on the original MP event. High moments control the
average of the good parts; a scalar first moment controls their complements. -/
theorem eventually_initialFresh_bounded_radial_norm_failure_le (c : ℕ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀(H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀(m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        (A*8^Dv)*(d : ℝ)^(-3/8 : ℝ) <
          ‖∑r, concreteRadialZeta d (v r) • initialFreshInverseRootCoefficient H v r‖} ≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) := by
  obtain ⟨Cg,hCg,hgood⟩ := exists_initialSplit_good_norm64_bound
  obtain ⟨B,hB,hremainder⟩ := exists_initialSplit_bad_radial_comparison
  let Cb : ℝ := 1600*B*(2056 : ℝ)^128/8192^127
  have hCb : 0 ≤ Cb := by dsimp [Cb]; positivity
  have hcR : (0 : ℝ) < 2*(c : ℝ) := by positivity
  have hcne : (c : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc : (0 : ℝ) < c).ne'
  filter_upwards [eventually_integral_maskedInitialFreshBadMajorant_le,
    eventually_averaged_radial_tail_shares Cg Cb (2*(c : ℝ)) hCb hcR,
    eventually_ge_atTop (1 : ℕ)] with
      d hbadMoment hnumeric hd H N Dv A hH hA hbudget m γ hcal hγ hγ1
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hH.2.2)
    simp [hHz,hAz,initialFreshInverseRootCoefficient]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let F : ℝ := A*8^Dv
  let R : ℝ := F*(d : ℝ)^(-3/8 : ℝ)
  let J : ℝ := 8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)*(d : ℝ)^(-7/16 : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    apply (div_le_one (sq_pos_of_pos hdR)).mp
    rw [hcal]
    linarith only [hγ1]
  let E : Set (Fin m → Fin d → ℝ) := {v |
    QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))}
  let Y (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) : Mat d :=
    ∑r, concreteRadialZeta d (v r) •
      splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r
  let G (b : Fin m → Bool) := actualSplitVarianceGatedRadialSeries (d:=d)
    (initialRootWeightedSource d H) b ((d : ℝ)*initialSplitVarianceRadius d Dv A)
  let f (b : Fin m → Bool) := maskedInitialFreshBadMajorant (d:=d) H b B J
  have hGI (b : Fin m → Bool) : Integrable (fun v => ‖G b v‖^64) (gaussianSample d m) :=
    (hgood d m hdpos H N Dv A hA hbudget b).1
  have hGM (b : Fin m → Bool) : (∫v, ‖G b v‖^64 ∂gaussianSample d m) ≤
      Cg*F^64/(d : ℝ)^27 := (hgood d m hdpos H N Dv A hA hbudget b).2
  have hfI (b : Fin m → Bool) : Integrable (f b) (gaussianSample d m) :=
    integrable_maskedInitialFreshBadMajorant hdpos H hH.1 b B J
  have hfM (b : Fin m → Bool) : (∫v, f b v ∂gaussianSample d m) ≤
      Cb*F*(d : ℝ)^(-71/16 : ℝ) :=
    hbadMoment H N Dv A B hH hA hB.le hbudget m γ hcal hγ1 b
  have hrem (v : Fin m → Fin d → ℝ) (hv : v ∈ E) (b : Fin m → Bool) :
      ‖Y b v-G b v‖ ≤ f b v := by
    dsimp [Y,G,f]
    rw [initialSplitVarianceRadius_mul_dimension]
    exact hremainder d m hdpos H v b J γ hJ hγ hγ1 hm hv
  have ht := finiteAverage_good_remainder_tail_le (gaussianSample d m) E Y G f
    (fun b => measurable_actualSplitVarianceGatedRadialSeries _ _ _) 64 hGI hGM
    (fun b v => by dsimp [f,maskedInitialFreshBadMajorant]; positivity) hfI hfM hrem
    (show 0 < R/2 by positivity)
  have havg (v : Fin m → Fin d → ℝ) :
      (∑r, concreteRadialZeta d (v r) • initialFreshInverseRootCoefficient H v r) =
        finiteMatrixAverage (fun b => Y b v) := by
    simpa only [finiteMatrixAverage,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,Y] using
      initialFreshInverseRoot_sum_eq_binary_average H v (fun r => concreteRadialZeta d (v r))
  have htail : gaussianSample d m {v | v ∈ E ∧ R <
      ‖∑r, concreteRadialZeta d (v r) • initialFreshInverseRootCoefficient H v r‖} ≤
      ENNReal.ofReal ((Cg*F^64/(d : ℝ)^27)/(R/2)^64)+
        ENNReal.ofReal ((Cb*F*(d : ℝ)^(-71/16 : ℝ))/(R/2)) := by
    simpa only [show R/2+R/2 = R by ring, ←havg] using ht
  apply htail.trans
  apply le_trans (add_le_add (ENNReal.ofReal_le_ofReal (hnumeric F hF).1)
    (ENNReal.ofReal_le_ofReal (hnumeric F hF).2))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  field_simp [hcne,hdne]
  ring

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_average_radial_tail` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling RadialGaussianStein ProperRecursion
  CompressedLiftGram OriginalEstimatesProof MPInsertion.GaussianIBP
  EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
variable {d m : ℕ}

/-- Every literal initial receiver coefficient is symmetric, including at
singular samples under the total inverse convention. -/
theorem initialFreshInverseRootCoefficient_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    (initialFreshInverseRootCoefficient H v r).IsSymm := by
  unfold initialFreshInverseRootCoefficient
  rw [inverseCoordinateReceiver_eq_lift]
  exact (offdiagLift_isSymm v _).smul _

/-- Arbitrary real radial multipliers preserve symmetry of the initial field. -/
theorem initialFreshInverseRoot_sum_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (∑ r, w r • initialFreshInverseRootCoefficient H v r).IsSymm := by
  show (∑ r, w r • initialFreshInverseRootCoefficient H v r)ᵀ = _
  simp only [Matrix.transpose_sum, Matrix.transpose_smul,
    fun r => (initialFreshInverseRootCoefficient_isSymm H v r).eq]

/-- One common row-annulus event identifies the bounded and raw full fields;
there is no intersection or union over binary masks. -/
theorem initialFresh_bounded_radial_eq_raw_on_annulus (H : FramedCombination)
    (v : Fin m → Fin d → ℝ)
    (hAnn : ∀ r, sqRadius (v r) ∈ Set.Icc (1/2 : ℝ) 2) :
    (∑ r, concreteRadialZeta d (v r) • initialFreshInverseRootCoefficient H v r) =
      ∑ r, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r := by
  apply Finset.sum_congr rfl
  intro r _
  rw [concreteRadialZeta_eq_centered d (hAnn r)]

/-- The full averaged initial field with the actual centered radii satisfies
the inverse-square norm failure bound on the original MP event. -/
theorem eventually_initialFresh_radial_norm_failure_le (c : ℕ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        (A*8^Dv)*(d : ℝ)^(-3/8 : ℝ) <
          ‖∑ r, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r‖} ≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) := by
  have hc2 : 0 < 2*c := by omega
  have hcR : (0 : ℝ) < 2*(c : ℝ) := by positivity
  have hcne : (c : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc : (0 : ℝ) < c).ne'
  filter_upwards [eventually_initialFresh_bounded_radial_norm_failure_le (2*c) hc2,
    eventually_gaussianSample_annulus_failure_le_fraction (2*(c : ℝ)) hcR,
    eventually_ge_atTop (1 : ℕ)] with
      d hbounded hAnn hd H N Dv A hH hA hbudget m γ hcal hγ hγ1
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hmR : (m : ℝ) ≤ (d : ℝ)^2 := by
    apply (div_le_one (sq_pos_of_pos hdR)).mp
    rw [hcal]
    linarith only [hγ1]
  have hm : m ≤ d^2 := by exact_mod_cast hmR
  let R : ℝ := (A*8^Dv)*(d : ℝ)^(-3/8 : ℝ)
  let E : Set (Fin m → Fin d → ℝ) := {v |
    QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))}
  have hsub : {v : Fin m → Fin d → ℝ | v ∈ E ∧ R <
      ‖∑ r, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r‖} ⊆
      {v | v ∈ E ∧ R <
        ‖∑ r, concreteRadialZeta d (v r) • initialFreshInverseRootCoefficient H v r‖} ∪
      {v | ∃ r, sqRadius (v r) ∉ Set.Icc (1/2 : ℝ) 2} := by
    rintro v ⟨hv,hraw⟩
    by_cases ha : ∃ r, sqRadius (v r) ∉ Set.Icc (1/2 : ℝ) 2
    · exact Or.inr ha
    · have hall : ∀ r, sqRadius (v r) ∈ Set.Icc (1/2 : ℝ) 2 := by
        push Not at ha
        exact ha
      exact Or.inl ⟨hv, by
        rw [initialFresh_bounded_radial_eq_raw_on_annulus H v hall]
        exact hraw⟩
  apply (measure_mono hsub).trans
  apply (measure_union_le _ _).trans
  apply le_trans (add_le_add (hbounded H N Dv A hH hA hbudget m γ hcal hγ hγ1) (hAnn m hm))
  have hcast : ((2*c : ℕ) : ℝ) = 2*(c : ℝ) := by norm_num
  rw [hcast, ←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  field_simp [hcne,hdne]
; ring

/-- The original quadratic-form form of the complete averaged radial bound.
All coefficient dependence and mask averaging are discharged by the preceding
moment proof; only the original source budget and MP event remain. -/
theorem eventually_initialFresh_radial_failure_le (c : ℕ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬ QFBound
          (∑ r, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r)
          ((A*8^Dv)*(d : ℝ)^(-3/8 : ℝ))} ≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_initialFresh_radial_norm_failure_le c hc] with
    d hbound H N Dv A hH hA hbudget m γ hcal hγ hγ1
  apply (measure_mono (μ := gaussianSample d m) ?_).trans
    (hbound H N Dv A hH hA hbudget m γ hcal hγ hγ1)
  rintro v ⟨hMP,hbad⟩
  refine ⟨hMP,?_⟩
  by_contra hn
  exact hbad (qfBound_of_symmetric_operatorNorm
    (initialFreshInverseRoot_sum_isSymm H v _) (le_of_not_gt hn))

/-- The actual averaged radial field fits the original graph-noise-plus-tail
radius, with an arbitrary prescribed inverse-square failure share. -/
theorem eventually_initialFresh_radial_original_radius_failure_le (c : ℕ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬ QFBound
          (∑ r, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r)
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} ≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_initialFresh_radial_failure_le c hc] with d hbound
  intro H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  apply (measure_mono (μ := gaussianSample d m) ?_).trans
    (hbound H N Dv A hH hA hbudget m γ hcal hγ hγ1)
  rintro v ⟨hMP,hbad⟩
  exact ⟨hMP,fun hg => hbad (hg.mono
    (VerticalCoarseEnvelope.coarse_radius_le_original_noise_add_tail hA hq))⟩

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_radial_correction_adapter` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied Quantitative
  MPInsertion.GaussianIBP CompressedLiftGram RadialCoefficientTransfer RadialGaussianStein
  VerticalLong.SingleHitDefect
variable {d m : ℕ}

/-- The joint physical correction remaining after the proved averaged radial
field is removed. Original source, MP, and vertex-budget gates are retained. -/
def InitialRadialCorrectionEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    (C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (initialInverseCorrection H v)
        (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
          (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (1/(256*(d : ℝ)^2))

variable {ε : ℝ} {a : ℕ} {sampleSize : ℕ → ℕ} {γ : ℕ → ℝ}

/-- The proved complete radial field pays half of the original inverse
failure budget. The other half is the displayed joint correction estimate. -/
theorem initialInverseResidualEstimate_of_initialRadialCorrection
    (h : AdmissibleFamily ε a sampleSize γ) {C r : ℝ} (hC : 0< C) (hr : 0< r)
    (hCorrection : InitialRadialCorrectionEstimate ε sampleSize γ C r) :
    InitialInverseResidualEstimate ε sampleSize γ (C+1) (max r (1/16)) := by
  unfold InitialInverseResidualEstimate
  filter_upwards [hCorrection,eventually_initialFresh_radial_original_radius_failure_le 256 (by decide),
    h.calibrated,h.aspect_range,eventually_sharpenedTraceOrder ε]
    with d hc hs hcal hwindow horder H N Dv A RH hH hA hRH hbudget
  have hcal' : (sampleSize d : ℝ)/(d : ℝ)^2=γ d/2 := by rw [hcal,aspect];ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := horder.2.1
  have hradialBound := hs H N Dv (sharpenedTraceOrder ε d) A (γ d) hH hA hq hbudget
    (sampleSize d) hcal' hwindow.1 hwindow.2
  let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
  let B := noise+(1+RH)*tailEnvelope (max r (1/16)) N
  let Rc := C*(noise+(1+RH)*tailEnvelope r N)
  let Rs := noise+tailEnvelope (1/16) N
  let CorrectionBad : Set (Fin (sampleSize d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (sampleSize d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (initialInverseCorrection H v) Rc}
  let RadialBad : Set (Fin (sampleSize d) → Fin d → ℝ) := {v |
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (sampleSize d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (∑r,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r) Rs}
  have htail {s : ℝ} (hs0 : 0 ≤ s) (hle : s ≤ max r (1/16)) :
      tailEnvelope s N ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hle N) (by positivity)
  have hRc : Rc ≤ C*B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail hr.le (le_max_left _ _))
      (by linarith only [hRH] : 0 ≤ 1+RH))) hC.le
  have htail0 : 0 ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_nonneg (by positivity) (pow_nonneg (hr.le.trans (le_max_left _ _)) _)
  have htailRH : tailEnvelope (1/16 : ℝ) N ≤ (1+RH)*tailEnvelope (max r (1/16)) N := by
    apply (htail (by norm_num) (le_max_right _ _)).trans
    exact le_mul_of_one_le_left htail0 (by linarith only [hRH])
  have hRs : Rs ≤ B := add_le_add le_rfl htailRH
  have hsum : Rs+Rc ≤ (C+1)*B := by nlinarith only [hRs,hRc]
  have hsub : {v : Fin (sampleSize d) → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (sampleSize d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (initialInverseResidual H v) ((C+1)*B)} ⊆ CorrectionBad∪RadialBad := by
    rintro v ⟨hsource,hMP,hbad⟩
    by_cases hCan : QFBound (initialInverseCorrection H v) Rc
    · by_cases hSrc : QFBound (∑r,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r) Rs
      · have hsplit := initialInverseResidual_eq_radial_add_correction
          (Nat.ne_of_gt horder.1) H v
        have hh := (hSrc.add hCan).mono hsum
        rw [←hsplit] at hh
        exact (hbad hh).elim
      · exact Or.inr ⟨hMP,hSrc⟩
    · exact Or.inl ⟨hsource,hMP,hCan⟩
  have hc' : gaussianSample d (sampleSize d) CorrectionBad ≤ ENNReal.ofReal (1/(256*(d : ℝ)^2)) :=
    hc H N Dv A RH hH hA hRH hbudget
  have hs' : gaussianSample d (sampleSize d) RadialBad ≤ ENNReal.ofReal (1/(256*(d : ℝ)^2)) :=
    hradialBound
  have hu := (measure_mono (μ:=gaussianSample d (sampleSize d)) hsub).trans
    ((measure_union_le CorrectionBad RadialBad).trans (add_le_add hc' hs'))
  have htotal : ENNReal.ofReal (1/(256*(d : ℝ)^2))+ENNReal.ofReal (1/(256*(d : ℝ)^2))=
      ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [B,noise,htotal] using hu

theorem initialInverseResidual_exists_of_initialRadialCorrection
    (h : AdmissibleFamily ε a sampleSize γ)
    (hCorrection : ∃ C r : ℝ, 0< C ∧ 0< r ∧ r<1 ∧
      InitialRadialCorrectionEstimate ε sampleSize γ C r) :
    ∃ C r : ℝ, 0< C ∧ 0< r ∧ r<1 ∧ InitialInverseResidualEstimate ε sampleSize γ C r := by
  obtain ⟨C,r,hC,hr,hr1,hc⟩ := hCorrection
  refine ⟨C+1,max r (1/16),by positivity,lt_of_lt_of_le hr (le_max_left _ _),
    max_lt hr1 (by norm_num),?_⟩
  exact initialInverseResidualEstimate_of_initialRadialCorrection h hC hr hc

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `long_single_initial_used_tail` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied Quantitative
  VerticalCoarseEnvelope InitialUsedColumn CompressedLiftGram VerticalLongFiniteCoefficients

/-- The literal old-column response is small after transport by the true
inverse. Its full signed moment is proved without any spectral restriction. -/
theorem eventually_initialUsedColumnResponse_failure_le (b : ℕ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (initialUsedColumnResponse H v)
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} ≤
        ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_initialUsedColumnCoordinates_moment_le,
    eventually_inverseLift_failure_le_of_coordinate_moment (2^67) b 6
      (by exact_mod_cast hb)]
    with d hmoment htail H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  have hRad : (A*4^Dv)*(d : ℝ)^(-3/8 : ℝ) ≤
      rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have hr : 0 ≤ rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
      simpa only [hAz, zero_mul] using hRad
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (initialUsedColumnResponse H v)
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨_,hbad⟩
      apply hbad
      rw [hHz, initialUsedColumnResponse_zero]
      exact QFBound.zero hr
    rw [he, measure_empty]
    exact bot_le
  have hF : 0 < A*4^Dv := mul_pos
    (lt_of_le_of_ne hA (Ne.symm hAz)) (by positivity)
  have hm := hmoment H N Dv A hH hA hbudget m γ hcal
    (by linarith only [hγ] : 0 ≤ γ) hγ1
  have hs := htail m N Dv (initialUsedColumnCoordinates H) γ (A*4^Dv)
    hbudget hγ hγ1 hF (initialUsedColumnCoordinates_energy_integrable H hH.1 16) hm
  apply (measure_mono (μ := gaussianSample d m) ?_).trans hs
  rintro v ⟨hMP,hbad⟩
  exact ⟨hMP,fun hgood => hbad (hgood.mono hRad)⟩

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `long_single_initial_derivative_insertion_adapter` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative VerticalLongNormalOccupied CompressedLiftGram

/-- The source derivative and true inverse insertion are kept together.
The radial field and literal used-column response are already bounded. -/
def InitialDerivativeInsertionEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    (C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (initialDerivativeInsertion H v)
        (C*(rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+
          (1+RH)*tailEnvelope r N))} ≤ ENNReal.ofReal (1/(512*(d : ℝ)^2))

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-- Removing the now-proved old-column response leaves precisely the joint
derivative/insertion estimate, with the original gates and failure budget. -/
theorem initialRadialCorrectionEstimate_of_derivativeInsertion
    (h : AdmissibleFamily ε a m γ) {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hPair : InitialDerivativeInsertionEstimate ε m γ C r) :
    InitialRadialCorrectionEstimate ε m γ (C+1) (max r (1/16)) := by
  unfold InitialRadialCorrectionEstimate
  filter_upwards [hPair,eventually_initialUsedColumnResponse_failure_le 512 (by decide),
    h.calibrated,h.aspect_range,eventually_sharpenedTraceOrder ε]
    with d hp hu hcal hwindow horder H N Dv A RH hH hA hRH hbudget
  have hcal' : (m d : ℝ)/(d : ℝ)^2 = γ d/2 := by rw [hcal,aspect]; ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := horder.2.1
  have hu' := hu H N Dv (sharpenedTraceOrder ε d) A (γ d) hH hA hq hbudget
    (m d) hcal' hwindow.1 hwindow.2
  let noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A
  let B := noise+(1+RH)*tailEnvelope (max r (1/16)) N
  let Rp := C*(noise+(1+RH)*tailEnvelope r N)
  let Ru := noise+tailEnvelope (1/16) N
  let PairBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (initialDerivativeInsertion H v) Rp}
  let UsedBad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
      (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
    ¬QFBound (initialUsedColumnResponse H v) Ru}
  have htail {s : ℝ} (hs : 0 ≤ s) (hle : s ≤ max r (1/16)) :
      tailEnvelope s N ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle N) (by positivity)
  have hRp : Rp ≤ C*B := mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail hr.le (le_max_left _ _))
      (by linarith only [hRH] : 0 ≤ 1+RH))) hC.le
  have htnn : 0 ≤ tailEnvelope (max r (1/16)) N := by
    unfold tailEnvelope
    exact mul_nonneg (by positivity) (pow_nonneg (hr.le.trans (le_max_left _ _)) _)
  have htu : tailEnvelope (1/16 : ℝ) N ≤ (1+RH)*tailEnvelope (max r (1/16)) N := by
    apply (htail (by norm_num) (le_max_right _ _)).trans
    exact le_mul_of_one_le_left htnn (by linarith only [hRH])
  have hRu : Ru ≤ B := add_le_add le_rfl htu
  have hsum : Rp+Ru ≤ (C+1)*B := by nlinarith only [hRp,hRu]
  have hsub : {v : Fin (m d) → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ)) ∧
      ¬QFBound (initialInverseCorrection H v) ((C+1)*B)} ⊆ PairBad∪UsedBad := by
    rintro v ⟨hsource,hMP,hbad⟩
    by_cases hPv : QFBound (initialDerivativeInsertion H v) Rp
    · by_cases hUv : QFBound (initialUsedColumnResponse H v) Ru
      · have hh := (hPv.sub hUv).mono hsum
        rw [←initialInverseCorrection_eq_derivativeInsertion_sub_used] at hh
        exact (hbad hh).elim
      · exact Or.inr ⟨hMP,hUv⟩
    · exact Or.inl ⟨hsource,hMP,hPv⟩
  have hp' : gaussianSample d (m d) PairBad ≤ ENNReal.ofReal (1/(512*(d : ℝ)^2)) :=
    hp H N Dv A RH hH hA hRH hbudget
  have hu'' : gaussianSample d (m d) UsedBad ≤ ENNReal.ofReal (1/(512*(d : ℝ)^2)) := hu'
  have htotal := (measure_mono (μ := gaussianSample d (m d)) hsub).trans
    ((measure_union_le PairBad UsedBad).trans (add_le_add hp' hu''))
  have he : ENNReal.ofReal (1/(512*(d : ℝ)^2))+ENNReal.ofReal (1/(512*(d : ℝ)^2)) =
      ENNReal.ofReal (1/(256*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [B,noise,he] using htotal

theorem initialRadialCorrection_exists_of_derivativeInsertion
    (h : AdmissibleFamily ε a m γ)
    (hPair : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      InitialDerivativeInsertionEstimate ε m γ C r) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ InitialRadialCorrectionEstimate ε m γ C r := by
  obtain ⟨C,r,hC,hr,hr1,hp⟩ := hPair
  refine ⟨C+1,max r (1/16),by positivity,lt_of_lt_of_le hr (le_max_left _ _),
    max_lt hr1 (by norm_num),?_⟩
  exact initialRadialCorrectionEstimate_of_derivativeInsertion h hC hr hp

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end
