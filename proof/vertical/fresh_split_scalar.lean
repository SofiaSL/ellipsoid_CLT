import proof.jacobi_kernel_events
import graph.vertical.fresh.split_coefficient_measurable

/-!
# Fresh split scalar

This module collects the following parts, each in its own section:

- `fresh_split_scalar_moment`
- `fresh_split_scalar_maximum`
-/

/-! ## `fresh_split_scalar_moment` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSourceMoments HorizontalSpaceSupport FreshBoundaryCovariance
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients FreshBoundaryMetadata
variable {d m n Dv T : ℕ}


/-- The literal masked scalar coefficient has an integrable 128th power.
No variance gate or MP event is imposed on the Gaussian measure. -/
theorem integrable_maskedInitialFreshCoefficient_abs128 (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (b : Fin m → Bool) (r : Fin m) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      |maskedInitialFreshCoefficient H b v r|^128) (gaussianSample d m) := by
  obtain ⟨n,e,he⟩ := exists_passiveSampleEmbedding b
  cases hr : b r with
  | false =>
    simp_rw [maskedInitialFreshCoefficient_eq_zero_of_passive H b _ r hr,
      abs_zero, zero_pow (by decide : 128 ≠ 0)]
    exact integrable_const 0
  | true =>
    have hrange : r ∉ Set.range e := by
      intro h
      have hh := (he r).mpr h
      rw [hr] at hh
      contradiction
    simp_rw [maskedInitialFreshCoefficient_eq_passive_quadratic H e b he _ r hr]
    exact integrable_selectedQuadratic_abs128 hd e r hrange
      (fun v : Fin n → Fin d → ℝ => evaluateFramed v (binaryInitialSource d H))
      (evaluateFramed_measurable _) (binaryInitialSource_isSymm H hH)
      (fun v => VerticalMPCollision.evaluateFramed_trace_eq_zero v _)
      (integrable_polynomial_matrix_norm_pow _ (evaluateFramed_isPolyFn _) 128)

/-- A moment estimate for one actual coefficient, including all finite
exclusion and binary source weights, uniform in the chosen mask and row. -/
theorem integral_maskedInitialFreshCoefficient_abs128_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (b : Fin m → Bool) (r : Fin m) :
    (∫v : Fin m → Fin d → ℝ, |maskedInitialFreshCoefficient H b v r|^128
      ∂gaussianSample d m) ≤
      (2*(2056 : ℝ)^128)*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)^128/(d : ℝ)^63 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨n,e,he⟩ := exists_passiveSampleEmbedding b
  have hnm : n ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  let γ' : ℝ := 2*((n : ℝ)/(d : ℝ)^2)
  have hγ' : 0 ≤ γ' := by dsimp [γ']; positivity
  have hγ'1 : γ' ≤ 3/4 := by
    have hn := div_le_div_of_nonneg_right hnmR (sq_nonneg (d : ℝ))
    rw [hcal] at hn
    dsimp [γ']
    linarith only [hn,hγ1]
  have hcal' : (n : ℝ)/(d : ℝ)^2 = γ'/2 := by dsimp [γ']; ring
  let F : ℝ := ((2 : ℝ)^(Dv/3+2)*A)*4^Dv
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hmom := integral_binaryInitialSource_norm128_le hd H hH hsize hA hL1
    hγ' hγ'1 hcal' hsmall
  cases hr : b r with
  | false =>
    simp_rw [maskedInitialFreshCoefficient_eq_zero_of_passive H b _ r hr,
      abs_zero, zero_pow (by decide : 128 ≠ 0), integral_zero]
    positivity
  | true =>
    have hrange : r ∉ Set.range e := by
      intro h
      have hh := (he r).mpr h
      rw [hr] at hh
      contradiction
    simp_rw [maskedInitialFreshCoefficient_eq_passive_quadratic H e b he _ r hr]
    apply (integral_selectedQuadratic_abs128_le hd e r hrange
      (fun v : Fin n → Fin d → ℝ => evaluateFramed v (binaryInitialSource d H))
      (evaluateFramed_measurable _) (binaryInitialSource_isSymm H hH)
      (fun v => VerticalMPCollision.evaluateFramed_trace_eq_zero v _)
      (integrable_polynomial_matrix_norm_pow _ (evaluateFramed_isPolyFn _) 128)).trans
    calc
      _ ≤ (2*(514 : ℝ)^128/(d : ℝ)^64)*((d : ℝ)*(4*F)^128) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = (2*(2056 : ℝ)^128)*F^128/(d : ℝ)^63 := by
        rw [show (2056 : ℝ) = 514*4 by norm_num, mul_pow, mul_pow]
        field_simp [hdR.ne']

/-- Summing the actual scalar moments costs only the original number of rows.
The original calibration bounds that number by d², giving the exponent 61. -/
theorem integral_maskedInitialFreshCoefficient_sum128_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (b : Fin m → Bool) :
    (∫v : Fin m → Fin d → ℝ, ∑r, |maskedInitialFreshCoefficient H b v r|^128
      ∂gaussianSample d m) ≤
      (2*(2056 : ℝ)^128)*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)^128/(d : ℝ)^61 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    apply (div_le_one (sq_pos_of_pos hdR)).mp
    rw [hcal]
    linarith only [hγ1]
  let F : ℝ := ((2 : ℝ)^(Dv/3+2)*A)*4^Dv
  have hF : 0 ≤ F := by dsimp [F]; positivity
  rw [integral_finsetSum Finset.univ (fun r _ =>
    integrable_maskedInitialFreshCoefficient_abs128 hd H hH b r)]
  calc
    _ ≤ ∑_r : Fin m, (2*(2056 : ℝ)^128)*F^128/(d : ℝ)^63 :=
      Finset.sum_le_sum (fun r _ =>
        integral_maskedInitialFreshCoefficient_abs128_le hd H hH hsize hA hL1
          hγ1 hcal hsmall b r)
    _ = (m : ℝ)*((2*(2056 : ℝ)^128)*F^128/(d : ℝ)^63) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ (d : ℝ)^2*((2*(2056 : ℝ)^128)*F^128/(d : ℝ)^63) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (2*(2056 : ℝ)^128)*F^128/(d : ℝ)^61 := by
      field_simp [hdR.ne']

/-- The original logarithmic source budget implies the literal scalar moment
bound, uniformly in the binary mask. There is no MP or additional source gate. -/
theorem eventually_integral_maskedInitialFreshCoefficient_sum128_le :
    ∀ᶠ d : ℕ in atTop, ∀(H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀(m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 → γ ≤ 3/4 →
      ∀b : Fin m → Bool,
      (∫v : Fin m → Fin d → ℝ, ∑r, |maskedInitialFreshCoefficient H b v r|^128
        ∂gaussianSample d m) ≤
        (2*(2056 : ℝ)^128)*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)^128/(d : ℝ)^61 := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num)] with
    d hmeta H N Dv A hH hA hbudget m γ hcal hγ1 b
  obtain ⟨hdpos,-,hsmall,-,-⟩ := hmeta N Dv hbudget
  exact integral_maskedInitialFreshCoefficient_sum128_le hdpos H hH.1 hH.2.1 hA hH.2.2
    hγ1 hcal hsmall b

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `fresh_split_scalar_maximum` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 10000

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSourceMoments FreshBoundaryCovariance FreshBoundaryMetadata RadialRowDecoupling
variable {d m Dv T : ℕ}

/-- The largest absolute literal scalar coefficient; the empty sample gives zero. -/
noncomputable def maskedInitialFreshMaximum (H : FramedCombination)
    (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) : ℝ :=
  ‖maskedInitialFreshCoefficient H b v‖

theorem measurable_maskedInitialFreshCoefficient (H : FramedCombination)
    (b : Fin m → Bool) (r : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ => maskedInitialFreshCoefficient H b v r) := by
  unfold maskedInitialFreshCoefficient
  apply Finset.measurable_sum
  intro τ _
  exact measurable_const.mul (splitFreshSampleWeight_isPolyFn τ b r).continuous.measurable

theorem measurable_maskedInitialFreshMaximum (H : FramedCombination)
    (b : Fin m → Bool) :
    Measurable (maskedInitialFreshMaximum (d:=d) H b) :=
  (measurable_pi_iff.mpr (fun r => measurable_maskedInitialFreshCoefficient H b r)).norm

theorem maskedInitialFreshMaximum_nonneg (H : FramedCombination)
    (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) :
    0 ≤ maskedInitialFreshMaximum H b v := norm_nonneg _

theorem abs_maskedInitialFreshCoefficient_le_maximum (H : FramedCombination)
    (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    |maskedInitialFreshCoefficient H b v r| ≤ maskedInitialFreshMaximum H b v := by
  simpa only [maskedInitialFreshMaximum,Real.norm_eq_abs] using
    norm_le_pi_norm (maskedInitialFreshCoefficient H b v) r

/-- The supremum power costs no cardinality factor beyond the actual finite
sum of scalar powers. This includes empty index types. -/
theorem pi_norm_pow_le_sum_abs_pow {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (p : ℕ) (hp : 0 < p) :
    ‖f‖^p ≤ ∑i, |f i|^p := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have hf : f = 0 := Subsingleton.elim _ _
    simp [hf,zero_pow hp.ne']
  | inr hi =>
    obtain ⟨i,he⟩ := (IsGreatest.pi_norm f).1
    rw [←he]
    change ‖f i‖^p ≤ _
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j : ι => |f j|^p)
      (fun j _ => pow_nonneg (abs_nonneg (f j)) p) (Finset.mem_univ i)

theorem maskedInitialFreshMaximum_pow128_le_sum (H : FramedCombination)
    (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) :
    (maskedInitialFreshMaximum H b v)^128 ≤
      ∑r, |maskedInitialFreshCoefficient H b v r|^128 :=
  pi_norm_pow_le_sum_abs_pow _ 128 (by decide)

theorem integrable_maskedInitialFreshMaximum_pow128 (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (b : Fin m → Bool) :
    Integrable (fun v : Fin m → Fin d → ℝ => (maskedInitialFreshMaximum H b v)^128)
      (gaussianSample d m) := by
  have hi := integrable_finsetSum Finset.univ (fun r _ =>
    integrable_maskedInitialFreshCoefficient_abs128 hd H hH b r)
  apply hi.mono' ((measurable_maskedInitialFreshMaximum H b).pow_const 128).aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  rw [Real.norm_of_nonneg (pow_nonneg (maskedInitialFreshMaximum_nonneg H b v) 128)]
  exact maskedInitialFreshMaximum_pow128_le_sum H b v

theorem integrable_maskedInitialFreshMaximum (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (b : Fin m → Bool) :
    Integrable (maskedInitialFreshMaximum (d:=d) H b) (gaussianSample d m) := by
  have hi : Integrable (fun v : Fin m → Fin d → ℝ => ‖maskedInitialFreshMaximum H b v‖^128)
      (gaussianSample d m) := by
    simpa only [Real.norm_of_nonneg (maskedInitialFreshMaximum_nonneg H b _)] using
      integrable_maskedInitialFreshMaximum_pow128 hd H hH b
  have hh := integrable_norm_pow_of_le (measurable_maskedInitialFreshMaximum H b).aestronglyMeasurable
    (by decide : 1 ≤ 128) hi
  simpa only [pow_one,Real.norm_of_nonneg (maskedInitialFreshMaximum_nonneg H b _)] using hh

/-- The scalar maximum inherits the full dimension gain from the summed
128th moment, without an MP restriction or a union over binary masks. -/
theorem integral_maskedInitialFreshMaximum_pow128_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (b : Fin m → Bool) :
    (∫v : Fin m → Fin d → ℝ, (maskedInitialFreshMaximum H b v)^128 ∂gaussianSample d m) ≤
      (2*(2056 : ℝ)^128)*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)^128/(d : ℝ)^61 := by
  apply le_trans (integral_mono (integrable_maskedInitialFreshMaximum_pow128 hd H hH b)
    (integrable_finsetSum Finset.univ (fun r _ => integrable_maskedInitialFreshCoefficient_abs128 hd H hH b r))
    (maskedInitialFreshMaximum_pow128_le_sum H b))
  exact integral_maskedInitialFreshCoefficient_sum128_le hd H hH hsize hA hL1 hγ1 hcal hsmall b

/-- A nonnegative moment bounds the first moment above a positive threshold.
The truncated first moment is itself integrable, even for an infinite measure. -/
theorem nonnegative_tail_firstMoment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q : Ω → ℝ) (hQ : Measurable Q) (hQn : ∀x, 0 ≤ Q x)
    (p : ℕ) (hInt : Integrable (fun x => (Q x)^(p+1)) μ) {J : ℝ} (hJ : 0 < J) :
    Integrable ({x | J < Q x}.indicator Q) μ ∧
      (∫x, {x | J < Q x}.indicator Q x ∂μ) ≤ (∫x, (Q x)^(p+1) ∂μ)/J^p := by
  let S : Set Ω := {x | J < Q x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hQ
  have hn (x) : 0 ≤ S.indicator Q x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact hQn x
    · rw [Set.indicator_of_notMem hx]
  have hb (x) : S.indicator Q x ≤ (Q x)^(p+1)/J^p := by
    have hQx := hQn x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      apply (le_div_iff₀ (pow_pos hJ p)).mpr
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ.le (show J ≤ Q x from hx.le) p) (hQn x)
      simpa only [pow_succ,mul_comm] using hh
    · rw [Set.indicator_of_notMem hx]
      positivity
  have hi : Integrable (S.indicator Q) μ := (hInt.div_const (J^p)).mono'
    (hQ.indicator hS).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hn x)]
      exact hb x)
  refine ⟨hi,?_⟩
  exact (integral_mono hi (hInt.div_const (J^p)) hb).trans_eq (integral_div _ _)

theorem integrable_maskedInitialFreshMaximum_tail (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (b : Fin m → Bool)
    {J : ℝ} (hJ : 0 < J) :
    Integrable ({v | J < maskedInitialFreshMaximum H b v}.indicator
      (maskedInitialFreshMaximum (d:=d) H b)) (gaussianSample d m) :=
  (nonnegative_tail_firstMoment_bound (gaussianSample d m) _
    (measurable_maskedInitialFreshMaximum H b) (maskedInitialFreshMaximum_nonneg H b) 127
    (integrable_maskedInitialFreshMaximum_pow128 hd H hH b) hJ).1

/-- The literal maximum above J has a small first moment; this is the scalar
estimate required for the bad-variance part of binary averaging. -/
theorem integral_maskedInitialFreshMaximum_tail_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (b : Fin m → Bool) {J : ℝ} (hJ : 0 < J) :
    (∫v : Fin m → Fin d → ℝ, {v | J < maskedInitialFreshMaximum H b v}.indicator
      (maskedInitialFreshMaximum H b) v ∂gaussianSample d m) ≤
      ((2*(2056 : ℝ)^128)*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)^128/(d : ℝ)^61)/J^127 := by
  apply (nonnegative_tail_firstMoment_bound (gaussianSample d m) _
    (measurable_maskedInitialFreshMaximum H b) (maskedInitialFreshMaximum_nonneg H b) 127
    (integrable_maskedInitialFreshMaximum_pow128 hd H hH b) hJ).2.trans
  exact div_le_div_of_nonneg_right
    (integral_maskedInitialFreshMaximum_pow128_le hd H hH hsize hA hL1 hγ1 hcal hsmall b)
    (pow_nonneg hJ.le 127)

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end
