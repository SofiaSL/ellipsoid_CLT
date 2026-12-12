import graph.offdiag.schur.scalar.original_combination_moments
import graph.offdiag.schur.original.source
import graph.offdiag.schur.source.coordinate_probability

/-!
# Prefix probability

This module collects the following parts, each in its own section:

- `original_probability`
- `prefix_probability`
-/

/-! ## `original_probability` -/

section

open Filter MeasureTheory Matrix Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Probability
open Combination ProperRecursion HorizontalSpaceSupport MPInverse Quantitative

/-- Scalar Markov with its full tail retained, including a zero radius. -/
theorem scalar_failure_le_quarter_even_radius {d m q : ℕ}
    (f : (Fin m → Fin d → ℝ) → ℝ) (hf : IsPolyFn f) (hq : 0 < q)
    {R : ℝ} (hR : 0  ≤  R)
    (hmoment : (∫v,f v^(2*q) ∂gaussianSample d m)  ≤  R^(2*q)) :
    gaussianSample d m {v | 4*R < |f v|}  ≤  ENNReal.ofReal ((1 : ℝ)/4^(2*q)) := by
  have hint:= (hf.pow (2*q)).integrable
  have hp (x : ℝ) : |x|^(2*q)=x^(2*q) := by rw [pow_mul,pow_mul,sq_abs]
  have hn (v : Fin m → Fin d → ℝ) : 0  ≤  f v^(2*q) := by rw [←hp];positivity
  by_cases hz : R=0
  · subst R
    have hi : (∫v,f v^(2*q) ∂gaussianSample d m)=0 := by
      apply le_antisymm
      · simpa only [zero_pow (by omega : 2*q  ≠  0)] using hmoment
      · exact integral_nonneg hn
    have hae:= (integral_eq_zero_iff_of_nonneg hn hint).mp hi
    have he : gaussianSample d m {v | 4*(0 : ℝ) < |f v|}=0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with v hv
      have hzero : f v=0 := by
        by_contra hnot
        exact pow_ne_zero (2*q) hnot (by simpa only [Pi.zero_apply] using hv)
      simp only [hzero,abs_zero,mul_zero,lt_self_iff_false,not_false_eq_true]
    rw [he]
    exact bot_le
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hz)
  have hden : 0 < (4*R)^(2*q) := pow_pos (by positivity) _
  calc
    _  ≤  ENNReal.ofReal (∫v,f v^(2*q)/(4*R)^(2*q) ∂gaussianSample d m) :=
      (hint.div_const _).measure_le_integral (s := {v | 4*R < |f v|})
        (Eventually.of_forall (fun v=>div_nonneg (hn v) hden.le)) (fun v (hv : 4*R < |f v|)=>by
          apply (le_div_iff₀ hden).mpr
          have hh:=pow_le_pow_left₀ (by positivity : (0 : ℝ)  ≤  4*R) hv.le (2*q)
          rw [hp] at hh
          rwa [one_mul])
    _  ≤  ENNReal.ofReal (R^(2*q)/(4*R)^(2*q)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      exact div_le_div_of_nonneg_right hmoment hden.le
    _ = _ := by
      congr 1
      rw [mul_pow]
      field_simp [hz,pow_ne_zero (2*q) hz]

private theorem scalar88_dimension_scale (d q : ℕ) (hd : 0 < d) :
    (d : ℝ)^(-(q : ℤ))=((d : ℝ)^(-1/2 : ℝ))^(2*q) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : ((d : ℝ)^(-1/2 : ℝ))^2=(d : ℝ)⁻¹ := by
    rw [←Real.rpow_mul_natCast hdR.le,
      show (-1/2 : ℝ)*(2 : ℕ)=-1 by norm_num,Real.rpow_neg hdR.le,Real.rpow_one]
  calc
    _=((d : ℝ)⁻¹)^q := by rw [_root_.zpow_neg,zpow_natCast,inv_pow]
    _=_ := by rw [pow_mul,hsq]

/-- The SAME original scalar moment supplies the unweakened tail at each
true shorter inverse cutoff. No eventual prefix event is inferred here. -/
theorem eventually_normalizedNoneScalar_failure_le (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      M  ≤  mpLongInverseCap κ d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | 4*scalarMomentRadius d (sharpenedTraceOrder ε d) Dv A <
        |normalizedNoneScalar H (mpInversePolynomial γ M) v|}  ≤ 
          ENNReal.ofReal ((1 : ℝ)/4^(2*sharpenedTraceOrder ε d)) := by
  filter_upwards [Scalar.eventually_none_scalar_ratio_small ε κ hκ,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (2000 : ℕ)]
    with d hr ho hd H N Dv M A hH hsize hL1 hbudget hM m γ hm hcal hγ0 hγ1
  have hA : 0  ≤  A := (finiteCoefficientL1_nonneg H).trans hL1
  have hi:=integral_normalizedNoneScalar_even_le H (sharpenedTraceOrder ε d) Dv d m M A γ
    ho.2.1 (horizontalSpace_support hH) hsize hL1 hd hm hcal hγ0 hγ1
    (fun S hS=>hr N Dv S M hbudget hS hM)
  have hmoment : (∫v : Fin m → Fin d → ℝ,
      normalizedNoneScalar H (mpInversePolynomial γ M) v^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m)  ≤  (scalarMomentRadius d (sharpenedTraceOrder ε d) Dv A)^
          (2*sharpenedTraceOrder ε d) := by
    apply hi.trans_eq
    rw [scalar88_dimension_scale d _ (by omega)]
    unfold scalarMomentRadius
    simp only [mul_pow]
    ring
  exact scalar_failure_le_quarter_even_radius _
    (normalizedNoneScalar_isPolyFn H _ (by omega)) ho.2.1
    (scalarMomentRadius_nonneg d _ Dv hA) hmoment

/-- The radius is precisely the already-funded original coordinate scale. -/
theorem scalarMomentRadius_le_original_noise (d N Dv q : ℕ) {A : ℝ} (hA : 0  ≤  A) :
    scalarMomentRadius d q Dv A  ≤ 
      SourceCoordinate.Scalar.sourceRadiusConstant*
        VerticalRootPairGramWick.FreeInterval.rawRootPairOriginalNoise d q N Dv A := by
  simpa only [scalarMomentRadius,SourceCoordinate.Combination.coordinateMomentRadius] using
    SourceSchurBudget.coordinateMomentRadius_le_original_noise d N Dv q hA

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Probability

end

/-! ## `prefix_probability` -/

section

open Filter MeasureTheory Matrix Topology Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Probability
open Combination ProperRecursion HorizontalSpaceSupport MPInverse Quantitative

/-- Actual cap cardinality, uniformly on the SAME original graph budget. -/
theorem eventually_inverse_cap_card_small (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      ((mpLongInverseCap κ d N+1 : ℕ) : ℝ)  ≤  (d : ℝ)/4096 := by
  let c : ℝ:=4096*(κ+3)
  have hs:=(((Real.isLittleO_pow_log_id_atTop (n:=1)).const_mul_left c).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs,hl,eventually_ge_atTop (1 : ℕ)] with d hs hl hd N Dv hbudget
  have hd0 : (0 : ℝ)  ≤  d := Nat.cast_nonneg _
  have hc : c*Real.log (d : ℝ)  ≤  (d : ℝ) := (le_abs_self _).trans (by
    simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hd0,pow_one] using hs)
  have hm:=mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hmul : ((mpLongInverseCap κ d N+1 : ℕ) : ℝ)  ≤  (κ+3)*Real.log (d : ℝ) := by
    push_cast
    nlinarith only [hm,hl]
  apply hmul.trans
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4096)).mpr
  dsimp only [c] at hc
  nlinarith only [hc]

/-- Keep the actual high-moment denominator, before any finite cap union. -/
theorem eventually_trace_order_fourth_power (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop,(d : ℝ)^4  ≤  (4 : ℝ)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_sharpenedTraceOrder ε,eventually_ge_atTop (2 : ℕ)] with d ho hd
  have hd2 : (2 : ℝ)  ≤  d := by exact_mod_cast hd
  have hm:=mul_le_mul_of_nonneg_left ho.2.2.2.1
    (Nat.cast_nonneg (sharpenedTraceOrder ε d))
  have hq : 3*Real.log (d : ℝ)  ≤  (sharpenedTraceOrder ε d : ℝ) := by
    nlinarith [ho.2.2.2.2,Real.log_nonneg (show (1 : ℝ)  ≤  d by linarith)]
  have hb:=OriginalEstimatesProof.dimension_add_one_le_two_pow hd hq
  have hh:=pow_le_pow_left₀ (Nat.cast_nonneg d)
    (by linarith : (d : ℝ)  ≤  2^sharpenedTraceOrder ε d) 4
  apply hh.trans_eq
  rw [←pow_mul,show sharpenedTraceOrder ε d*4=2*(2*sharpenedTraceOrder ε d) by omega,pow_mul]
  norm_num

/-- The existing coordinate moment retains its stronger actual tail. -/
theorem eventually_coordinateDiagonal_strong_failure_le (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      M  ≤  mpLongInverseCap κ d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | ¬QFBound
        (SourceCoordinate.Combination.coordinateDiagonal H (mpInversePolynomial γ M) v)
        (4*scalarMomentRadius d (sharpenedTraceOrder ε d) Dv A)}  ≤ 
          ENNReal.ofReal ((d : ℝ)/4^(2*sharpenedTraceOrder ε d)) := by
  filter_upwards [SourceCoordinate.Scalar.eventually_ordinary_coordinate_ratio_small ε κ hκ,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (2000 : ℕ)]
    with d hr ho hd H N Dv M A hH hsize hL1 hbudget hM m γ hm hcal hγ0 hγ1
  have hA : 0  ≤  A := (finiteCoefficientL1_nonneg H).trans hL1
  have hi:=SourceCoordinate.Combination.integral_coordinateDiagonal_norm_even_le H
    (sharpenedTraceOrder ε d) Dv d m M A γ ho.2.1
    (horizontalSpace_support hH) hsize hL1 hd hm hcal hγ0 hγ1
    (fun S hS=>hr N Dv S M hbudget hS hM)
  simpa only [scalarMomentRadius,SourceCoordinate.Combination.coordinateMomentRadius] using
    HorizontalSourceMoments.qfBound_failure_le_quarter_moment_radius
      (fun v : Fin m → Fin d → ℝ=>SourceCoordinate.Combination.coordinateDiagonal H
        (mpInversePolynomial γ M) v)
      (SourceCoordinate.Combination.coordinateDiagonal_isPolyFn H _ (by omega))
      (SourceCoordinate.Combination.coordinateDiagonal_isSymm H _)
      (by omega : 0 < 2*sharpenedTraceOrder ε d)
      (SourceCoordinate.Combination.coordinateMomentRadius_nonneg d _ Dv hA) hi

private theorem scalar88_prefix_tail_arithmetic {d T q : ℕ} (hd : 1  ≤  d)
    (hcard : ((T+1 : ℕ) : ℝ)  ≤  (d : ℝ)/4096)
    (hpow : (d : ℝ)^4  ≤  (4 : ℝ)^(2*q)) :
    ((T+1 : ℕ) : ℝ)*(((d : ℝ)+1)/(4 : ℝ)^(2*q))  ≤  1/(2048*(d : ℝ)^2) := by
  have hdR : (1 : ℝ)  ≤  d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hnum : ((T+1 : ℕ) : ℝ)*((d : ℝ)+1)  ≤  ((d : ℝ)/4096)*(2*(d : ℝ)) :=
    mul_le_mul hcard (by linarith) (by positivity) (by positivity)
  calc
    _=(((T+1 : ℕ) : ℝ)*((d : ℝ)+1))/(4 : ℝ)^(2*q) := by ring
    _  ≤  (((d : ℝ)/4096)*(2*(d : ℝ)))/(4 : ℝ)^(2*q) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _  ≤  (((d : ℝ)/4096)*(2*(d : ℝ)))/(d : ℝ)^4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = _ := by field_simp [hd0.ne']; ring

/-- A genuine single good event for every shorter true cap. Each full
original scalar and coordinate product is bounded before the FINITE union;
the actual cap cardinality is explicitly paid by the retained moment tail. -/
theorem eventually_original_scalar_coordinate_prefix_failure_le (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | ∃M  ≤  mpLongInverseCap κ d N,
        4*scalarMomentRadius d (sharpenedTraceOrder ε d) Dv A <
          |normalizedNoneScalar H (mpInversePolynomial γ M) v| ∨
        ¬QFBound (SourceCoordinate.Combination.coordinateDiagonal H (mpInversePolynomial γ M) v)
          (4*scalarMomentRadius d (sharpenedTraceOrder ε d) Dv A)}  ≤ 
            ENNReal.ofReal (1/(2048*(d : ℝ)^2)) := by
  filter_upwards [eventually_normalizedNoneScalar_failure_le ε κ hκ,
    eventually_coordinateDiagonal_strong_failure_le ε κ hκ,
    eventually_inverse_cap_card_small κ hκ,eventually_trace_order_fourth_power ε,
    eventually_ge_atTop (1 : ℕ)]
    with d hn hc hcard hpow hd H N Dv A hH hsize hL1 hbudget m γ hm hcal hγ0 hγ1
  let T:=mpLongInverseCap κ d N
  let q:=sharpenedTraceOrder ε d
  let R:=4*scalarMomentRadius d q Dv A
  let E : ℕ → Set (Fin m → Fin d → ℝ) := fun M=>
    {v | R < |normalizedNoneScalar H (mpInversePolynomial γ M) v|} ∪
      {v | ¬QFBound (SourceCoordinate.Combination.coordinateDiagonal H (mpInversePolynomial γ M) v) R}
  let c : ℝ:=((d : ℝ)+1)/(4 : ℝ)^(2*q)
  have hE (M : Fin (T+1)) : gaussianSample d m (E M.val)  ≤  ENNReal.ofReal c := by
    have hM : M.val  ≤  mpLongInverseCap κ d N := Nat.le_of_lt_succ M.isLt
    have hs:=hn H N Dv M.val A hH hsize hL1 hbudget hM m γ hm hcal hγ0 hγ1
    have ht:=hc H N Dv M.val A hH hsize hL1 hbudget hM m γ hm hcal hγ0 hγ1
    apply (measure_union_le _ _).trans
    apply (add_le_add hs ht).trans_eq
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [c]
    ring
  have hset : {v : Fin m → Fin d → ℝ | ∃M  ≤  T,
      R < |normalizedNoneScalar H (mpInversePolynomial γ M) v| ∨
      ¬QFBound (SourceCoordinate.Combination.coordinateDiagonal H (mpInversePolynomial γ M) v) R}=
      ⋃M : Fin (T+1),E M.val := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_union,E]
    constructor
    · rintro ⟨M,hM,h⟩
      exact ⟨⟨M,Nat.lt_succ_iff.mpr hM⟩,h⟩
    · rintro ⟨M,hM⟩
      exact ⟨M.val,Nat.le_of_lt_succ M.isLt,hM⟩
  change gaussianSample d m {v | ∃M  ≤  T,
    R < |normalizedNoneScalar H (mpInversePolynomial γ M) v| ∨
    ¬QFBound (SourceCoordinate.Combination.coordinateDiagonal H (mpInversePolynomial γ M) v) R}  ≤  _
  rw [hset]
  calc
    _  ≤  ∑M : Fin (T+1),gaussianSample d m (E M.val) := measure_iUnion_fintype_le _ _
    _  ≤  ∑_M : Fin (T+1),ENNReal.ofReal c := Finset.sum_le_sum (fun M _=>hE M)
    _=ENNReal.ofReal (((T+1 : ℕ) : ℝ)*c) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by dsimp only [c];positivity)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _  ≤  _ := ENNReal.ofReal_le_ofReal
      (scalar88_prefix_tail_arithmetic hd (hcard N Dv hbudget) hpow)

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.Probability

end
