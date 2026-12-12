import graph.offdiag.schur.source.energy_all_prefix_probability
import graph.projected.identity_source_feedback_probability

/-! Simultaneous ACTUAL inverse-Gram feedback for all true shorter source
caps. The MP, H2 and identity-diagonal gates are shared across the entire
family; only the source-energy event is a genuine finite cap union. -/
open Matrix Polynomial MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.ProjectedIdentityFeedback
open GramRankOne CompressedLiftGram MPInverse ProjectedIdentityRotation
open ProperRecursion OriginalEstimatesProof Quantitative SourceSchurBudget
open SourceEnergy.Probability SourceEnergy.Combination
open VerticalRootPairGramWick.FreeInterval
variable {d m : ℕ}

/-- q from feedback times q from the JOINT source-energy radius gives
exactly the existing original q-squared noise. No extra trace-order loss. -/
theorem identityFeedbackScalarRadius_order_energy_le_original_noise
    (d N Dv q : ℕ) {A : ℝ} (hA : 0  ≤  A) :
    identityFeedbackScalarRadius d q ((q : ℝ)*originalSourceEnergyRadius A Dv)  ≤ 
      originalIdentityFeedbackConstant*rawRootPairOriginalNoise d q N Dv A := by
  have hc : 0  ≤  SourceEnergy.FourthScalar.sourceRadiusConstant := by
    unfold SourceEnergy.FourthScalar.sourceRadiusConstant
    positivity
  have hs : 0  ≤  (d : ℝ)^(-1/2 : ℝ):=Real.rpow_nonneg (Nat.cast_nonneg d) _
  calc
    _  ≤  (3*120801*1024 : ℝ)*(q : ℝ)*(d : ℝ)^(-1/2 : ℝ)*
        ((q : ℝ)*(SourceEnergy.FourthScalar.sourceRadiusConstant*originalSourceBase A Dv)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (originalSourceEnergyRadius_le_sourceBase hA Dv) (Nat.cast_nonneg q))
        (by positivity)
    _=originalIdentityFeedbackConstant*((q : ℝ)^2*(d : ℝ)^(-1/2 : ℝ)*originalSourceBase A Dv) := by
      unfold originalIdentityFeedbackConstant
      ring
    _  ≤  _:=mul_le_mul_of_nonneg_left
      (originalSourceBase_q_square_dimension_le_target d N Dv q hA)
      originalIdentityFeedbackConstant_pos.le

/-- Every shorter source polynomial is controlled on ONE actual sample
simultaneously. The outer operator is the genuine inverse Goff; no claim
is made that an arbitrary short polynomial replaces that inverse. -/
theorem eventually_originalSource_identityFeedback_all_prefix_failure_le
    (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧ ‖H2Covariance.h2Gram v‖  ≤  2 ∧
        ∃ M  ≤  mpLongInverseCap κ d N,
          originalIdentityFeedbackConstant*rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A <
            |identityFeedbackScalar v (combinationVector H (mpInversePolynomial γ M) v)|}  ≤ 
              ENNReal.ofReal (1/(32*(d : ℝ)^2)) := by
  filter_upwards [eventually_combination_inverseEnergy_all_prefix_failure_le ε κ hκ,
    eventually_identityDiagonalEnergy_Markov_ratio ε,eventually_sharpenedTraceOrder ε,
    eventually_ge_atTop (2 : ℕ)] with d hevent hratio ho hd H N Dv A hH hsize hL1 hbudget
  intro m γ hm hcal hγ hγ1
  let q:=sharpenedTraceOrder ε d
  let T:=mpLongInverseCap κ d N
  let B:=originalSourceEnergyRadius A Dv
  have hA : 0  ≤  A:=(finiteCoefficientL1_nonneg H).trans hL1
  have hB : 0  ≤  B:=originalSourceEnergyRadius_nonneg hA Dv
  have hqB : 0  ≤  (q : ℝ)*B:=mul_nonneg (Nat.cast_nonneg q) hB
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℝ)  ≠  0:=hdpos.ne'
  have hq : 0 < q:=ho.2.1
  have hmBound : m  ≤  d^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2  ≤  1 := by linarith only [hcal,hγ1]
    have hh:=(div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    have hmr : (m : ℝ)  ≤  (d : ℝ)^2 := by simpa only [one_mul] using hh
    exact_mod_cast hmr
  have hmLower : (d : ℝ)^2/8  ≤  (m : ℝ) := by
    have hr : (1/8 : ℝ)  ≤  (m : ℝ)/(d : ℝ)^2 := by linarith only [hcal,hγ]
    have hh:=(le_div_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    linarith
  have henergy:=hevent H N Dv A hH hsize hL1 hbudget m γ hm hcal hγ hγ1
  have hdiag:=identityDiagonalEnergy_failure_on_window_le (by omega : 0 < d) hmLower q hq hγ hγ1
  have hsub : {v : Fin m → Fin d → ℝ |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖  ≤  2 ∧ ∃ M  ≤  T,
        originalIdentityFeedbackConstant*rawRootPairOriginalNoise d q N Dv A <
          |identityFeedbackScalar v (combinationVector H (mpInversePolynomial γ M) v)|} ⊆
      {v | ∃ M  ≤  T,9*((q : ℝ)*B)^2 < combinationEnergy H (mpInversePolynomial γ M) v} ∪
      {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        (1024*(q : ℝ))^2/(d : ℝ) < traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v} := by
    rintro v ⟨hG,hH2,M,hM,hscalar⟩
    by_cases he : ∃ K  ≤  T,9*((q : ℝ)*B)^2 < combinationEnergy H (mpInversePolynomial γ K) v
    · exact Or.inl he
    · apply Or.inr
      refine ⟨hG,lt_of_not_ge (fun hy=>?_)⟩
      have hu : combinationVector H (mpInversePolynomial γ M) v ⬝ᵥ
          combinationVector H (mpInversePolynomial γ M) v  ≤  9*((q : ℝ)*B)^2 :=
        le_of_not_gt (fun h=>he ⟨M,hM,h⟩)
      have hs:=identityFeedbackScalar_abs_le_of_diagonal_energy (by omega : 1  ≤  d)
        hmBound v hγ hγ1 hG hH2 q (combinationVector H (mpInversePolynomial γ M) v) hqB hy hu
      exact (not_lt_of_ge (hs.trans
        (identityFeedbackScalarRadius_order_energy_le_original_noise d N Dv q hA))) hscalar
  calc
    _  ≤  _ := (measure_mono hsub).trans (measure_union_le _ _)
    _  ≤  ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096)+
        (ENNReal.ofReal (1/(128*(d : ℝ)^2))+ENNReal.ofReal ((1 : ℝ)/16^q)) :=
      add_le_add henergy hdiag
    _  ≤  ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096)+
        (ENNReal.ofReal (1/(128*(d : ℝ)^2))+ENNReal.ofReal (1/(128*(d : ℝ)^2))) :=
      add_le_add le_rfl (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hratio))
    _  ≤  _ := by
      rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ)  ≤  1/(128*(d : ℝ)^2)) (by positivity),
        ←ENNReal.ofReal_add (by positivity : (0 : ℝ)  ≤  (d : ℝ)^(-2 : ℤ)/4096) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [_root_.zpow_neg,_root_.zpow_ofNat]
      field_simp [hd0]
      norm_num

end EllipsoidFitting.Graph.ProjectedIdentityFeedback
