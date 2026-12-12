import graph.gaussian.row_labels
import graph.vertical.fresh.split_coefficient_measurable
import graph.horizontal.source
import proof.vertical.long_single

/-!
# Fresh split

This module collects the following parts, each in its own section:

- `fresh_split_source`
- `fresh_split_source_probability`
- `fresh_split_source_proxy`
- `fresh_split_variance`
-/

/-! ## `fresh_split_source` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof HorizontalSourceMoments HorizontalSpaceSupport
  VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening RadialRowDecoupling
  MPInsertion.GaussianIBP WrapProductBridge
variable {d m n k Dv : ℕ}

/-- Exact passive-label reindexing. No row is replaced by zero, and all
original Hermite factors remain evaluated on the selected passive sample. -/
theorem splitFreshSampleWeight_eq_passive_quadratic (τ : FramedShape)
    (e : Fin n ↪ Fin m) (b : Fin m → Bool)
    (he : ∀i,b i=false ↔ i∈Set.range e)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (hr : b r=true) :
    splitFreshSampleWeight τ v b r=
      v r ⬝ᵥ (τ.toShape.matrix (fun i=>v (e i)) *ᵥ v r) := by
  unfold splitFreshSampleWeight
  simp only [hr,true_and]
  rw [quadratic_graph_labeling_sum]
  calc
    _ = ∑s : {s : Fin τ.squares ↪ Fin m // ∀i,b (s i)=false},
        ∑c : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r s.val c := by
      calc
        _ = ∑s∈Finset.univ.filter (fun s : Fin τ.squares ↪ Fin m=>∀i,b (s i)=false),
            ∑c : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r s c := by
          rw [Finset.sum_filter]
        _ = _ := Finset.sum_subtype _ (by intro s;simp) _
    _ = _ := by
      symm
      apply Fintype.sum_equiv (passiveEmbeddingEquiv (k:=τ.squares) e b he)
      intro s
      apply Finset.sum_congr rfl
      intro c _
      rfl

/-- The exact source weight in a binary split of the finite-exclusion initial
root. Both factors remain inside the original signed source combination. -/
noncomputable def binaryInitialSourceWeight (d : ℕ) (τ : FramedShape) : ℝ :=
  initialRootExclusionWeight d τ*(2 : ℝ)^(τ.squares+1)

noncomputable def binaryInitialSource (d : ℕ) (H : FramedCombination) : FramedCombination :=
  weightedSourceCombination (binaryInitialSourceWeight d) H

noncomputable def maskedInitialFreshCoefficient (H : FramedCombination)
    (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  ∑τ∈H.support,H τ*binaryInitialSourceWeight d τ*splitFreshSampleWeight τ v b r

/-- The literal signed masked coefficient is a quadratic form in its active
root, with the complete reweighted source evaluated only on passive rows. -/
theorem maskedInitialFreshCoefficient_eq_passive_quadratic
    (H : FramedCombination) (e : Fin n ↪ Fin m) (b : Fin m → Bool)
    (he : ∀i,b i=false ↔ i∈Set.range e)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (hr : b r=true) :
    maskedInitialFreshCoefficient H b v r=
      v r ⬝ᵥ (evaluateFramed (fun i=>v (e i)) (binaryInitialSource d H) *ᵥ v r) := by
  unfold maskedInitialFreshCoefficient binaryInitialSource
  rw [evaluate_weightedSourceCombination]
  simp only [weightedHorizontalEvaluation,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [splitFreshSampleWeight_eq_passive_quadratic τ e b he v r hr]
  ring

theorem maskedInitialFreshCoefficient_eq_zero_of_passive (H : FramedCombination)
    (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) (r : Fin m) (hr : b r=false) :
    maskedInitialFreshCoefficient H b v r=0 := by
  unfold maskedInitialFreshCoefficient
  simp only [RadialRowDecoupling.splitFreshSampleWeight_eq_zero_of_passive _ v b r hr,mul_zero,Finset.sum_const_zero]

theorem binaryInitialSource_support (d : ℕ) (H : FramedCombination) :
    (binaryInitialSource d H).support⊆H.support := weightedSourceCombination_support _ H

theorem binaryInitialSourceWeight_abs_le (d : ℕ) (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (hsize : τ.toShape.vertexCount≤ Dv) :
    |binaryInitialSourceWeight d τ|≤(2 : ℝ)^(Dv/3+2) := by
  have hs : τ.squares≤ Dv/3 := by
    rw [hτ.vertexCount_eq_three_mul_squares_add_one] at hsize
    omega
  rw [binaryInitialSourceWeight,abs_mul,abs_of_nonneg (by positivity : 0≤(2 : ℝ)^(τ.squares+1))]
  calc
    _ ≤ 2*(2 : ℝ)^(Dv/3+1) := mul_le_mul (initialRootExclusionWeight_abs_le d τ)
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by norm_num)
    _ = _ := by rw [show Dv/3+2=(Dv/3+1)+1 by omega,pow_succ];ring

theorem binaryInitialSource_l1_le (d : ℕ) (H : FramedCombination)
    (hH : H∈horizontalSpace) (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv) {A : ℝ}
    (hL1 : finiteCoefficientL1 H≤ A) :
    finiteCoefficientL1 (binaryInitialSource d H)≤(2 : ℝ)^(Dv/3+2)*A :=
  (weightedSourceCombination_l1_le _ H
    (fun τ hτ=>binaryInitialSourceWeight_abs_le d τ (horizontalSpace_support hH τ hτ) (hsize τ hτ))).trans
      (mul_le_mul_of_nonneg_left hL1 (by positivity))

theorem binaryInitialSourceWeight_transposeIso (d : ℕ) (ν μ : FramedShape)
    (e : BipartiteShape.Iso ν.toShape.transpose μ.toShape) :
    binaryInitialSourceWeight d ν=binaryInitialSourceWeight d μ := by
  have hc := Fintype.card_congr e.square
  simp only [Fintype.card_fin] at hc
  change ν.squares=μ.squares at hc
  simp only [binaryInitialSourceWeight,initialRootExclusionWeight_transposeIso d ν μ e,hc]

theorem binaryInitialSource_isSymm (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin n → Fin d → ℝ) : (evaluateFramed v (binaryInitialSource d H)).IsSymm := by
  rw [binaryInitialSource,evaluate_weightedSourceCombination]
  exact weightedHorizontalEvaluation_isSymm v _ (binaryInitialSourceWeight_transposeIso d) H hH

/-- The source reweighting used by the finite exclusion theorem gives exactly
our masked coefficient after the existing binary split. -/
theorem maskedInitialFreshCoefficient_eq_initialRootWeightedSource
    (H : FramedCombination) (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    maskedInitialFreshCoefficient H b v r=
      ∑τ∈(initialRootWeightedSource d H).support,
        (initialRootWeightedSource d H) τ*(2 : ℝ)^(τ.squares+1)*
          splitFreshSampleWeight τ v b r := by
  have hh : (Finsupp.linearCombination ℝ (fun τ=>
      (2 : ℝ)^(τ.squares+1)*splitFreshSampleWeight τ v b r))
      (initialRootWeightedSource d H)=
      ∑τ∈H.support,H τ*binaryInitialSourceWeight d τ*splitFreshSampleWeight τ v b r := by
    simp only [initialRootWeightedSource,weightedSourceCombination,map_sum,
      Finsupp.linearCombination_single,smul_eq_mul,binaryInitialSourceWeight]
    apply Finset.sum_congr rfl
    intro τ _
    ring
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,
    maskedInitialFreshCoefficient,mul_assoc] using hh.symm

/-- A finite enumeration of precisely the passive rows exists for every mask. -/
theorem exists_passiveSampleEmbedding (b : Fin m → Bool) :
    ∃n : ℕ, ∃e : Fin n ↪ Fin m, ∀i,b i=false ↔ i∈Set.range e := by
  let P := {i : Fin m // b i=false}
  let e : Fin (Fintype.card P) ↪ Fin m :=
    (Fintype.equivFin P).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨Fintype.card P,e,?_⟩
  intro i
  constructor
  · intro hi
    refine ⟨(Fintype.equivFin P) ⟨i,hi⟩,?_⟩
    simp [e]
  · rintro ⟨j,rfl⟩
    exact ((Fintype.equivFin P).symm j).property

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `fresh_split_source_probability` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSourceMoments HorizontalSpaceSupport FreshBoundaryCovariance
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients FreshBoundaryMetadata
variable {d m n Dv T : ℕ}


/-- Selecting distinct original rows preserves the literal Gaussian sample
law. The selected sample need not use a contiguous interval of row indices. -/
theorem gaussianSample_select_measurePreserving (e : Fin n ↪ Fin m) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ=>fun i=>v (e i))
      (gaussianSample d m) (gaussianSample d n) := by
  have hi : iIndepFun (fun i (v : Fin m → Fin d → ℝ)=>v i) (gaussianSample d m) :=
    iIndepFun_pi (fun _=>measurable_id.aemeasurable)
  have hh := iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n=>(measurable_pi_apply (e i)).aemeasurable) (hi.precomp e.injective)
  have hmarg (i : Fin n) :
      (gaussianSample d m).map (fun v=>v (e i))=gaussianPoint d :=
    (measurePreserving_eval (fun _ : Fin m=>gaussianPoint d) (e i)).map_eq
  simp_rw [hmarg] at hh
  exact ⟨by fun_prop,hh⟩

/-- The tested active row is independent of a selected passive source sample
by exact Gaussian coordinate selection, without an independence premise. -/
theorem selectedQuadratic_failure_le_inverse_seventh (hd : 0< d)
    (e : Fin n ↪ Fin m) (r : Fin m) (hr : r∉Set.range e)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v,(K v).IsSymm) (htr : ∀v,(K v).trace=0)
    (hInt : Integrable (fun v=>‖K v‖^128) (gaussianSample d n))
    {F : ℝ} (hF : 0< F)
    (hmom : (∫v,‖K v‖^128 ∂gaussianSample d n)≤(d : ℝ)*(4*F)^128) :
    gaussianSample d m {v | 8192*F*(d : ℝ)^(-7/16 : ℝ)<
      |v r ⬝ᵥ(K (fun i=>v (e i)) *ᵥ v r)|}≤ ENNReal.ofReal (1/(d : ℝ)^7) := by
  let E : Fin (n+1) ↪ Fin m := Fin.Embedding.cons e hr
  let B : Set (Fin (n+1) → Fin d → ℝ) :=
    {v | 8192*F*(d : ℝ)^(-7/16 : ℝ)< |freshQuadratic K 0 v|}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    ((measurable_freshQuadratic K hK 0).abs)
  have heq (v : Fin m → Fin d → ℝ) :
      freshQuadratic K 0 (fun i=>v (E i))=v r ⬝ᵥ(K (fun i=>v (e i)) *ᵥv r) := by
    have hdel : FreshQuadraticGate.deleteRow (0 : Fin (n+1)) (fun i=>v (E i))=fun i=>v (e i) := by
      funext i
      simp [FreshQuadraticGate.deleteRow,E,Fin.Embedding.cons]
    unfold freshQuadratic
    rw [hdel]
    rfl
  have hset : {v : Fin m → Fin d → ℝ | 8192*F*(d : ℝ)^(-7/16 : ℝ)<
      |v r ⬝ᵥ(K (fun i=>v (e i)) *ᵥv r)|}=
      (fun v : Fin m → Fin d → ℝ=>fun i=>v (E i)) ⁻¹' B := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,B,heq]
  rw [hset,←Measure.map_apply (by fun_prop) hB,
    (gaussianSample_select_measurePreserving E).map_eq]
  exact freshQuadratic_failure_le_inverse_seventh hd K hK hsym htr hInt hF hmom 0

/-- A source moment for the exact signed source with both binary-decoupling
and finite-exclusion weights, evaluated on any smaller passive sample. -/
theorem integral_binaryInitialSource_norm128_le (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (n : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin n → Fin d → ℝ,‖evaluateFramed v (binaryInitialSource d H)‖^128
      ∂gaussianSample d n)≤
      (d : ℝ)*(4*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv))^128 := by
  have hsub := binaryInitialSource_support d H
  have hh := integral_sourceMap_norm128_of_support_le hd (binaryInitialSource d H)
    (fun τ hτ=>horizontalSpace_support hH τ (hsub hτ))
    (fun v=>binaryInitialSource_isSymm H hH v)
    (fun τ hτ=>hsize τ (hsub hτ))
    (show 0≤(2 : ℝ)^(Dv/3+2)*A by positivity)
    (binaryInitialSource_l1_le d H hH hsize hL1) hγ hγ1 hcal hsmall none (by simp)
  simpa only [sourceMap_none] using hh

/-- For any one fixed binary mask, all of its literal initial fresh
coefficients are small simultaneously. There is no union over masks. -/
theorem maskedInitialFreshCoefficient_max_failure_le (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d≤1/2)
    (b : Fin m → Bool) :
    gaussianSample d m {v | ∃r,
      8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)*(d : ℝ)^(-7/16 : ℝ)<
        |maskedInitialFreshCoefficient H b v r|}≤ ENNReal.ofReal (1/(d : ℝ)^5) := by
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    simp [hHz,hAz,maskedInitialFreshCoefficient]
  have hApos : 0< A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  obtain ⟨n,e,he⟩ := exists_passiveSampleEmbedding b
  have hnm : n≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  have hnmR : (n : ℝ)≤ m := by exact_mod_cast hnm
  let γ' : ℝ := 2*((n : ℝ)/(d : ℝ)^2)
  have hγ' : 0≤γ' := by dsimp [γ'];positivity
  have hγ'1 : γ'≤3/4 := by
    have hn := div_le_div_of_nonneg_right hnmR (sq_nonneg (d : ℝ))
    rw [hcal] at hn
    dsimp [γ']
    linarith only [hn,hγ1]
  have hcal' : (n : ℝ)/(d : ℝ)^2=γ'/2 := by dsimp [γ'];ring
  have hm : (m : ℝ)≤(d : ℝ)^2 := by
    apply (div_le_one (sq_pos_of_pos hdR)).mp
    rw [hcal]
    linarith only [hγ1]
  let F : ℝ := ((2 : ℝ)^(Dv/3+2)*A)*4^Dv
  have hF : 0< F := by dsimp [F];positivity
  have hmom := integral_binaryInitialSource_norm128_le hd H hH hsize hA hL1
    hγ' hγ'1 hcal' hsmall
  have hsingle (r : Fin m) : gaussianSample d m
      {v | 8192*F*(d : ℝ)^(-7/16 : ℝ)< |maskedInitialFreshCoefficient H b v r|}≤
        ENNReal.ofReal (1/(d : ℝ)^7) := by
    cases hr : b r with
    | false =>
      have heq (v : Fin m → Fin d → ℝ) := maskedInitialFreshCoefficient_eq_zero_of_passive H b v r hr
      simp only [heq,abs_zero]
      have hnon : ¬8192*F*(d : ℝ)^(-7/16 : ℝ)<0 := not_lt.mpr (by positivity)
      simp only [hnon,Set.ofPred_false,measure_empty]
      exact zero_le
    | true =>
      have hrange : r∉Set.range e := by
        intro h
        have hh := (he r).mpr h
        rw [hr] at hh
        contradiction
      simp_rw [maskedInitialFreshCoefficient_eq_passive_quadratic H e b he _ r hr]
      exact selectedQuadratic_failure_le_inverse_seventh hd e r hrange
        (fun v : Fin n → Fin d → ℝ=>evaluateFramed v (binaryInitialSource d H))
        (evaluateFramed_measurable _) (binaryInitialSource_isSymm H hH)
        (fun v => VerticalMPCollision.evaluateFramed_trace_eq_zero v _)
        (integrable_polynomial_matrix_norm_pow _ (evaluateFramed_isPolyFn _) 128) hF hmom
  change gaussianSample d m {v | ∃r,8192*F*(d : ℝ)^(-7/16 : ℝ)<
    |maskedInitialFreshCoefficient H b v r|}≤_
  rw [show {v | ∃r,8192*F*(d : ℝ)^(-7/16 : ℝ)< |maskedInitialFreshCoefficient H b v r|}=
    ⋃r,{v |8192*F*(d : ℝ)^(-7/16 : ℝ)< |maskedInitialFreshCoefficient H b v r|} by ext v;simp]
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum fun r _=>hsingle r).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (d : ℝ)^2*(1/(d : ℝ)^7) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 1/(d : ℝ)^5 := by field_simp

/-- The original logarithmic source budget funds any fixed inverse-square
failure share, uniformly over a fixed mask; there is no extra source gate. -/
theorem eventually_maskedInitialFreshCoefficient_max_failure_le (c : ℕ) (hc : 0< c) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → γ≤3/4 →
      ∀b : Fin m → Bool,
      gaussianSample d m {v | ∃r,
        8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)*(d : ℝ)^(-7/16 : ℝ)<
          |maskedInitialFreshCoefficient H b v r|}≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num),
    eventually_ge_atTop (max 1 c)] with d hmeta hd H N Dv A hH hA hbudget m γ hcal hγ1 b
  obtain ⟨hdpos,-,hsmall,-,-⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hdpos
  have hcR : (0 : ℝ)< c := Nat.cast_pos.mpr hc
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hcD : (c : ℝ)≤ d := by exact_mod_cast (show c≤ d by omega)
  have hshare : 1/(d : ℝ)^5≤1/((c : ℝ)*(d : ℝ)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hp : (d : ℝ)≤(d : ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1≤3)
    nlinarith only [mul_le_mul_of_nonneg_right (hcD.trans hp) (sq_nonneg (d : ℝ))]
  exact (maskedInitialFreshCoefficient_max_failure_le hdpos H hH.1 hH.2.1 hA hH.2.2
    hγ1 hcal hsmall b).trans (ENNReal.ofReal_le_ofReal hshare)

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `fresh_split_source_proxy` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open CompressedLiftGram ProperRecursion OriginalEstimatesProof MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- The square-sum proxy for one exact binary component of the finite-exclusion
initial root term. The inverse receivers are the original same-sample receivers. -/
noncomputable def scaledMaskedInitialFreshReceiverProxy (H : FramedCombination)
    (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) : Mat d :=
  (d : ℝ)⁻¹ • ∑r,(maskedInitialFreshCoefficient H b v r • inverseCoordinateReceiver v r)^2

theorem scaledMaskedInitialFreshReceiverProxy_qfBound (hd : 0< d)
    (H : FramedCombination) (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) {γ J : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hJ : 0≤ J) (hcoef : ∀r, |maskedInitialFreshCoefficient H b v r|≤ J) :
    QFBound (scaledMaskedInitialFreshReceiverProxy H b v) (40000*J^2) := by
  have hframe := weighted_inverseCoordinateReceiver_square_qfBound v
    (maskedInitialFreshCoefficient H b v) hγ hγ1 hG hJ hcoef
  have hscaled := hframe.smul (d : ℝ)⁻¹
  have hdR : (d : ℝ)≠0 := (Nat.cast_pos.mpr hd : (0 : ℝ)< d).ne'
  have he : |(d : ℝ)⁻¹| *(40000*(d : ℝ)*J^2)=40000*J^2 := by
    rw [abs_of_nonneg (by positivity)]
    field_simp
  simpa only [he,scaledMaskedInitialFreshReceiverProxy] using hscaled

/-- A fixed mask costs its exact binary source weight, bounded using
3*squares+1<=Dv. No union over the exponentially many masks is performed. -/
theorem eventually_scaledMaskedInitialFreshReceiverProxy_failure_le (c : ℕ) (hc : 0< c) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      ∀b : Fin m → Bool,
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (scaledMaskedInitialFreshReceiverProxy H b v)
          (40000*(8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv))^2*(d : ℝ)^(-7/8 : ℝ))}≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_maskedInitialFreshCoefficient_max_failure_le c hc,
    eventually_ge_atTop (1 : ℕ)] with d hcoeff hd H N Dv A hH hA hbudget m γ hcal hγ hγ1 b
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hdpos
  let J : ℝ := 8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)*(d : ℝ)^(-7/16 : ℝ)
  have hJ : 0≤ J := by dsimp [J];positivity
  have hpow : ((d : ℝ)^(-7/16 : ℝ))^2=(d : ℝ)^(-7/8 : ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hdR.le]
    norm_num
  have he : 40000*J^2=
      40000*(8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv))^2*(d : ℝ)^(-7/8 : ℝ) := by
    dsimp [J]
    rw [mul_pow,hpow]
    ring
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans
    (hcoeff H N Dv A hH hA hbudget m γ hcal hγ1 b)
  rintro v ⟨hMP,hbad⟩
  by_contra hn
  have hcv : ∀r, |maskedInitialFreshCoefficient H b v r|≤ J := by
    intro r
    exact le_of_not_gt (fun hr=>hn ⟨r,hr⟩)
  have hh := scaledMaskedInitialFreshReceiverProxy_qfBound hdpos H b v hγ hγ1 hMP hJ hcv
  rw [he] at hh
  exact hbad hh

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `fresh_split_variance` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open FreshQuadraticGate RadialRowDecoupling MPInsertion.GaussianIBP
  CompressedLiftGram ProperRecursion VerticalLongFiniteCoefficients
  OriginalEstimatesProof
variable {d m : ℕ}

theorem splitInitialCoefficient_eq_masked_scalar (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) :
    splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r=
      maskedInitialFreshCoefficient H b v r • inverseCoordinateReceiver v r := by
  rw [maskedInitialFreshCoefficient_eq_initialRootWeightedSource]
  rfl

theorem scaledMaskedInitialFreshReceiverProxy_eq_split (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) :
    scaledMaskedInitialFreshReceiverProxy H b v=
      (d : ℝ)⁻¹ • ∑r,(splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r)^2 := by
  simp only [scaledMaskedInitialFreshReceiverProxy,splitInitialCoefficient_eq_masked_scalar]

theorem splitInitialReceiverVariance_qfBound_of_scaled (hd : 0< d)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) {U : ℝ}
    (hU : QFBound (scaledMaskedInitialFreshReceiverProxy H b v) U) :
    QFBound (∑r,(splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r)^2)
      ((d : ℝ)*U) := by
  have hh := hU.smul (d : ℝ)
  rw [scaledMaskedInitialFreshReceiverProxy_eq_split,smul_smul,
    mul_inv_cancel₀ (Nat.cast_pos.mpr hd : (0 : ℝ)< d).ne',one_smul,
    abs_of_nonneg (Nat.cast_nonneg d)] at hh
  exact hh

/-- A uniform fixed-mask variance bound on the original MP event. The
proper-shape identity saves a factor of three in the binary degree cost. -/
theorem eventually_splitInitialReceiverVariance_failure_le (c : ℕ) (hc : 0< c) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0≤ A →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      ∀b : Fin m → Bool,
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (∑r,(splitFreshInverseRootCoefficient (initialRootWeightedSource d H) v b r)^2)
          ((d : ℝ)*(40000*(8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv))^2*
            (d : ℝ)^(-7/8 : ℝ)))} ≤
        ENNReal.ofReal (1/((c : ℝ)*(d : ℝ)^2)) := by
  filter_upwards [eventually_scaledMaskedInitialFreshReceiverProxy_failure_le c hc,
    eventually_ge_atTop (1 : ℕ)] with d hproxy hd H N Dv A hH hA hbudget m γ hcal hγ hγ1 b
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans
    (hproxy H N Dv A hH hA hbudget m γ hcal hγ hγ1 b)
  rintro v ⟨hMP,hbad⟩
  exact ⟨hMP,fun hV=>hbad (splitInitialReceiverVariance_qfBound_of_scaled
    (by omega) H v b hV)⟩

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end
