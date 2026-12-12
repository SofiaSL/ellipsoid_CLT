import graph.gaussian.fixed_chaos_fourth
import graph.polynomial.vertical.column_source_fluctuation
import graph.polynomial.vertical.column
import graph.vertical.physical.pair_fiber_identity
import graph.vertical.original_source_ibp
import graph.vertical.initial.boundary.gradient

/-!
# Column influence

This module collects the following parts, each in its own section:

- `column_fourth`: Fourth moments on the conditional measured graph source
- `column_fluctuation_probability`: Simultaneous conditional pin fluctuations under the actual Gaussian sample
- `column_coefficient_energy`: Energy of the same-row quadratic coefficients of a measured source
- `column_refresh_energy`: Total influence of refreshing the physical columns
- `column_gradient_transfer`: A physical-column refresh costs one normalized gradient
- `column_influence`: Aggregate Gaussian influence of all physical columns of a measured source
-/

/-! ## `column_fourth` -/

section

/-! # Fourth moments on the conditional measured graph source -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianLinearHilbertMoment GaussianProductQuadratic ProperRecursion GaussianCreationMoment
variable {m d : ℕ}

private theorem centered_score_diagonal (c : Fin m → ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (centeredPoly d (diagonal c))=centeredColumnSquare d x ⬝ᵥ c := by
  simp only [centeredPoly_eval,centeredQuadraticVariance,dotProduct,mulVec_diagonal,trace_diagonal,NNReal.coe_inv,
    NNReal.coe_natCast,Finset.mul_sum,centeredColumnSquare,sub_mul,Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun r _ => by ring)

theorem score_degrees (K : Fin m → Mat m) (hK : ∀r,(K r).IsSymm) (c : Fin m → ℝ) :
    let q := fun x r => centeredQuadraticVariance (d:ℝ≥0)⁻¹ (K r) x
    let t := (2*(d:ℝ)⁻¹^2)*∑r,K r r r
    ∃U∈chaosSubmodule d 4,∃V∈chaosSubmodule d 2,∀x,
      MvPolynomial.eval x (U+V)=centeredColumnSquare d x ⬝ᵥ (q x+c)-t := by
  intro q t
  let P := fun r => centeredPoly d (K r)
  let C := creationOperator (σ:=Fin m) d
  let D := fun r => MvPolynomial.pderiv r (P r)
  let U := ∑r,C r (C r (P r))
  let V := (2*(d:ℝ)⁻¹) • (∑r,C r (D r))+centeredPoly d (diagonal c)
  have hP r : P r∈chaosSubmodule d 2 := centered_mem d _
  refine ⟨U,Submodule.sum_mem _ (fun r _ => creation_mem_chaosSubmodule d 3 _ (creation_mem_chaosSubmodule d 2 _ (hP r) r) r),V,?_,?_⟩
  · apply Submodule.add_mem _ _ (centered_mem d _)
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ => creation_mem_chaosSubmodule d 1 _ (pderiv_mem_chaosSubmodule d 2 _ (hP r) r) r)
  · intro x
    have he r : MvPolynomial.eval x (C r (C r (P r)))+(2*(d:ℝ)⁻¹)*MvPolynomial.eval x (C r (D r))=
        (x r^2-(d:ℝ)⁻¹)*q x r-(2*(d:ℝ)⁻¹^2)*K r r r := by
      have h := congrArg (MvPolynomial.eval x) (multiplied_square_score (d:=d) (P r) r)
      simp only [map_mul,map_sub,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C,map_add,MvPolynomial.smul_eval] at h
      rw [show MvPolynomial.pderiv r (MvPolynomial.pderiv r (P r))=MvPolynomial.C (2*K r r r) from centered_derivative_twice d _ (hK r) r,
        MvPolynomial.eval_C] at h
      change MvPolynomial.eval x (C r (C r (P r)))+(2*(d:ℝ)⁻¹)*MvPolynomial.eval x (C r (D r))=_ 
      simp only [q,←centeredPoly_eval]
      dsimp only [C,D,P] at h ⊢
      linarith only [h]
    simp only [U,V,map_add,map_sum,MvPolynomial.smul_eval,centered_score_diagonal,dotProduct_add,t]
    rw [←add_assoc,Finset.mul_sum,←Finset.sum_add_distrib]
    simp_rw [he,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [centeredColumnSquare,dotProduct]
    ring

theorem quadratic_score_fourth_of_second (hd : 0< d) (K : Fin m → Mat m) (hK : ∀r,(K r).IsSymm) (c : Fin m → ℝ) :
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let q := fun x r => centeredQuadraticVariance (d:ℝ≥0)⁻¹ (K r) x
    let s := fun x => centeredColumnSquare d x ⬝ᵥ (q x+c)-(2*(d:ℝ)⁻¹^2)*∑r,K r r r
    (∫x,s x^4 ∂μ) ≤ (8*256^4)*(∫x,s x^2 ∂μ)^2 := by
  intro μ q s
  obtain ⟨U,hU,V,hV,he⟩ := score_degrees (d:=d) K hK c
  have h := GaussianFixedChaos.fourth_add hd (k:=4) (n:=2) (L:=4) (by decide) le_rfl (by decide)
    (I:=Unit) (fun _ => U) (fun _ => V) (fun _ => hU) (fun _ => hV)
  change ∀x,MvPolynomial.eval x (U+V)=s x at he
  simpa only [Fintype.sum_unique,he,←pow_mul] using h

theorem quadratic_energy_fourth_of_second (hd : 0< d) (K : Fin m → Mat m) (c : Fin m → ℝ) :
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let y := fun x r => centeredQuadraticVariance (d:ℝ≥0)⁻¹ (K r) x+c r
    (∫x,(∑r,y x r^2)^2 ∂μ)≤(8*256^2)*(∫x,∑r,y x r^2 ∂μ)^2 := by
  intro μ y
  have h := GaussianFixedChaos.fourth_add hd (k:=2) (n:=0) (L:=2) (by decide) le_rfl (by decide)
    (fun r => centeredPoly d (K r)) (fun r => MvPolynomial.C (c r)) (fun _ => centered_mem d _) (fun _ => constant_mem_chaos_zero d _)
  simpa only [y,map_add,centeredPoly_eval,MvPolynomial.eval_C] using h

theorem quadratic_score_variance (K : Fin m → Mat m) (hK : ∀r,(K r).IsSymm) (c : Fin m → ℝ) :
    let ν := (d:ℝ≥0)⁻¹
    let μ := iidGaussian (Fin m) ν
    let q := fun x r => centeredQuadraticVariance ν (K r) x
    let t := (2*(d:ℝ)⁻¹^2)*∑r,K r r r
    (∫x,(centeredColumnSquare d x ⬝ᵥ (q x+c)-t)^2 ∂μ) ≤
      4096*(d:ℝ)⁻¹^2*(∫x,∑r,(q x r+c r)^2 ∂μ) := by
  intro ν μ q t
  have h1 (r : Fin m) : Integrable (fun x => q x r) μ := by simpa only [pow_one] using integrable_centeredQuadraticVariance_pow ν (K r) 1
  have h2 (r : Fin m) : Integrable (fun x => q x r^2) μ := integrable_centeredQuadraticVariance_pow ν (K r) 2
  have e (r : Fin m) (x : Fin m → ℝ) : (q x r+c r)^2=q x r^2+(2*c r)*q x r+c r^2 := by ring
  have e1 (r : Fin m) : Integrable (fun x => q x r^2+(2*c r)*q x r+c r^2) μ :=
    ((h2 r).add ((h1 r).const_mul _)).add (integrable_const _)
  have ew : (∫x,∑r,(q x r+c r)^2 ∂μ)=(∫x,∑r,q x r^2 ∂μ)+∑r,c r^2 := by
    simp_rw [e]
    rw [integral_finsetSum _ (fun r _ => e1 r),integral_finsetSum _ (fun r _ => h2 r),←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    rw [integral_add (f:=fun x => q x r^2+(2*c r)*q x r) (g:=fun _ => c r^2) ((h2 r).fun_add ((h1 r).const_mul (2*c r))) (integrable_const (c r^2)),
      integral_add (h2 r) ((h1 r).const_mul (2*c r)),integral_const_mul,integral_const,probReal_univ,one_smul]
    simp only [q,ν,μ,centered_quadratic_mean_zero,mul_zero,add_zero]
  let a := fun x => centeredColumnSquare d x ⬝ᵥ q x-t
  let b := fun x => centeredColumnSquare d x ⬝ᵥ c
  have ha : Integrable (fun x => a x^2) μ := by
    obtain ⟨U,_,V,_,he⟩ := score_degrees (d:=d) K hK 0
    apply (integrable_iid_polynomial_eval ν ((U+V)^2)).congr
    apply Filter.Eventually.of_forall
    intro x
    change MvPolynomial.eval x ((U+V)^2)=_
    simp only [map_pow,he,add_zero,a,q,t,ν]
  have hb : Integrable (fun x => b x^2) μ := by
    apply (integrable_iid_polynomial_eval ν (centeredPoly d (diagonal c)^2)).congr
    apply Filter.Eventually.of_forall
    intro x
    change MvPolynomial.eval x (centeredPoly d (diagonal c)^2)=_
    rw [map_pow,centered_score_diagonal]
  have hpoint x : (centeredColumnSquare d x ⬝ᵥ (q x+c)-t)^2≤2*(a x^2+b x^2) := by
    rw [dotProduct_add];dsimp only [a,b];nlinarith only [sq_nonneg (centeredColumnSquare d x ⬝ᵥ q x-t-centeredColumnSquare d x ⬝ᵥ c)]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((ha.add hb).const_mul 2)
    (Filter.Eventually.of_forall hpoint)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add ha hb,ew]
  have hq := quadratic_vector_score_fluctuation (d:=d) K hK
  change (∫x,a x^2 ∂μ)≤2048*(d:ℝ)⁻¹^2*(∫x,∑r,q x r^2 ∂μ) at hq
  have hc := square_score_constant d c
  change (∫x,b x^2 ∂μ)=2*(d:ℝ)⁻¹^2*∑r,c r^2 at hc
  rw [hc]
  have hn : 0≤(d:ℝ)⁻¹^2*∑r,c r^2 := by positivity
  linarith only [hq,hn]

theorem restored_weight_degrees (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) (A : Mat m) :
    let b := restoredMeasurement H Z i
    let u := fun x => A *ᵥ b x
    let t := (2*(d:ℝ)⁻¹^2)*∑r,(A *ᵥ (b (Pi.single r 1)-b 0)) r
    ∃K : Fin m → Mat m, (∀r,(K r).IsSymm) ∧ ∃c : Fin m → ℝ,
      (∀x,u x=(fun r => centeredQuadraticVariance (d:ℝ≥0)⁻¹ (K r) x)+c) ∧
      t=(2*(d:ℝ)⁻¹^2)*∑r,K r r r := by
  intro b u t
  obtain ⟨K,hK,h⟩ := response_quadratic H hH Z i A
  change ∀r x,(A *ᵥ (b x-b 0)) r=x ⬝ᵥ (K r *ᵥ x) at h
  let q := fun x r => centeredQuadraticVariance (d:ℝ≥0)⁻¹ (K r) x
  let c := fun r => (u 0 r)+(d:ℝ)⁻¹*(K r).trace
  have he (x : Fin m → ℝ) : u x=q x+c := by
    ext r
    have hr := h r x
    simp only [mulVec_sub,Pi.sub_apply] at hr
    simp only [u,q,c,Pi.add_apply,centeredQuadraticVariance,NNReal.coe_inv,NNReal.coe_natCast]
    linarith only [hr]
  have ht : t=(2*(d:ℝ)⁻¹^2)*∑r,K r r r := by simp [t,h,single_dotProduct]
  exact ⟨K,hK,c,he,ht⟩

theorem deleted_source_conditional_fourth (hd : 0< d) (H : FramedCombination)
    (hH : ∀τ∈H.support,τ.RegularColumns) (Z : Fin m → Fin d → ℝ) (i : Fin d) (A : Mat m) :
    let b := restoredMeasurement H Z i
    let u := fun x => A *ᵥ b x
    let t := (2*(d:ℝ)⁻¹^2)*∑r,(A *ᵥ (b (Pi.single r 1)-b 0)) r
    let s := fun x => centeredColumnSquare d x ⬝ᵥ u x-t
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    (∫x,s x^4 ∂μ)≤(8*256^4)*(∫x,s x^2 ∂μ)^2 ∧
    (∫x,(∑r,u x r^2)^2 ∂μ)≤(8*256^2)*(∫x,∑r,u x r^2 ∂μ)^2 ∧
    (∫x,s x^2 ∂μ)≤4096*(d:ℝ)⁻¹^2*(∫x,∑r,u x r^2 ∂μ) := by
  intro b u t s μ
  obtain ⟨K,hK,c,he,ht⟩ := restored_weight_degrees H hH Z i A
  change ∀x,u x=_ at he
  change t=_ at ht
  simp only [s,he,ht,Pi.add_apply]
  exact ⟨quadratic_score_fourth_of_second hd K hK c,quadratic_energy_fourth_of_second hd K c,quadratic_score_variance K hK c⟩

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_fluctuation_probability` -/

section

/-! # Simultaneous conditional pin fluctuations under the actual Gaussian sample -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion OriginalEstimatesProof CompressedLiftGram GaussianLinearHilbertMoment
variable {d m : ℕ}

noncomputable def deletedConditionalWeight (H : FramedCombination) (Z : Fin m → Fin d → ℝ)
    (i : Fin d) (x : Fin m → ℝ) : Fin m → ℝ :=
  (offdiagGram Z)⁻¹ *ᵥ restoredMeasurement H Z i x

noncomputable def deletedConditionalEnergy (H : FramedCombination) (Z : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∫x,∑r,deletedConditionalWeight H Z i x r^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹

noncomputable def deletedConditionalPinMean (H : FramedCombination) (Z : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  (2*(d:ℝ)⁻¹^2)*∑r,(deletedConditionalWeight H Z i (Pi.single r 1) r-deletedConditionalWeight H Z i 0 r)

noncomputable def deletedConditionalPinFluctuation (H : FramedCombination) (Z : Fin m → Fin d → ℝ)
    (i : Fin d) (x : Fin m → ℝ) :=
  centeredColumnSquare d x ⬝ᵥ deletedConditionalWeight H Z i x-deletedConditionalPinMean H Z i

private theorem finite_fiber (hd : 0< d) (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) {ρ : ℝ} (hρ : 0<ρ) :
    let E := deletedConditionalEnergy H Z i
    let T := deletedConditionalPinFluctuation H Z i
    iidGaussian (Fin m) (d:ℝ≥0)⁻¹ {x | ρ*Real.sqrt (1+E)< |T x|} ≤
      ENNReal.ofReal ((8*256^4*4096^2)*(d:ℝ)⁻¹^4/ρ^4) := by
  intro E T
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let A := (offdiagGram Z)⁻¹
  have he : 0≤ E := integral_nonneg fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ht (x : Fin m → ℝ) : T x=centeredColumnSquare d x ⬝ᵥ (A *ᵥ restoredMeasurement H Z i x)-
      (2*(d:ℝ)⁻¹^2)*∑r,(A *ᵥ (restoredMeasurement H Z i (Pi.single r 1)-restoredMeasurement H Z i 0)) r := by
    simp only [T,A,deletedConditionalPinFluctuation,deletedConditionalPinMean,deletedConditionalWeight,mulVec_sub,Pi.sub_apply]
  obtain ⟨K,hK,c,hy,hm⟩ := restored_weight_degrees H hH Z i A
  dsimp only at hy hm
  obtain ⟨U,_,V,_,hp⟩ := score_degrees (d:=d) K hK c
  have hpoly (x : Fin m → ℝ) : T x=MvPolynomial.eval x (U+V) := by
    rw [ht,hy,hm,hp]
  have hi : Integrable (fun x => T x^4) μ := by
    apply (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ ((U+V)^4)).congr
    apply Filter.Eventually.of_forall
    intro x
    change MvPolynomial.eval x ((U+V)^4)=(T x)^4
    rw [map_pow,hpoly]
  obtain ⟨h4,_,h2⟩ := deleted_source_conditional_fourth hd H hH Z i A
  dsimp only at h4 h2
  simp only [←ht] at h4 h2
  change (∫x,T x^2 ∂μ)≤4096*(d:ℝ)⁻¹^2*E at h2
  have hc := h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) h2 2) (by positivity))
  let R := ρ*Real.sqrt (1+E)
  have hR : 0< R := mul_pos hρ (Real.sqrt_pos.mpr (by linarith))
  refine ((hi.div_const (R^4)).measure_le_integral (s := {x | R < |T x|})
    (.of_forall fun _ => by positivity) (fun x (hx : R < |T x|) => ?_)).trans ?_
  · apply (one_le_div (pow_pos hR _)).mpr
    have h := pow_le_pow_left₀ hR.le (le_of_lt hx) 4
    rwa [Even.pow_abs (show Even 4 by decide)] at h
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hc (by positivity)).trans
    rw [div_le_div_iff₀ (pow_pos hR _) (pow_pos hρ _)]
    have hRs : R^4=ρ^4*(1+E)^2 := by
      calc R^4=(ρ^2*(Real.sqrt (1+E))^2)^2 := by dsimp [R];ring
           _=_ := by rw [Real.sq_sqrt (by linarith : 0≤1+E)];ring
    rw [hRs]
    have hE' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (by linarith : E≤1+E) 2)
      (by positivity : 0≤(8*256^4*4096^2)*(d:ℝ)⁻¹^4*ρ^4)
    linarith only [hE']

private theorem weight_measurable (H : FramedCombination) (i : Fin d) :
    Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => deletedConditionalWeight H p.1 i p.2) := by
  let v := fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => restoreColumn p.1 i p.2
  have hv : Measurable v := by
    apply Measurable.of_eval_matrix
    intro r j
    by_cases h : j=i <;> simp [v,restoreColumn,h] <;> fun_prop
  have hY (a b : Fin d) : Measurable (fun p => evaluateFramed (v p) H a b) :=
    (evaluateFramed_isPolyFn H a b).continuous.measurable.comp hv
  have hA (r s : Fin m) : Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => (offdiagGram p.1)⁻¹ r s) :=
    (RadialRowDecoupling.measurable_split_offdiagGram_inv_entry r s).comp measurable_fst
  apply Measurable.of_eval
  intro r
  simp only [deletedConditionalWeight,restoredMeasurement,constraintMap_apply,mulVec,dotProduct]
  apply Finset.measurable_fun_sum
  intro s _
  apply (hA r s).mul
  apply Finset.measurable_fun_sum
  intro a _
  apply (((measurable_pi_apply a).comp ((measurable_pi_apply s).comp hv))).mul
  apply Finset.measurable_fun_sum
  intro b _
  exact (hY a b).mul ((measurable_pi_apply b).comp ((measurable_pi_apply s).comp hv))

private def fluctuationFailure (H : FramedCombination) (ρ : ℝ) (i : Fin d) : Set (Fin m → Fin d → ℝ) :=
  {v | let Z := erasePhysicalPair v i i
       ρ*Real.sqrt (1+deletedConditionalEnergy H Z i)< |deletedConditionalPinFluctuation H Z i (fun r => v r i)|}

attribute [local irreducible] deletedConditionalWeight in
private theorem failure_measurable_set (H : FramedCombination) (ρ : ℝ) (i : Fin d) :
    MeasurableSet (fluctuationFailure (m:=m) H ρ i) := by
  let Z := fun v : Fin m → Fin d → ℝ => erasePhysicalPair v i i
  have hZ : Measurable Z := by
    apply Measurable.of_eval_matrix
    intro r j
    by_cases h : j=i <;> simp [Z,erasePhysicalPair,h]
    fun_prop
  let x := fun (v : Fin m → Fin d → ℝ) r => v r i
  have hx : Measurable x := by dsimp [x];fun_prop
  have hw := weight_measurable (m:=m) H i
  have hg : Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => ∑r,deletedConditionalWeight H p.1 i p.2 r^2) := by
    apply Finset.measurable_fun_sum
    intro r _
    exact (((measurable_pi_apply r).comp hw).pow_const 2)
  have hE' : Measurable (fun v : Fin m → Fin d → ℝ => deletedConditionalEnergy H v i) := by
    unfold deletedConditionalEnergy
    exact (hg.stronglyMeasurable.integral_prod_right' (ν:=iidGaussian (Fin m) (d:ℝ≥0)⁻¹)).measurable
  have hE := hE'.comp hZ
  have hy (f : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hf : Measurable f) (r : Fin m) :
      Measurable (fun v => deletedConditionalWeight H (Z v) i (f v) r) := by
    let g := fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => deletedConditionalWeight H p.1 i p.2 r
    let z := fun v => (Z v, f v)
    have hg' : Measurable g := (measurable_pi_apply r).comp hw
    have hz : Measurable z := hZ.prodMk hf
    exact hg'.comp hz
  change MeasurableSet {v | ρ*Real.sqrt (1+deletedConditionalEnergy H (Z v) i)< |centeredColumnSquare d (x v) ⬝ᵥ deletedConditionalWeight H (Z v) i (x v)-deletedConditionalPinMean H (Z v) i|}
  have hl : Measurable (fun v => ρ*Real.sqrt (1+deletedConditionalEnergy H (Z v) i)) := by
    exact ((measurable_const.add hE).sqrt.const_mul ρ)
  apply measurableSet_lt hl (Measurable.abs ?_)
  apply Measurable.fun_sub
  · unfold dotProduct
    apply Finset.measurable_fun_sum
    intro r _
    apply Measurable.fun_mul _ (hy x hx r)
    dsimp only [centeredColumnSquare,x];fun_prop
  · unfold deletedConditionalPinMean
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro r _
    exact (hy _ measurable_const r).fun_sub (hy _ measurable_const r)

theorem deleted_pin_fluctuations_failure (hd : 0< d) (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    {ρ : ℝ} (hρ : 0<ρ) :
    gaussianSample d m {v | ∃i,let Z := erasePhysicalPair v i i
      ρ*Real.sqrt (1+deletedConditionalEnergy H Z i)< |deletedConditionalPinFluctuation H Z i (fun r => v r i)|} ≤
      ENNReal.ofReal ((d:ℝ)*((8*256^4*4096^2)*(d:ℝ)⁻¹^4/ρ^4)) := by
  let S := fluctuationFailure (d:=d) (m:=m) H ρ
  have hf (i : Fin d) : gaussianSample d m (S i)≤ ENNReal.ofReal ((8*256^4*4096^2)*(d:ℝ)⁻¹^4/ρ^4) := by
    apply gaussianSample_probability_le_of_columnPair_fiber (failure_measurable_set H ρ i) i i (by positivity)
    intro w
    let v := (sampleColumnTranspose d m).symm w
    let Z := erasePhysicalPair v i i
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let F := {x | ρ*Real.sqrt (1+deletedConditionalEnergy H Z i)< |deletedConditionalPinFluctuation H Z i x|}
    have he (x y : Fin m → ℝ) : refreshPhysicalPair v i i x y∈S i ↔ y∈F := by
      simp only [S,F,fluctuationFailure,Set.mem_ofPred_eq,erasePhysicalPair_refresh,refreshPhysicalPair,Function.update_self,Z]
    change (μ.prod μ) {p | refreshPhysicalPair v i i p.1 p.2∈S i}≤_
    simp only [he]
    apply ((measurePreserving_snd (μ:=μ) (ν:=μ)).measure_preimage_le F).trans
    exact finite_fiber hd H hH Z i hρ
  apply (measure_mono (fun _ h => Set.mem_iUnion.mpr h)).trans ((measure_iUnion_fintype_le _ S).trans ?_)
  apply (Finset.sum_le_sum fun i _ => hf i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_coefficient_energy` -/

section

/-! # Energy of the same-row quadratic coefficients of a measured source -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion GaussianLinearHilbertMoment GaussianProductQuadratic GaussianMehler OriginalEstimatesProof
variable {d m : ℕ}

noncomputable def pinCoefficientMatrix (H : FramedCombination) (Z : Fin m → Fin d → ℝ) (i : Fin d) : Mat m :=
  fun s r => restoredMeasurement H Z i (Pi.single r 1) s-restoredMeasurement H Z i 0 s

theorem measurable_pinCoefficientMatrix (H : FramedCombination) (i : Fin d) (s r : Fin m) :
    Measurable (fun Z => pinCoefficientMatrix H Z i s r) := by
  have h (x : Fin m → ℝ) : Measurable (fun Z => restoredMeasurement H Z i x s) := by
    let v := fun Z : Fin m → Fin d → ℝ => restoreColumn Z i x
    have hv : Measurable v := by
      apply Measurable.of_eval_matrix;intro t j
      by_cases hj : j=i <;> simp [v,restoreColumn,hj]
      fun_prop
    have hY (a b : Fin d) : Measurable (fun Z => evaluateFramed (v Z) H a b) :=
      (evaluateFramed_isPolyFn H a b).continuous.measurable.comp hv
    change Measurable (fun Z => constraintMap (v Z) (evaluateFramed (v Z) H) s)
    simp only [constraintMap_apply,mulVec,dotProduct]
    apply Finset.measurable_fun_sum;intro a _
    apply (((measurable_pi_apply a).comp ((measurable_pi_apply s).comp hv))).mul
    apply Finset.measurable_fun_sum;intro b _
    exact (hY a b).mul ((measurable_pi_apply b).comp ((measurable_pi_apply s).comp hv))
  exact (h _).sub (h _)

theorem coefficient_energy_of_restored_mean (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) :
    let C := pinCoefficientMatrix H Z i
    (2*(d:ℝ)⁻¹^2)*(∑r,∑s,C s r^2)≤
      ∫x,∑s,restoredMeasurement H Z i x s^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹ := by
  intro C
  let b := restoredMeasurement H Z i
  let ν := (d:ℝ≥0)⁻¹
  let μ := iidGaussian (Fin m) ν
  obtain ⟨K,hK,c,he,_⟩ := restored_weight_degrees H hH Z i (1:Mat m)
  simp only [one_mulVec] at he
  let q := fun x s => centeredQuadraticVariance ν (K s) x
  have hy (x : Fin m → ℝ) (s : Fin m) : b x s=q x s+c s := congrFun (he x) s
  have hC (s r : Fin m) : C s r=K s r r := by
    change b (Pi.single r 1) s-b 0 s=_
    simp only [hy,q,centeredQuadraticVariance,single_dotProduct,mulVec_single_one,zero_dotProduct,Matrix.col_apply]
    ring
  have h1 s : Integrable (fun x => q x s) μ := by simpa only [pow_one] using integrable_centeredQuadraticVariance_pow ν (K s) 1
  have h2 s : Integrable (fun x => q x s^2) μ := integrable_centeredQuadraticVariance_pow ν (K s) 2
  have hr (x : Fin m → ℝ) (s : Fin m) : b x s^2=(q x s^2+(2*c s)*q x s)+c s^2 := by rw [hy];ring
  have hi s : Integrable (fun x => b x s^2) μ := by
    simp_rw [hr]; exact ((h2 s).add ((h1 s).const_mul _)).add (integrable_const _)
  have hs s : (2*(ν:ℝ)^2)*(∑r,K s r r^2)≤∫x,b x s^2 ∂μ := by
    simp_rw [hr]
    rw [integral_add (f:=fun x => q x s^2+(2*c s)*q x s) (g:=fun _ => c s^2) ((h2 s).fun_add ((h1 s).const_mul _)) (integrable_const _),
      integral_add (h2 s) ((h1 s).const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
    rw [show (∫x,q x s ∂μ)=0 from centered_quadratic_mean_zero d (K s),mul_zero,add_zero]
    simp only [q,μ,PhysicalReceiverMoments.integral_centeredQuadraticVariance_sq _ _ (hK s)]
    have hle : (∑r,K s r r^2)≤ frobInner (K s) (K s) := by
      simp only [frobInner_eq_sum,←sq]
      exact Finset.sum_le_sum (fun r _ => Finset.single_le_sum (fun t _ => sq_nonneg (K s r t)) (Finset.mem_univ r))
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _))
  change _≤∫x,∑s,b x s^2 ∂μ
  rw [integral_finsetSum _ (fun s _ => hi s),Finset.sum_comm,Finset.mul_sum]
  simp only [hC]
  exact Finset.sum_le_sum (fun s _ => hs s)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_refresh_energy` -/

section

/-! # Total influence of refreshing the physical columns -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianLinearHilbertMoment RemainingScaffold.ProductVariance
variable {d m : ℕ}

private theorem preserving_pi_update {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (i : Fin d) :
    let π := Measure.pi (fun _ : Fin d => μ)
    MeasurePreserving (fun p : (Fin d → Ω) × Ω => Function.update p.1 i p.2) (π.prod μ) π := by
  intro π
  let U := fun p : (Fin d → Ω) × Ω => Function.update p.1 i p.2
  have hU : Measurable U := measurable_update_pair i
  refine ⟨hU,Measure.ext (fun S hS => ?_)⟩
  rw [Measure.map_apply hU hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hS
  have hb (w : Fin d → Ω) : |f w|≤1 := by by_cases h : w∈S <;> simp [f,h]
  have hi : Integrable (fun p => f (U p)) (π.prod μ) := integrable_bounded (hf.comp hU) (fun p => hb _)
  have he (p : (Fin d → Ω) × Ω) : f (U p)=(U ⁻¹' S).indicator 1 p := by
    by_cases h : U p∈S <;> simp [f,h]
  change (π.prod μ).real (U ⁻¹' S)=π.real S
  calc _=∫p,f (U p) ∂π.prod μ := by simp_rw [he];exact (integral_indicator_one (hS.preimage hU)).symm
       _=∫w,∫x,f (Function.update w i x) ∂μ ∂π := integral_prod _ hi
       _=∫w,f w ∂π := (integral_pi_refresh f hf hb i).symm
       _=_ := integral_indicator_one hS

theorem preserving_restoreColumn (i : Fin d) :
    MeasurePreserving (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => restoreColumn p.1 i p.2)
      ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)) (gaussianSample d m) := by
  let E := sampleColumnTranspose d m
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let f := fun p : (Fin d → Fin m → ℝ) × (Fin m → ℝ) => Function.update p.1 i p.2
  have h := (measurePreserving_sampleColumnTranspose d m).symm.comp ((preserving_pi_update μ i).comp
    ((measurePreserving_sampleColumnTranspose d m).prod (MeasurePreserving.id μ)))
  have he : (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => restoreColumn p.1 i p.2)=
      E.symm ∘ f ∘ Prod.map E id := by
    ext p r j
    by_cases hj : j=i <;> simp [restoreColumn,E,f,sampleColumnTranspose,hj,Function.update_of_ne]
  rw [he]
  exact h

theorem integral_restoreColumn (i : Fin d) (f : (Fin m → Fin d → ℝ) → ℝ) (hf : Integrable f (gaussianSample d m)) :
    (∫v,∫x,f (restoreColumn v i x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹ ∂gaussianSample d m)=
      ∫v,f v ∂gaussianSample d m := by
  let R := fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => restoreColumn p.1 i p.2
  have h := preserving_restoreColumn (m:=m) i
  have hi := h.integrable_comp_of_integrable hf
  rw [←integral_prod (fun p => f (R p)) hi]
  have hm : AEStronglyMeasurable f (Measure.map R ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹))) := by
    rw [h.map_eq]
    exact hf.aestronglyMeasurable
  exact (integral_map h.measurable.aemeasurable hm).symm.trans (congrArg (fun μ => ∫v,f v ∂μ) h.map_eq)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_gradient_transfer` -/

section

/-! # A physical-column refresh costs one normalized gradient -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion OriginalEstimatesProof GaussianMehler GaussianLinearHilbertMoment GaussianPolynomialEnergy
  MPInsertion.GaussianIBP CompressedLiftGram GaussianProductQuadratic
variable {d m : ℕ}

noncomputable def freezeColumn (Z : Fin m → Fin d → ℝ) (i : Fin d) :=
  MvPolynomial.bind₁ (fun p : Fin m × Fin d => if p.2=i then MvPolynomial.X p.1 else MvPolynomial.C (Z p.1 p.2))

theorem freezeColumn_eval (Z : Fin m → Fin d → ℝ) (i : Fin d) (P : SamplePoly d m) (x : Fin m → ℝ) :
    MvPolynomial.eval x (freezeColumn Z i P)=MvPolynomial.eval (fun p : Fin m × Fin d => restoreColumn Z i x p.1 p.2) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [freezeColumn]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P p hp =>
    rw [map_mul,map_mul,hp,map_mul,MvPolynomial.eval_X]
    congr 1
    by_cases hi : p.2=i <;> simp [freezeColumn,restoreColumn,hi]

theorem freezeColumn_partial (Z : Fin m → Fin d → ℝ) (i : Fin d) (P : SamplePoly d m) (r : Fin m) :
    MvPolynomial.pderiv r (freezeColumn Z i P)=freezeColumn Z i (MvPolynomial.pderiv (r,i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [freezeColumn]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P p hp =>
    simp only [map_mul,MvPolynomial.pderiv_mul,map_add,hp,MvPolynomial.pderiv_X,Pi.single_apply]
    by_cases hr : p.1=r <;> by_cases hi : p.2=i <;>
      simp_all [freezeColumn,Prod.ext_iff,MvPolynomial.pderiv_X]

theorem input_eval (H : FramedCombination) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) (sourceConstraintRow r (framedPolynomial d m H))=
      constraintMap v (evaluateFramed v H) r := by
  rw [sourceConstraintRow_eval]
  have he : evalPolyMatrix (fun p : Fin m × Fin d => v p.1 p.2) (framedPolynomial d m H)=evaluateFramed v H :=
    Matrix.ext (fun a b => framedPolynomial_eval H v a b)
  rw [he]

theorem fiber_quadratic (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) (r : Fin m) :
    let P := freezeColumn Z i (sourceConstraintRow r (framedPolynomial d m H))
    ∃Q∈chaosSubmodule d 2, ∃c : ℝ,
      P=Q+MvPolynomial.C c ∧ (∫x,MvPolynomial.eval x Q ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=0 := by
  intro P
  obtain ⟨K,_,c,he,_⟩ := restored_weight_degrees H hH Z i (1:Mat m)
  refine ⟨centeredPoly d (K r),centered_mem d _,c r,?_,?_⟩
  · apply MvPolynomial.funext;intro x
    have h := congrFun (he x) r
    simp only [one_mulVec,Pi.add_apply] at h
    simpa only [P,freezeColumn_eval,input_eval,map_add,centeredPoly_eval,MvPolynomial.eval_C,restoredMeasurement] using h
  · simp only [centeredPoly_eval,centered_quadratic_mean_zero]

private theorem eval_square_int (P : MvPolynomial (Fin m) ℝ) :
    Integrable (fun x => MvPolynomial.eval x P^2) (iidGaussian (Fin m) (d:ℝ≥0)⁻¹) := by
  apply (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ (P^2)).congr
  exact Filter.Eventually.of_forall (fun x => map_pow (MvPolynomial.eval x) P 2)

private theorem shifted_energy (P : MvPolynomial (Fin m) ℝ)
    (h0 : (∫x,MvPolynomial.eval x P ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=0) (c : ℝ) :
    (∫x,(MvPolynomial.eval x P-c)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=
      (∫x,MvPolynomial.eval x P^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)+c^2 := by
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have h1 : Integrable (fun x => MvPolynomial.eval x P) μ := integrable_iid_polynomial_eval _ _
  have h2 : Integrable (fun x => MvPolynomial.eval x P^2) μ := eval_square_int P
  have he x : (MvPolynomial.eval x P-c)^2=MvPolynomial.eval x P^2+(-2*c)*MvPolynomial.eval x P+c^2 := by ring
  simp_rw [he]
  rw [integral_add (f:=fun x => MvPolynomial.eval x P^2+(-2*c)*MvPolynomial.eval x P) (g:=fun _ => c^2)
    (h2.fun_add (h1.const_mul _)) (integrable_const _),integral_add h2 (h1.const_mul (-2*c)),integral_const_mul,h0,
    integral_const,probReal_univ,one_smul,mul_zero,add_zero]

def QuadraticColumnFiber (P : SamplePoly d m) (Z : Fin m → Fin d → ℝ) (i : Fin d) : Prop :=
  ∃Q∈chaosSubmodule d 2, ∃c : ℝ,freezeColumn Z i P=Q+MvPolynomial.C c ∧
    (∫x,MvPolynomial.eval x Q ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=0

theorem quadratic_column_refresh_identity (hd : 0< d) (P : SamplePoly d m) (Z : Fin m → Fin d → ℝ) (i : Fin d)
    (h : QuadraticColumnFiber P Z i) :
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let f := fun x => MvPolynomial.eval x (freezeColumn Z i P)
    (∫y,∫x,(f x-f y)^2 ∂μ ∂μ)=(d:ℝ)⁻¹*∑s,∫x,MvPolynomial.eval x (freezeColumn Z i (MvPolynomial.pderiv (s,i) P))^2 ∂μ := by
  intro μ f
  obtain ⟨Q,hQ,c,he,h0⟩ := h
  have hv (x : Fin m → ℝ) : f x=MvPolynomial.eval x Q+c := by simp only [f,he,map_add,MvPolynomial.eval_C]
  have hgrad (s : Fin m) : freezeColumn Z i (MvPolynomial.pderiv (s,i) P)=MvPolynomial.pderiv s Q := by
    rw [←freezeColumn_partial,he,map_add,MvPolynomial.pderiv_C,add_zero]
  have hh (y : Fin m → ℝ) : (∫x,(f x-f y)^2 ∂μ)=(∫x,MvPolynomial.eval x Q^2 ∂μ)+MvPolynomial.eval y Q^2 := by
    simp_rw [hv,add_sub_add_right_eq_sub]
    exact shifted_energy Q h0 _
  simp_rw [hh,hgrad]
  rw [integral_add (integrable_const _) (eval_square_int Q),integral_const,probReal_univ,one_smul]
  simpa only [Nat.cast_ofNat,two_mul] using (GaussianFixedChaos.gradient_second hd 2 Q hQ).symm

theorem column_row_refresh_identity (hd : 0< d) (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) (r : Fin m) :
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let P := sourceConstraintRow r (framedPolynomial d m H)
    (∫y,∫x,(restoredMeasurement H Z i x r-restoredMeasurement H Z i y r)^2 ∂μ ∂μ)=
      (d:ℝ)⁻¹*∑s,∫x,MvPolynomial.eval (fun p : Fin m×Fin d => restoreColumn Z i x p.1 p.2)
        (MvPolynomial.pderiv (s,i) P)^2 ∂μ := by
  simpa only [freezeColumn_eval,input_eval,restoredMeasurement] using quadratic_column_refresh_identity hd _
    Z i (fiber_quadratic H hH Z i r)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_influence` -/

section

/-! # Aggregate Gaussian influence of all physical columns of a measured source -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion OriginalEstimatesProof GaussianLinearHilbertMoment GaussianPolynomialEnergy
  MPInsertion.GaussianIBP CompressedLiftGram VerticalLongNormalOccupied
variable {d m : ℕ}

noncomputable def rawEval (P : SamplePoly d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  MvPolynomial.eval (fun rc => v rc.1 rc.2) P

private theorem raw_poly (P : SamplePoly d m) : IsPolyFn (rawEval P) := ⟨P,fun _ => rfl⟩

private theorem raw_integrable (P : SamplePoly d m) : Integrable (fun v => rawEval P v^2) (gaussianSample d m) :=
  (IsPolyFn.pow (raw_poly P) 2).integrable

noncomputable def singleColumnCost (P : SamplePoly d m) (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∫x,(rawEval P (restoreColumn v i x)-rawEval P v)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹

theorem singleCost_integrable (P : SamplePoly d m) (i : Fin d) :
    Integrable (fun v => singleColumnCost P v i) (gaussianSample d m) := by
  let μ := gaussianSample d m
  let ν := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let R := fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => restoreColumn p.1 i p.2
  let f := rawEval P
  have h := preserving_restoreColumn (m:=m) i
  have hf := (raw_poly P).continuous.measurable
  have hi := raw_integrable P
  have hg : Integrable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => 2*(f (R p)^2+f p.1^2)) (μ.prod ν) :=
    ((h.integrable_comp_of_integrable hi).add ((measurePreserving_fst (μ:=μ) (ν:=ν)).integrable_comp_of_integrable hi)).const_mul 2
  have hj : Integrable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => (f (R p)-f p.1)^2) (μ.prod ν) := by
    apply hg.mono' ((((hf.comp h.measurable).sub (hf.comp measurable_fst)).pow_const 2).aestronglyMeasurable)
    apply Filter.Eventually.of_forall;intro p
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    change (f (R p)-f p.1)^2≤2*(f (R p)^2+f p.1^2)
    nlinarith only [sq_nonneg (f (R p)+f p.1)]
  exact hj.integral_prod_left

theorem integral_singleCost_quadratic (hd : 0< d) (P : SamplePoly d m) (i : Fin d)
    (hP : ∀v,QuadraticColumnFiber P v i) :
    (∫v,singleColumnCost P v i ∂gaussianSample d m)=(d:ℝ)⁻¹*∑s,expectation d m ((MvPolynomial.pderiv (s,i) P)^2) := by
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let Q := fun s => MvPolynomial.pderiv (s,i) P
  have e (v : Fin m → Fin d → ℝ) (x y : Fin m → ℝ) : restoreColumn (restoreColumn v i y) i x=restoreColumn v i x := by
    ext r j;by_cases h : j=i <;> simp [restoreColumn,h]
  have hF (v : Fin m → Fin d → ℝ) : (∫y,singleColumnCost P (restoreColumn v i y) i ∂μ)=
      (d:ℝ)⁻¹*∑s,(∫x,rawEval (Q s) (restoreColumn v i x)^2 ∂μ) := by
    simp only [singleColumnCost,e,rawEval,←freezeColumn_eval]
    exact quadratic_column_refresh_identity hd P v i (hP v)
  have hj (s : Fin m) : Integrable (fun v => ∫x,rawEval (Q s) (restoreColumn v i x)^2 ∂μ) (gaussianSample d m) :=
    ((preserving_restoreColumn i).integrable_comp_of_integrable (raw_integrable (Q s))).integral_prod_left
  calc
    _=∫v,∫y,singleColumnCost P (restoreColumn v i y) i ∂μ ∂gaussianSample d m :=
      (integral_restoreColumn i _ (singleCost_integrable P i)).symm
    _=_ := by
      simp_rw [hF]
      rw [integral_const_mul,integral_finsetSum _ (fun s _ => hj s),Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro s _
      congr 1
      have he := integral_restoreColumn i _ (raw_integrable (Q s))
      simpa only [rawEval,expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,Q] using he

private theorem integral_singleCost (hd : 0< d) (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (i : Fin d) (r : Fin m) :
    let P := sourceConstraintRow r (framedPolynomial d m H)
    (∫v,singleColumnCost P v i ∂gaussianSample d m)=(d:ℝ)⁻¹*∑s,expectation d m ((MvPolynomial.pderiv (s,i) P)^2) :=
  integral_singleCost_quadratic hd _ i (fun Z => fiber_quadratic H hH Z i r)

noncomputable def columnCost (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑r,singleColumnCost (sourceConstraintRow r (framedPolynomial d m H)) v i

theorem total_column_cost_integrable (H : FramedCombination) :
    Integrable (fun v : Fin m → Fin d → ℝ => ∑i,columnCost H v i) (gaussianSample d m) :=
  integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun _r _ => singleCost_integrable _ i))

theorem column_cost_nonneg (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    0≤ columnCost H v i := Finset.sum_nonneg (fun _r _ => integral_nonneg (fun _ => sq_nonneg _))

/-- The exact sum of all one-column replacement variances equals the normalized
gradient energy of the original measured source, at its full Gaussian sample. -/
theorem total_column_cost (hd : 0< d) (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns) :
    let B := fun r => sourceConstraintRow r (framedPolynomial d m H)
    (∫v : Fin m → Fin d → ℝ,∑i,columnCost H v i ∂gaussianSample d m)=
      (d:ℝ)⁻¹*expectation d m (hilbertEnergyPolynomial (gradientFamily B)) := by
  intro B
  have h (i : Fin d) (r : Fin m) := integral_singleCost (m:=m) hd H hH i r
  change ∀i r,(∫v,singleColumnCost (B r) v i ∂gaussianSample d m)=_ at h
  simp only [columnCost]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun _r _ => singleCost_integrable _ i))]
  simp_rw [integral_finsetSum _ (fun r _ => singleCost_integrable _ _)]
  change (∑i,∑r,(∫v,singleColumnCost (B r) v i ∂gaussianSample d m))=_
  simp only [h,←Finset.mul_sum,hilbertEnergyPolynomial,gradientFamily,Fintype.sum_prod_type,map_sum]
  congr 1
  let a := fun (s : Fin m) (i : Fin d) (r : Fin m) => expectation d m ((MvPolynomial.pderiv (s,i) (B r))^2)
  change (∑i,∑r,∑s,a s i r)=∑s,∑i,∑r,a s i r
  calc _=∑i,∑s,∑r,a s i r := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
       _=_ := Finset.sum_comm

theorem row_column_cost_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let b := constraintMap v (evaluateFramed v H)
    columnCost H v i=∫x,∑r,(restoredMeasurement H v i x r-b r)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹ := by
  intro b
  let P := fun r => sourceConstraintRow r (framedPolynomial d m H)
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have hi (r : Fin m) : Integrable (fun x => (restoredMeasurement H v i x r-b r)^2) μ := by
    apply (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ ((freezeColumn v i (P r)-MvPolynomial.C (b r))^2)).congr
    apply Filter.Eventually.of_forall;intro x
    change MvPolynomial.eval x ((freezeColumn v i (P r)-MvPolynomial.C (b r))^2)=_
    rw [map_pow,map_sub,MvPolynomial.eval_C,freezeColumn_eval,input_eval]
    rfl
  rw [integral_finsetSum _ (fun r _=>hi r)]
  apply Finset.sum_congr rfl;intro r _
  simp only [singleColumnCost,rawEval,input_eval,restoredMeasurement,b,μ]

theorem erased_conditional_energy_le (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) (A : Mat m) :
    let b := constraintMap v (evaluateFramed v H)
    (∫x,∑r,(A *ᵥ restoredMeasurement H (erasePhysicalPair v i i) i x) r^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ≤
      2*‖A‖^2*(columnCost H v i+∑r,b r^2) := by
  intro b
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let F := restoredMeasurement H v i
  have hh (x : Fin m → ℝ) : restoredMeasurement H (erasePhysicalPair v i i) i x=F x := by
    have he : restoreColumn (erasePhysicalPair v i i) i x=restoreColumn v i x := by
      ext r j;by_cases hj : j=i <;> simp [restoreColumn,erasePhysicalPair,hj]
    simp only [restoredMeasurement,F,he]
  have hi (r : Fin m) : Integrable (fun x => (F x r-b r)^2) μ := by
    let P := sourceConstraintRow r (framedPolynomial d m H)
    apply (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ ((freezeColumn v i P-MvPolynomial.C (b r))^2)).congr
    apply Filter.Eventually.of_forall;intro x
    change MvPolynomial.eval x ((freezeColumn v i P-MvPolynomial.C (b r))^2)=_
    rw [map_pow,map_sub,MvPolynomial.eval_C,freezeColumn_eval,input_eval]
    rfl
  let e := fun x => ∑r,(F x r-b r)^2
  have he : Integrable e μ := integrable_finsetSum _ (fun r _=>hi r)
  have hle (x : Fin m → ℝ) : (∑r,(A *ᵥ F x) r^2)≤2*‖A‖^2*(e x+∑r,b r^2) := by
    have hb := rectangular_mulVec_energy_le_l2_opNorm A (F x)
    simp only [dotProduct,←sq] at hb
    apply hb.trans
    have hl : (∑r,F x r^2)≤2*(e x+∑r,b r^2) := by
      simp only [e,←Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_le_sum (fun r _=>by nlinarith only [sq_nonneg (F x r-2*b r)])
    exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans_eq (by ring)
  simp_rw [hh]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    ((he.add (integrable_const (∑r,b r^2))).const_mul (2*‖A‖^2)) (Filter.Eventually.of_forall hle)).trans_eq
  change (∫x,2*‖A‖^2*(e x+∑r,b r^2) ∂μ)=_
  rw [integral_const_mul,integral_add he (integrable_const _),integral_const,probReal_univ,one_smul,row_column_cost_eq]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
