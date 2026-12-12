import graph.offdiag.schur.independent_gap_geometric_decay
import graph.finite.paired
import graph.offdiag.schur.coupled.source
import graph.vertical.root.pair.raw.coupled_source_response
import graph.mp.series_coefficient_support
import graph.multi.walk.clean.full_signed_family

/-!
# Source finite tensor

This module collects the following parts, each in its own section:

- `source_geometric_contraction`: Genuine geometric source/response control of the actual signed triangular coefficient. Every shared coordinate has a geometric mass; physical loops and excess incidences introduce no cutoff loss.
- `source_primitive_support`: Exact support of the coupled source/response coefficient. The true source cutoff gives a joint triangle, and every nonzero paired family has bounded actual shared coordinates. No signed selector is di
- `source_finite_tensor`: Canonical enumeration of an arbitrary finite shared-coordinate carrier. The complete signed tensor is renamed, including all source cutoffs and mode weights. The actual copy convention has source=inr.
-/

/-! ## `source_geometric_contraction` -/

section

/-! Genuine geometric source/response control of the actual signed
triangular coefficient. Every shared coordinate has a geometric mass;
physical loops and excess incidences introduce no cutoff loss. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

noncomputable def coupledRawPrimitiveGeometricRadius : ℝ := 2*24576*256^2

theorem coupledRawPrimitiveGeometricRadius_sq :
    coupledRawPrimitiveGeometricRadius^2=gramIndependentGapGeometricConstant := by
  norm_num [coupledRawPrimitiveGeometricRadius,gramIndependentGapGeometricConstant]

private theorem coupledGeometric_weight_bounds {d : ℕ} (hd : 2000 ≤ d)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    0 ≤ gramFiniteFeatureScale d*γ ∧ gramFiniteFeatureScale d*γ ≤ 6/7 := by
  have ha0:=(gramFiniteFeatureScale_pos (by omega : 1 < d)).le
  have ha1 : gramFiniteFeatureScale d ≤ 1 := by
    rw [gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)]
    have hi : 0 ≤ (d : ℝ)⁻¹:=inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  refine ⟨mul_nonneg ha0 (by linarith),?_⟩
  have hh:=mul_le_mul_of_nonneg_right ha1 (by linarith : 0 ≤ γ)
  linarith

/-- Both true modes decay at the SAME fixed geometric rate. The source
sign, varying polynomial N-source and literal triangular switch remain. -/
theorem coupledRawPrimitiveTensorMode_geometric_sq_le {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (triangular : Bool) (N r q : ℕ) :
    (gramFiniteFeatureScale d*γ)^(r+q)*(coupledRawPrimitiveTensorMode triangular d m γ N r q)^2 ≤
      gramIndependentGapGeometricConstant*(6/7 : ℝ)^(r+q) := by
  obtain ⟨hW,hWρ⟩:=coupledGeometric_weight_bounds hd hγ hγ1
  have hcut : (coupledRawPrimitiveTensorMode triangular d m γ N r q)^2 ≤
      (coupledRawPrimitiveMode d m γ N r q)^2 := by
    unfold coupledRawPrimitiveTensorMode
    split_ifs
    · simpa using
        sq_nonneg (coupledRawPrimitiveMode d m γ N r q)
    · exact le_rfl
  have hg:=gramIndependentGap_raw_primitive_geometric_pointwise hd hm hcal hγ hγ1 (N-r) q
  calc
    _ ≤ (gramFiniteFeatureScale d*γ)^(r+q)*(coupledRawPrimitiveMode d m γ N r q)^2 :=
      mul_le_mul_of_nonneg_left hcut (pow_nonneg hW _)
    _=(gramFiniteFeatureScale d*γ)^r*((gramFiniteFeatureScale d*γ)^q*
        (mpSeriesCoefficientFunctional
          (HorizontalMPEvolution.rawMPPrimitivePolynomial γ (N-r))
          (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))^2) := by
      rw [pow_add,coupledTensor_mode_sq]
      ring
    _ ≤ (gramFiniteFeatureScale d*γ)^r*(gramIndependentGapGeometricConstant*(6/7 : ℝ)^q) :=
      mul_le_mul_of_nonneg_left hg (pow_nonneg hW _)
    _ ≤ (6/7 : ℝ)^r*(gramIndependentGapGeometricConstant*(6/7 : ℝ)^q) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW hWρ r)
        (by unfold gramIndependentGapGeometricConstant;positivity)
    _=_:=by rw [pow_add];ring

/-- Actual local envelope for the deterministic full shared-coordinate
contraction, with an explicit universal radius and no degree cutoff. -/
theorem coupledRawPrimitiveTensorMode_geometric_abs_le {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (triangular : Bool) (N r q : ℕ) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^(r+q)*
      coupledRawPrimitiveTensorMode triangular d m γ N r q| ≤
      coupledRawPrimitiveGeometricRadius*(Real.sqrt (6/7 : ℝ))^(r+q) := by
  have hW:=(coupledGeometric_weight_bounds hd hγ hγ1).1
  have hs:=coupledRawPrimitiveTensorMode_geometric_sq_le hd hm hcal hγ hγ1 triangular N r q
  have hp (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : ((Real.sqrt a)^k)^2=a^k := by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt ha]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg
    (by norm_num [coupledRawPrimitiveGeometricRadius]) (pow_nonneg (Real.sqrt_nonneg _) _))).mp
  simp only [sq_abs,mul_pow,hp _ hW,hp _ (by norm_num : (0 : ℝ) ≤ 6/7),
    coupledRawPrimitiveGeometricRadius_sq]
  simpa only [mul_pow] using hs

/-- The complete actual source/response gap box has a geometric cost7
per physical coordinate, uniformly in its cutoff, with no incidence cap.
The source is the original inr copy and response is the inl copy. -/
theorem coupledRawPrimitiveTensorMode_finite_actual_geometric_contraction {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    {E V : Type*} [Fintype E] [Fintype V] (L : ℕ)
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (triangular : Bool) (N : ℕ) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^(∑c : V⊕V,base c)*
      (∑x : E→ Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑a : E,(x a).val)*
        ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
          (incidentMode src tgt base (.inr v) (fun a=>(x a).val))
          (incidentMode src tgt base (.inl v) (fun a=>(x a).val)))| ≤
      coupledRawPrimitiveGeometricRadius^Fintype.card V*
        (Real.sqrt (6/7 : ℝ))^(∑c : V⊕V,base c)*7^Fintype.card E := by
  have hρ : (0 : ℝ) ≤ 6/7:=by norm_num
  have ht : (Real.sqrt (6/7 : ℝ))^2 < 1:=by rw [Real.sq_sqrt hρ];norm_num
  have hh:=paired_geometric_contraction src tgt base (gramFiniteFeatureScale d*γ)
    (Real.sqrt (6/7 : ℝ)) (coupledGeometric_weight_bounds hd hγ hγ1).1
    (Real.sqrt_nonneg _) ht (fun _ : V=>coupledRawPrimitiveGeometricRadius)
    (fun _=>by norm_num [coupledRawPrimitiveGeometricRadius])
    (fun _ : V=>coupledRawPrimitiveTensorMode triangular d m γ N)
    (fun _ r q=>coupledRawPrimitiveTensorMode_geometric_abs_le hd hm hcal hγ hγ1 triangular N r q) L
  have hden : (1-(Real.sqrt (6/7 : ℝ))^2)⁻¹=(7 : ℝ) := by
    rw [Real.sq_sqrt hρ]
    norm_num
  rw [hden] at hh
  simpa only [Finset.prod_const,Finset.card_univ] using hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_primitive_support` -/

section

/-! Exact support of the coupled source/response coefficient. The true
source cutoff gives a joint triangle, and every nonzero paired family
has bounded actual shared coordinates. No signed selector is discarded.
The uncut mode need not vanish when source>N and response=0. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse HorizontalMPEvolution FiniteUniformAverage

/-- The actual response polynomial has degree at most N-source. -/
theorem coupledRawPrimitiveMode_eq_zero_of_response_gt
    (d m : ℕ) (γ : ℝ) (N r q : ℕ) (hq : N-r < q) :
    coupledRawPrimitiveMode d m γ N r q=0 := by
  have hz:=mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero
    (rawMPPrimitivePolynomial γ (N-r)) (gramIndependentGapWeightSeries d m) q
    ((rawMPPrimitivePolynomial_natDegree_le γ (N-r)).trans_lt hq)
  unfold coupledRawPrimitiveMode
  rw [hz,mul_zero]

/-- This joint support statement uses the TRUE source cutoff. It is not
asserted for the uncut literal mode at source>N. -/
theorem coupledRawPrimitiveTensorMode_true_eq_zero_of_large_joint
    (d m : ℕ) (γ : ℝ) (N r q : ℕ) (h : N < r+q) :
    coupledRawPrimitiveTensorMode true d m γ N r q=0 := by
  unfold coupledRawPrimitiveTensorMode
  by_cases hr : N < r
  · rw [ite_eq_left ⟨rfl,hr⟩]
  · rw [ite_eq_right (fun he=>hr he.2)]
    exact coupledRawPrimitiveMode_eq_zero_of_response_gt d m γ N r q (by omega)

/-- The local triangular selector is an exact coefficient identity. -/
theorem coupledRawPrimitiveTensorMode_true_eq_triangle
    (d m : ℕ) (γ : ℝ) (N r q : ℕ) :
    coupledRawPrimitiveTensorMode true d m γ N r q=
      if r+q≤ N then coupledRawPrimitiveMode d m γ N r q else 0 := by
  by_cases h : r+q≤ N
  · rw [ite_eq_left h]
    unfold coupledRawPrimitiveTensorMode
    rw [ite_eq_right (by rintro ⟨_,hr⟩;omega)]
  · rw [ite_eq_right h]
    exact coupledRawPrimitiveTensorMode_true_eq_zero_of_large_joint d m γ N r q (by omega)

/-- The whole signed product has exactly the genuine joint triangle as
its selector, including empty physical vertex sets. -/
theorem prod_coupledRawPrimitiveTensorMode_true_eq_triangle
    {V : Type*} [Fintype V] (d m : ℕ) (γ : ℝ) (N : ℕ)
    (source response : V→ℕ) :
    (∏v : V,coupledRawPrimitiveTensorMode true d m γ N (source v) (response v))=
      if ∀v,source v+response v≤ N then
        ∏v : V,coupledRawPrimitiveMode d m γ N (source v) (response v) else 0 := by
  by_cases h : ∀v,source v+response v≤ N
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro v _
    rw [coupledRawPrimitiveTensorMode_true_eq_triangle,ite_eq_left (h v)]
  · rw [ite_eq_right h]
    obtain ⟨v,hv⟩:=not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v)
      (coupledRawPrimitiveTensorMode_true_eq_zero_of_large_joint d m γ N _ _ (by omega))

/-- Original source signs remain inside the same complete product. -/
theorem prod_coupledRawPrimitiveMode_eq_signed_response
    {V : Type*} [Fintype V] (d m : ℕ) (γ : ℝ) (N : ℕ)
    (source response : V→ℕ) :
    (∏v : V,coupledRawPrimitiveMode d m γ N (source v) (response v))=
      (∏v : V,(-1 : ℝ)^(source v))*
        ∏v : V,mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-source v))
          (gramIndependentGapWeightSeries d m*
            (PowerSeries.X*gramIndependentGapWeightSeries d m)^(response v)) := by
  simp only [coupledRawPrimitiveMode,Finset.prod_mul_distrib]

theorem prod_coupledRawPrimitiveTensorMode_true_eq_signed_triangle
    {V : Type*} [Fintype V] (d m : ℕ) (γ : ℝ) (N : ℕ)
    (source response : V→ℕ) :
    (∏v : V,coupledRawPrimitiveTensorMode true d m γ N (source v) (response v))=
      if ∀v,source v+response v≤ N then
        (∏v : V,(-1 : ℝ)^(source v))*
          ∏v : V,mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N-source v))
            (gramIndependentGapWeightSeries d m*
              (PowerSeries.X*gramIndependentGapWeightSeries d m)^(response v)) else 0 := by
  rw [prod_coupledRawPrimitiveTensorMode_true_eq_triangle,
    prod_coupledRawPrimitiveMode_eq_signed_response]

/-- A real endpoint incidence, including a returning endpoint, contributes
at least the shared coordinate to its actual copy mode. -/
theorem pairedCoordinate_le_incidentMode
    {E C : Type*} [Fintype E] [Fintype C]
    (src tgt : E→ C) (base : C→ℕ) (r : E→ℕ) (e : E) (c : C)
    (he : src e=c ∨tgt e=c) :
    r e≤ incidentMode src tgt base c (fun a=>r a) := by
  let ei : incidentCoordinates src tgt c:=⟨e,by
    simpa only [incidentCoordinates,Finset.mem_filter,Finset.mem_univ,true_and] using he⟩
  have hm:=incidentMultiplicity_pos src tgt c ei
  have hle : r e≤ incidentMultiplicity src tgt c e*r e:=Nat.le_mul_of_pos_left (r e) hm
  have hsum : incidentMultiplicity src tgt c ei*r ei≤
      ∑a : incidentCoordinates src tgt c,incidentMultiplicity src tgt c a*r a:=
    Finset.single_le_sum
      (f:=fun a : incidentCoordinates src tgt c=>incidentMultiplicity src tgt c a*r a)
      (fun a _=>Nat.zero_le _) (Finset.mem_univ ei)
  change incidentMultiplicity src tgt c e*r e≤
    ∑a : incidentCoordinates src tgt c,incidentMultiplicity src tgt c a*r a at hsum
  change r e≤ base c+∑a : incidentCoordinates src tgt c,
    incidentMultiplicity src tgt c a*r a
  exact hle.trans (hsum.trans (Nat.le_add_left _ _))

/-- Joint degree bounds at actual physical vertices bound every shared
coordinate; a src endpoint suffices and no acyclicity is assumed. -/
theorem pairedCoordinate_le_of_joint_modes
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (r : E→ℕ) (N : ℕ)
    (h : ∀v,incidentMode src tgt base (.inl v) (fun e=>r e)+
      incidentMode src tgt base (.inr v) (fun e=>r e)≤ N) (e : E) : r e≤ N := by
  rcases hs : src e with v|v
  · have he:=pairedCoordinate_le_incidentMode src tgt base r e (.inl v) (Or.inl hs)
    have hv:=h v
    omega
  · have he:=pairedCoordinate_le_incidentMode src tgt base r e (.inr v) (Or.inl hs)
    have hv:=h v
    omega

/-- Nonvanishing of the TRUE signed local product itself certifies the
common coordinate box. No positivity or calibration is needed. -/
theorem pairedCoordinate_le_of_coupled_product_ne_zero
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (r : E→ℕ)
    (d m : ℕ) (γ : ℝ) (N : ℕ)
    (hnz : (∏v : V,coupledRawPrimitiveTensorMode true d m γ N
      (incidentMode src tgt base (.inl v) (fun e=>r e))
      (incidentMode src tgt base (.inr v) (fun e=>r e)))≠0)
    (e : E) : r e≤ N := by
  have h : ∀v,incidentMode src tgt base (.inl v) (fun e=>r e)+
      incidentMode src tgt base (.inr v) (fun e=>r e)≤ N := by
    by_contra h
    have hz:=prod_coupledRawPrimitiveTensorMode_true_eq_triangle d m γ N
      (fun v=>incidentMode src tgt base (.inl v) (fun e=>r e))
      (fun v=>incidentMode src tgt base (.inr v) (fun e=>r e))
    rw [ite_eq_right h] at hz
    exact hnz hz
  exact pairedCoordinate_le_of_joint_modes src tgt base r N h e

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_finite_tensor` -/

section

/-! Canonical enumeration of an arbitrary finite shared-coordinate
carrier. The complete signed tensor is renamed, including all source
cutoffs and mode weights. The actual copy convention has source=inr. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteUniformAverage

private theorem coupledFinite_mode_reindex
    {E F C : Type*} [Fintype E] [Fintype F] [Fintype C]
    (e : E≃F) (src tgt : E→ C) (base : C→ℕ) (c : C) (r : F→ℕ) :
    incidentMode src tgt base c (fun a=>r (e a))=
      incidentMode (src∘e.symm) (tgt∘e.symm) base c (fun a=>r a) := by
  rw [incidentMode_eq_full_sum src tgt base c (fun a : E=>r (e a)),
    incidentMode_eq_full_sum (src∘e.symm) (tgt∘e.symm) base c r]
  congr 1
  have hh:=e.sum_comp (fun a : F=>
    incidentMultiplicity (src∘e.symm) (tgt∘e.symm) c a*r a)
  simpa only [incidentMultiplicity,Function.comp_apply,Equiv.symm_apply_apply] using hh

/-- The coordinate rename is computed by Fintype.equivFin. Its explicit
physical maps determine the cap; no loop-cardinality invariance or caller
chosen coordinate equivalence is required. -/
theorem coupledRawPrimitiveMode_finite_paired_contraction {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {E V : Type*} [Fintype E] [Fintype V] (L : ℕ)
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (triangular : Bool) (N : ℕ) :
    (gramFiniteFeatureScale d*γ)^(∑c : V⊕V,base c)*
      (∑x : E→ Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑a : E,(x a).val)*
        ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
          (incidentMode src tgt base (.inl v) (fun a=>(x a).val))
          (incidentMode src tgt base (.inr v) (fun a=>(x a).val)))^2≤
      (L+1 : ℝ)^((loopCoordinates
        ((Sum.elim id id)∘(src∘(Fintype.equivFin E).symm))
        ((Sum.elim id id)∘(tgt∘(Fintype.equivFin E).symm))).card+
          ∑v : V,((incidentCoordinates
            ((Sum.elim id id)∘(src∘(Fintype.equivFin E).symm))
            ((Sum.elim id id)∘(tgt∘(Fintype.equivFin E).symm)) v).card-1))*
              (16*17440^2 : ℝ)^Fintype.card V := by
  let e:=Fintype.equivFin E
  let src' : Fin (Fintype.card E)→ V⊕V:=src∘e.symm
  let tgt' : Fin (Fintype.card E)→ V⊕V:=tgt∘e.symm
  let P : (Fin (Fintype.card E)→ Fin (L+1))≃(E→ Fin (L+1)):=
    (Equiv.piCongrLeft (fun _ : Fin (Fintype.card E)=>Fin (L+1)) e).symm
  let W : ℝ:=gramFiniteFeatureScale d*γ
  let oldTerm : (E→ Fin (L+1))→ℝ:=fun x=>W^(∑a : E,(x a).val)*
    ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
      (incidentMode src tgt base (.inl v) (fun a=>(x a).val))
      (incidentMode src tgt base (.inr v) (fun a=>(x a).val))
  let newTerm : (Fin (Fintype.card E)→ Fin (L+1))→ℝ:=fun y=>W^(∑a : Fin (Fintype.card E),(y a).val)*
    ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
      (incidentMode src' tgt' base (.inl v) (fun a=>(y a).val))
      (incidentMode src' tgt' base (.inr v) (fun a=>(y a).val))
  have hP (y : Fin (Fintype.card E)→ Fin (L+1)) (a : E) : P y a=y (e a) := by
    simp only [P,Equiv.piCongrLeft_symm_apply]
  have heval (y : Fin (Fintype.card E)→ Fin (L+1)) : oldTerm (P y)=newTerm y := by
    dsimp only [oldTerm,newTerm]
    simp_rw [hP]
    rw [e.sum_comp (fun a : Fin (Fintype.card E)=>(y a).val)]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [coupledFinite_mode_reindex e src tgt base (.inl v) (fun a=>(y a).val),
      coupledFinite_mode_reindex e src tgt base (.inr v) (fun a=>(y a).val)]
  have hsum : (∑x : E→ Fin (L+1),oldTerm x)=
      ∑y : Fin (Fintype.card E)→ Fin (L+1),newTerm y := by
    calc
      _=∑y : Fin (Fintype.card E)→ Fin (L+1),oldTerm (P y):=(P.sum_comp oldTerm).symm
      _=_:=by apply Finset.sum_congr rfl;intro y _;exact heval y
  have hh:=coupledRawPrimitiveMode_paired_contraction hd hm hcal hγ hγ1
    (Fintype.card E) L src' tgt' base triangular N
  change W^(∑c : V⊕V,base c)*(∑y : Fin (Fintype.card E)→ Fin (L+1),newTerm y)^2≤_ at hh
  rw [←hsum] at hh
  exact hh

private theorem coupledFinite_multiplicity_swap
    {E V : Type*} [Fintype E] (src tgt : E→ V⊕V) (c : V⊕V) (a : E) :
    incidentMultiplicity (Sum.swap∘src) (Sum.swap∘tgt) c a=
      incidentMultiplicity src tgt (Sum.swap c) a := by
  cases c with
  | inl v =>
    rcases hs : src a with b|b <;> rcases ht : tgt a with k|k <;>
      simp [incidentMultiplicity,Function.comp_apply,hs,ht]
  | inr v =>
    rcases hs : src a with b|b <;> rcases ht : tgt a with k|k <;>
      simp [incidentMultiplicity,Function.comp_apply,hs,ht]

private theorem coupledFinite_mode_swap
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (c : V⊕V) (r : E→ℕ) :
    incidentMode (Sum.swap∘src) (Sum.swap∘tgt) (base∘Sum.swap) c (fun a=>r a)=
      incidentMode src tgt base (Sum.swap c) (fun a=>r a) := by
  rw [incidentMode_eq_full_sum,incidentMode_eq_full_sum]
  simp only [Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [coupledFinite_multiplicity_swap]

/-- The original source walk is inr and the response walk is inl.
Explicit copy swapping reduces that actual convention to the checked
finite tensor theorem without changing the physical projection. -/
theorem coupledRawPrimitiveMode_finite_actual_paired_contraction {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {E V : Type*} [Fintype E] [Fintype V] (L : ℕ)
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (triangular : Bool) (N : ℕ) :
    (gramFiniteFeatureScale d*γ)^(∑c : V⊕V,base c)*
      (∑x : E→ Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑a : E,(x a).val)*
        ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
          (incidentMode src tgt base (.inr v) (fun a=>(x a).val))
          (incidentMode src tgt base (.inl v) (fun a=>(x a).val)))^2≤
      (L+1 : ℝ)^((loopCoordinates
        ((Sum.elim id id)∘(src∘(Fintype.equivFin E).symm))
        ((Sum.elim id id)∘(tgt∘(Fintype.equivFin E).symm))).card+
          ∑v : V,((incidentCoordinates
            ((Sum.elim id id)∘(src∘(Fintype.equivFin E).symm))
            ((Sum.elim id id)∘(tgt∘(Fintype.equivFin E).symm)) v).card-1))*
              (16*17440^2 : ℝ)^Fintype.card V := by
  have hh:=coupledRawPrimitiveMode_finite_paired_contraction hd hm hcal hγ hγ1 L
    (Sum.swap∘src) (Sum.swap∘tgt) (base∘Sum.swap) triangular N
  have hb : (∑c : V⊕V,(base∘Sum.swap) c)=∑c : V⊕V,base c := by
    simp only [Function.comp_apply,Fintype.sum_sum_type,Sum.swap_inl,Sum.swap_inr]
    exact Nat.add_comm _ _
  have hp (f : E→ V⊕V) :
      ((Sum.elim id id)∘((Sum.swap∘f)∘(Fintype.equivFin E).symm))=
        (Sum.elim id id)∘(f∘(Fintype.equivFin E).symm) := by
    funext a
    change Sum.elim id id (Sum.swap (f ((Fintype.equivFin E).symm a)))=
      Sum.elim id id (f ((Fintype.equivFin E).symm a))
    cases f ((Fintype.equivFin E).symm a) <;> rfl
  rw [hb,hp src,hp tgt] at hh
  have hsum :
      (∑x : E→ Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑a : E,(x a).val)*
        ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
          (incidentMode (Sum.swap∘src) (Sum.swap∘tgt) (base∘Sum.swap) (.inl v)
            (fun a=>(x a).val))
          (incidentMode (Sum.swap∘src) (Sum.swap∘tgt) (base∘Sum.swap) (.inr v)
            (fun a=>(x a).val)))=
      ∑x : E→ Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑a : E,(x a).val)*
        ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
          (incidentMode src tgt base (.inr v) (fun a=>(x a).val))
          (incidentMode src tgt base (.inl v) (fun a=>(x a).val)) := by
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    have hS:=coupledFinite_mode_swap src tgt base (.inl v) (fun a : E=>(x a).val)
    have hQ:=coupledFinite_mode_swap src tgt base (.inr v) (fun a : E=>(x a).val)
    rw [hS,hQ]
    simp only [Sum.swap_inl,Sum.swap_inr]
  rw [hsum] at hh
  exact hh

end EllipsoidFitting.Graph.CompressedLiftGram

end
