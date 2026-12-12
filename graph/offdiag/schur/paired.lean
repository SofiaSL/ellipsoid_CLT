import graph.finite.paired
import graph.offdiag.schur.tensor_bessel_norm
import graph.mp.rescaled_root_coefficient_bessel
import graph.mp.series_coefficient_support
import graph.offdiag.schur.actual.paired_cover_data
import graph.offdiag.schur.mixed.copy_connectivity

/-!
# Paired

This module collects the following parts, each in its own section:

- `response_contraction`: Joint contraction of signed ordinary polynomial responses along an actual paired incidence network. Shared clean lengths are summed once, including loops whose one length enters the same copy twice. T
- `response_envelope`: The joint signed response with its explicit suppressed-length cost. The cap exponent counts only excess incidences and actual returning edges; disjoint ordinary pairs have no cutoff dependence.
- `response_support`: Completing the actual affine copy-length fiber is an exact signed identity. Every extra mode vanishes by the original polynomial degree.
- `cap_exponent`: Exact cap exponent of a whole signed paired network, with the ordinary disjoint-pair case independent of the number of clean lengths.
- `cover_zero_seeds`: Every genuine physical row/circle component reaches an actual output root, which is already in the computed initial record. The proved paired exploration therefore uses zero component-seed addresses. 
-/

/-! ## `response_contraction` -/

section

/-! Joint contraction of signed ordinary polynomial responses along an
actual paired incidence network. Shared clean lengths are summed once,
including loops whose one length enters the same copy twice. The cap
exponent is zero for a disjoint network of ordinary pairs. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

 theorem gramIndependentGapWeightSeries_paired_response_contraction {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L : ℕ) (src tgt : Fin n → V)
    (base : V → ℕ) (p : V → ℝ[X]) (B : V → ℝ)
    (hB : ∀v (x : ℝ),|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|(p v).eval x|≤ B v) :
    (gramFiniteFeatureScale d*γ)^(∑v : V,base v)*
      (∑r : Fin n → Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑e : Fin n,(r e).val)*
        ∏v : V,mpSeriesCoefficientFunctional (p v) (gramIndependentGapWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode src tgt base v (fun e=>(r e).val))))^2≤
      (L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*(∏v : V,4*(B v)^2):=by
  classical
  let W : ℝ:=gramFiniteFeatureScale d*γ
  let response : V → ℕ → ℝ:=fun v k=>mpSeriesCoefficientFunctional (p v)
    (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k)
  let f : (v : V) → (incidentCoordinates src tgt v → Fin (L+1)) → ℝ:=
    fun v r=>(Real.sqrt W)^(incidentMode src tgt base v (fun e=>(r e).val))*
      response v (incidentMode src tgt base v (fun e=>(r e).val))
  have hW : 0≤ W:=mul_nonneg (gramFiniteFeatureScale_pos (by omega : 1< d)).le (by linarith)
  have hs (k : ℕ) : ((Real.sqrt W)^k)^2=W^k:=by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hW]
  have hlocal (v : V) : (∑r : incidentCoordinates src tgt v → Fin (L+1),(f v r)^2)≤
      (L+1 : ℝ)^((incidentCoordinates src tgt v).card-1)*(4*(B v)^2):=by
    apply sum_le_instance_transport
    exact gramIndependentGapWeightSeries_incident_sqrt_tensor_norm hd hm hcal hγ hγ1
      (p v) src tgt base v L (hB v)
  have hprod : (∏v : V,∑r : incidentCoordinates src tgt v → Fin (L+1),(f v r)^2)≤
      ∏v : V,(L+1 : ℝ)^((incidentCoordinates src tgt v).card-1)*(4*(B v)^2):=by
    apply Finset.prod_le_prod₀
    · intro v _
      exact Finset.sum_nonneg (fun r _=>sq_nonneg (f v r))
    · intro v _
      exact hlocal v
  have hraw:=paired_tensor_contraction_sq_le n src tgt f
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hraw
  have hh:=hraw.trans
    (mul_le_mul_of_nonneg_left hprod (pow_nonneg (by positivity : (0 : ℝ)≤ L+1) _))
  have heq : (∑r : Fin n → Fin (L+1),∏v : V,
      f v (fun e : incidentCoordinates src tgt v=>r e))=
      (Real.sqrt W)^(∑v : V,base v)*
        (∑r : Fin n → Fin (L+1),W^(∑e : Fin n,(r e).val)*
          ∏v : V,response v (incidentMode src tgt base v (fun e=>(r e).val))):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change (∏v : V,(Real.sqrt W)^(incidentMode src tgt base v (fun e=>(r e).val))*
      response v (incidentMode src tgt base v (fun e=>(r e).val)))=_
    rw [Finset.prod_mul_distrib,prod_incident_mode_sqrt_weights src tgt base (fun e=>(r e).val) hW]
    ring
  rw [heq,mul_pow,hs] at hh
  have hr : (L+1 : ℝ)^(loopCoordinates src tgt).card*
      (∏v : V,(L+1 : ℝ)^((incidentCoordinates src tgt v).card-1)*(4*(B v)^2))=
      (L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*(∏v : V,4*(B v)^2):=by
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pow_add]
    ring
  rw [hr] at hh
  exact hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `response_envelope` -/

section

/-! The joint signed response with its explicit suppressed-length cost.
The cap exponent counts only excess incidences and actual returning
edges; disjoint ordinary pairs have no cutoff dependence. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

noncomputable def pairedGapResponse {V : Type*} [Fintype V] (d m n L : ℕ)
    (γ : ℝ) (src tgt : Fin n → V) (base : V → ℕ) (p : V → ℝ[X]) : ℝ:=
  ∑r : Fin n → Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑e : Fin n,(r e).val)*
    ∏v : V,mpSeriesCoefficientFunctional (p v) (gramIndependentGapWeightSeries d m*
      (PowerSeries.X*gramIndependentGapWeightSeries d m)^
        (incidentMode src tgt base v (fun e=>(r e).val)))

 theorem gramIndependentGapWeightSeries_paired_response_sq_le {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L : ℕ) (src tgt : Fin n → V)
    (base : V → ℕ) (p : V → ℝ[X]) (B : V → ℝ)
    (hB : ∀v (x : ℝ),|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|(p v).eval x|≤ B v) :
    (pairedGapResponse d m n L γ src tgt base p)^2≤
      8^(∑v : V,base v)*(L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*(∏v : V,4*(B v)^2):=by
  let W : ℝ:=gramFiniteFeatureScale d*γ
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,hν0,hν1⟩
  have he:=gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1< d)
  rw [←he] at ha ha1 hdef hν0 hν1
  have hw : 1≤8*W:=by
    have hh : 1/2≤ gramFiniteFeatureScale d:=by linarith
    have hmul:=mul_le_mul hh hγ (by norm_num : (0 : ℝ)≤1/4) ha.le
    dsimp [W]
    nlinarith only [hmul]
  have hp : 1≤8^(∑v : V,base v)*W^(∑v : V,base v):=by
    rw [←mul_pow]
    exact one_le_pow₀ hw
  have hh:=gramIndependentGapWeightSeries_paired_response_contraction hd hm hcal hγ hγ1
    n L src tgt base p B hB
  change W^(∑v : V,base v)*(pairedGapResponse d m n L γ src tgt base p)^2≤_ at hh
  have hc:=mul_le_mul_of_nonneg_left hh (pow_nonneg (by norm_num : (0 : ℝ)≤8) (∑v : V,base v))
  have hl:=mul_le_mul_of_nonneg_right hp (sq_nonneg (pairedGapResponse d m n L γ src tgt base p))
  calc
    _≤(8^(∑v : V,base v)*W^(∑v : V,base v))*
        (pairedGapResponse d m n L γ src tgt base p)^2:=by simpa only [one_mul] using hl
    _≤8^(∑v : V,base v)*((L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*(∏v : V,4*(B v)^2)):=by
      simpa only [mul_assoc] using hc
    _=_:=by ring

 theorem pairedGapResponse_inverse_polynomial_sq_le {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L N : ℕ) (src tgt : Fin n → V) (base : V → ℕ) :
    (pairedGapResponse d m n L γ src tgt base (fun _=>mpInversePolynomial γ N))^2≤
      8^(∑v : V,base v)*(L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*(4*54500^2)^(Fintype.card V):=by
  simpa only [Finset.prod_const,Finset.card_univ] using
    gramIndependentGapWeightSeries_paired_response_sq_le hd hm hcal hγ hγ1 n L src tgt base
      (fun _=>mpInversePolynomial γ N) (fun _=>54500)
      (fun _ x hx=>mpInversePolynomial_uniform_eval_bound hγ hγ1 hx N)

 theorem pairedGapResponse_raw_primitive_sq_le {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L N : ℕ) (src tgt : Fin n → V) (base : V → ℕ) :
    (pairedGapResponse d m n L γ src tgt base
      (fun _=>HorizontalMPEvolution.rawMPPrimitivePolynomial γ N))^2≤
      8^(∑v : V,base v)*(L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*(4*17440^2)^(Fintype.card V):=by
  simpa only [Finset.prod_const,Finset.card_univ] using
    gramIndependentGapWeightSeries_paired_response_sq_le hd hm hcal hγ hγ1 n L src tgt base
      (fun _=>HorizontalMPEvolution.rawMPPrimitivePolynomial γ N) (fun _=>17440)
      (fun _ x hx=>HorizontalMPEvolution.rawMPPrimitivePolynomial_uniform_eval_bound hγ hγ1 (Or.inr hx) N)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `response_support` -/

section

/-! Completing the actual affine copy-length fiber is an exact signed
identity. Every extra mode vanishes by the original polynomial degree. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

 theorem pairedGapResponse_eq_degree_restricted_sum {V : Type*} [Fintype V]
    (d m n L : ℕ) (γ : ℝ) (src tgt : Fin n → V) (base : V → ℕ) (p : V → ℝ[X]) :
    pairedGapResponse d m n L γ src tgt base p=
      ∑r∈(Finset.univ : Finset (Fin n → Fin (L+1))).filter
        (fun r=>∀v,incidentMode src tgt base v (fun e=>(r e).val)≤(p v).natDegree),
        (gramFiniteFeatureScale d*γ)^(∑e : Fin n,(r e).val)*
          ∏v : V,mpSeriesCoefficientFunctional (p v) (gramIndependentGapWeightSeries d m*
            (PowerSeries.X*gramIndependentGapWeightSeries d m)^
              (incidentMode src tgt base v (fun e=>(r e).val))):=by
  classical
  unfold pairedGapResponse
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro r _ hr
  have hn : ¬∀v,incidentMode src tgt base v (fun e=>(r e).val)≤(p v).natDegree:=by
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hr
  push Not at hn
  obtain ⟨v,hv⟩:=hn
  have hz:=mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero (p v)
    (gramIndependentGapWeightSeries d m)
    (incidentMode src tgt base v (fun e=>(r e).val)) hv
  have hp : (∏v : V,mpSeriesCoefficientFunctional (p v) (gramIndependentGapWeightSeries d m*
      (PowerSeries.X*gramIndependentGapWeightSeries d m)^
        (incidentMode src tgt base v (fun e=>(r e).val))))=0:=
    Finset.prod_eq_zero (Finset.mem_univ v) hz
  rw [hp,mul_zero]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cap_exponent` -/

section

/-! Exact cap exponent of a whole signed paired network, with the
ordinary disjoint-pair case independent of the number of clean lengths. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

 theorem pairedGapResponse_sq_le_active_exponent {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L : ℕ) (src tgt : Fin n → V)
    (base : V → ℕ) (p : V → ℝ[X]) (B : V → ℝ)
    (hB : ∀v (x : ℝ),|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|(p v).eval x|≤ B v) :
    (pairedGapResponse d m n L γ src tgt base p)^2≤
      8^(∑v : V,base v)*(L+1 : ℝ)^(2*n-(activeVertices src tgt).card)*(∏v : V,4*(B v)^2):=by
  have hc:=paired_cap_exponent_ledger src tgt
  simp only [Fintype.card_fin] at hc
  have he : (loopCoordinates src tgt).card+
      (∑v : V,((incidentCoordinates src tgt v).card-1))=2*n-(activeVertices src tgt).card:=by omega
  have hh:=gramIndependentGapWeightSeries_paired_response_sq_le hd hm hcal hγ hγ1
    n L src tgt base p B hB
  rwa [he] at hh

 theorem pairedGapResponse_sq_le_of_disjoint_pairs {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L : ℕ) (src tgt : Fin n → V)
    (hno : ∀e,src e≠tgt e) (hdeg : ∀v,(incidentCoordinates src tgt v).card≤1)
    (base : V → ℕ) (p : V → ℝ[X]) (B : V → ℝ)
    (hB : ∀v (x : ℝ),|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|(p v).eval x|≤ B v) :
    (pairedGapResponse d m n L γ src tgt base p)^2≤
      8^(∑v : V,base v)*(∏v : V,4*(B v)^2):=by
  classical
  have he : loopCoordinates src tgt=∅:=by ext e;simp [loopCoordinates,hno e]
  have hv (v : V) : (incidentCoordinates src tgt v).card-1=0:=Nat.sub_eq_zero_of_le (hdeg v)
  have hh:=gramIndependentGapWeightSeries_paired_response_sq_le hd hm hcal hγ hγ1
    n L src tgt base p B hB
  simpa only [he,Finset.card_empty,hv,Finset.sum_const_zero,Nat.add_zero,pow_zero,mul_one] using hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cover_zero_seeds` -/

section

/-! Every genuine physical row/circle component reaches an actual output
root, which is already in the computed initial record. The proved paired
exploration therefore uses zero component-seed addresses. The remaining
count concerns completions of the fixed actual bad-mate record; counting
those records is a separate original-budget obligation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber FiniteIncidence
variable {I : Type*} [Fintype I]

 theorem schurPairedCover_initial_components_all (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) :
    visitedRowCircleComponents (physicalCircleMatching τ l hshape)
      (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l z.1)
        (schurCoverBadRows τ l hshape P)=Finset.univ:=by
  classical
  let Q:=physicalCircleMatching τ l hshape
  let f : GlobalSlots (sectorDegree τ l (fun _=>0))→ Row τ l:=fun z=>factorRow τ l z.1
  let r:=imageSetoid Q f
  let K:=Setoid.ker (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>Quotient.mk r (f z))
  have hR : Setoid.ker f≤ K:=by
    intro z w h
    exact congrArg (Quotient.mk r) h
  have hC : Setoid.ker (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorCircle τ l z.1)≤ K:=by
    intro z w h
    have hq : (matchingSetoid Q).r z w:=by
      change (matchingSetoid (physicalCircleMatching τ l hshape)).r z w
      rw [physicalCircleMatching_setoid_eq]
      exact h
    rcases hq with h|h
    · exact congrArg (fun z=>Quotient.mk r (f z)) h
    · exact (congrArg (fun z=>Quotient.mk r (f z)) h).trans
        (Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge w)))
  apply Finset.eq_univ_of_forall
  intro C
  obtain ⟨a,rfl⟩:=Quotient.exists_rep C
  let z:=(angularRowSlotsEquiv τ l hshape a (0,0)).val
  let b:=factorCopy τ l z.1
  have hz : f z=a:=(angularRowSlotsEquiv τ l hshape a (0,0)).property
  have hanchor:=mixedOriginalSlot_class_eq_anchor τ l (fun _=>0) hshape K hR hC z
  have hlast : Quotient.mk K (copyBoundaryAnchor τ l (fun _=>0) b)=
      Quotient.mk K (mixedWalkRowAnchor τ l (fun _=>0) b (Fin.last (l b))):=
    Quotient.sound (hR ((copyBoundaryAnchor_row τ l (fun _=>0) b).trans
      (mixedWalkRowAnchor_row τ l (fun _=>0) b (Fin.last (l b))).symm))
  have hzero:=mixedWalkRowAnchor_class_eq_zero τ l (fun _=>0) hshape K hR hC b (Fin.last (l b))
  have he : Quotient.mk r (f z)=Quotient.mk r (f (mixedWalkRowAnchor τ l (fun _=>0) b 0)):=
    Quotient.exact (hanchor.trans (hlast.trans hzero))
  have heRows : Quotient.mk r a=Quotient.mk r (Sum.inr ⟨b,0⟩):=
    (congrArg (Quotient.mk r) hz).symm.trans
      (he.trans (congrArg (Quotient.mk r) (mixedWalkRowAnchor_row τ l (fun _=>0) b 0)))
  exact Finset.mem_image.mpr ⟨Sum.inr ⟨b,0⟩,schurCover_output_mem τ l hshape P b,heRows.symm⟩

 theorem schurPairedCover_initial_components_card (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) :
    (visitedRowCircleComponents (schurPairedCoverData τ l hshape P).circle
      (schurPairedCoverData τ l hshape P).row (schurPairedCoverData τ l hshape P).badRows).card=
        Nat.card (Quotient (imageSetoid (schurPairedCoverData τ l hshape P).circle
          (schurPairedCoverData τ l hshape P).row)):=by
  have h:=schurPairedCover_initial_components_all τ l hshape P
  change visitedRowCircleComponents (schurPairedCoverData τ l hshape P).circle
    (schurPairedCoverData τ l hshape P).row (schurPairedCoverData τ l hshape P).badRows=Finset.univ at h
  rw [h,Finset.card_univ,Nat.card_eq_fintype_card]

 theorem schurPairedCover_completions_card_le (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) :
    Nat.card (schurPairedCoverData τ l hshape P).Pairing ≤
      2^((Fintype.card (Row τ l)-(schurCoverBadRows τ l hshape P).card)/2):=
  (schurPairedCoverData τ l hshape P).pairing_card_le_of_initial_components
    (schurPairedCover_initial_components_card τ l hshape P)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
