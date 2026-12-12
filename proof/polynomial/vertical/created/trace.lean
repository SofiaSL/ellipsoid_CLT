import proof.vertical.long_single_defect_moment
import graph.vertical.initial.trace.moment
import graph.vertical.initial.rooted.trace_count

/-!
# Trace

This module collects the following parts, each in its own section:

- `entries`: Marked Hermite entries of the centered single-coordinate source
- `trace`: Fourth trace of the two single-coordinate orientations
-/

/-! ## `entries` -/

section

/-! # Marked Hermite entries of the centered single-coordinate source

A fresh root can hit either exterior coordinate. A boundary-pair match
therefore has multiplicity two. Subtracting both leading terms leaves
the three positive Hermite sectors of that pair with precisely this
same multiplicity.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open MPInsertion.GaussianIBP InitialWrapHermite FreshBoundaryPairContractions WrapProductBridge HorizontalSpaceSupport
  RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.SingleHitDefect

variable {d m : ℕ}

noncomputable def hitMultiplicity {τ : FramedShape} (x : InitialAssignment τ d m) (i j : Fin d) : ℝ :=
  if x.1 ∈ Set.range x.2.1 then 0 else
    (if i ∈ Set.range x.2.2.1 then 1 else 0)+(if j ∈ Set.range x.2.2.1 then 1 else 0)

theorem hitMultiplicity_bounds {τ : FramedShape} (x : InitialAssignment τ d m) (i j : Fin d) :
    0≤ hitMultiplicity x i j ∧ hitMultiplicity x i j≤2 := by
  unfold hitMultiplicity
  split_ifs <;> norm_num

theorem hitMultiplicity_old {τ : FramedShape} (x : InitialAssignment τ d m) (i j : Fin d)
    (h : ValidAssignment τ x i j) (hk : x.2.2.2=0) : hitMultiplicity x i j=0 := by
  have hh := h.2
  simp only [Marked,hk,ite_true] at hh
  exact ite_eq_left hh

noncomputable def freshCreatedEntry (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ x : InitialAssignment τ d m, hitMultiplicity x i j * assignmentTerm τ v x i j

private theorem created_pair_count (τ : FramedShape) (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) :
    let w : ℝ := if a∈Set.range s then 0 else (if i∈Set.range c then 1 else 0)+(if j∈Set.range c then 1 else 0)
    (∑ k : Fin 5, w * (if Marked τ k a s c i j then coefficient d k * termProduct τ k v a s c i j else 0)) =
      (if a∉Set.range s ∧ i∈Set.range c then interaction τ v a s c i j else 0)+
      (if a∉Set.range s ∧ j∈Set.range c then interaction τ v a s c i j else 0)-
      2*(if a∉Set.range s ∧ boundaryPairMatch τ c i j then interaction τ v a s c i j else 0)+
      2*(if a∉Set.range s ∧ boundaryPairMatch τ c i j then PairLinearization.pairRemainder d (v a i) (v a j)*
        τ.toShape.labelingWeight v s c else 0) := by
  dsimp only
  rw [←Finset.mul_sum,sum_marked_terms]
  have hp (h : boundaryPairMatch τ c i j) : i∈Set.range c ∧ j∈Set.range c := by
    rcases h with h|h
    · exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
    · exact ⟨⟨_,h.2⟩,⟨_,h.1⟩⟩
  by_cases ha : a∈Set.range s
  · simp [ha]
  · by_cases hpair : boundaryPairMatch τ c i j
    · simp [ha,hpair,(hp hpair).1,(hp hpair).2]
      ring
    · by_cases hi : i∈Set.range c <;> by_cases hj : j∈Set.range c <;> (simp [ha,hpair,hi,hj]; try ring)

theorem freshCreatedEntry_eq (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshCreatedEntry τ v =
      freshSingleACollision τ v+freshSingleBCollision τ v-(boundaryPairLeadingMatrix τ v+boundaryPairLeadingMatrix τ v) := by
  have he : boundaryPairLeadingMatrix τ v=boundaryPairCollision τ v-boundaryPairRemainder τ v := by
    rw [boundaryPairCollision_eq,add_sub_cancel_right]
    rfl
  rw [he]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [freshCreatedEntry,assignmentTerm,ValidAssignment,freshSingleACollision,freshSingleBCollision,
      boundaryPairCollision,boundaryPairRemainder]
  · simp only [Matrix.sub_apply,Matrix.add_apply]
    simp only [freshCreatedEntry,InitialAssignment,Fintype.sum_prod_type,hitMultiplicity,assignmentTerm,
      ValidAssignment,hij,ne_eq,not_false_eq_true,true_and]
    simp_rw [created_pair_count τ v]
    rw [boundaryPairRemainder_apply _ _ _ _ hij]
    simp only [freshSingleACollision,freshSingleBCollision,boundaryPairCollision,ite_eq_right hij,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    ring

theorem freshCreatedEntry_eq_eval (τ : FramedShape) (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) : freshCreatedEntry τ v = evalPolyMatrix (fun rc => v rc.1 rc.2)
      (jointCreatedOperator (τ.toShape.matrixPolynomial d m)) := by
  rw [freshCreatedEntry_eq,jointCreatedOperator_source_eval τ hrow hcol]

theorem freshCreatedEntry_isSymm (τ : FramedShape) (v : Fin m → Fin d → ℝ) : (freshCreatedEntry τ v).IsSymm := by
  change (freshCreatedEntry τ v)ᵀ=freshCreatedEntry τ v
  rw [freshCreatedEntry_eq,freshSingleBCollision_eq_transpose_singleA]
  simp only [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_transpose,boundaryPairLeadingMatrix_transpose]
  abel

theorem assignmentTerm_poly (τ : FramedShape) (x : InitialAssignment τ d m) (i j : Fin d) :
    IsPolyFn (fun v => assignmentTerm τ v x i j) := by
  unfold assignmentTerm
  split
  · apply IsPolyFn.smul
    unfold termProduct
    apply IsPolyFn.prod
    intro a _
    simp_rw [Polynomial.eval_eq_sum_range]
    apply IsPolyFn.sum
    intro n _
    exact ((IsPolyFn.coord _ _).pow n).smul _
  · exact IsPolyFn.const 0

theorem freshCreatedEntry_poly (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => freshCreatedEntry τ v i j) :=
  IsPolyFn.sum _ (fun x _ => (assignmentTerm_poly τ x i j).smul _)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `trace` -/

section

/-! # Fourth trace of the two single-coordinate orientations -/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite
variable {d m : ℕ}

theorem assigned_wick {B : Type*} [Fintype B] (τ : B → FramedShape) (hrow : ∀b,(τ b).DegreeFourRows)
    (i j : B → Fin d) (x : ∀ b, InitialAssignment (τ b) d m) :
    (∫v : Fin m → Fin d → ℝ, ∏ b,assignmentTerm (τ b) v (x b) (i b) (j b) ∂gaussianSample d m) =
      if ∀b, ValidAssignment (τ b) (x b) (i b) (j b) then
        (Nat.card (GlobalNumericPairing (productDegree τ (fun b => (x b).2.2.2)) (productCoordinate τ
          (fun b => (x b).1) (fun b => (x b).2.1) (fun b => (x b).2.2.1) i j)):ℝ) *
          (d:ℝ)⁻¹^(2*∑ b, ((τ b).squares+1)) else 0 := by
  classical
  simp only [assignmentTerm,Fintype.prod_ite_zero,Finset.prod_mul_distrib]
  split
  · rw [integral_const_mul]
    exact coefficient_product_integral_normalized_of_rows τ hrow _ _ _ _ _ _
  · exact integral_zero _ _

private noncomputable def price (τ : Fin 4 → FramedShape) (t : RawInitialTraceData τ d m) : ℝ :=
  (Nat.card (InitialTracePairing τ (fun _ => false) t):ℝ)*(d:ℝ)⁻¹^(2*∑ b,((τ b).squares+1))

private noncomputable def hits (τ : Fin 4 → FramedShape) (t : RawInitialTraceData τ d m) : ℝ :=
  ∏ b, hitMultiplicity (t.2 b) (t.1 b).1 (t.1 b).2

private theorem hits_product (τ : Fin 4 → FramedShape) (hrow : ∀b,(τ b).DegreeFourRows)
    (e : TraceEndpoints 4 d) :
    (∫ v : Fin m → Fin d → ℝ, (if CyclicTraceEndpoints e then ∏ b,freshCreatedEntry (τ b) v (e b).1 (e b).2 else 0)
      ∂gaussianSample d m) =
      ∑ x : ∀b, InitialAssignment (τ b) d m,
        if ValidInitialTraceData τ (fun _=>false) (e,x) then hits τ (e,x)*price τ (e,x) else 0 := by
  classical
  by_cases hc : CyclicTraceEndpoints e
  · simp only [hc,ite_true,ValidInitialTraceData,true_and]
    simp only [freshCreatedEntry,Fintype.prod_sum,Finset.prod_mul_distrib]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [integral_const_mul,assigned_wick τ hrow]
      simp only [sourceEntryLeft,sourceEntryRight,Bool.false_eq_true,ite_false]
      split <;> (simp_all only [hits,price,InitialTracePairing,mul_zero]; first | rfl | done)
    · intro x _
      exact ((IsPolyFn.prod Finset.univ (fun b _ => assignmentTerm_poly (τ b) (x b) _ _)).smul _).integrable
  · simp [hc,ValidInitialTraceData]

private theorem fresh_trace_eq (τ : Fin 4 → FramedShape) (hrow : ∀b,(τ b).DegreeFourRows) :
    (∫ v : Fin m → Fin d → ℝ,(List.ofFn (fun b => freshCreatedEntry (τ b) v)).prod.trace ∂gaussianSample d m) =
      ∑ t : InitialTraceLabeling τ (fun _=>false) d m,hits τ t.val * price τ t.val := by
  classical
  simp_rw [matrixProduct_trace_eq_cyclic_entries _ (by decide : 0<4)]
  rw [integral_finsetSum]
  · simp_rw [hits_product τ hrow]
    rw [←Fintype.sum_prod_type (fun t : RawInitialTraceData τ d m => if ValidInitialTraceData τ (fun _=>false) t then
      hits τ t*price τ t else 0),←Finset.sum_filter]
    exact Finset.sum_subtype _ (p := ValidInitialTraceData τ (fun _=>false)) (F:=inferInstance) (by simp) _
  · intro e _
    by_cases h : CyclicTraceEndpoints e
    · simp only [h,ite_true]
      exact (IsPolyFn.prod Finset.univ (fun b _ => freshCreatedEntry_poly (τ b) _ _)).integrable
    · simp [h]

noncomputable def freshTracePrice (τ : Fin 4 → FramedShape) (d m : ℕ) : ℝ :=
  ∑ k : Fin 4 → Fin 5, if ∀b,k b≠0 then ∑ l : Labeling τ d m, if AllSectorMarked l.pattern k then
    (Nat.card (Pairing l.pattern k):ℝ)*(d:ℝ)⁻¹^(2*∑ b,((τ b).squares+1)) else 0 else 0

/-- The true fourth trace only uses fresh marked pairings. Each of the
four copies has multiplicity at most two. -/
theorem fresh_trace_bounds (τ : Fin 4 → FramedShape) (hrow : ∀b,(τ b).DegreeFourRows) :
    let z := (∫ v : Fin m → Fin d → ℝ,(List.ofFn (fun b => freshCreatedEntry (τ b) v)).prod.trace ∂gaussianSample d m)
    0≤ z ∧ z≤2^4*freshTracePrice τ d m := by
  classical
  dsimp only
  rw [fresh_trace_eq τ hrow]
  have hp (t : RawInitialTraceData τ d m) : 0≤ price τ t := by unfold price; positivity
  constructor
  · exact Finset.sum_nonneg fun t _ => mul_nonneg (Finset.prod_nonneg fun b _ => (hitMultiplicity_bounds _ _ _).1) (hp _)
  have hb (t : InitialTraceLabeling τ (fun _=>false) d m) :
      hits τ t.val * price τ t.val ≤ 2^4 * (if ∀b,traceSector t b≠0 then price τ t.val else 0) := by
    split
    · apply mul_le_mul_of_nonneg_right _ (hp _)
      simpa only [hits,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s:=Finset.univ) (fun b _ => (hitMultiplicity_bounds (t.val.2 b) _ _).1)
          (fun b _ => (hitMultiplicity_bounds (t.val.2 b) _ _).2))
    · rename_i h
      push Not at h
      obtain ⟨b,hb⟩ := h
      have h0 := hitMultiplicity_old _ _ _ (t.property.2 b) hb
      have he : hits τ t.val=0 := Finset.prod_eq_zero (Finset.mem_univ b) h0
      simp [he]
  apply (Finset.sum_le_sum fun t _ => hb t).trans_eq
  rw [←Finset.mul_sum]
  refine congrArg (fun x : ℝ => 2^4 * x) ?_
  calc
    _ = ∑ s : MarkedRootedLabeling τ d m, if ∀b,s.1 b≠0 then
        (Nat.card (Pairing s.2.val.pattern s.1):ℝ)*(d:ℝ)⁻¹^(2*∑ b,((τ b).squares+1)) else 0 := by
      apply Fintype.sum_equiv (traceLabelingRootedEquiv τ d m)
      intro t
      change (if ∀b,traceSector t b≠0 then price τ t.val else 0)=_
      simp only [price,traceLabelingToRooted_pairing_card t]
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      unfold freshTracePrice
      apply Finset.sum_congr rfl
      intro k _
      dsimp only
      by_cases hk : ∀ b : Fin 4, k b ≠ (0 : Fin 5)
      ·
        simp only [ite_eq_left hk]
        symm
        rw [←Finset.sum_filter]
        exact Finset.sum_subtype _ (p:=fun l : Labeling τ d m => AllSectorMarked l.pattern k) (F:=inferInstance) (by simp) _
      · simp [hk]

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end
