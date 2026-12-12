import graph.offdiag.schur.whole.network
import graph.offdiag.schur.source.dimension_gain
import graph.three

/-!
# Angular pair slack charge

This module collects the following parts, each in its own section:

- `occupied_copy_components`: Actual occupied-copy components and singleton-copy mate closure
- `angular_pair_slack_charge`: The actual PT loss remains available after the Schur source charge
-/

/-! ## `occupied_copy_components` -/

section

/-! # Actual occupied-copy components and singleton-copy mate closure

This module uses only the all-H₂ original-slot model. The root of a copy
is its genuine walk row zero in the full row/constraint incidence graph.
The kernel quotient is exactly that graph's actual component quotient.
A singleton copy fiber is therefore closed under every original Wick
mate. No signed cancellation or deficit bound enters these constructions.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport FiniteIncidence
variable {I : Type*} [Fintype I]

noncomputable local instance schurOccupiedCopyQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

section Actual
variable (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
  (P : RawPairing τ l (fun _=>0))

noncomputable def wholeNetworkCopyRoot (b : I) : WholeNetworkComponents τ l hshape P:=
  wholeNetworkRowClass τ l hshape P (.inr ⟨b,0⟩)

 theorem wholeNetworkCopyRoot_eq_rootColor (b : I) :
    wholeNetworkCopyRoot τ l hshape P b=
      wholeNetworkColorClass τ l hshape P (rootConstraintClass τ l (fun _=>0) P b):=
  wholeNetworkWalkRow_eq_root τ l hshape P b 0

 theorem wholeNetworkCopyRoot_surjective :
    Function.Surjective (wholeNetworkCopyRoot τ l hshape P):=by
  intro K
  induction K using Quotient.inductionOn with
  | _ v=>
    obtain ⟨b,hb⟩:=wholeNetworkVertex_reaches_root τ l hshape P v
    exact ⟨b,(wholeNetworkCopyRoot_eq_rootColor τ l hshape P b).trans hb.symm⟩

noncomputable def schurOccupiedCopySetoid : Setoid I:=
  Setoid.ker (wholeNetworkCopyRoot τ l hshape P)

noncomputable def schurOccupiedCopyComponentEquiv :
    Quotient (schurOccupiedCopySetoid τ l hshape P) ≃ WholeNetworkComponents τ l hshape P:=
  Setoid.quotientKerEquivOfSurjective (wholeNetworkCopyRoot τ l hshape P)
    (wholeNetworkCopyRoot_surjective τ l hshape P)

@[simp] theorem schurOccupiedCopyComponentEquiv_mk (b : I) :
    schurOccupiedCopyComponentEquiv τ l hshape P
      (Quotient.mk (schurOccupiedCopySetoid τ l hshape P) b)=
        wholeNetworkCopyRoot τ l hshape P b:=rfl

 theorem wholeNetworkPhysicalRow_eq_copyRoot (r : Row τ l) :
    wholeNetworkRowClass τ l hshape P r=
      wholeNetworkCopyRoot τ l hshape P (rowCopy τ l r):=by
  cases r with
  | inr r=>
    rcases r with ⟨b,q⟩
    exact (wholeNetworkWalkRow_eq_root τ l hshape P b q).trans
      (wholeNetworkCopyRoot_eq_rootColor τ l hshape P b).symm
  | inl r=>
    rcases r with ⟨b,q⟩
    exact (wholeNetworkRow_eq_endpoint τ l hshape P (.inl ⟨b,q⟩) 0).trans
      ((congrArg (wholeNetworkColorClass τ l hshape P)
        (rowEndpointColor_source τ l hshape P b q 0)).trans
          ((wholeNetworkSourceColor_eq_root τ l hshape P b 0).trans
            (wholeNetworkCopyRoot_eq_rootColor τ l hshape P b).symm))

 theorem wholeNetworkCopyRoot_mate
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    wholeNetworkCopyRoot τ l hshape P (factorCopy τ l (P.val z).1)=
      wholeNetworkCopyRoot τ l hshape P (factorCopy τ l z.1):=by
  have he:=Quotient.sound (rowSetoid_mate τ l (fun _=>0) P z)
  have hw : wholeNetworkRowClass τ l hshape P (factorRow τ l (P.val z).1)=
      wholeNetworkRowClass τ l hshape P (factorRow τ l z.1):=
    congrArg (fun R : Quotient (rowSetoid τ l (fun _=>0) P)=>
      Quotient.mk (componentSetoid (wholeNetworkLeft τ l hshape P)
        (wholeNetworkRight τ l hshape P)) (Sum.inl R)) he
  have h:=(wholeNetworkPhysicalRow_eq_copyRoot τ l hshape P
    (factorRow τ l (P.val z).1)).symm.trans
      (hw.trans (wholeNetworkPhysicalRow_eq_copyRoot τ l hshape P (factorRow τ l z.1)))
  simpa only [rowCopy_factorRow] using h

 theorem schurOccupiedCopySetoid_mate
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    (schurOccupiedCopySetoid τ l hshape P).r
      (factorCopy τ l (P.val z).1) (factorCopy τ l z.1):=
  wholeNetworkCopyRoot_mate τ l hshape P z

abbrev SchurOccupiedCopyFiber (b : I):=
  {c : I //wholeNetworkCopyRoot τ l hshape P c=wholeNetworkCopyRoot τ l hshape P b}

/-- Singleton means the actual component fiber contains one literal copy.
It forces closure of all original slots, including the output and boundary. -/
 theorem schurSingletonOccupiedCopy_mate_closed (b : I)
    (hcard : Nat.card (SchurOccupiedCopyFiber τ l hshape P b)=1)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorCopy τ l z.1=b) :
    factorCopy τ l (P.val z).1=b:=by
  have hsub : Subsingleton (SchurOccupiedCopyFiber τ l hshape P b):=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  have hm : wholeNetworkCopyRoot τ l hshape P (factorCopy τ l (P.val z).1)=
      wholeNetworkCopyRoot τ l hshape P b:=
    (wholeNetworkCopyRoot_mate τ l hshape P z).trans
      (congrArg (wholeNetworkCopyRoot τ l hshape P) hz)
  exact congrArg Subtype.val (hsub.allEq
    (⟨factorCopy τ l (P.val z).1,hm⟩ : SchurOccupiedCopyFiber τ l hshape P b)
    ⟨b,rfl⟩)

/-- Keep the genuine occupied-copy count instead of weakening it to the
number of root constraint classes. -/
 theorem wholeNetwork_vertex_edge_bound_by_occupiedCopies :
    Nat.card (Quotient (rowSetoid τ l (fun _=>0) P))+Nat.card (ConstraintColor τ l P) ≤
      Nat.card (WholeNetworkEdge τ l hshape P)+
        Nat.card (Quotient (schurOccupiedCopySetoid τ l hshape P)):=by
  have hv:=vertices_le_edges_add_components
    (wholeNetworkLeft τ l hshape P) (wholeNetworkRight τ l hshape P)
  have hc : Nat.card (WholeNetworkComponents τ l hshape P)=
      Nat.card (Quotient (schurOccupiedCopySetoid τ l hshape P)):=
    (Nat.card_congr (schurOccupiedCopyComponentEquiv τ l hshape P)).symm
  have hs : Nat.card (WholeNetworkVertex τ l P)=
      Nat.card (Quotient (rowSetoid τ l (fun _=>0) P))+Nat.card (ConstraintColor τ l P):=Nat.card_sum
  calc
    _=Nat.card (WholeNetworkVertex τ l P):=hs.symm
    _≤ Nat.card (WholeNetworkEdge τ l hshape P)+Nat.card (WholeNetworkComponents τ l hshape P):=hv
    _=_:=by rw [hc]

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `angular_pair_slack_charge` -/

section

/-! # The actual PT loss remains available after the Schur source charge

All quotients are computed on the original Gaussian slots. Row joining
retains the surplus between physical rows and genuine PT components, so
actual normal-row returns can be charged before any sharp run count.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber GramRankOne
variable {I : Type} [Fintype I]

noncomputable local instance schurPairSlackQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def sourceAngularPairSlack (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) : ℕ:=
  Nat.card (Row τ l)-Nat.card (Quotient
    (matchingSetoid (rawSlotMatching τ l (fun _=>0) P) ⊔
      matchingSetoid (sourceAngularMatching τ l hshape)))

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)

include S C A D X W hshape hD
 theorem schurSourceTopology_core_charge_add_pair_slack :
    (Fintype.card I : ℤ)+(sourceAngularPairSlack τ l hshape W.val : ℤ)≤
      2*((Nat.card (Row τ l) : ℤ)-(Nat.card (WholeNetworkEdge τ l hshape W.val) : ℤ))+
        2*(Nat.card (ConstraintColor τ l W.val) : ℤ)-
        (Nat.card (Quotient (circleSetoid τ l (fun _=>0) W.val)) : ℤ):=by
  let T:=sourceAngularMatching τ l hshape
  let P:=rawSlotMatching τ l (fun _=>0) W.val
  let Q:=physicalCircleMatching τ l hshape
  let a:=matchingSetoid P ⊔ matchingSetoid T
  let b:=a ⊔ matchingSetoid Q
  let u:=sourceRowSlotSetoid τ l
  let N:=Nat.card (Row τ l)
  let J:=Nat.card (WholeNetworkEdge τ l hshape W.val)
  let Z:=Nat.card (ConstraintColor τ l W.val)
  let cc:=Nat.card (Quotient (circleSetoid τ l (fun _=>0) W.val))
  let np:=Nat.card (Quotient a)
  let nh:=Nat.card (Quotient (a⊔u))
  let nf:=Nat.card (Quotient (angularPhysicalFaceSetoid τ l hshape))
  have hTr : ∀z,factorRow τ l (T.val z).1=factorRow τ l z.1:=sourceAngularMatching_row τ l hshape
  have hTc : ∀z,slotConstraintColor τ l W.val (T.val z)=slotConstraintColor τ l W.val z:=
    sourceAngularMatching_constraintColor τ l hshape W.val
  have hTg : ∀(i : I)(e : Fin (l i)),
      T.val (gramCircleSlot τ l (fun _=>0) i e 0 0)=gramCircleSlot τ l (fun _=>0) i e 1 0:=
    sourceAngularMatching_gram_pair τ l hshape
  have hJ : J≤ nh:=wholeNetwork_edges_le_sourceAugmented_classes τ l hshape W.val T hTr hTc
  have hnp : np≤ N:=schurPT_classes_le_physicalRows τ l S C A D X W hshape hD T hTr
    (sourceAngularMatching_walk_rev τ l hshape)
  have hnf : N+Fintype.card I≤ nf:=angularPhysicalFace_count_ge_rows_add_copies τ l hshape
  have hbu : b⊔u=schurSourceColorSetoid τ l hshape W.val T:=by
    change ((matchingSetoid P ⊔ matchingSetoid T) ⊔ matchingSetoid Q) ⊔ sourceRowSlotSetoid τ l=
      ((matchingSetoid P ⊔ matchingSetoid T) ⊔ sourceRowSlotSetoid τ l) ⊔ matchingSetoid Q
    ac_rfl
  have hZ : Nat.card (Quotient (b⊔u))=Z:=by
    rw [hbu]
    exact schurSourceColor_classes_card τ l hshape W.val T hTr hTc hTg
  have hPQ : Nat.card (Quotient (pairSetoid P Q))=cc:=
    (physicalCircle_matching_join_card τ l hshape W.val).symm
  have hQT : pairSetoid Q T=angularPhysicalFaceSetoid τ l hshape:=by
    change matchingSetoid (physicalCircleMatching τ l hshape) ⊔ matchingSetoid T=_
    rw [physicalCircleMatching_setoid_eq]
    rfl
  have hEuler:=ThreeMatching.row_join_euler P Q T u
  change 2*nh+Nat.card (Quotient (pairSetoid P Q))+Nat.card (Quotient (pairSetoid Q T))≤
    Nat.card (GlobalSlots (sectorDegree τ l (fun _=>0)))/2+np+2*Nat.card (Quotient (b⊔u)) at hEuler
  rw [hPQ,hQT,schurOriginalSlots_card τ l hshape,hZ] at hEuler
  have hsl : (sourceAngularPairSlack τ l hshape W.val : ℤ)=(N : ℤ)-(np : ℤ):=by
    change ((N-np : ℕ) : ℤ)=(N : ℤ)-(np : ℤ)
    rw [Nat.cast_sub hnp]
  change (Fintype.card I : ℤ)+(sourceAngularPairSlack τ l hshape W.val : ℤ)≤
    2*((N : ℤ)-(J : ℤ))+2*(Z : ℤ)-(cc : ℤ)
  rw [hsl]
  omega

 theorem schurSource_component_deficit_ge_copies_pair_slack_sub_roots :
    (Fintype.card I : ℤ)+(sourceAngularPairSlack τ l hshape W.val : ℤ)-
      ((rootConstraintComponents τ l (fun _=>0) W.val).card : ℤ)+1≤
        generatedComponentDeficit τ l (fun _=>0) W.val:=by
  have hcore:=schurSourceTopology_core_charge_add_pair_slack τ l S C A D X W hshape hD
  have hnetwork:=wholeNetwork_vertex_edge_bound τ l hshape W.val
  have hrow:=schurPhysicalRow_card τ l
  unfold generatedComponentDeficit
  omega

 theorem schurSource_surviving_component_gap_add_pair_slack (q : ℕ)
    (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _=>0) W.val) :
    (q : ℤ)+1+(sourceAngularPairSlack τ l hshape W.val : ℤ)≤
      generatedComponentDeficit τ l (fun _=>0) W.val:=by
  have hc:=schurSource_component_deficit_ge_copies_pair_slack_sub_roots τ l S C A D X W hshape hD
  have hg:=rootConstraintComponents_card_le_half τ l (fun _=>0) W.val hP
  omega
end Actual

 theorem sameRaw_source_normalized_mass_le_q_pair_slack {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ) (P : RawPairing τ l (fun _=>0))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _=>0) P) (a : Fin d) :
    |∑Y : SameRawLabels τ l (fun _=>0) P d m,∏b : I,traceFreeDiagonalWeight a (Y.rootCircle b)| *
      (d : ℝ)⁻¹^(2*((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I))≤
        (γ/2)^(Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))*
          (d : ℝ)^(-((q+sourceAngularPairSlack τ l hshape P : ℕ) : ℤ)):=by
  have hγ : 0≤γ/2:=by rw [←hcal];positivity
  have hd1 : (1 : ℝ)≤ d:=by exact_mod_cast hd
  by_cases hn : Nonempty (SameRawLabels τ l (fun _=>0) P d m)
  · obtain ⟨Y⟩:=hn
    have hδ:=schurSource_surviving_component_gap_add_pair_slack τ l Y.sourceRows Y.sourceCircles
      Y.walkRows Y.gramCircles Y.rootCircle Y.pairing hshape Y.gram_distinct q hcopies hP
    change (q : ℤ)+1+(sourceAngularPairSlack τ l hshape P : ℤ)≤
      generatedComponentDeficit τ l (fun _=>0) P at hδ
    have hm:=sameRaw_component_normalized_mass_le τ l (fun _=>0) P hd hcal hP a
    have hz : (d : ℝ)^(1-generatedComponentDeficit τ l (fun _=>0) P)≤
        (d : ℝ)^(-((q+sourceAngularPairSlack τ l hshape P : ℕ) : ℤ)):=by
      apply zpow_le_zpow_right₀ hd1
      push_cast
      omega
    exact hm.trans (mul_le_mul_of_nonneg_left hz (pow_nonneg hγ _))
  · let : IsEmpty (SameRawLabels τ l (fun _=>0) P d m):=not_nonempty_iff.mp hn
    simp only [Finset.univ_eq_empty,Finset.sum_empty,abs_zero,zero_mul]
    exact mul_nonneg (pow_nonneg hγ _) (zpow_nonneg (by positivity) _)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
