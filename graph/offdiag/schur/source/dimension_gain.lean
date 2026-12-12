import graph.offdiag.schur.protected_singleton_large_pair
import graph.offdiag.schur.generated_circle_commutation
import graph.offdiag.schur.source.boundary_angular_pair
import graph.offdiag.schur.whole.network
import graph.finite.partition.opened_kernel
import graph.offdiag.schur.component.dimension_mass

/-!
# Dimension gain

This module collects the following parts, each in its own section:

- `color_kernel`: The actual augmented jacket quotient is the constraint-color quotient
- `component_gap`: The actual Schur source topology charge and surviving component gap
- `dimension_gain`: The true signed Schur source-label mass has the q-dimensional gain
-/

/-! ## `color_kernel` -/

section

/-! # The actual augmented jacket quotient is the constraint-color quotient

The equality follows from original Wick, physical-circle, source-row and
literal two-column Gram endpoint generators. All remaining transition
hypotheses are individual original-slot mate identities and their actual
row/color preservation, rather than a quotient cardinality premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I]

noncomputable local instance schurColorKernelQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def schurSourceColorSetoid (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (T : Wick.Pairing (id : GlobalSlots (sectorDegree τ l (fun _=>0))→_)) :
    Setoid (GlobalSlots (sectorDegree τ l (fun _=>0))):=
  schurSourceAugmentedSetoid τ l P T ⊔ matchingSetoid (physicalCircleMatching τ l hshape)

section Kernel
variable (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
  (P : RawPairing τ l (fun _=>0))
  (T : Wick.Pairing (id : GlobalSlots (sectorDegree τ l (fun _=>0))→_))
  (hTr : ∀z,factorRow τ l (T.val z).1=factorRow τ l z.1)
  (hTc : ∀z,slotConstraintColor τ l P (T.val z)=slotConstraintColor τ l P z)
  (hTg : ∀(b : I)(e : Fin (l b)),
    T.val (gramCircleSlot τ l (fun _=>0) b e 0 0)=gramCircleSlot τ l (fun _=>0) b e 1 0)

 include hTr hTc hTg in
 theorem schurSourceColorSetoid_eq_constraintKernel :
    schurSourceColorSetoid τ l hshape P T=Setoid.ker (slotConstraintColor τ l P):=by
  let K:=schurSourceColorSetoid τ l hshape P T
  have hH : schurSourceAugmentedSetoid τ l P T≤ K:=le_sup_left
  have hQ : matchingSetoid (physicalCircleMatching τ l hshape)≤ K:=le_sup_right
  have hPT : matchingSetoid (rawSlotMatching τ l (fun _=>0) P) ⊔ matchingSetoid T≤
      schurSourceAugmentedSetoid τ l P T:=le_sup_left
  have hP : matchingSetoid (rawSlotMatching τ l (fun _=>0) P)≤ K:=
    le_trans (le_trans le_sup_left hPT) hH
  have hT : matchingSetoid T≤ K:=le_trans (le_trans le_sup_right hPT) hH
  have hS : sourceRowSlotSetoid τ l≤ K:=le_trans le_sup_right hH
  have hC : Setoid.ker (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorCircle τ l z.1)≤ K:=by
    rw [←physicalCircleMatching_setoid_eq τ l hshape]
    exact hQ
  apply le_antisymm
  · apply sup_le
    · intro x y hxy
      exact congrArg Prod.snd (schurSourceAugmentedSetoid_le_jointLabel τ l P T hTr hTc hxy)
    · intro x y hxy
      have hc : factorCircle τ l x.1=factorCircle τ l y.1:=by
        have hh:=physicalCircleMatching_setoid_eq τ l hshape
        exact (congrArg (fun r : Setoid (GlobalSlots (sectorDegree τ l (fun _=>0)))=>r.r x y) hh).mp hxy
      exact congrArg (fun c : Circle τ l=>coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ c)) hc
  · apply coordinateConstraintKernel_le_of_original_generators τ l hshape P K hP hC hS
    intro b e
    have hh : K.r (T.val (gramCircleSlot τ l (fun _=>0) b e 0 0))
        (gramCircleSlot τ l (fun _=>0) b e 0 0):=hT (Or.inr rfl)
    rw [hTg b e] at hh
    exact K.symm hh

 include hshape in
 omit [Fintype I] in
 theorem slotConstraintColor_surjective : Function.Surjective (slotConstraintColor τ l P):=by
  intro K
  induction K using Quotient.inductionOn with
  | _ C=>
    induction C using Quotient.inductionOn with
    | _ c=>
      obtain ⟨z,hz⟩:=schurPhysicalCircle_has_slot τ l hshape c
      exact ⟨z,congrArg (fun c : Circle τ l=>coordinateConstraintClass τ l (fun _=>0) P (Quotient.mk _ c)) hz⟩

noncomputable def schurSourceColorQuotientEquiv :
    Quotient (schurSourceColorSetoid τ l hshape P T)≃ConstraintColor τ l P:=
  Equiv.ofBijective (Quotient.lift (slotConstraintColor τ l P) (by
    intro x y h
    exact (congrArg (fun r : Setoid (GlobalSlots (sectorDegree τ l (fun _=>0)))=>r.r x y)
      (schurSourceColorSetoid_eq_constraintKernel τ l hshape P T hTr hTc hTg)).mp h)) (by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with
      | _ x=>
        induction b using Quotient.inductionOn with
        | _ y=>
          apply Quotient.sound
          exact (congrArg (fun r : Setoid (GlobalSlots (sectorDegree τ l (fun _=>0)))=>r.r x y)
            (schurSourceColorSetoid_eq_constraintKernel τ l hshape P T hTr hTc hTg)).mpr hab
    · intro C
      obtain ⟨z,hz⟩:=slotConstraintColor_surjective τ l hshape P C
      exact ⟨Quotient.mk _ z,hz⟩)

 include hTr hTc hTg in
 theorem schurSourceColor_classes_card :
    Nat.card (Quotient (schurSourceColorSetoid τ l hshape P T))=Nat.card (ConstraintColor τ l P):=
  Nat.card_congr (schurSourceColorQuotientEquiv τ l hshape P T hTr hTc hTg)

end Kernel
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `component_gap` -/

section

/-! # The actual Schur source topology charge and surviving component gap

The genuine angular faces give N+copies. Original endpoint exclusion gives
PT<=N. Actual marginal join-loss, source-row augmentation and the true
constraint kernel give the full source charge. The root-reaching network
and the proved singleton-root cancellation then yield the q+1 gap.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges FinitePartitionLoss
variable {I : Type} [Fintype I]

noncomputable local instance schurSourceGapQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)

include S C A D X W hshape hD
 theorem schurSourceTopology_core_charge :
    (Fintype.card I : ℤ)≤
      2*((Nat.card (Row τ l) : ℤ)-(Nat.card (WholeNetworkEdge τ l hshape W.val) : ℤ))+
        2*(Nat.card (ConstraintColor τ l W.val) : ℤ)-
        (Nat.card (Quotient (circleSetoid τ l (fun _=>0) W.val)) : ℤ):=by
  let T:=sourceAngularMatching τ l hshape
  let a:=matchingSetoid (rawSlotMatching τ l (fun _=>0) W.val) ⊔ matchingSetoid T
  let b:=a ⊔ matchingSetoid (physicalCircleMatching τ l hshape)
  let u:=sourceRowSlotSetoid τ l
  let N:=Nat.card (Row τ l)
  let J:=Nat.card (WholeNetworkEdge τ l hshape W.val)
  let Z:=Nat.card (ConstraintColor τ l W.val)
  let cc:=Nat.card (Quotient (circleSetoid τ l (fun _=>0) W.val))
  let np:=Nat.card (Quotient a)
  let ng:=Nat.card (Quotient b)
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
  have hEuler : cc+np+nf≤2*N+2*ng:=schurAngular_jacket_euler τ l hshape W.val
  have hLoss:=quotient_join_loss_le_of_base_le a b u (le_sup_left : a≤ b)
  have hbu : b⊔u=schurSourceColorSetoid τ l hshape W.val T:=by
    change ((matchingSetoid (rawSlotMatching τ l (fun _=>0) W.val) ⊔ matchingSetoid T) ⊔
      matchingSetoid (physicalCircleMatching τ l hshape)) ⊔ sourceRowSlotSetoid τ l=
      ((matchingSetoid (rawSlotMatching τ l (fun _=>0) W.val) ⊔ matchingSetoid T) ⊔
        sourceRowSlotSetoid τ l) ⊔ matchingSetoid (physicalCircleMatching τ l hshape)
    ac_rfl
  have hZ : Nat.card (Quotient (b⊔u))=Z:=by
    rw [hbu]
    exact schurSourceColor_classes_card τ l hshape W.val T hTr hTc hTg
  rw [hZ] at hLoss
  change (ng : ℤ)-(Z : ℤ)≤(np : ℤ)-(nh : ℤ) at hLoss
  change (Fintype.card I : ℤ)≤2*((N : ℤ)-(J : ℤ))+2*(Z : ℤ)-(cc : ℤ)
  omega

 theorem schurSource_component_deficit_ge_copies_sub_roots :
    (Fintype.card I : ℤ)-((rootConstraintComponents τ l (fun _=>0) W.val).card : ℤ)+1≤
      generatedComponentDeficit τ l (fun _=>0) W.val:=by
  have hcore:=schurSourceTopology_core_charge τ l S C A D X W hshape hD
  have hnetwork:=wholeNetwork_vertex_edge_bound τ l hshape W.val
  have hrow:=schurPhysicalRow_card τ l
  unfold generatedComponentDeficit
  omega

 theorem schurSource_surviving_component_gap (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _=>0) W.val) :
    (q : ℤ)+1≤ generatedComponentDeficit τ l (fun _=>0) W.val:=by
  have hc:=schurSource_component_deficit_ge_copies_sub_roots τ l S C A D X W hshape hD
  have hg:=rootConstraintComponents_card_le_half τ l (fun _=>0) W.val hP
  omega

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `dimension_gain` -/

section

/-! # The true signed Schur source-label mass has the q-dimensional gain

An occupied numerical fiber supplies its actual proper source embeddings,
original pairing and distinct Gram columns. The genuine source gap then
bounds the exact signed label sum. Empty numerical fibers contribute zero.
No source-deficit or dimension-count premise is added.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport GramRankOne
variable {I : Type} [Fintype I]

noncomputable local instance schurSourceMassQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem sameRaw_source_component_gap_of_nonempty {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ) (P : RawPairing τ l (fun _=>0))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _=>0) P)
    (hn : Nonempty (SameRawLabels τ l (fun _=>0) P d m)) :
    (q : ℤ)+1≤ generatedComponentDeficit τ l (fun _=>0) P:=by
  obtain ⟨Y⟩:=hn
  exact schurSource_surviving_component_gap τ l Y.sourceRows Y.sourceCircles Y.walkRows
    Y.gramCircles Y.rootCircle Y.pairing hshape Y.gram_distinct q hcopies hP

 theorem sameRaw_source_normalized_mass_le_q {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ) (P : RawPairing τ l (fun _=>0))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _=>0) P) (a : Fin d) :
    |∑X : SameRawLabels τ l (fun _=>0) P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b)| *
      (d : ℝ)⁻¹^(2*((∑b : I,(τ b).squares)+(∑b : I,l b)+Fintype.card I))≤
        (γ/2)^(Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))*(d : ℝ)^(-(q : ℤ)):=by
  have hγ : 0≤γ/2:=by rw [←hcal];positivity
  have hd1 : (1 : ℝ)≤ d:=by exact_mod_cast hd
  by_cases hn : Nonempty (SameRawLabels τ l (fun _=>0) P d m)
  · have hδ:=sameRaw_source_component_gap_of_nonempty τ l P hshape q hcopies hP hn
    have hm:=sameRaw_component_normalized_mass_le τ l (fun _=>0) P hd hcal hP a
    have hz : (d : ℝ)^(1-generatedComponentDeficit τ l (fun _=>0) P)≤(d : ℝ)^(-(q : ℤ)):=
      zpow_le_zpow_right₀ hd1 (by omega)
    exact hm.trans (mul_le_mul_of_nonneg_left hz (pow_nonneg hγ _))
  · let : IsEmpty (SameRawLabels τ l (fun _=>0) P d m):=not_nonempty_iff.mp hn
    simp only [Finset.univ_eq_empty,Finset.sum_empty,abs_zero,zero_mul]
    exact mul_nonneg (pow_nonneg hγ _) (zpow_nonneg (by positivity) _)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
