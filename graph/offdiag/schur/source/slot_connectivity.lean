import graph.offdiag.schur.whole.network
import graph.offdiag.schur.uncut_row_label
import graph.wick.matching_edge_chart
import graph.offdiag.schur.uncut_h2_row_budget
import graph.offdiag.schur.normal.h2_factor_alignment
import graph.offdiag.schur.normal.source_pieces
import graph.vertical.initial.source.row_pruning

/-!
# Slot connectivity

This module collects the following parts, each in its own section:

- `endpoint_join`: The genuine source-row augmentation of the endpoint matching
- `h2_anomaly_budget`: One actual weighted budget for Schur source H₂ anomalies
- `row_incidence_deficit`: The real row/color incidence deficit pays half of ALL original source rows. This retains the exact occupied-color count in every original row class, including monochromatic classes and free sample sin
- `slot_connectivity`: Actual source-circle connectivity after joining original source rows
-/

/-! ## `endpoint_join` -/

section

/-! # The genuine source-row augmentation of the endpoint matching

Only original source rows may join their two endpoint pairs. The actual
slot label is the pair of its generated row class and its computed
constraint color. Every occupied row/color pair has an original slot, so
the augmented matching quotient has at least that many classes.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I]

noncomputable local instance schurSourceJoinQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

inductive SourceRowSlotStep (τ : I→ FramedShape) (l : I→ℕ) :
    GlobalSlots (sectorDegree τ l (fun _=>0))→ GlobalSlots (sectorDegree τ l (fun _=>0))→ Prop
  | source (b : I) (q : Fin (τ b).squares)
      (x y : GlobalSlots (sectorDegree τ l (fun _=>0)))
      (hx : factorRow τ l x.1=.inl ⟨b,q⟩) (hy : factorRow τ l y.1=.inl ⟨b,q⟩) :
      SourceRowSlotStep τ l x y

def sourceRowSlotSetoid (τ : I→ FramedShape) (l : I→ℕ) :
    Setoid (GlobalSlots (sectorDegree τ l (fun _=>0))):=
  Relation.EqvGen.setoid (SourceRowSlotStep τ l)

def schurSlotJointLabel (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    Quotient (rowSetoid τ l (fun _=>0) P)×ConstraintColor τ l P:=
  (Quotient.mk _ (factorRow τ l z.1),slotConstraintColor τ l P z)

 omit [Fintype I] in
 theorem sourceRowSlotSetoid_le_jointLabel (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) :
    sourceRowSlotSetoid τ l≤ Setoid.ker (schurSlotJointLabel τ l P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | source b q z w hx hy=>
    apply Prod.ext
    · exact congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) P)) (hx.trans hy.symm)
    · exact (source_row_slot_color τ l P b q ⟨x,hx⟩).trans
        (source_row_slot_color τ l P b q ⟨y,hy⟩).symm

 omit [Fintype I] in
 theorem rawSlotMatching_le_jointLabel (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) :
    matchingSetoid (rawSlotMatching τ l (fun _=>0) P)≤ Setoid.ker (schurSlotJointLabel τ l P):=by
  intro x y h
  rcases h with h|h
  · exact congrArg (schurSlotJointLabel τ l P) h
  · subst x
    exact Prod.ext (Quotient.sound (rowSetoid_mate τ l (fun _=>0) P y))
      (slotConstraintColor_mate τ l P y)

noncomputable def schurSourceAugmentedSetoid (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0))
    (T : Wick.Pairing (id : GlobalSlots (sectorDegree τ l (fun _=>0))→_)) :
    Setoid (GlobalSlots (sectorDegree τ l (fun _=>0))):=
  (matchingSetoid (rawSlotMatching τ l (fun _=>0) P) ⊔ matchingSetoid T) ⊔ sourceRowSlotSetoid τ l

 omit [Fintype I] in
 theorem schurSourceAugmentedSetoid_le_jointLabel (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0))
    (T : Wick.Pairing (id : GlobalSlots (sectorDegree τ l (fun _=>0))→_))
    (hTr : ∀z,factorRow τ l (T.val z).1=factorRow τ l z.1)
    (hTc : ∀z,slotConstraintColor τ l P (T.val z)=slotConstraintColor τ l P z) :
    schurSourceAugmentedSetoid τ l P T≤ Setoid.ker (schurSlotJointLabel τ l P):=by
  apply sup_le
  · apply sup_le (rawSlotMatching_le_jointLabel τ l P)
    intro x y h
    rcases h with h|h
    · exact congrArg (schurSlotJointLabel τ l P) h
    · subst x
      exact Prod.ext (congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) P)) (hTr y)) (hTc y)
  · exact sourceRowSlotSetoid_le_jointLabel τ l P

 theorem wholeNetworkEdge_ext (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (a b : WholeNetworkEdge τ l hshape P) (hr : a.1=b.1) (hc : a.2.val=b.2.val) : a=b:=by
  rcases a with ⟨R,a⟩
  rcases b with ⟨S,b⟩
  dsimp only at hr hc
  cases hr
  have hh : a=b:=Subtype.ext hc
  cases hh
  rfl

 theorem wholeNetworkEdge_exists_slot (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (a : WholeNetworkEdge τ l hshape P) :
    ∃z : GlobalSlots (sectorDegree τ l (fun _=>0)),
      schurSlotJointLabel τ l P z=(a.1,a.2.val):=by
  obtain ⟨u,_,hu⟩:=Finset.mem_image.mp a.2.property
  let z:=rowEndpointSlot τ l hshape u.1.val u.2 0
  refine ⟨z,Prod.ext ?_ ?_⟩
  · exact (congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) P))
      (rowEndpointSlot_row τ l hshape u.1.val u.2 0)).trans u.1.property
  · change rowClassEndpointColor τ l hshape P a.1 u=a.2.val at hu
    exact (rowEndpointSlot_color τ l hshape P u.1.val u.2 0).trans hu

noncomputable def wholeNetworkEdgeSlot (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (a : WholeNetworkEdge τ l hshape P) : GlobalSlots (sectorDegree τ l (fun _=>0)):=
  Classical.choose (wholeNetworkEdge_exists_slot τ l hshape P a)

 theorem wholeNetworkEdgeSlot_label (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (a : WholeNetworkEdge τ l hshape P) :
    schurSlotJointLabel τ l P (wholeNetworkEdgeSlot τ l hshape P a)=(a.1,a.2.val):=
  Classical.choose_spec (wholeNetworkEdge_exists_slot τ l hshape P a)

 theorem wholeNetwork_edges_le_sourceAugmented_classes (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (T : Wick.Pairing (id : GlobalSlots (sectorDegree τ l (fun _=>0))→_))
    (hTr : ∀z,factorRow τ l (T.val z).1=factorRow τ l z.1)
    (hTc : ∀z,slotConstraintColor τ l P (T.val z)=slotConstraintColor τ l P z) :
    Nat.card (WholeNetworkEdge τ l hshape P)≤
      Nat.card (Quotient (schurSourceAugmentedSetoid τ l P T)):=by
  let f : WholeNetworkEdge τ l hshape P→ Quotient (schurSourceAugmentedSetoid τ l P T):=
    fun a=>Quotient.mk _ (wholeNetworkEdgeSlot τ l hshape P a)
  apply Nat.card_le_card_of_injective f
  intro a b hab
  have h:=(schurSourceAugmentedSetoid_le_jointLabel τ l P T hTr hTc) (Quotient.exact hab)
  change schurSlotJointLabel τ l P (wholeNetworkEdgeSlot τ l hshape P a)=
    schurSlotJointLabel τ l P (wholeNetworkEdgeSlot τ l hshape P b) at h
  rw [wholeNetworkEdgeSlot_label,wholeNetworkEdgeSlot_label] at h
  exact wholeNetworkEdge_ext τ l hshape P a b (congrArg Prod.fst h) (congrArg Prod.snd h)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `h2_anomaly_budget` -/

section

/-! # One actual weighted budget for Schur source H₂ anomalies

An incidence is exceptional when its original circle class has a real
row cut, or its genuine row fiber is not normal. The cut-circle charge
and correlated full-three-row compensation use disjoint circle classes.
All remaining row fibers pay by twice their actual continuation excess.
The result is exactly 2*rowCost+circleCost, with no constant per copy,
independent receiver word or desired source-deficit premise.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurH2AnomalyBudgetQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def sourceH2Anomalies (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) : Finset (SourceH2Incidence τ):=
  Finset.univ.filter (fun a=>
    CircleClassHasRowCut τ l P (Quotient.mk (circleSetoid τ l (fun _=>0) P) (sourceH2IncidenceCircle τ l a)) ∨
    (quotientPhysicalSupport (rowSetoid τ l (fun _=>0) P)
      (Quotient.mk (rowSetoid τ l (fun _=>0) P) (sourceH2IncidenceRow τ l a))).card≠2)

 theorem sourceH2Anomalies_card_le_weightedContinuation {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (sourceH2Anomalies τ l W.val).card≤
      2*quotientContinuationCost (rowSetoid τ l (fun _=>0) W.val)+
        quotientContinuationCost (circleSetoid τ l (fun _=>0) W.val):=by
  classical
  let T : Finset (SourceH2Incidence τ):=Finset.univ.filter (fun a=>
    CircleClassHasRowCut τ l W.val
      (Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceCircle τ l a)))
  have hsplit : sourceH2Anomalies τ l W.val=T∪uncutAbnormalRowSourceH2 τ l W.val:=by
    ext a
    simp only [sourceH2Anomalies,T,uncutAbnormalRowSourceH2,Finset.mem_filter,
      Finset.mem_univ,true_and,Finset.mem_union]
    tauto
  have hdis : Disjoint T (uncutAbnormalRowSourceH2 τ l W.val):=by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2.1 ((Finset.mem_filter.mp ha).2)
  let f : T→ cutSourceH2Circles τ l W.val:=fun a=>
    ⟨sourceH2IncidenceCircle τ l a.val,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,⟨a.val.2.val.1,a.val.2.property⟩,(Finset.mem_filter.mp a.property).2⟩⟩
  have hf : Function.Injective f:=by
    intro a b he
    exact Subtype.ext (sourceH2IncidenceCircle_injective τ l hshape (congrArg Subtype.val he))
  have hcut : T.card≤(cutSourceH2Circles τ l W.val).card:=by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hf
  have hrow:=uncutAbnormalRowSourceH2_card_le_rowCost_add_three τ l S C A D X W hshape
  have hc:=cutSourceH2_add_fullThreeRows_le_circleContinuation τ l S C A D X W hshape
  rw [hsplit,Finset.card_union_of_disjoint hdis]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `row_incidence_deficit` -/

section

/-! The real row/color incidence deficit pays half of ALL original source
rows. This retains the exact occupied-color count in every original row
class, including monochromatic classes and free sample singletons. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph
namespace FiniteIncidence
variable {V E : Type*} [Fintype V] [Fintype E]
 theorem branchCost_add_twice_vertices_of_min_degree_two (left right : E→ V)
    (hmin : ∀v,2 ≤ incidenceDegree left right v) :
    incidenceBranchCost left right+2*Nat.card V=2*Nat.card E := by
  have hl : leafVertices left right=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v h
    have hh:=(Finset.mem_filter.mp h).2
    have hm:=hmin v
    omega
  have hi : isolatedVertices left right=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v h
    have hh:=(Finset.mem_filter.mp h).2
    have hm:=hmin v
    omega
  have h:=incidenceDegree_ledger left right
  simpa only [hl,hi,Finset.card_empty,mul_zero,add_zero] using h
end FiniteIncidence
namespace CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport FiniteIncidence
variable {I : Type*} [Fintype I]
noncomputable local instance schurRowDeficitQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem properHorizontalShape_squares_ge_two {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    2 ≤ τ.squares := by
  obtain ⟨j,hj,ts,_,rfl⟩:=hτ
  have hs : j ≤ ∑i : Fin j,(ts i).cost := by
    calc
      j=∑_i : Fin j,1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _=>Nat.succ_le_of_lt (ts i).cost_pos)
  simpa only [FramedShape.chain_squares,List.map_ofFn,List.sum_ofFn,
    FramedShape.toShape_squares,Cactus.encode_squares,Function.comp_def] using hj.trans hs

 theorem properSourceRows_card_ge_twice_copies (τ : I→ FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : 2*Fintype.card I ≤ Nat.card (VerticalRootPairGramWick.SourceRows τ) := by
  have h:=Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset I))=>
    properHorizontalShape_squares_ge_two (hshape b))
  simpa only [VerticalRootPairGramWick.SourceRows,Nat.card_sigma,Nat.card_fin,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_comm,Nat.cast_id] using h

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
include S C A D X W hshape hD

 theorem rowClassNetwork_min_degree_two (R : Quotient (rowSetoid τ l (fun _=>0) W.val))
    (v : rowClassConstraintColors τ l hshape W.val R) :
    2 ≤ incidenceDegree (rowClassNetworkEndpoint τ l hshape W.val R 0)
      (rowClassNetworkEndpoint τ l hshape W.val R 1) v := by
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp v.property
  have hn:=rowClassEndpointColor_fiber_card_ge_two τ l S C A D X W hshape hD R a
  have he:=congrArg (fun c : ConstraintColor τ l W.val=>
    Nat.card {b : RowClassPhysicalRows τ l W.val R×Fin 2 //
      rowClassEndpointColor τ l hshape W.val R b=c}) ha
  exact (hn.trans_eq he).trans_eq
    (rowClassNetwork_degree_eq_endpoint_fiber τ l hshape W.val R v).symm

 theorem rowClassNetwork_exact_branch (R : Quotient (rowSetoid τ l (fun _=>0) W.val)) :
    incidenceBranchCost (rowClassNetworkEndpoint τ l hshape W.val R 0)
      (rowClassNetworkEndpoint τ l hshape W.val R 1)+
      2*(rowClassConstraintColors τ l hshape W.val R).card=
        2*Nat.card (RowClassPhysicalRows τ l W.val R) := by
  have h:=branchCost_add_twice_vertices_of_min_degree_two
    (rowClassNetworkEndpoint τ l hshape W.val R 0) (rowClassNetworkEndpoint τ l hshape W.val R 1)
    (rowClassNetwork_min_degree_two τ l S C A D X W hshape hD R)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

 theorem rowClassSourceRows_card_le_physical (R : Quotient (rowSetoid τ l (fun _=>0) W.val)) :
    (rowClassSourceRows τ l W.val R).card ≤ Nat.card (RowClassPhysicalRows τ l W.val R) := by
  let f : rowClassSourceRows τ l W.val R→ RowClassPhysicalRows τ l W.val R:=fun q=>
    ⟨Sum.inl q.val,(Finset.mem_filter.mp q.property).2⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hf

 theorem rowClassSourceRows_nonempty_physical_card_ge_two
    (R : Quotient (rowSetoid τ l (fun _=>0) W.val))
    (hn : (rowClassSourceRows τ l W.val R).Nonempty) :
    2 ≤ Nat.card (RowClassPhysicalRows τ l W.val R) := by
  obtain ⟨q,hq⟩:=hn
  have hqR:=(Finset.mem_filter.mp hq).2
  let z:=rowEndpointSlot τ l hshape (Sum.inl q) 0 0
  have hz : factorRow τ l z.1=Sum.inl q:=rowEndpointSlot_row τ l hshape (Sum.inl q) 0 0
  let a : RowClassPhysicalRows τ l W.val R:=⟨Sum.inl q,hqR⟩
  let b : RowClassPhysicalRows τ l W.val R:=⟨factorRow τ l (W.val.val z).1,
    (Quotient.sound (rowSetoid_mate τ l (fun _=>0) W.val z)).trans
      ((congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) W.val)) hz).trans hqR)⟩
  have hab : a≠b := by
    intro h
    exact sourceRowSlot_mate_row_ne τ l S C A D X W q.1 q.2 z hz
      (congrArg Subtype.val h).symm
  have hh:=Fintype.one_lt_card_iff.mpr ⟨a,b,hab⟩
  rw [←Nat.card_eq_fintype_card] at hh
  omega

 theorem rowClass_source_incidence_deficit (R : Quotient (rowSetoid τ l (fun _=>0) W.val)) :
    (rowClassSourceRows τ l W.val R).card+2*(rowClassConstraintColors τ l hshape W.val R).card ≤ 
      2*Nat.card (RowClassPhysicalRows τ l W.val R) := by
  have he:=rowClassNetwork_exact_branch τ l S C A D X W hshape hD R
  by_cases hv : 2 ≤ (rowClassConstraintColors τ l hshape W.val R).card
  · have hv' : 2 ≤ Nat.card (rowClassConstraintColors τ l hshape W.val R) := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hv
    have hl:=(rowClassSourceRows_le_network_loops τ l hshape W.val R).trans
      (loopEdges_card_le_branchCost_of_connected _ _ (rowClassNetwork_connected τ l hshape W.val R) hv')
    omega
  · by_cases hs : (rowClassSourceRows τ l W.val R).Nonempty
    · have hmin:=rowClassSourceRows_nonempty_physical_card_ge_two τ l S C A D X W hshape hD R hs
      have hle:=rowClassSourceRows_card_le_physical τ l S C A D X W hshape hD R
      omega
    · have hc : (rowClassSourceRows τ l W.val R).card=0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs)
      omega

noncomputable def rowColorIncidenceCount (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) : ℕ :=
  ∑R : Quotient (rowSetoid τ l (fun _=>0) P),(rowClassConstraintColors τ l hshape P R).card

 theorem source_row_incidence_deficit :
    Nat.card (VerticalRootPairGramWick.SourceRows τ)+2*rowColorIncidenceCount τ l hshape W.val ≤ 2*Nat.card (Row τ l) := by
  have hs : (∑R : Quotient (rowSetoid τ l (fun _=>0) W.val),
      (rowClassSourceRows τ l W.val R).card)=Nat.card (VerticalRootPairGramWick.SourceRows τ) := by
    have h:=Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (VerticalRootPairGramWick.SourceRows τ))
      (Finset.univ : Finset (Quotient (rowSetoid τ l (fun _=>0) W.val)))
      (fun q=>Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (Sum.inl q))
    simpa only [rowClassSourceRows,Finset.mem_univ,Finset.filter_true,Finset.card_univ,
      Nat.card_eq_fintype_card] using h
  have hr : (∑R : Quotient (rowSetoid τ l (fun _=>0) W.val),
      Nat.card (RowClassPhysicalRows τ l W.val R))=Nat.card (Row τ l) := by
    simpa only [RowClassPhysicalRows,Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (Quotient.mk (rowSetoid τ l (fun _=>0) W.val)))
  have h:=Finset.sum_le_sum (fun R (_ : R∈(Finset.univ : Finset
    (Quotient (rowSetoid τ l (fun _=>0) W.val))))=>
      rowClass_source_incidence_deficit τ l S C A D X W hshape hD R)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hs,hr] at h
  exact h

 theorem rowColorIncidenceCount_add_copies_le_physical_rows :
    rowColorIncidenceCount τ l hshape W.val+Fintype.card I ≤ Nat.card (Row τ l) := by
  have h:=source_row_incidence_deficit τ l S C A D X W hshape hD
  have hs:=properSourceRows_card_ge_twice_copies τ hshape
  omega
end Actual
end CompressedLiftGram.SchurSourcePhysical
end EllipsoidFitting.Graph

end

/-! ## `slot_connectivity` -/

section

/-! # Actual source-circle connectivity after joining original source rows

An arbitrary original-slot equivalence which joins physical-circle ports
and all slots of each source row joins all source circles of one proper
copy. This follows from the genuine horizontal-source incidence paths.
No global quotient or contour equality is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick
variable {I : Type*} [Fintype I]

 omit [Fintype I] in
 theorem schurPhysicalCircle_has_slot (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (c : Circle τ l) :
    ∃z : GlobalSlots (sectorDegree τ l (fun _=>0)),factorCircle τ l z.1=c:=by
  obtain ⟨x,_,_,_⟩:=(Nat.card_eq_two_iff).mp (physicalCircleFiber_card_two τ l hshape c)
  exact ⟨x.val,x.property⟩

noncomputable def schurPhysicalCircleSlot (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (c : Circle τ l) :
    GlobalSlots (sectorDegree τ l (fun _=>0)):=
  Classical.choose (schurPhysicalCircle_has_slot τ l hshape c)

 omit [Fintype I] in
 theorem schurPhysicalCircleSlot_circle (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (c : Circle τ l) :
    factorCircle τ l (schurPhysicalCircleSlot τ l hshape c).1=c:=
  Classical.choose_spec (schurPhysicalCircle_has_slot τ l hshape c)

section SourceConnected
variable (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
  (K : Setoid (GlobalSlots (sectorDegree τ l (fun _=>0))))
  (hC : Setoid.ker (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorCircle τ l z.1)≤ K)
  (hS : sourceRowSlotSetoid τ l≤ K)

noncomputable def schurPhysicalCircleClass (c : Circle τ l) : Quotient K:=
  Quotient.mk K (schurPhysicalCircleSlot τ l hshape c)

 include hC in
 omit [Fintype I] in
 theorem schurPhysicalCircleClass_slot (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    schurPhysicalCircleClass τ l hshape K (factorCircle τ l z.1)=Quotient.mk K z:=by
  apply Quotient.sound
  exact hC (schurPhysicalCircleSlot_circle τ l hshape (factorCircle τ l z.1))

noncomputable def schurSourceVertexClass (b : I) : (τ b).toShape.Vertex→ Quotient K
  | .inl q=>Quotient.mk K (rowEndpointSlot τ l hshape (.inl ⟨b,q⟩) 0 0)
  | .inr c=>schurPhysicalCircleClass τ l hshape K (.inl ⟨b,c⟩)

 include hC hS in
 omit [Fintype I] in
 theorem schurSourceVertexClass_incident (b : I) (q : Fin (τ b).squares)
    (c : Fin ((τ b).interior+2)) (hc : 0<(τ b).edge q c) :
    schurSourceVertexClass τ l hshape K b (.inl q)=
      schurSourceVertexClass τ l hshape K b (.inr c):=by
  let z:=sourceRawSlot τ l (fun _=>0) b q ⟨c,⟨0,hc⟩⟩
  have hzrow : factorRow τ l z.1=.inl ⟨b,q⟩:=rfl
  have hzcircle : factorCircle τ l z.1=.inl ⟨b,c⟩:=rfl
  have hs : K.r (rowEndpointSlot τ l hshape (.inl ⟨b,q⟩) 0 0) z:=
    hS (Relation.EqvGen.rel _ _ (SourceRowSlotStep.source b q _ _
      (rowEndpointSlot_row τ l hshape (.inl ⟨b,q⟩) 0 0) hzrow))
  change Quotient.mk K (rowEndpointSlot τ l hshape (.inl ⟨b,q⟩) 0 0)=
    schurPhysicalCircleClass τ l hshape K (.inl ⟨b,c⟩)
  exact (Quotient.sound hs).trans (by
    simpa only [hzcircle] using (schurPhysicalCircleClass_slot τ l hshape K hC z).symm)

 include hC hS in
 omit [Fintype I] in
 theorem schurSourceVertexClass_adjacent (b : I) (x y : (τ b).toShape.Vertex)
    (hxy : (τ b).toShape.Adjacent x y) :
    schurSourceVertexClass τ l hshape K b x=schurSourceVertexClass τ l hshape K b y:=by
  cases x with
  | inl q=>cases y with
    | inl r=>exact hxy.elim
    | inr c=>exact schurSourceVertexClass_incident τ l hshape K hC hS b q c (Nat.pos_of_ne_zero hxy)
  | inr c=>cases y with
    | inr d=>exact hxy.elim
    | inl q=>exact (schurSourceVertexClass_incident τ l hshape K hC hS b q c (Nat.pos_of_ne_zero hxy)).symm

 include hC hS in
 omit [Fintype I] in
 theorem schurSourceVertexClass_constant (b : I) (x y : (τ b).toShape.Vertex) :
    schurSourceVertexClass τ l hshape K b x=schurSourceVertexClass τ l hshape K b y:=by
  have hr (z : (τ b).toShape.Vertex)
      (hz : Relation.ReflTransGen (τ b).toShape.Adjacent (.inr (τ b).toShape.left) z) :
      schurSourceVertexClass τ l hshape K b (.inr (τ b).toShape.left)=
        schurSourceVertexClass τ l hshape K b z:=by
    induction hz with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (schurSourceVertexClass_adjacent τ l hshape K hC hS b _ _ h)
  exact (hr x (horizontal_source_connected (hshape b) x)).symm.trans
    (hr y (horizontal_source_connected (hshape b) y))

 include hC hS in
 omit [Fintype I] in
 theorem schurPhysicalCircleClass_source (b : I) (c d : Fin ((τ b).interior+2)) :
    schurPhysicalCircleClass τ l hshape K (.inl ⟨b,c⟩)=
      schurPhysicalCircleClass τ l hshape K (.inl ⟨b,d⟩):=
  schurSourceVertexClass_constant τ l hshape K hC hS b (.inr c) (.inr d)

end SourceConnected
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
