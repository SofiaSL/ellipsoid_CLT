import graph.offdiag.schur.row.constraint_network
import graph.cycle_ownership
import graph.three
import graph.offdiag.schur.gram.neighbor_transport

/-!
# Boundary angular pair

This module collects the following parts, each in its own section:

- `angular_ownership`: The original planar cycle owners and literal parent/descendant Gaussian slot pairs of a proper horizontal source.
- `angular_matching`: The genuine original-slot planar angular matching. Old source rows pair their actual two parent slots and their two descendant slots; free and output rows keep the literal incoming/outgoing endpoint c
- `angular_gram_pair`: The angular matching contains the literal two left Gaussian ports of every original Gram edge, including the first/output-row endpoint.
- `boundary_angular_pair`: The two original boundary H₁ colors form the literal outgoing angular pair at the last free-walk position, including walk length zero.
-/

/-! ## `angular_ownership` -/

section

/-! The original planar cycle owners and literal parent/descendant
Gaussian slot pairs of a proper horizontal source. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport BipartiteShape

 theorem properHorizontalShape_cycleOwnership_nonempty {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) : Nonempty (FramedShape.CycleOwnership τ) := by
  obtain ⟨j,hj,ts,_,rfl⟩:=hτ
  let ss:=List.ofFn (fun i=>SquareTree.expand (ts i))
  have hne : ss≠[] := by
    intro h
    have hl:=congrArg List.length h
    simp only [ss,List.length_ofFn,List.length_nil] at hl
    omega
  have he : SquareTree.chainFrame ss=FramedShape.chain (List.ofFn (fun i=>Cactus.encode (ts i))) := by
    simp only [SquareTree.chainFrame,SquareTree.encodeList_eq_map,ss,List.map_ofFn,Function.comp_def,SquareTree.encode_expand]
  rw [←he]
  exact ⟨SquareTree.chainCycleOwnership ss hne (fun t _=>SquareTree.cycleOwnership t)⟩

noncomputable def sourceAngularOwnership {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    FramedShape.CycleOwnership τ := Classical.choice (properHorizontalShape_cycleOwnership_nonempty hτ)

 theorem properHorizontalShape_parentPairs {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.toShape.ParentPairs := by
  obtain ⟨j,hj,ts,_,rfl⟩:=hτ
  apply FramedShape.chain_parentPairs
  · intro h
    have hl:=congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hl
    omega
  · intro σ hσ
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hσ
    exact Cactus.encode_parentPairs (ts i)
  · intro σ hσ
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hσ
    exact Cactus.encode_boundaryConnected (ts i)

noncomputable def sourceParentSlotsEquiv {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (q : Fin τ.squares) : Fin 2≃τ.toShape.ParentRowSlot q :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,card_parentRowSlot (properHorizontalShape_parentPairs hτ q)])

noncomputable def sourceDescendantSlotsEquiv {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (q : Fin τ.squares) : Fin 2≃τ.toShape.DescendantRowSlot q :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,card_descendantRowSlot (properHorizontalShape_parentPairs hτ q)]
    exact degreeFourRows_of_horizontalShape hτ q q.isLt)

 theorem sourceAngularOwner_parent {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (q : Fin τ.squares) :
    ∃p,p≠some q ∧ ∀u : τ.toShape.ParentRowSlot q,
      (sourceAngularOwnership hτ).owner u.val.1=p := by
  obtain ⟨p,hp,hr⟩:=(sourceAngularOwnership hτ).row q
  refine ⟨p,hp,?_⟩
  intro u
  have hi : τ.toShape.index q u.val.1≠0 := by have h:=u.val.2.isLt;omega
  simpa only [ite_eq_left u.property] using hr u.val.1 hi

 theorem sourceAngularOwner_descendant {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (q : Fin τ.squares) (u : τ.toShape.DescendantRowSlot q) :
    (sourceAngularOwnership hτ).owner u.val.1=some q := by
  obtain ⟨p,hp,hr⟩:=(sourceAngularOwnership hτ).row q
  have hi : τ.toShape.index q u.val.1≠0 := by have h:=u.val.2.isLt;omega
  have he:=hr u.val.1 hi
  change (sourceAngularOwnership hτ).owner u.val.1=
    (if τ.toShape.ExteriorVertex q (Sum.inr u.val.1) then p else some q) at he
  rw [ite_eq_right u.property] at he
  exact he

 theorem sourceAngularOwner_surjective {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    Function.Surjective (sourceAngularOwnership hτ).owner := by
  intro u
  cases u with
  | none => exact ⟨τ.toShape.left,(sourceAngularOwnership hτ).left_none⟩
  | some q =>
    let a:=sourceDescendantSlotsEquiv hτ q 0
    exact ⟨a.val.1,sourceAngularOwner_descendant hτ q a⟩
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `angular_matching` -/

section

/-! The genuine original-slot planar angular matching. Old source rows
pair their actual two parent slots and their two descendant slots; free
and output rows keep the literal incoming/outgoing endpoint charts. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport BipartiteShape
variable {I : Type*} [Fintype I]

private def twoEndpointSplit : Fin 2×Fin 2≃Fin 2⊕Fin 2 where
  toFun u := if u.1=0 then Sum.inl u.2 else Sum.inr u.2
  invFun u := match u with | Sum.inl v=>(0,v) | Sum.inr v=>(1,v)
  left_inv u := by rcases u with ⟨e,v⟩;fin_cases e <;> rfl
  right_inv u := by cases u <;> rfl

omit [Fintype I] in
noncomputable def sourceAngularEnumeration (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (q : Fin (τ b).squares) :
    Fin 2×Fin 2≃RowSlots τ l (fun _=>0) (Sum.inl ⟨b,q⟩) :=
  ((twoEndpointSplit.trans (Equiv.sumCongr (sourceParentSlotsEquiv (hshape b) q)
    (sourceDescendantSlotsEquiv (hshape b) q))).trans
    (Equiv.sumCompl (fun u : (τ b).toShape.RowSlot q=>(τ b).toShape.ExteriorVertex q (Sum.inr u.1)))).trans
    (sourceRowSlotsEquiv τ l (fun _=>0) b q)

 omit [Fintype I] in
 theorem sourceAngularEnumeration_parent (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (q : Fin (τ b).squares) (v : Fin 2) :
    (sourceAngularEnumeration τ l hshape b q (0,v)).val=
      sourceRawSlot τ l (fun _=>0) b q (sourceParentSlotsEquiv (hshape b) q v).val := rfl

 omit [Fintype I] in
 theorem sourceAngularEnumeration_descendant (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (q : Fin (τ b).squares) (v : Fin 2) :
    (sourceAngularEnumeration τ l hshape b q (1,v)).val=
      sourceRawSlot τ l (fun _=>0) b q (sourceDescendantSlotsEquiv (hshape b) q v).val := rfl

noncomputable def angularRowSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) :
    Fin 2×Fin 2≃RowSlots τ l (fun _=>0) r :=
  match r with
  | Sum.inl ⟨b,q⟩=>sourceAngularEnumeration τ l hshape b q
  | Sum.inr r=>rowEndpointSlotsEquiv τ l hshape (Sum.inr r)

omit [Fintype I] in
noncomputable def angularGlobalSlotEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (Σ _r : Row τ l,Fin 2×Fin 2)≃GlobalSlots (sectorDegree τ l (fun _=>0)) :=
  (Equiv.sigmaCongrRight (angularRowSlotsEquiv τ l hshape)).trans
    (Equiv.sigmaFiberEquiv (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l z.1))

 omit [Fintype I] in
 theorem angularGlobalSlotEquiv_row (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) (e v : Fin 2) :
    factorRow τ l (angularGlobalSlotEquiv τ l hshape ⟨r,(e,v)⟩).1=r :=
  (angularRowSlotsEquiv τ l hshape r (e,v)).property

private def angularFlip (τ : I→ FramedShape) (l : I→ℕ) :
    (Σ _r : Row τ l,Fin 2×Fin 2)→(Σ _r : Row τ l,Fin 2×Fin 2) :=
  fun u=>⟨u.1,(u.2.1,Equiv.swap (0 : Fin 2) 1 u.2.2)⟩

omit [Fintype I] in
private theorem angularFlip_involutive (τ : I→ FramedShape) (l : I→ℕ) :
    Function.Involutive (angularFlip τ l) := by
  rintro ⟨r,e,v⟩
  fin_cases v <;> rfl

private theorem flipFinTwo_ne (v : Fin 2) : Equiv.swap (0 : Fin 2) 1 v≠v := by
  fin_cases v <;> decide

omit [Fintype I] in
noncomputable def sourceAngularMate (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) : GlobalSlots (sectorDegree τ l (fun _=>0)) :=
  angularGlobalSlotEquiv τ l hshape (angularFlip τ l ((angularGlobalSlotEquiv τ l hshape).symm z))

 omit [Fintype I] in
 theorem sourceAngularMate_involutive (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Involutive (sourceAngularMate τ l hshape) := by
  intro z
  simp only [sourceAngularMate,Equiv.symm_apply_apply]
  rw [angularFlip_involutive τ l]
  exact (angularGlobalSlotEquiv τ l hshape).apply_symm_apply z

 omit [Fintype I] in
 theorem sourceAngularMate_ne (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    sourceAngularMate τ l hshape z≠z := by
  intro h
  have hh:=congrArg (angularGlobalSlotEquiv τ l hshape).symm h
  simp only [sourceAngularMate,Equiv.symm_apply_apply] at hh
  have hv:=congrArg (fun u : Σ r : Row τ l,Fin 2×Fin 2=>u.2.2) hh
  exact flipFinTwo_ne _ hv

noncomputable def sourceAngularMatching (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    ThreeMatching.Matching (GlobalSlots (sectorDegree τ l (fun _=>0))) :=
  ⟨(sourceAngularMate_involutive τ l hshape).toPerm (sourceAngularMate τ l hshape),
    sourceAngularMate_involutive τ l hshape,sourceAngularMate_ne τ l hshape⟩

 omit [Fintype I] in
 theorem sourceAngularMatching_chart (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) (e v : Fin 2) :
    (sourceAngularMatching τ l hshape).val (angularGlobalSlotEquiv τ l hshape ⟨r,(e,v)⟩)=
      angularGlobalSlotEquiv τ l hshape ⟨r,(e,Equiv.swap (0 : Fin 2) 1 v)⟩ := by
  change sourceAngularMate τ l hshape (angularGlobalSlotEquiv τ l hshape ⟨r,(e,v)⟩)=_
  simp only [sourceAngularMate,Equiv.symm_apply_apply,angularFlip]

 omit [Fintype I] in
 theorem sourceAngularMatching_row (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    factorRow τ l ((sourceAngularMatching τ l hshape).val z).1=factorRow τ l z.1 := by
  obtain ⟨⟨r,e,v⟩,rfl⟩:=(angularGlobalSlotEquiv τ l hshape).surjective z
  rw [sourceAngularMatching_chart,angularGlobalSlotEquiv_row,angularGlobalSlotEquiv_row]

 omit [Fintype I] in
 theorem sourceAngularMatching_walk_chart (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : VerticalRootPairGramWick.WalkRows l) (e v : Fin 2) :
    (sourceAngularMatching τ l hshape).val (rowEndpointSlot τ l hshape (Sum.inr r) e v)=
      rowEndpointSlot τ l hshape (Sum.inr r) e (Equiv.swap (0 : Fin 2) 1 v) :=
  sourceAngularMatching_chart τ l hshape (Sum.inr r) e v

 omit [Fintype I] in
 theorem sourceAngularMatching_walk_rev (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (q : Fin (l b+1)) (e v : Fin 2) :
    (sourceAngularMatching τ l hshape).val (rowEndpointSlot τ l hshape (Sum.inr ⟨b,q⟩) e v)=
      rowEndpointSlot τ l hshape (Sum.inr ⟨b,q⟩) e v.rev := by
  have h:=sourceAngularMatching_walk_chart τ l hshape ⟨b,q⟩ e v
  have he : Equiv.swap (0 : Fin 2) 1 v=v.rev := by fin_cases v <;> rfl
  simpa only [he] using h

 omit [Fintype I] in
 theorem sourceAngularMatching_constraintColor (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    slotConstraintColor τ l P ((sourceAngularMatching τ l hshape).val z)=slotConstraintColor τ l P z := by
  obtain ⟨⟨r,e,v⟩,rfl⟩:=(angularGlobalSlotEquiv τ l hshape).surjective z
  rw [sourceAngularMatching_chart]
  cases r with
  | inl r =>
    rcases r with ⟨b,q⟩
    exact (source_row_slot_color τ l P b q (sourceAngularEnumeration τ l hshape b q (e,Equiv.swap 0 1 v))).trans
      (source_row_slot_color τ l P b q (sourceAngularEnumeration τ l hshape b q (e,v))).symm
  | inr r =>
    exact (rowEndpointSlot_color τ l hshape P (Sum.inr r) e (Equiv.swap 0 1 v)).trans
      (rowEndpointSlot_color τ l hshape P (Sum.inr r) e v).symm
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `angular_gram_pair` -/

section

/-! The angular matching contains the literal two left Gaussian ports
of every original Gram edge, including the first/output-row endpoint. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem angularGramSlot_ext {τ : I→ FramedShape} {l : I→ℕ}
    (z w : GlobalSlots (sectorDegree τ l (fun _=>0))) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

 omit [Fintype I] in
 theorem gramCircleSlot_left_endpoint_chart (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (e : Fin (l b)) (u : Fin 2) :
    gramCircleSlot τ l (fun _=>0) b e u 0=
      rowEndpointSlot τ l hshape (Sum.inr ⟨b,e.castSucc⟩) 1 u := by
  by_cases hz : e.val=0
  · have hl : l b≠0 := by have h:=e.isLt;omega
    let e0 : Fin (l b):=⟨0,by have h:=e.isLt;omega⟩
    have he : e=e0:=Fin.ext hz
    rw [he]
    have hrow : e0.castSucc=(0 : Fin (l b+1)):=Fin.ext rfl
    rw [hrow]
    change gramCircleSlot τ l (fun _=>0) b e0 u 0=outputRowEndpointSlot τ l b 1 u
    apply angularGramSlot_ext
    · fin_cases u <;> simp [gramCircleSlot,outputRowEndpointSlot,outputNeighborFactor,hl,e0]
    · rfl
  · let q : Fin (l b):=⟨e.val-1,by have h:=e.isLt;omega⟩
    have hqe : q.val+1=e.val := by change e.val-1+1=e.val;omega
    have hq : q.val+1≠l b := by have h:=e.isLt;omega
    have hr : e.castSucc=q.succ := Fin.ext hqe.symm
    rw [hr]
    change gramCircleSlot τ l (fun _=>0) b e u 0=
      freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv ((1 : Fin 2),u))
    have hemax : e.val≠l b:=Nat.ne_of_lt e.isLt
    apply angularGramSlot_ext
    · fin_cases u <;>
        simp [gramCircleSlot,freeRowSlot,freeRowFactor,finProdFinEquiv,hqe,hemax]
    · rfl

 omit [Fintype I] in
 theorem sourceAngularMatching_gram_pair (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (e : Fin (l b)) :
    (sourceAngularMatching τ l hshape).val (gramCircleSlot τ l (fun _=>0) b e 0 0)=
      gramCircleSlot τ l (fun _=>0) b e 1 0 := by
  rw [gramCircleSlot_left_endpoint_chart τ l hshape,gramCircleSlot_left_endpoint_chart τ l hshape,
    sourceAngularMatching_walk_rev]
  rfl
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `boundary_angular_pair` -/

section

/-! The two original boundary H₁ colors form the literal outgoing
angular pair at the last free-walk position, including walk length zero. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

def sourceBoundarySlot (τ : I→ FramedShape) (l : I→ℕ) (b : I) (u : Fin 2) :
    GlobalSlots (sectorDegree τ l (fun _=>0)):=
  ⟨.inl ⟨b,.inl (.inr u)⟩,⟨0,by change 0<1;omega⟩⟩

omit [Fintype I] in
@[simp] theorem sourceBoundarySlot_circle (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (u : Fin 2) :
    factorCircle τ l (sourceBoundarySlot τ l b u).1=.inl ⟨b,sourceBoundaryCircle (τ b) u⟩:=rfl

omit [Fintype I] in
@[simp] theorem sourceBoundarySlot_row (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (u : Fin 2) :
    factorRow τ l (sourceBoundarySlot τ l b u).1=.inr ⟨b,Fin.last (l b)⟩:=rfl

 omit [Fintype I] in
 theorem sourceBoundarySlot_endpoint_chart (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (u : Fin 2) :
    sourceBoundarySlot τ l b u=
      rowEndpointSlot τ l hshape (Sum.inr ⟨b,Fin.last (l b)⟩) 1 u:=by
  by_cases hz : l b=0
  · have hr : Fin.last (l b)=(0 : Fin (l b+1)):=Fin.ext hz
    rw [hr]
    change sourceBoundarySlot τ l b u=outputRowEndpointSlot τ l b 1 u
    apply angularGramSlot_ext
    · simp only [sourceBoundarySlot,outputRowEndpointSlot,show (1 : Fin 2)≠0 by decide,
        ite_false,outputNeighborFactor,dite_eq_left hz]
    · rfl
  · let q : Fin (l b):=⟨l b-1,by omega⟩
    have hq : q.val+1=l b:=by dsimp [q];omega
    have hr : Fin.last (l b)=q.succ:=Fin.ext hq.symm
    rw [hr]
    change sourceBoundarySlot τ l b u=
      freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv ((1 : Fin 2),u))
    apply angularGramSlot_ext
    · fin_cases u <;>
        simp [sourceBoundarySlot,freeRowSlot,freeRowFactor,finProdFinEquiv,hq]
    · rfl

 omit [Fintype I] in
 theorem sourceAngularMatching_boundary_pair (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (u : Fin 2) :
    (sourceAngularMatching τ l hshape).val (sourceBoundarySlot τ l b u)=
      sourceBoundarySlot τ l b u.rev:=by
  rw [sourceBoundarySlot_endpoint_chart τ l hshape,
    sourceBoundarySlot_endpoint_chart τ l hshape,sourceAngularMatching_walk_rev]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
