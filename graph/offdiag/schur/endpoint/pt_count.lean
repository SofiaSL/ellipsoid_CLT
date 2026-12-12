import graph.offdiag.schur.row.constraint_network
import graph.offdiag.schur.uncut_row_label
import graph.two.slot_row_mate_recovery

/-!
# Pt count

This module collects the following parts, each in its own section:

- `mate_exclusion`: Genuine original mates leave every Schur endpoint address
- `pt_count`: Actual endpoint and Wick matchings have no common mate
-/

/-! ## `mate_exclusion` -/

section

/-! # Genuine original mates leave every Schur endpoint address

Source mates leave the entire old row. The output H₂ endpoint is one
original Hermite color. Every H₁ endpoint consists of two genuine source
or Gram coordinates which are distinct in the actual numerical word.
Consequently no original matching edge stays within a two-port address.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I] {d m : ℕ}

 omit [Fintype I] in
 theorem freeRowEndpointFactor_coordinate_injective
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (hD : ∀b e,(D b e).1≠(D b e).2)
    (b : I) (q : Fin (l b)) (e : Fin 2) : Function.Injective
      (fun j : Fin 2=>
        (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
          (fun b=>A b 0) (fun b=>(0,X b))
          (freeRowFactor τ l b q (finProdFinEquiv (e,j)))).2):=by
  intro j k h
  fin_cases e
  · fin_cases j <;> fin_cases k
    · rfl
    · exfalso
      apply hD b q
      simpa [freeRowFactor,finProdFinEquiv,VerticalDiagonalMixedRootWick.coordinate,
        schurSourceProductCoordinate,schurSourceCoordinate,gramTraceCoordinate,
        VerticalRootPairGramWick.pathLabels] using h
    · exfalso
      apply hD b q
      simpa [freeRowFactor,finProdFinEquiv,VerticalDiagonalMixedRootWick.coordinate,
        schurSourceProductCoordinate,schurSourceCoordinate,gramTraceCoordinate,
        VerticalRootPairGramWick.pathLabels] using h.symm
    · rfl
  · by_cases hq : q.val+1=l b
    · have hc : C b ⟨j.val,by have hj:=j.isLt;omega⟩=
          C b ⟨k.val,by have hk:=k.isLt;omega⟩:=by
        fin_cases j <;> fin_cases k <;>
          simpa [freeRowFactor,hq,finProdFinEquiv,VerticalDiagonalMixedRootWick.coordinate,
            schurSourceProductCoordinate,schurSourceCoordinate] using h
      exact Fin.ext (congrArg (fun c : Fin ((τ b).interior+2)=>c.val) ((C b).injective hc))
    · let t : Fin (l b):=⟨q.val+1,by have hq':=q.isLt;omega⟩
      fin_cases j <;> fin_cases k
      · rfl
      · exfalso
        apply hD b t
        simpa [t,freeRowFactor,hq,finProdFinEquiv,VerticalDiagonalMixedRootWick.coordinate,
          schurSourceProductCoordinate,schurSourceCoordinate,gramTraceCoordinate,
          VerticalRootPairGramWick.pathLabels] using h
      · exfalso
        apply hD b t
        simpa [t,freeRowFactor,hq,finProdFinEquiv,VerticalDiagonalMixedRootWick.coordinate,
          schurSourceProductCoordinate,schurSourceCoordinate,gramTraceCoordinate,
          VerticalRootPairGramWick.pathLabels] using h.symm
      · rfl

 omit [Fintype I] in
 theorem rowEndpointSlot_mate_ne_same_endpoint
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
    (r : Row τ l) (e j k : Fin 2) :
    W.val.val (rowEndpointSlot τ l hshape r e j)≠rowEndpointSlot τ l hshape r e k:=by
  intro he
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    let z:=rowEndpointSlotsEquiv τ l hshape (.inl ⟨b,q⟩) (e,j)
    obtain ⟨u,hu⟩:=sourceRawSlot_covers τ l (fun _=>0) b q z
    change sourceRawSlot τ l (fun _=>0) b q u=rowEndpointSlot τ l hshape (.inl ⟨b,q⟩) e j at hu
    have hn:=source_slot_mate_row_ne τ l S C A D (fun b=>(0,X b)) W b q u
    apply hn
    change factorRow τ l (W.val.val (sourceRawSlot τ l (fun _=>0) b q u)).1=_
    rw [hu,he,rowEndpointSlot_row]
  | inr r=>
    rcases r with ⟨b,q⟩
    induction q using Fin.cases with
    | zero=>
      change W.val.val (outputRowEndpointSlot τ l b e j)=outputRowEndpointSlot τ l b e k at he
      fin_cases e
      · change W.val.val (outputRowEndpointSlot τ l b 0 j)=outputRowEndpointSlot τ l b 0 k at he
        have hf:=congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>z.1) he
        change (W.val.val (outputRowEndpointSlot τ l b 0 j)).1=.inr b at hf
        exact W.val.property.2 (outputRowEndpointSlot τ l b 0 j) hf
      · change W.val.val (outputRowEndpointSlot τ l b 1 j)=outputRowEndpointSlot τ l b 1 k at he
        have hc:=congrArg Prod.snd (W.property (outputRowEndpointSlot τ l b 1 j))
        rw [he] at hc
        have hkj : k=j:=outputNeighborFactor_coordinate_injective τ l S C A D
          (fun b=>(0,X b)) hD b hc
        subst k
        exact W.val.property.2 (outputRowEndpointSlot τ l b 1 j) (congrArg Sigma.fst he)
    | succ q=>
      change W.val.val (freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,j)))=
        freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,k)) at he
      have hc:=congrArg Prod.snd (W.property (freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,j))))
      rw [he] at hc
      have hkj : k=j:=freeRowEndpointFactor_coordinate_injective τ l S C A D X hD b q e hc
      subst k
      exact W.val.property.2 (freeRowSlot τ l (fun _=>0) b q (finProdFinEquiv (e,j)))
        (congrArg Sigma.fst he)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `pt_count` -/

section

/-! # Actual endpoint and Wick matchings have no common mate

Source transitions stay in their actual original row, where a proper
source Wick mate is excluded. Walk transitions use the literal two-port
endpoint swap, where genuine coordinate distinctness excludes a mate.
The real four-slot row chart then bounds PT classes by physical rows.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I]

 theorem schurOriginalSlots_card (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (GlobalSlots (sectorDegree τ l (fun _=>0)))=4*Nat.card (Row τ l):=by
  have hcard (r : Row τ l) : Nat.card (RowSlots τ l (fun _=>0) r)=4:=by
    have h:=Nat.card_congr (rowEndpointSlotsEquiv τ l hshape r)
    simpa only [Nat.card_prod,Nat.card_fin] using h.symm
  have hs:=Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l z.1))
  rw [Nat.card_sigma] at hs
  calc
    _=(∑r : Row τ l,Nat.card (RowSlots τ l (fun _=>0) r)):=hs.symm
    _=∑_r : Row τ l,4:=Finset.sum_congr rfl (fun r _=>hcard r)
    _=4*Nat.card (Row τ l):=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ←Nat.card_eq_fintype_card,Nat.mul_comm,Nat.cast_id]

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
  (T : Wick.Pairing (id : GlobalSlots (sectorDegree τ l (fun _=>0))→_))
  (hTr : ∀z,factorRow τ l (T.val z).1=factorRow τ l z.1)
  (hTw : ∀(b : I)(q : Fin (l b+1))(e j : Fin 2),
    T.val (rowEndpointSlot τ l hshape (.inr ⟨b,q⟩) e j)=
      rowEndpointSlot τ l hshape (.inr ⟨b,q⟩) e j.rev)

include S C A D X W hshape hD hTr hTw
 omit [Fintype I] in
 theorem schurEndpoint_no_common_mate (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    W.val.val z≠T.val z:=by
  intro he
  cases hr : factorRow τ l z.1 with
  | inl r=>
    rcases r with ⟨b,q⟩
    obtain ⟨u,hu⟩:=sourceRawSlot_covers τ l (fun _=>0) b q ⟨z,hr⟩
    change sourceRawSlot τ l (fun _=>0) b q u=z at hu
    have hn:=source_slot_mate_row_ne τ l S C A D (fun b=>(0,X b)) W b q u
    change factorRow τ l (W.val.val (sourceRawSlot τ l (fun _=>0) b q u)).1≠.inl ⟨b,q⟩ at hn
    rw [hu] at hn
    exact hn ((congrArg (fun x : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l x.1) he).trans
      ((hTr z).trans hr))
  | inr r=>
    rcases r with ⟨b,q⟩
    obtain ⟨⟨e,j⟩,hz⟩:=rowEndpointSlot_covers τ l hshape z
    rw [hr] at hz
    have hTz : T.val z=rowEndpointSlot τ l hshape (.inr ⟨b,q⟩) e j.rev:=by
      rw [←hz]
      exact hTw b q e j
    have hW : W.val.val (rowEndpointSlot τ l hshape (.inr ⟨b,q⟩) e j)=
        rowEndpointSlot τ l hshape (.inr ⟨b,q⟩) e j.rev:=by
      rw [hz]
      exact he.trans hTz
    exact rowEndpointSlot_mate_ne_same_endpoint τ l S C A D X W hshape hD
      (.inr ⟨b,q⟩) e j j.rev hW

 theorem schurPT_classes_le_physicalRows :
    Nat.card (Quotient (matchingSetoid (rawSlotMatching τ l (fun _=>0) W.val) ⊔ matchingSetoid T))≤
      Nat.card (Row τ l):=by
  have h:=four_mul_matching_join_classes_le_slots (rawSlotMatching τ l (fun _=>0) W.val) T
    (schurEndpoint_no_common_mate τ l S C A D X W hshape hD T hTr hTw)
  rw [schurOriginalSlots_card τ l hshape] at h
  omega

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
