import graph.vertical.root.pair.angular.faces
import graph.vertical.root.pair.exact_cut_mark_ledger
import graph.vertical.root.pair.normal.free_row_backward
import graph.vertical.root.pair.root_internal_mate_exclusion
import graph.two.slot_row_mate_recovery
import graph.vertical.root.pair.row.join_jacket
import graph.vertical.root.pair.actual.run_payload

/-!
# Dimension gap

This module collects the following parts, each in its own section:

- `no_common_mate`: Every literal angular pair forbids an original Wick mate
- `dimension_gap`: The original cactus angular faces and actual row-join Euler inequality force the full half-copy dimension gap after the literal chronological trace joins. Occupied numerical fibers supply their genuin
-/

/-! ## `no_common_mate` -/

section

/-! # Every literal angular pair forbids an original Wick mate

Source pairs use actual source injection or the original same-factor
Hermite exclusion. Incoming and outgoing pairs retain their true unequal
coordinate ports. The anchored source-boundary pair has distinct original
C2/C3 labels, while each active mark stays inside its H₂ factor. Therefore
all PT components contain at least four original slots.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairAngular
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges
variable {B : Type} [Fintype B]
universe noMateU noMateV

private theorem angularNoMate_mpr_heq {A D : Sort noMateU} (h : A=D) (x : D) : HEq (Eq.mpr h x) x:=by
  cases h
  rfl

private theorem angularNoMate_transport {A C : Type noMateU} {D : Type noMateV} (hA : A=C)
    (E : A×Fin 2≃D) (F : C×Fin 2≃D) (hE : HEq E F)
    (p : D→ D→ Prop) (g : Fin 2→ Fin 2)
    (h : ∀a u,p (F (a,u)) (F (a,g u))) : ∀a u,p (E (a,u)) (E (a,g u)):=by
  cases hA
  have he : E=F:=eq_of_heq hE
  subst F
  exact h

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (hij : ∀b,i b≠j b) (hD : ∀b e,(D b e).1≠(D b e).2)

include hij hD in
omit [Fintype B] in
private theorem incoming_ne (b : B) (u : Fin 2) :
    W.val.val (lastIncomingSlot τ k l b u)≠lastIncomingSlot τ k l b (Equiv.swap 0 1 u) := by
  intro hm
  have hc:=congrArg Prod.snd (W.property (lastIncomingSlot τ k l b u))
  rw [hm] at hc
  have he:=lastIncomingSlot_coordinate_injective τ k l S C A D i j b (hij b) (hD b) hc
  fin_cases u <;> norm_num at he

omit [Fintype B] in
private theorem boundary_ne (b : B) (u : Fin 2) :
    W.val.val (NormalMarkedGram.boundaryRootSlot τ k l b u)≠
      NormalMarkedGram.boundaryRootSlot τ k l b (Equiv.swap 0 1 u) := by
  intro hm
  have hc:=congrArg Prod.snd (W.property (NormalMarkedGram.boundaryRootSlot τ k l b u))
  rw [hm] at hc
  have hne : (C b) (2 : Fin ((τ b).interior+4))≠(C b) 3:=by
    intro h
    have he:=congrArg Fin.val ((C b).injective h)
    change (2 : ℕ)=3 at he
    omega
  fin_cases u
  · change (C b) (3 : Fin ((τ b).interior+4))=(C b) 2 at hc
    exact hne hc.symm
  · change (C b) (2 : Fin ((τ b).interior+4))=(C b) 3 at hc
    exact hne hc

include hshape hij hD
 omit [Fintype B] in
 theorem matching_no_common_original_mate (z : GlobalSlots (productDegree τ k l)) :
    W.val.val z≠(matching τ k l hshape).val z := by
  obtain ⟨⟨r,e,u⟩,rfl⟩:=(globalSlotsEquiv τ k l hshape).surjective z
  intro hm
  rw [matching_chart] at hm
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    let z:=globalSlotsEquiv τ k l hshape ⟨Sum.inl ⟨b,q⟩,e,u⟩
    have hz : factorRow τ l z.1=Sum.inl ⟨b,q⟩:=globalSlotsEquiv_row τ k l hshape _ _ _
    obtain ⟨v,hv⟩:=sourceSlot_covers τ k l b q ⟨z,hz⟩
    have hmate : factorRow τ l (W.val.val z).1=Sum.inl ⟨b,q⟩:=
      (congrArg (fun t : GlobalSlots (productDegree τ k l)=>factorRow τ l t.1) hm).trans
        (globalSlotsEquiv_row τ k l hshape _ _ _)
    have hv' : sourceSlot τ k l b q v=z:=hv
    exact source_slot_mate_row_ne τ k l S C A D i j W b q v
      ((congrArg (fun t : GlobalSlots (productDegree τ k l)=>factorRow τ l (W.val.val t).1) hv').trans hmate)
  | inr r=>
    rcases r with ⟨b,q⟩
    revert e
    change ∀e : AngleAt τ k l (Sum.inr ⟨b,q⟩),
      W.val.val (rowSlotsEquiv τ k l hshape (Sum.inr ⟨b,q⟩) (e,u)).val=
        (rowSlotsEquiv τ k l hshape (Sum.inr ⟨b,q⟩) (e,Equiv.swap 0 1 u)).val→ False
    induction q using Fin.lastCases with
    | last=>
      have htyped (a : RootAngle (k b)) (v : Fin 2) :
          W.val.val (rootSlotsEquiv τ k l b (a,v)).val≠
            (rootSlotsEquiv τ k l b (a,Equiv.swap 0 1 v)).val:=by
        intro hm
        cases a with
        | inl a=>
          fin_cases a
          · have hleft:=rootSlotsEquiv_incoming τ k l b v
            have hright:=rootSlotsEquiv_incoming τ k l b (Equiv.swap 0 1 v)
            exact incoming_ne τ k l S C A D i j W hij hD b v
              ((congrArg W.val.val hleft.symm).trans (hm.trans hright))
          · have hleft:=rootSlotsEquiv_boundary τ k l b v
            have hright:=rootSlotsEquiv_boundary τ k l b (Equiv.swap 0 1 v)
            exact boundary_ne τ k l S C A D i j W b v
              ((congrArg W.val.val hleft.symm).trans (hm.trans hright))
        | inr a=>
          rw [rootSlotsEquiv_mark τ k l b a v,rootSlotsEquiv_mark τ k l b a (Equiv.swap 0 1 v)] at hm
          have hc : (W.val.val (NormalMarkedGram.markSlot τ k l b a.val a.property v)).1=
              (NormalMarkedGram.markSlot τ k l b a.val a.property (Equiv.swap 0 1 v)).1:=
            congrArg (fun z : GlobalSlots (productDegree τ k l)=>z.1) hm
          have hf : (NormalMarkedGram.markSlot τ k l b a.val a.property (Equiv.swap 0 1 v)).1=
              (NormalMarkedGram.markSlot τ k l b a.val a.property v).1:=rfl
          exact W.val.property.2 (NormalMarkedGram.markSlot τ k l b a.val a.property v) (hc.trans hf)
      have hA : AngleAt τ k l (Sum.inr ⟨b,Fin.last (l b)⟩)=RootAngle (k b):=by
        simp only [AngleAt,Fin.val_last,lt_self_iff_false,ite_false]
      have hE : HEq (rowSlotsEquiv τ k l hshape (Sum.inr ⟨b,Fin.last (l b)⟩)) (rootSlotsEquiv τ k l b):=by
        simp only [rowSlotsEquiv,Fin.lastCases_last]
        exact angularNoMate_mpr_heq _ _
      exact fun e=>angularNoMate_transport hA _ _ hE
        (fun z w=>W.val.val z.val≠w.val) (Equiv.swap 0 1) htyped e u
    | cast q=>
      have htyped (a v : Fin 2) :
          W.val.val (freeRowSlot τ k l b q (finProdFinEquiv (a,v)))≠
            freeRowSlot τ k l b q (finProdFinEquiv (a,Equiv.swap 0 1 v)):=by
        intro hm
        fin_cases a
        · fin_cases v
          · exact freeIncoming_mate_ne_incoming τ k l S C A D i j W b q (hij b) (hD b) 0 1 hm
          · exact freeIncoming_mate_ne_incoming τ k l S C A D i j W b q (hij b) (hD b) 1 0 hm
        · fin_cases v
          · exact freeOutgoing_mate_ne_outgoing τ k l S C A D i j W b q (hD b q) 0 1 hm
          · exact freeOutgoing_mate_ne_outgoing τ k l S C A D i j W b q (hD b q) 1 0 hm
      have hA : AngleAt τ k l (Sum.inr ⟨b,q.castSucc⟩)=Fin 2:=by
        simp only [AngleAt,Fin.val_castSucc,ite_eq_left q.isLt]
      have hE : HEq (rowSlotsEquiv τ k l hshape (Sum.inr ⟨b,q.castSucc⟩))
          ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).trans (freeRowSlotsEquiv τ k l b q)):=by
        simp only [rowSlotsEquiv,Fin.lastCases_castSucc]
        exact angularNoMate_mpr_heq _ _
      exact fun e=>angularNoMate_transport hA _ _ hE
        (fun z w=>W.val.val z.val≠w.val) (Equiv.swap 0 1) htyped e u

 theorem angular_pair_components_card_bound :
    2*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l W.val) (matching τ k l hshape)))+
      Nat.card (SourceGhost τ k)≤2*generatedClassEdgeCount τ l := by
  have hp:=four_mul_matching_join_classes_le_slots (rawSlotMatching τ k l W.val) (matching τ k l hshape)
    (matching_no_common_original_mate τ k l S C A D i j W hshape hij hD)
  change 4*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l W.val)
    (matching τ k l hshape)))≤ Nat.card (GlobalSlots (productDegree τ k l)) at hp
  have hs:=originalSlot_card_add_ghosts τ k l hshape
  omega
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairAngular

end

/-! ## `dimension_gap` -/

section

/-! The original cactus angular faces and actual row-join Euler inequality
force the full half-copy dimension gap after the literal chronological
trace joins. Occupied numerical fibers supply their genuine source and
port exclusions; no deficit premise or normal-source assumption is used. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber OuterTransfer RootPairAngular

 theorem physicalRow_card_add_copies_eq_edges {B : Type} [Fintype B]
    (τ : B→ FramedShape) (l : B→ℕ) :
    Nat.card (PhysicalRow τ l)+Fintype.card B=generatedClassEdgeCount τ l:=by
  rw [Nat.card_eq_fintype_card,physicalRow_card τ l]
  unfold generatedClassEdgeCount
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  omega

 theorem sourceGhost_card_le_copies {B : Type} [Fintype B] (τ : B→ FramedShape) (k : B→ Fin 3) :
    Nat.card (SourceGhost τ k)≤ Fintype.card B:=by
  rw [sourceGhost_card_sum]
  calc
    _≤∑_b : B,1:=by
      apply Finset.sum_le_sum
      intro b _
      generalize k b=v
      fin_cases v <;> norm_num [VerticalRootPairWick.coefficientPower]
    _=_:=by simp

 theorem angular_pair_exact_charge {K : ℕ} (τ : Fin K→ FramedShape)
    (k : Fin K→ Fin 3) (l : Fin K→ℕ) (P : RawPairing τ k l)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0< K) :
    2*(generatedClassEdgeCount τ l : ℤ)+2*(K : ℤ)≤
      2*generatedClassDeficit τ k l nextIndex P+
        2*(Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l hshape))) : ℤ)+
          2*(Nat.card (SourceGhost τ k) : ℤ):=by
  have he:=actual_row_join_jacket τ k l hshape P (matching τ k l hshape)
    (matching_row τ k l hshape)
  have hf:=angularFace_count_add_ghost_ge τ k l hshape
  have hm:=generatedClassDeficit_ge_pretrace_outer_charge τ k l hshape P hK
  rw [pretraceOuterCircleClasses_card τ k l hshape P] at hm
  have hN:=physicalRow_card_add_copies_eq_edges τ l
  simp only [Fintype.card_fin] at he hf hm hN
  unfold generatedPretraceDeficit at hm
  omega

 theorem angular_pair_slack_charge {K : ℕ} (τ : Fin K→ FramedShape)
    (k : Fin K→ Fin 3) (l : Fin K→ℕ) (P : RawPairing τ k l)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0< K) :
    2*(generatedClassEdgeCount τ l : ℤ)-(Nat.card (SourceGhost τ k) : ℤ)-
      2*(Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l hshape))) : ℤ)≤
        2*generatedClassDeficit τ k l nextIndex P-(K : ℤ):=by
  have h:=angular_pair_exact_charge τ k l P hshape hK
  have hg:=sourceGhost_card_le_copies τ k
  simp only [Fintype.card_fin] at hg
  omega

 theorem sameRaw_dimension_gap_twice_with_ghost {K d m : ℕ} (τ : Fin K→ FramedShape)
    (k : Fin K→ Fin 3) (l : Fin K→ℕ) (P : RawPairing τ k l)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0< K)
    (hn : Nonempty (SameRawNumericLabels τ k l nextIndex P d m)) :
    2*(K : ℤ)-(Nat.card (SourceGhost τ k) : ℤ)≤2*generatedClassDeficit τ k l nextIndex P:=by
  obtain ⟨Y⟩:=hn
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  have hs:=angular_pair_exact_charge τ k l P hshape hK
  have hp:=angular_pair_components_card_bound τ k l Y.sourceRows Y.sourceCircles Y.walkRows
    Y.gramCircles Y.outerLeft Y.outerRight W hshape Y.outer_distinct Y.gram_distinct
  change 2*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l hshape)))+
    Nat.card (SourceGhost τ k)≤2*generatedClassEdgeCount τ l at hp
  omega

 theorem sameRaw_dimension_gap_twice {K d m : ℕ} (τ : Fin K→ FramedShape)
    (k : Fin K→ Fin 3) (l : Fin K→ℕ) (P : RawPairing τ k l)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0< K)
    (hn : Nonempty (SameRawNumericLabels τ k l nextIndex P d m)) :
    (K : ℤ)≤2*generatedClassDeficit τ k l nextIndex P:=by
  have h:=sameRaw_dimension_gap_twice_with_ghost τ k l P hshape hK hn
  have hg:=sourceGhost_card_le_copies τ k
  simp only [Fintype.card_fin] at hg
  omega

 theorem sameRaw_dimension_gap {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (P : RawPairing τ k l)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hq : 0< q)
    (hn : Nonempty (SameRawNumericLabels τ k l nextIndex P d m)) :
    (q : ℤ)≤ generatedClassDeficit τ k l nextIndex P:=by
  have h:=sameRaw_dimension_gap_twice τ k l P hshape (by omega : 0<2*q) hn
  push_cast at h
  omega

 theorem sameRaw_normalized_mass_le_half_copies {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (P : RawPairing τ k l)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hq : 0< q) (hd : 0< d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (Nat.card (SameRawNumericLabels τ k l nextIndex P d m) : ℝ)*
      (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)≤
        (γ/2)^(generatedRowCount τ k l P)*(d : ℝ)^(1-(q : ℤ)):=by
  by_cases hn : Nonempty (SameRawNumericLabels τ k l nextIndex P d m)
  · have hδ:=sameRaw_dimension_gap τ k l P hshape hq hn
    have hm:=sameRawNumericLabels_normalized_mass_le τ k l nextIndex P d m hd hcal
    have hd1 : (1 : ℝ)≤ d:=by exact_mod_cast hd
    have hγ : 0≤γ/2:=by rw [←hcal];positivity
    exact hm.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hd1 (by omega)) (pow_nonneg hγ _))
  · let : IsEmpty (SameRawNumericLabels τ k l nextIndex P d m):=not_nonempty_iff.mp hn
    rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_mul]
    have hγ : 0≤γ/2:=by rw [←hcal];positivity
    exact mul_nonneg (pow_nonneg hγ _) (zpow_nonneg (Nat.cast_nonneg d) _)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
