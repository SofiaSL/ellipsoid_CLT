import graph.vertical.root.pair.source.geometry
import graph.vertical.root.pair.angular.faces
import graph.vertical.root.pair.exact_cut_mark_ledger
import graph.vertical.root.pair.normal.free_row_backward
import graph.vertical.root.pair.root_internal_mate_exclusion
import graph.two.slot_row_mate_recovery
import graph.two.matching
import graph.vertical.root.pair.row.circle_connectivity
import graph.vertical.root.pair.normal.source_outer_propagation

/-!
# Gram slot transport

This module collects the following parts, each in its own section:

- `angular_matching`: Literal angular matching from proved source geometry
- `no_common_mate`: No original Wick mate equals a genuine cactus angular mate
- `six_root_partner`: A genuine normal six-slot anchored root has an anchored root partner
- `gram_slot_transport`: Angular transitions on both literal Gram endpoint pairs
-/

/-! ## `angular_matching` -/

section

/-! # Literal angular matching from proved source geometry

This is the original parent/descendant and endpoint construction on the
actual unchanged slots.  It accepts the constructed cactus incidence
data, including introduced stems, without a horizontal-shape assertion
on the wrapped source.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport BipartiteShape RootPairAngular
namespace RootPairTrace
variable {B : Type} [Fintype B]

private def twoEndpointSplit : Fin 2×Fin 2≃Fin 2⊕Fin 2 where
  toFun u:=if u.1=0 then Sum.inl u.2 else Sum.inr u.2
  invFun u:=match u with | Sum.inl v=>(0,v) | Sum.inr v=>(1,v)
  left_inv u:=by rcases u with ⟨e,v⟩;fin_cases e <;> rfl
  right_inv u:=by cases u <;> rfl

omit [Fintype B] in
noncomputable def oldSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (q : Fin (τ b).squares) :
    Fin 2×Fin 2≃PhysicalRowSlots τ k l (Sum.inl ⟨b,q⟩) :=
  ((twoEndpointSplit.trans (Equiv.sumCongr
    (SourceGeometry.parentSlotsEquiv (G b) q)
    (SourceGeometry.descendantSlotsEquiv (G b) q))).trans
    (Equiv.sumCompl (fun u : (τ b).toShape.RowSlot q=>(τ b).toShape.ExteriorVertex q (Sum.inr u.1)))).trans
      (sourceRowSlotsEquiv τ k l b q)

 omit [Fintype B] in
 theorem oldSlotsEquiv_parent (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (q : Fin (τ b).squares) (u : Fin 2) :
    (oldSlotsEquiv τ k l G b q (0,u)).val=sourceSlot τ k l b q
      (SourceGeometry.parentSlotsEquiv (G b) q u).val := rfl

 omit [Fintype B] in
 theorem oldSlotsEquiv_descendant (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (q : Fin (τ b).squares) (u : Fin 2) :
    (oldSlotsEquiv τ k l G b q (1,u)).val=sourceSlot τ k l b q
      (SourceGeometry.descendantSlotsEquiv (G b) q u).val := rfl


noncomputable def rowSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : PhysicalRow τ l) :
    AngleAt τ k l r×Fin 2≃PhysicalRowSlots τ k l r := by
  cases r with
  | inl r=>exact oldSlotsEquiv τ k l G r.1 r.2
  | inr r=>
    rcases r with ⟨b,q⟩
    induction q using Fin.lastCases with
    | last=>simpa only [AngleAt,Fin.val_last,lt_self_iff_false,ite_false] using rootSlotsEquiv τ k l b
    | cast q=>
      simpa only [AngleAt,Fin.val_castSucc,ite_eq_left q.isLt] using
        (finProdFinEquiv.trans (freeRowSlotsEquiv τ k l b q))

noncomputable def globalSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) : Port τ k l≃GlobalSlots (productDegree τ k l) :=
  (Equiv.sigmaCongrRight (rowSlotsEquiv τ k l G)).trans
    (Equiv.sigmaFiberEquiv (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))

 omit [Fintype B] in
 theorem globalSlotsEquiv_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : PhysicalRow τ l) (e : AngleAt τ k l r) (u : Fin 2) :
    factorRow τ l (globalSlotsEquiv τ k l G ⟨r,e,u⟩).1=r :=
  (rowSlotsEquiv τ k l G r (e,u)).property

private def flip (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) : Port τ k l→ Port τ k l :=
  fun u=>⟨u.1,u.2.1,Equiv.swap (0 : Fin 2) 1 u.2.2⟩

omit [Fintype B] in
private theorem flip_involutive (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) : Function.Involutive (flip τ k l) := by
  rintro ⟨r,e,u⟩
  fin_cases u <;> rfl

private theorem flip_ne (u : Fin 2) : Equiv.swap (0 : Fin 2) 1 u≠u := by fin_cases u <;> decide

noncomputable def mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    GlobalSlots (productDegree τ k l) :=
  globalSlotsEquiv τ k l G (flip τ k l ((globalSlotsEquiv τ k l G).symm z))

 omit [Fintype B] in
 theorem mate_involutive (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) : Function.Involutive (mate τ k l G) := by
  intro z
  simp only [mate,Equiv.symm_apply_apply]
  rw [flip_involutive τ k l]
  exact (globalSlotsEquiv τ k l G).apply_symm_apply z

 omit [Fintype B] in
 theorem mate_ne (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) : mate τ k l G z≠z := by
  intro h
  have hh:=congrArg (globalSlotsEquiv τ k l G).symm h
  simp only [mate,Equiv.symm_apply_apply] at hh
  have hv:=congrArg (fun u : Port τ k l=>u.2.2) hh
  exact flip_ne _ hv

noncomputable def matching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) : ThreeMatching.Matching (GlobalSlots (productDegree τ k l)) :=
  ⟨(mate_involutive τ k l G).toPerm (mate τ k l G),mate_involutive τ k l G,mate_ne τ k l G⟩

 omit [Fintype B] in
 theorem matching_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : PhysicalRow τ l) (e : AngleAt τ k l r) (u : Fin 2) :
    (matching τ k l G).val (globalSlotsEquiv τ k l G ⟨r,e,u⟩)=
      globalSlotsEquiv τ k l G ⟨r,e,Equiv.swap (0 : Fin 2) 1 u⟩ := by
  change mate τ k l G (globalSlotsEquiv τ k l G ⟨r,e,u⟩)=_
  exact congrArg (globalSlotsEquiv τ k l G)
    (congrArg (flip τ k l) ((globalSlotsEquiv τ k l G).symm_apply_apply ⟨r,e,u⟩))

 omit [Fintype B] in
 theorem matching_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    factorRow τ l ((matching τ k l G).val z).1=factorRow τ l z.1 := by
  obtain ⟨⟨r,e,u⟩,rfl⟩:=(globalSlotsEquiv τ k l G).surjective z
  rw [matching_chart,globalSlotsEquiv_row,globalSlotsEquiv_row]
end RootPairTrace
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `no_common_mate` -/

section

/-! # No original Wick mate equals a genuine cactus angular mate

The checked source and endpoint exclusions use only literal source-label
injection and true distinct endpoint coordinates.  The angular matching
is supplied by the proved SourceGeometry construction, including actual
introduced stems, rather than a horizontal-shape premise on that stem.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular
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
  (G : ∀b,SourceGeometry (τ b))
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

include G hij hD
 omit [Fintype B] in
 theorem matching_no_common_original_mate (z : GlobalSlots (productDegree τ k l)) :
    W.val.val z≠(matching τ k l G).val z := by
  obtain ⟨⟨r,e,u⟩,rfl⟩:=(globalSlotsEquiv τ k l G).surjective z
  intro hm
  rw [matching_chart] at hm
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    let z:=globalSlotsEquiv τ k l G ⟨Sum.inl ⟨b,q⟩,e,u⟩
    have hz : factorRow τ l z.1=Sum.inl ⟨b,q⟩:=globalSlotsEquiv_row τ k l G _ _ _
    obtain ⟨v,hv⟩:=sourceSlot_covers τ k l b q ⟨z,hz⟩
    have hmate : factorRow τ l (W.val.val z).1=Sum.inl ⟨b,q⟩:=
      (congrArg (fun t : GlobalSlots (productDegree τ k l)=>factorRow τ l t.1) hm).trans
        (globalSlotsEquiv_row τ k l G _ _ _)
    have hv' : sourceSlot τ k l b q v=z:=hv
    exact source_slot_mate_row_ne τ k l S C A D i j W b q v
      ((congrArg (fun t : GlobalSlots (productDegree τ k l)=>factorRow τ l (W.val.val t).1) hv').trans hmate)
  | inr r=>
    rcases r with ⟨b,q⟩
    revert e
    change ∀e : AngleAt τ k l (Sum.inr ⟨b,q⟩),
      W.val.val (rowSlotsEquiv τ k l G (Sum.inr ⟨b,q⟩) (e,u)).val=
        (rowSlotsEquiv τ k l G (Sum.inr ⟨b,q⟩) (e,Equiv.swap 0 1 u)).val→ False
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
      have hE : HEq (rowSlotsEquiv τ k l G (Sum.inr ⟨b,Fin.last (l b)⟩)) (rootSlotsEquiv τ k l b):=by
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
      have hE : HEq (rowSlotsEquiv τ k l G (Sum.inr ⟨b,q.castSucc⟩))
          ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).trans (freeRowSlotsEquiv τ k l b q)):=by
        simp only [rowSlotsEquiv,Fin.lastCases_castSucc]
        exact angularNoMate_mpr_heq _ _
      exact fun e=>angularNoMate_transport hA _ _ hE
        (fun z w=>W.val.val z.val≠w.val) (Equiv.swap 0 1) htyped e u

 theorem angular_pair_components_card_bound :
    2*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l W.val) (matching τ k l G)))+
      Nat.card (SourceGhost τ k)≤2*generatedClassEdgeCount τ l := by
  have hp:=four_mul_matching_join_classes_le_slots (rawSlotMatching τ k l W.val) (matching τ k l G)
    (matching_no_common_original_mate τ k l S C A D i j W G hij hD)
  change 4*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l W.val)
    (matching τ k l G)))≤ Nat.card (GlobalSlots (productDegree τ k l)) at hp
  have hs:=SourceGeometry.originalSlot_card_add_ghosts τ k l G
  omega
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `six_root_partner` -/

section

/-! # A genuine normal six-slot anchored root has an anchored root partner

All non-root physical rows have four original slots. A true generated
row class of size two cannot contain one six-slot anchor and one such
quartic row when the anchor avoids the computed large PT support. The
proof uses the exact ten-slot obstruction, with no source-column type
exclusion. Sector-zero eight-slot root receivers remain possible.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular
variable {B : Type} [Fintype B]
noncomputable local instance sixRootQuotientFintype {α : Type*} [Finite α] (r : Setoid α) :
    Fintype (Quotient r):=Fintype.ofFinite _

 theorem normal_six_root_partner_is_root
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (G : ∀b,SourceGeometry (τ b))
    (hPT : ∀z,P.val z≠(matching τ k l G).val z)
    (b : B) (hk : k b≠0)
    (hR : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)}=2)
    (hgood : ∀z : GlobalSlots (productDegree τ k l),
      factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        z∉largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)) :
    ∃g : B,g≠b ∧ Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨g,Fin.last (l g)⟩)=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩):=by
  classical
  let f:=fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1
  let r : PhysicalRow τ l:=Sum.inr ⟨b,Fin.last (l b)⟩
  let R:=Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) r
  have hset : imageSetoid (rawSlotMatching τ k l P) f=generatedRowSetoid τ k l P:=
    rawSlotMatching_row_imageSetoid τ k l P
  have hcard : Nat.card {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}=2:=by
    change Nat.card {a : PhysicalRow τ l //
      Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=
        Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) r}=2
    rw [hset]
    simpa only [r] using hR
  have hex : ∃s : PhysicalRow τ l,Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) s=R ∧ s≠r:=by
    by_contra hn
    have hall (s : {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}) : s.val=r:=by
      by_contra hs
      exact hn ⟨s.val,s.property,hs⟩
    let : Subsingleton {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}:=
      ⟨fun a c=>Subtype.ext ((hall a).trans (hall c).symm)⟩
    have hh : Nat.card {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}≤1:=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨s,hs,hsne⟩:=hex
  have hsgen : (generatedRowSetoid τ k l P).r s r:=hset ▸ (Quotient.exact hs)
  have hcover (a : PhysicalRow τ l) (ha : Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R) : a=r ∨ a=s:=by
    let ar : {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}:=⟨r,rfl⟩
    let ss : {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}:=⟨s,hs⟩
    have hne : ar≠ss:=fun h=>hsne (congrArg Subtype.val h).symm
    have heq : ({ar,ss} : Finset {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R})=Finset.univ:=by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,←Nat.card_eq_fintype_card,hcard,Finset.card_pair hne]
    have hm : (⟨a,ha⟩ : {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R})∈({ar,ss} : Finset _):=by
      rw [heq]
      exact Finset.mem_univ _
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.elim (fun h=>Or.inl (congrArg Subtype.val h)) (fun h=>Or.inr (congrArg Subtype.val h))
  have hr6 : Nat.card {z : GlobalSlots (productDegree τ k l) //f z=r}=6:=by
    exact (anchoredRootSlots_card τ k l b).trans (ite_eq_right hk)
  by_contra hn
  have hs4 : Nat.card {z : GlobalSlots (productDegree τ k l) //f z=s}=4:=by
    cases s with
    | inl a=>
      rcases a with ⟨g,q⟩
      exact (sourcePhysicalRowSlots_card τ k l g q).trans
        ((G g).degreeFourRows q q.isLt)
    | inr a=>
      rcases a with ⟨g,q⟩
      by_cases hq : q.val< l g
      · let e : Fin (l g):=⟨q.val,hq⟩
        have he : q=e.castSucc:=Fin.ext rfl
        rw [he]
        exact freeRowSlots_card τ k l g e
      · have he : q=Fin.last (l g):=Fin.ext (by change q.val=l g;have hh:=q.isLt;omega)
        have hgb : g≠b:=by
          intro h
          subst g
          exact hsne (by simp only [r,he])
        exact False.elim (hn ⟨g,hgb,Quotient.sound (by simpa only [he,r] using hsgen)⟩)
  obtain ⟨z,hzr,hlarge⟩:=six_quartic_row_has_large_pair_slot (rawSlotMatching τ k l P)
    (matching τ k l G) hPT f (matching_row τ k l G) R r s hsne.symm rfl hs hcover hr6 hs4
  exact hgood z hzr hlarge

 theorem sameRaw_normal_six_root_partner_is_root
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l next P d m)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (hk : k b≠0)
    (hR : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)}=2)
    (hgood : ∀z : GlobalSlots (productDegree τ k l),
      factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        z∉largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)) :
    ∃g : B,g≠b ∧ Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨g,Fin.last (l g)⟩)=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩):=by
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  exact normal_six_root_partner_is_root τ k l P G
    (matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
      Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct) b hk hR hgood

private theorem sixRoot_two_class_cover {α : Type*} [Fintype α] (r : Setoid α)
    (a c : α) (hne : a≠c) (hac : Quotient.mk r c=Quotient.mk r a)
    (hcard : Nat.card {x : α //Quotient.mk r x=Quotient.mk r a}=2)
    (x : α) (hx : Quotient.mk r x=Quotient.mk r a) : x=a ∨ x=c:=by
  let u : {x : α //Quotient.mk r x=Quotient.mk r a}:=⟨a,rfl⟩
  let v : {x : α //Quotient.mk r x=Quotient.mk r a}:=⟨c,hac⟩
  have huv : u≠v:=fun h=>hne (congrArg Subtype.val h)
  have heq : ({u,v} : Finset {x : α //Quotient.mk r x=Quotient.mk r a})=Finset.univ:=by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,←Nat.card_eq_fintype_card,hcard,Finset.card_pair huv]
  have hm : (⟨x,hx⟩ : {x : α //Quotient.mk r x=Quotient.mk r a})∈({u,v} : Finset _):=by
    rw [heq]
    exact Finset.mem_univ _
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  exact hm.elim (fun h=>Or.inl (congrArg Subtype.val h)) (fun h=>Or.inr (congrArg Subtype.val h))

 theorem sameRaw_normal_six_root_mates_in_root_pair
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l next P d m)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (hk : k b≠0)
    (hR : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)}=2)
    (hgood : ∀z : GlobalSlots (productDegree τ k l),
      factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        z∉largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)) :
    ∃g : B,g≠b ∧ (∀z : GlobalSlots (productDegree τ k l),
      factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        factorRow τ l (P.val z).1=Sum.inr ⟨b,Fin.last (l b)⟩ ∨
          factorRow τ l (P.val z).1=Sum.inr ⟨g,Fin.last (l g)⟩):=by
  obtain ⟨g,hgb,hg⟩:=sameRaw_normal_six_root_partner_is_root τ k l next P Y G b hk hR hgood
  refine ⟨g,hgb,?_⟩
  intro z hz
  have hne : (Sum.inr ⟨b,Fin.last (l b)⟩ : PhysicalRow τ l)≠Sum.inr ⟨g,Fin.last (l g)⟩:=by
    intro h
    exact hgb (congrArg (physicalRowCopy τ l) h).symm
  have hp : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l (P.val z).1)=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩):=by
    exact (Quotient.sound (generatedRowSetoid_mate τ k l P z)).trans
      (congrArg (Quotient.mk (generatedRowSetoid τ k l P)) hz)
  exact sixRoot_two_class_cover (generatedRowSetoid τ k l P) _ _ hne hg hR _ hp

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `gram_slot_transport` -/

section

/-! # Angular transitions on both literal Gram endpoint pairs

The final right endpoint is transported through the anchored incoming
chart, while every earlier right endpoint uses the next free row's true
incoming chart. The source-side endpoint is the actual outgoing chart.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport RootPairAngular
variable {B : Type} [Fintype B]

universe actionU actionV

private theorem angularAction_mpr_heq {A D : Sort actionU} (h : A=D) (x : D) : HEq (Eq.mpr h x) x:=by
  cases h
  rfl

private theorem angularAction_transport {A C : Type actionU} {D : Type actionV} (hA : A=C)
    (E : A×Fin 2≃D) (F : C×Fin 2≃D) (hE : HEq E F)
    (p : D→ D→ Prop) (g : Fin 2→ Fin 2)
    (h : ∀a u,p (F (a,u)) (F (a,g u))) : ∀a u,p (E (a,u)) (E (a,g u)):=by
  cases hA
  have he : E=F:=eq_of_heq hE
  subst F
  exact h

 omit [Fintype B] in
 theorem matching_row_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : PhysicalRow τ l) (a : AngleAt τ k l r) (u : Fin 2) :
    (matching τ k l G).val (rowSlotsEquiv τ k l G r (a,u)).val=
      (rowSlotsEquiv τ k l G r (a,Equiv.swap 0 1 u)).val:=
  matching_chart τ k l G r a u

 omit [Fintype B] in
 theorem matching_free_row_chart (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (e : Fin (l b)) (a u : Fin 2) :
    (matching τ k l G).val (freeRowSlot τ k l b e (finProdFinEquiv (a,u)))=
      freeRowSlot τ k l b e (finProdFinEquiv (a,Equiv.swap 0 1 u)):=by
  have hA : AngleAt τ k l (Sum.inr ⟨b,e.castSucc⟩)=Fin 2:=by
    simp only [AngleAt,Fin.val_castSucc,ite_eq_left e.isLt]
  have hE : HEq (rowSlotsEquiv τ k l G (Sum.inr ⟨b,e.castSucc⟩))
      ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).trans (freeRowSlotsEquiv τ k l b e)):=by
    simp only [rowSlotsEquiv,Fin.lastCases_castSucc]
    exact angularAction_mpr_heq _ _
  exact angularAction_transport hA.symm _ _ hE.symm
    (fun z w=>(matching τ k l G).val z.val=w.val) (Equiv.swap 0 1)
    (matching_row_chart τ k l G _) a u

 omit [Fintype B] in
 theorem matching_freeIncomingSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (e : Fin (l b)) (u : Fin 2) :
    (matching τ k l G).val (freeIncomingSlot τ k l b e u)=
      freeIncomingSlot τ k l b e (Equiv.swap 0 1 u):=by
  have h:=matching_free_row_chart τ k l G b e 0 u
  fin_cases u <;> exact h

 omit [Fintype B] in
 theorem matching_freeOutgoingSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (e : Fin (l b)) (u : Fin 2) :
    (matching τ k l G).val (freeOutgoingSlot τ k l b e u)=
      freeOutgoingSlot τ k l b e (Equiv.swap 0 1 u):=by
  have h:=matching_free_row_chart τ k l G b e 1 u
  rw [freeOutgoingSlot_chart,freeOutgoingSlot_chart]
  fin_cases u <;> exact h

 omit [Fintype B] in
 theorem matching_lastIncomingSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (u : Fin 2) :
    (matching τ k l G).val (lastIncomingSlot τ k l b u)=
      lastIncomingSlot τ k l b (Equiv.swap 0 1 u):=by
  have hA : AngleAt τ k l (Sum.inr ⟨b,Fin.last (l b)⟩)=RootAngle (k b):=by
    simp only [AngleAt,Fin.val_last,lt_self_iff_false,ite_false]
  have hE : HEq (rowSlotsEquiv τ k l G (Sum.inr ⟨b,Fin.last (l b)⟩)) (rootSlotsEquiv τ k l b):=by
    simp only [rowSlotsEquiv,Fin.lastCases_last]
    exact angularAction_mpr_heq _ _
  have hh:=angularAction_transport hA.symm _ _ hE.symm
    (fun z w=>(matching τ k l G).val z.val=w.val) (Equiv.swap 0 1)
    (matching_row_chart τ k l G _) (Sum.inl 0) u
  rw [rootSlotsEquiv_incoming τ k l b u,rootSlotsEquiv_incoming τ k l b (Equiv.swap 0 1 u)] at hh
  exact hh

 omit [Fintype B] in
 theorem matching_gramEdgeRightSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (e : Fin (l b)) (u : Fin 2) :
    (matching τ k l G).val (gramEdgeRightSlot τ k l b e u)=
      gramEdgeRightSlot τ k l b e (Equiv.swap 0 1 u):=by
  by_cases he : e.val+1=l b
  · have hl : l b≠0:=by have h:=e.isLt;omega
    have hi : (⟨l b-1,by omega⟩ : Fin (l b))=e:=Fin.ext (by change l b-1=e.val;omega)
    have h:=matching_lastIncomingSlot τ k l G b u
    rw [lastIncomingSlot_eq_last_gram τ k l b hl,lastIncomingSlot_eq_last_gram τ k l b hl,hi] at h
    exact h
  · have hlt : e.val+1< l b:=by have h:=e.isLt;omega
    let q : Fin (l b):=⟨e.val+1,hlt⟩
    have hq : 0< q.val:=by dsimp [q];omega
    have h:=matching_freeIncomingSlot τ k l G b q u
    rw [freeIncomingSlot_eq_preceding τ k l b q hq,freeIncomingSlot_eq_preceding τ k l b q hq] at h
    simp only [freePrecedingEdge] at h
    have hi : (⟨q.val-1,by omega⟩ : Fin (l b))=e:=Fin.ext (by change q.val-1=e.val;rfl)
    rw [hi] at h
    exact h

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end
