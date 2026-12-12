import graph.vertical.root.pair.normal.boundary_partners
import graph.vertical.root.pair.free.loop_identification
import graph.vertical.root.pair.gram.normal_components
import graph.vertical.root.pair.source.collision_expansion
import graph.vertical.root.pair.pretrace.ghost_budget
import graph.vertical.root.pair.normal.free_row_backward

/-!
# H2 factor alignment

This module collects the following parts, each in its own section:

- `endcap_receivers`: The two original source boundaries have a genuine common predecessor chart
- `endcap_obstruction`: A normal marked-root Gram endcap has an actual abnormal source boundary
- `source_h2_receiver`: Actual normal source H₂ receivers in the mixed root-pair word
- `source_exit`: A fully normal proper mixed source has an actual other-source mate
- `h2_factor_alignment`: Genuine whole-factor H₂ transport on a normal root-pair row
-/

/-! ## `endcap_receivers` -/

section

/-! # The two original source boundaries have a genuine common predecessor chart

For a two-row root class tangent to its last Gram edge, a normal source
boundary cannot stay on that root or enter the last edge. Its actual mate
is therefore on the preceding edge, with the original incoming side.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B]
namespace NormalMarkedGram
section Actual
variable {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (b : B) (v : Fin 2) (e : Fin (l b)) (he : e.val+1=l b)

 omit [Fintype B] in
 theorem boundaryRootSlot_numeric_snd :
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
      (boundaryRootSlot τ k l b v).1).2=(C b) (boundaryColumn (τ b) v).succ.succ := by
  fin_cases v <;> rfl

include he in
 omit [Fintype B] in
 theorem boundary_internal_mate_circle_last
    (hr : factorRow τ l (W.val.val (boundaryRootSlot τ k l b v)).1=Sum.inr ⟨b,Fin.last (l b)⟩) :
    ∃u : Fin 2,factorCircle τ l (W.val.val (boundaryRootSlot τ k l b v)).1=
      Sum.inr (Sum.inr ⟨b,e,u⟩) := by
  have hc:=congrArg Prod.snd (W.property (boundaryRootSlot τ k l b v))
  have hp:=W.val.property.2 (boundaryRootSlot τ k l b v)
  rcases hm : W.val.val (boundaryRootSlot τ k l b v) with ⟨⟨g,f⟩,r⟩
  rw [hm] at hr hc hp
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow] at hb
  change g=b at hb
  subst g
  cases f with
  | inl f =>
    cases f with
    | inl f => cases hr
    | inr w =>
      by_cases hw:w.val<2
      · have hv:=congrArg (fun x : WalkRows l=>x.2.val) (Sum.inr.inj hr)
        change (if w.val<2 then (0 : Fin (l b+1)) else Fin.last (l b)).val=(Fin.last (l b)).val at hv
        rw [ite_eq_left hw] at hv
        change (0 : ℕ)=l b at hv
        have hh:=e.isLt
        omega
      · change (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
          (⟨b,Sum.inl (Sum.inr w)⟩ : ProductFactor τ l)).2=
          (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
            (boundaryRootSlot τ k l b v).1).2 at hc
        rw [boundaryRootSlot_numeric_snd] at hc
        have hs : (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
            (⟨b,Sum.inl (Sum.inr w)⟩ : ProductFactor τ l)).2=
              (C b) ⟨w.val-2,by have hh:=w.isLt;omega⟩ := by
          fin_cases w <;> try {norm_num at hw}
          all_goals rfl
        rw [hs] at hc
        have hh:=congrArg Fin.val ((C b).injective hc)
        change w.val-2=v.val+1+1 at hh
        exfalso
        apply hp
        apply congrArg (fun u : Fin 6=>(⟨b,Sum.inl (Sum.inr u)⟩ : ProductFactor τ l))
        apply Fin.ext
        change w.val=v.val+4
        have h:=w.isLt
        omega
  | inr f =>
    rcases f with ⟨a,w⟩
    have hv:=congrArg (fun x : WalkRows l=>x.2.val) (Sum.inr.inj hr)
    change (if w.val<2 then a.castSucc else a.succ).val=(Fin.last (l b)).val at hv
    by_cases hw:w.val<2
    · rw [ite_eq_left hw] at hv
      change a.val=l b at hv
      have ha:=a.isLt
      omega
    · rw [ite_eq_right hw] at hv
      change a.val+1=l b at hv
      have ha:a=e:=Fin.ext (by omega)
      subst a
      refine ⟨⟨w.val%2,Nat.mod_lt _ (by omega)⟩,?_⟩
      rfl

variable (hτ : ProperHorizontalShape (τ b))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
  (hcircle : (quotientPhysicalSupport (OuterTransfer.pretraceCircleSetoid τ k l W.val)
    (Quotient.mk _ (boundaryCircle τ l b v))).card=2)
  (hleft : (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨b,e.castSucc⟩) (Sum.inr ⟨b,Fin.last (l b)⟩))
  (hright : (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨b,e.succ⟩) (Sum.inr ⟨b,Fin.last (l b)⟩))

include hτ hanchor hcircle hleft hright he
 theorem boundary_mate_not_root :
    factorRow τ l (W.val.val (boundaryRootSlot τ k l b v)).1≠Sum.inr ⟨b,Fin.last (l b)⟩ := by
  intro hr
  obtain ⟨u,hu⟩:=boundary_internal_mate_circle_last τ k l S C A D i j W b v e he hr
  exact boundary_partner_not_tangent_gram τ k l S C A D i j W b hτ v hcircle
    hanchor b e u hleft hright hu

 theorem boundary_mate_preceding
    (hrow : (quotientPhysicalSupport (generatedRowSetoid τ k l W.val)
      (Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩))).card=2) :
    ∃hpos : 0< e.val,∃u : Fin 2,
      W.val.val (boundaryRootSlot τ k l b v)=gramEdgeRightSlot τ k l b (freePrecedingEdge l b e hpos) u := by
  let R:=generatedRowSetoid τ k l W.val
  have hne : (Sum.inr (⟨b,Fin.last (l b)⟩ : WalkRows l) : PhysicalRow τ l)≠Sum.inr ⟨b,e.castSucc⟩ := by
    intro h
    have hh:=congrArg (fun x : WalkRows l=>x.2.val) (Sum.inr.inj h)
    change l b=e.val at hh
    have hh':=e.isLt
    omega
  have hs : ({Sum.inr ⟨b,Fin.last (l b)⟩,Sum.inr ⟨b,e.castSucc⟩} : Finset (PhysicalRow τ l))⊆
      quotientPhysicalSupport R (Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hleft⟩
  have hset : ({Sum.inr ⟨b,Fin.last (l b)⟩,Sum.inr ⟨b,e.castSucc⟩} : Finset (PhysicalRow τ l))=
      quotientPhysicalSupport R (Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)) :=
    Finset.eq_of_subset_of_card_le hs (by simpa only [Finset.card_pair hne] using hrow.le)
  have hr:=generatedRowSetoid_mate τ k l W.val (boundaryRootSlot τ k l b v)
  rw [boundaryRootSlot_row] at hr
  have hm : factorRow τ l (W.val.val (boundaryRootSlot τ k l b v)).1∈
      quotientPhysicalSupport R (Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hr⟩
  rw [←hset] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have hrecv := hm.resolve_left (boundary_mate_not_root τ k l S C A D i j W b v e he
    hτ hanchor hcircle hleft hright)
  obtain ⟨w,hw⟩:=freeRowSlot_covers τ k l b e _ hrecv
  by_cases hwl:w.val<2
  · let u : Fin 2:=⟨w.val,hwl⟩
    have hslot : freeIncomingSlot τ k l b e u=freeRowSlot τ k l b e w := rfl
    by_cases he0:e.val=0
    · have hz : factorCircle τ l (freeIncomingSlot τ k l b e u).1=Sum.inr (Sum.inl (b,u)) := by
        have hu : u.val≤1:=by have h:=u.isLt;omega
        simp [freeIncomingSlot,freeRowSlot,freeRowFactor,he0,factorCircle,u.isLt]
      have hh:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>factorCircle τ l z.1) (hslot.trans hw)
      rw [hz] at hh
      exact False.elim (boundary_partner_not_outer τ k l S C A D i j W b hτ v hcircle b u hh.symm)
    · have hpos:0< e.val:=by omega
      refine ⟨hpos,u,?_⟩
      rw [←hslot,freeIncomingSlot_eq_preceding τ k l b e hpos] at hw
      exact hw.symm
  · let u : Fin 2:=⟨w.val-2,by have h:=w.isLt;omega⟩
    have hslot : freeOutgoingSlot τ k l b e u=freeRowSlot τ k l b e w := by
      rw [freeOutgoingSlot_chart]
      apply congrArg (freeRowSlot τ k l b e)
      apply Fin.ext
      dsimp [u]
      have h:=w.isLt
      omega
    have hh:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>factorCircle τ l z.1) (hslot.trans hw)
    rw [freeOutgoingSlot_circle] at hh
    exact False.elim (boundary_partner_not_tangent_gram τ k l S C A D i j W b hτ v hcircle
      hanchor b e u hleft hright hh.symm)
end Actual
end NormalMarkedGram
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `endcap_obstruction` -/

section

/-! # A normal marked-root Gram endcap has an actual abnormal source boundary

The two boundary root mates must be incoming ports of the same preceding
edge. Their normal physical-circle classes then force the two distinct
old boundary rows to its common left endpoint. Original source injection
forbids this, so one literal boundary circle has positive continuation.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B]
namespace NormalMarkedGram
section Actual
variable {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (b : B) (hτ : ProperHorizontalShape (τ b))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
  (e : Fin (l b)) (he : e.val+1=l b)
  (hleft : (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨b,e.castSucc⟩) (Sum.inr ⟨b,Fin.last (l b)⟩))
  (hright : (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨b,e.succ⟩) (Sum.inr ⟨b,Fin.last (l b)⟩))
  (hrow : (quotientPhysicalSupport (generatedRowSetoid τ k l W.val)
    (Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩))).card=2)

include hτ hanchor he hleft hright hrow
 theorem normal_endcap_boundaries_impossible
    (hboundary : ∀v : Fin 2,(quotientPhysicalSupport (OuterTransfer.pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (boundaryCircle τ l b v))).card=2) : False := by
  let p : Fin (l b):=⟨e.val-1,by have hh:=e.isLt;omega⟩
  have hjoin (v : Fin 2) : (S b) (boundaryOldRow (τ b) hτ v).succ=A b p.castSucc := by
    obtain ⟨hpos,u,hu⟩:=boundary_mate_preceding τ k l S C A D i j W b v e he
      hτ hanchor (hboundary v) hleft hright hrow
    have hc:=boundary_actual_partner_constant τ k l S C A D i j W b hτ v (hboundary v)
    rw [hu,gramEdgeRightSlot_circle] at hc
    rcases gramPhysicalCircle_slots τ k l b (freePrecedingEdge l b e hpos) u _ hc with h|h
    · have hr:=generatedRowSetoid_mate τ k l W.val (boundaryOldSlot τ k l b hτ v)
      rw [h,freeOutgoingSlot_row,boundaryOldSlot_row] at hr
      have hh:=generatedRowSetoid_le_numeric τ k l S C A D i j W hanchor hr
      change A b (freePrecedingEdge l b e hpos).castSucc=(S b) (boundaryOldRow (τ b) hτ v).succ at hh
      exact hh.symm
    · have hz:=W.val.val.injective (h.trans hu.symm)
      have hr:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1) hz
      rw [boundaryOldSlot_row,boundaryRootSlot_row] at hr
      cases hr
  have hsame:=(S b).injective ((hjoin 0).trans (hjoin 1).symm)
  exact boundaryOldRows_distinct (τ b) hτ ((Fin.succ_injective _) hsame)

 theorem endcap_forces_boundary_continuation :
    ∃v : Fin 2,3≤(quotientPhysicalSupport (OuterTransfer.pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (boundaryCircle τ l b v))).card := by
  have hbad : ∃v : Fin 2,(quotientPhysicalSupport (OuterTransfer.pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (boundaryCircle τ l b v))).card≠2 := by
    by_contra h
    push Not at h
    exact normal_endcap_boundaries_impossible τ k l S C A D i j W b hτ hanchor e he hleft hright hrow h
  obtain ⟨v,hv⟩:=hbad
  refine ⟨v,?_⟩
  let r:=OuterTransfer.pretraceCircleSetoid τ k l W.val
  let a:=boundaryCircle τ l b v
  let z:=boundaryRootSlot τ k l b v
  let t:=factorCircle τ l (W.val.val z).1
  have ht : t≠a:=protected_source_slot_mate_circle_ne τ k l S C A D i j W z b
    (boundaryColumn (τ b) v).succ.succ (boundaryRootSlot_circle τ k l b v)
  have hr : r.r t a := by
    have h:=OuterTransfer.pretraceCircleSetoid_mate τ k l W.val z
    rw [show factorCircle τ l z.1=a from boundaryRootSlot_circle τ k l b v] at h
    exact h
  have hs : ({a,t} : Finset (PhysicalCircle τ l))⊆quotientPhysicalSupport r (Quotient.mk r a) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hr⟩
  have hc:=Finset.card_le_card hs
  rw [Finset.card_pair ht.symm] at hc
  change 2≤(quotientPhysicalSupport r (Quotient.mk r a)).card at hc
  change (quotientPhysicalSupport r (Quotient.mk r a)).card≠2 at hv
  change 3≤(quotientPhysicalSupport r (Quotient.mk r a)).card
  omega

 theorem endcap_circle_continuation_pos :
    1≤ OuterTransfer.pretraceCircleContinuationCost τ k l W.val := by
  obtain ⟨v,hv⟩:=endcap_forces_boundary_continuation τ k l S C A D i j W b hτ hanchor e he hleft hright hrow
  let r:=OuterTransfer.pretraceCircleSetoid τ k l W.val
  let : Fintype (Quotient r):=Fintype.ofFinite _
  have hs : (quotientPhysicalSupport r (Quotient.mk r (boundaryCircle τ l b v))).card-2≤
      ∑Q : Quotient r,((quotientPhysicalSupport r Q).card-2) :=
    Finset.single_le_sum (s:=Finset.univ)
      (f:=fun Q : Quotient r=>(quotientPhysicalSupport r Q).card-2)
      (a:=Quotient.mk r (boundaryCircle τ l b v))
      (fun Q _=>Nat.zero_le _) (Finset.mem_univ _)
  change 3≤(quotientPhysicalSupport r (Quotient.mk r (boundaryCircle τ l b v))).card at hv
  have hpos : 1≤(quotientPhysicalSupport r (Quotient.mk r (boundaryCircle τ l b v))).card-2 := by omega
  change 1≤∑Q : Quotient r,((quotientPhysicalSupport r Q).card-2)
  exact hpos.trans hs
end Actual

section Marked
variable {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (b : B) (hτ : ProperHorizontalShape (τ b))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
  (c : Fin 2) (hd : productDegree τ k l (markFactor τ l b c)=2)
  (g : B) (e : Fin (l g)) (u : Fin 2)
  (hfirst : factorCircle τ l (W.val.val (markSlot τ k l b c hd 0)).1=Sum.inr (Sum.inr ⟨g,e,u⟩))
  (hmark : (quotientPhysicalSupport (OuterTransfer.pretraceCircleSetoid τ k l W.val)
    (Quotient.mk _ (markCircle τ l b c))).card=2)
  (hrow : (quotientPhysicalSupport (generatedRowSetoid τ k l W.val)
    (Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩))).card=2)

include hτ hanchor hfirst hmark hrow
end Marked
end NormalMarkedGram
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `source_h2_receiver` -/

section

/-! # Actual normal source H₂ receivers in the mixed root-pair word

Two original H₂ slots have one physical receiver row and one physical
receiver circle. Their actual factors therefore agree and have degree
at least two. The receiver is an old source H₂ factor or one literal
marked-root H₂ factor; no free Gram receiver kind is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} {d m : ℕ}

 theorem factorRowCircle_injective (τ : B→ FramedShape) (l : B→ℕ) :
    Function.Injective (fun f : ProductFactor τ l=>(factorRow τ l f,factorCircle τ l f)) := by
  intro f g h
  have hr:=congrArg Prod.fst h
  have hc:=congrArg Prod.snd h
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow,physicalRowCopy_factorRow] at hb
  rcases f with ⟨b,f⟩
  rcases g with ⟨b',g⟩
  change b=b' at hb
  subst b'
  apply congrArg (fun x=>(⟨b,x⟩ : ProductFactor τ l))
  cases f with
  | inl f=>
    cases f with
    | inl f=>
      rcases f with ⟨q,c⟩
      cases g with
      | inr g=>cases hr
      | inl g=>
        cases g with
        | inr u=>cases hr
        | inl g=>
          rcases g with ⟨q',c'⟩
          have hq : q=q':=Fin.ext (congrArg (fun r : PhysicalRow τ l=>match r with
            | .inl a=>a.2.val | .inr _=>0) hr)
          have hcc : c=c':=by
            apply Fin.ext
            have hh:=congrArg (fun r : PhysicalCircle τ l=>match r with
              | .inl a=>a.2.val | .inr _=>0) hc
            change c.val+1+1=c'.val+1+1 at hh
            omega
          cases hq;cases hcc;rfl
    | inr u=>
      cases g with
      | inr g=>fin_cases u <;> cases hc
      | inl g=>
        cases g with
        | inl g=>cases hr
        | inr v=>fin_cases u <;> fin_cases v <;> simp [factorCircle] at hc <;> rfl
  | inr f=>
    cases g with
    | inl g=>
      cases g with
      | inl g=>cases hr
      | inr u=>fin_cases u <;> cases hc
    | inr g=>
      rcases f with ⟨e,u⟩
      rcases g with ⟨e',v⟩
      have he : e=e':=Fin.ext (congrArg (fun r : PhysicalCircle τ l=>match r with
        | .inr (.inr a)=>a.2.1.val | _=>0) hc)
      subst e'
      have hp:=congrArg (fun r : PhysicalCircle τ l=>match r with
        | .inr (.inr a)=>a.2.2.val | _=>0) hc
      have hq:=congrArg (fun r : PhysicalRow τ l=>match r with
        | .inr a=>a.2.val | _=>0) hr
      have huv : u=v:=by
        apply Fin.ext
        change u.val%2=v.val%2 at hp
        simp only [factorRow] at hq
        have hu:=u.isLt
        have hv:=v.isLt
        split_ifs at hq <;> simp only [Fin.val_castSucc,Fin.val_succ] at hq <;> omega
      cases huv;rfl

 theorem two_distinct_original_slots_degree_ge_two
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (z w : GlobalSlots (productDegree τ k l)) (hne : z≠w) (hf : z.1=w.1) :
    2≤ productDegree τ k l z.1 := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  by_contra hd
  change ¬2≤ productDegree τ k l f at hd
  have hu:=u.isLt
  have hv:=v.isLt
  have he : u=v:=Fin.ext (by omega)
  cases he
  exact hne rfl

 theorem normal_source_h2_mate_source_or_mark
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (h2 : 2≤(τ b).edge q c)
    (r : PhysicalRow τ l) (hR : TwoPhysicalRowFiber τ l S A (Sum.inl ⟨b,q⟩) r)
    (t : PhysicalCircle τ l) (hC : TwoPhysicalCircleFiber τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩) t) :
    let z : GlobalSlots (productDegree τ k l):=sourceSlot τ k l b q ⟨c,⟨0,by omega⟩⟩
    (∃(g : B)(a : Fin (τ g).squares)(e : Fin ((τ g).interior+2)),
      (W.val.val z).1=⟨g,Sum.inl (Sum.inl (a,e))⟩ ∧2≤(τ g).edge a e) ∨
    ∃(g : B)(u : Fin 2),(W.val.val z).1=NormalMarkedGram.markFactor τ l g u := by
  let u0 : SourceRowSlots (τ b) q:=⟨c,⟨0,by omega⟩⟩
  let u1 : SourceRowSlots (τ b) q:=⟨c,⟨1,by omega⟩⟩
  let z0:=sourceSlot τ k l b q u0
  let z1:=sourceSlot τ k l b q u1
  have hr0:=source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q⟩ r hR u0
  have hr1:=source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q⟩ r hR u1
  have hm (u : SourceRowSlots (τ b) q) (hu : u.1=c) :
      factorCircle τ l (W.val.val (sourceSlot τ k l b q u)).1=t := by
    have hn : circleLabel τ l C D i j (factorCircle τ l (W.val.val (sourceSlot τ k l b q u)).1)=
        circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩) := by
      rw [circleLabel_factorCircle]
      exact (congrArg Prod.snd (W.property (sourceSlot τ k l b q u))).trans
        (congrArg ((C b) ∘ Fin.succ ∘ Fin.succ) hu)
    rcases hC.cover _ hn with he|he
    · have hx:=source_slot_mate_circle_ne τ k l S C A D i j W b q u
      have hs : sourcePhysicalCircle τ l ⟨b,u.1⟩=sourcePhysicalCircle τ l ⟨b,c⟩:=by rw [hu]
      exact (hx (he.trans hs.symm)).elim
    · exact he
  have hf : (W.val.val z0).1=(W.val.val z1).1:=factorRowCircle_injective τ l
    (Prod.ext (hr0.trans hr1.symm) ((hm u0 rfl).trans (hm u1 rfl).symm))
  have hn : W.val.val z0≠W.val.val z1:=by
    intro he
    have hh:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>z.2.val) (W.val.val.injective he)
    change (0 : ℕ)=1 at hh
    omega
  have hd:=two_distinct_original_slots_degree_ge_two τ k l (W.val.val z0) (W.val.val z1) hn hf
  change (∃(g : B)(a : Fin (τ g).squares)(e : Fin ((τ g).interior+2)),
      (W.val.val z0).1=⟨g,Sum.inl (Sum.inl (a,e))⟩ ∧2≤(τ g).edge a e) ∨
    ∃(g : B)(u : Fin 2),(W.val.val z0).1=NormalMarkedGram.markFactor τ l g u
  rcases he : (W.val.val z0).1 with ⟨g,f⟩
  rw [he] at hd
  cases f with
  | inr f=>change 2≤1 at hd;omega
  | inl f=>cases f with
    | inl f=>exact Or.inl ⟨g,f.1,f.2,rfl,hd⟩
    | inr u=>
      fin_cases u
      · change 2≤1 at hd;omega
      · change 2≤1 at hd;omega
      · exact Or.inr ⟨g,0,rfl⟩
      · exact Or.inr ⟨g,1,rfl⟩
      · change 2≤1 at hd;omega
      · change 2≤1 at hd;omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `source_exit` -/

section

/-! # A fully normal proper mixed source has an actual other-source mate

The two H₂ incidences lie on different original old rows. Normal source
connectivity fixes one receiver copy; the two distinct sample classes
cannot both use that copy's single physical root row. Thus one original
mate is a genuine old-source mate in another copy.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick
variable {B : Type} [Fintype B] {d m : ℕ}

section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (b : B) (hshape : ProperHorizontalShape (τ b))
  (hR : ∀q : Fin (τ b).squares,Nat.card {r : PhysicalRow τ l //
    rowLabel τ l S A r=rowLabel τ l S A (Sum.inl ⟨b,q⟩)}=2)
  (hC : ∀c : Fin ((τ b).interior+2),Nat.card {t : PhysicalCircle τ l //
    circleLabel τ l C D i j t=circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩)}=2)

include k hanchor W hshape hR hC
 theorem normalSourcePartnerCopy_eq_of_fully_normal (q r : Fin (τ b).squares) :
    normalSourcePartnerCopy τ l S C A D i j b (Sum.inl q)=
      normalSourcePartnerCopy τ l S C A D i j b (Sum.inl r) := by
  have hdel : normalSourceDeleted τ l S C A D i j b=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    cases x with
    | inl q=>simp only [normalSourceDeleted,Finset.mem_filter,Finset.mem_univ,true_and,hR q,not_true_eq_false] at hx
    | inr c=>simp only [normalSourceDeleted,Finset.mem_filter,Finset.mem_univ,true_and,hC c,not_true_eq_false] at hx
  have hstep (x y : (τ b).toShape.Vertex) (hxy : (τ b).toShape.Adjacent x y) :
      normalSourcePartnerCopy τ l S C A D i j b x=normalSourcePartnerCopy τ l S C A D i j b y := by
    exact normalSourcePartnerCopy_adjacent τ k l S C A D i j hanchor W b
      ⟨x,by rw [hdel];simp⟩ ⟨y,by rw [hdel];simp⟩ hxy
  have hreach (x : (τ b).toShape.Vertex)
      (hp : Relation.ReflTransGen (τ b).toShape.Adjacent (Sum.inr (τ b).toShape.left) x) :
      normalSourcePartnerCopy τ l S C A D i j b (Sum.inr (τ b).toShape.left)=
        normalSourcePartnerCopy τ l S C A D i j b x := by
    induction hp with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (hstep _ _ h)
  exact (hreach _ (horizontal_source_connected hshape (Sum.inl q))).symm.trans
    (hreach _ (horizontal_source_connected hshape (Sum.inl r)))

 theorem normal_proper_source_has_other_source_mate :
    ∃(q : Fin (τ b).squares)(c : Fin ((τ b).interior+2))(h2 : 2≤(τ b).edge q c)
      (g : B)(a : Fin (τ g).squares)(e : Fin ((τ g).interior+2)),
      g≠b ∧(W.val.val (sourceSlot τ k l b q ⟨c,⟨0,by omega⟩⟩)).1=⟨g,Sum.inl (Sum.inl (a,e))⟩ := by
  obtain ⟨q0,q1,c0,c1,hq,hc,h20,h21⟩:=proper_horizontal_exists_two_h2_rows hshape
  let R (q : Fin (τ b).squares):=normalFiberPartner (rowLabel τ l S A) (Sum.inl ⟨b,q⟩)
  let T (c : Fin ((τ b).interior+2)):=normalFiberPartner (circleLabel τ l C D i j)
    (sourcePhysicalCircle τ l ⟨b,c⟩)
  have hr (q : Fin (τ b).squares) : TwoPhysicalRowFiber τ l S A (Sum.inl ⟨b,q⟩) (R q) := by
    have h:=normalFiberPartner_spec (rowLabel τ l S A) (Sum.inl ⟨b,q⟩) (hR q)
    exact ⟨h.1.symm,Ne.symm h.2.1,h.2.2⟩
  have ht (c : Fin ((τ b).interior+2)) : TwoPhysicalCircleFiber τ l C D i j
      (sourcePhysicalCircle τ l ⟨b,c⟩) (T c) := by
    have h:=normalFiberPartner_spec (circleLabel τ l C D i j)
      (sourcePhysicalCircle τ l ⟨b,c⟩) (hC c)
    exact ⟨h.1.symm,Ne.symm h.2.1,h.2.2⟩
  let u0 : SourceRowSlots (τ b) q0:=⟨c0,⟨0,by omega⟩⟩
  let u1 : SourceRowSlots (τ b) q1:=⟨c1,⟨0,by omega⟩⟩
  have h0:=normal_source_h2_mate_source_or_mark τ k l S C A D i j hanchor W b q0 c0
    (by omega) (R q0) (hr q0) (T c0) (ht c0)
  have h1:=normal_source_h2_mate_source_or_mark τ k l S C A D i j hanchor W b q1 c1
    (by omega) (R q1) (hr q1) (T c1) (ht c1)
  have hne (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q)
      (g : B) (a : Fin (τ g).squares) (e : Fin ((τ g).interior+2))
      (hm : (W.val.val (sourceSlot τ k l b q u)).1=⟨g,Sum.inl (Sum.inl (a,e))⟩) : g≠b := by
    intro hg
    subst g
    have hn:=congrArg Prod.fst (W.property (sourceSlot τ k l b q u))
    dsimp only at hn
    rw [hm] at hn
    change (S b) a.succ=(S b) q.succ at hn
    have ha:=Fin.succ_injective _ ((S b).injective hn)
    subst a
    exact source_slot_mate_row_ne τ k l S C A D i j W b q u (by rw [hm];rfl)
  rcases h0 with ⟨g,a,e,hm,_⟩|⟨g0,v0,hm0⟩
  · exact ⟨q0,c0,(by omega),g,a,e,hne q0 u0 g a e hm,hm⟩
  · rcases h1 with ⟨g,a,e,hm,_⟩|⟨g1,v1,hm1⟩
    · exact ⟨q1,c1,(by omega),g,a,e,hne q1 u1 g a e hm,hm⟩
    · have hp0:=source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q0⟩ (R q0) (hr q0) u0
      have hp1:=source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q1⟩ (R q1) (hr q1) u1
      have hcp:=normalSourcePartnerCopy_eq_of_fully_normal τ k l S C A D i j hanchor W b hshape hR hC q0 q1
      change physicalRowCopy τ l (R q0)=physicalRowCopy τ l (R q1) at hcp
      have hb0 : physicalRowCopy τ l (R q0)=g0 := by
        rw [←hp0,hm0,physicalRowCopy_factorRow];rfl
      have hb1 : physicalRowCopy τ l (R q1)=g1 := by
        rw [←hp1,hm1,physicalRowCopy_factorRow];rfl
      have hg : g0=g1:=hb0.symm.trans (hcp.trans hb1)
      have hn0:=congrArg Prod.fst (W.property (sourceSlot τ k l b q0 u0))
      have hn1:=congrArg Prod.fst (W.property (sourceSlot τ k l b q1 u1))
      dsimp only at hn0 hn1
      rw [hm0] at hn0
      rw [hm1] at hn1
      have hmarked (g : B) (v : Fin 2) :
          (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
            (NormalMarkedGram.markFactor τ l g v)).1=(S g) 0 := by
        fin_cases v <;> rfl
      rw [hmarked] at hn0 hn1
      change (S g0) 0=(S b) q0.succ at hn0
      change (S g1) 0=(S b) q1.succ at hn1
      rw [hg] at hn0
      have he:=(S b).injective (hn0.symm.trans hn1)
      exact (hq (Fin.succ_injective _ he)).elim
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `h2_factor_alignment` -/

section

/-! # Genuine whole-factor H₂ transport on a normal root-pair row

Outside the actual any-port H₁ receiver event, both original ports have
real degree-two receivers. Original coordinate injection distinguishes
the two possible marked-root H₂ factors. The actual normal generated row
then forces one common receiver factor, retaining the full original mates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B] {d m : ℕ}

 theorem originalFactorDegree_le_two (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (f : ProductFactor τ l) : productDegree τ k l f≤2 := by
  let zslot : Fin (productDegree τ k l f)→ CircleSlotFiber τ k l (factorCircle τ l f):=
    fun u=>⟨⟨f,u⟩,rfl⟩
  have hi : Function.Injective zslot:=by
    intro u v h
    exact Fin.ext (congrArg (fun z : CircleSlotFiber τ k l (factorCircle τ l f)=>z.val.2.val) h)
  have h:=Nat.card_le_card_of_injective zslot hi
  rw [Nat.card_fin] at h
  exact h.trans (physicalCircleSlotFiber_card_le_two τ k l hshape (factorCircle τ l f))

 theorem degree_two_factor_has_source_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (f : ProductFactor τ l) (hf : productDegree τ k l f=2) :
    ∃c : SourceCircles τ,factorCircle τ l f=Sum.inl c := by
  rcases f with ⟨b,f⟩
  cases f with
  | inr f=>change (1 : ℕ)=2 at hf;omega
  | inl f=>cases f with
    | inl f=>exact ⟨⟨b,f.2.succ.succ⟩,rfl⟩
    | inr u=>
      fin_cases u
      · change (1 : ℕ)=2 at hf;omega
      · change (1 : ℕ)=2 at hf;omega
      · exact ⟨⟨b,0⟩,rfl⟩
      · exact ⟨⟨b,1⟩,rfl⟩
      · change (1 : ℕ)=2 at hf;omega
      · change (1 : ℕ)=2 at hf;omega

 theorem degree_two_factor_row_coordinate_injective
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (f g : ProductFactor τ l) (hf : productDegree τ k l f=2) (hg : productDegree τ k l g=2)
    (hr : factorRow τ l f=factorRow τ l g)
    (hc : (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) f).2=
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) g).2) : f=g := by
  obtain ⟨⟨b,c⟩,hfc⟩:=degree_two_factor_has_source_circle τ k l f hf
  obtain ⟨⟨a,e⟩,hgc⟩:=degree_two_factor_has_source_circle τ k l g hg
  have hb : b=a:=by
    calc
      b=physicalCircleCopy τ l (factorCircle τ l f):=congrArg (physicalCircleCopy τ l) hfc.symm
      _=f.1:=physicalCircleCopy_factorCircle τ l f
      _=physicalRowCopy τ l (factorRow τ l f):=(physicalRowCopy_factorRow τ l f).symm
      _=physicalRowCopy τ l (factorRow τ l g):=congrArg (physicalRowCopy τ l) hr
      _=g.1:=physicalRowCopy_factorRow τ l g
      _=physicalCircleCopy τ l (factorCircle τ l g):=(physicalCircleCopy_factorCircle τ l g).symm
      _=a:=congrArg (physicalCircleCopy τ l) hgc
  subst a
  have hn : circleLabel τ l C D i j (factorCircle τ l f)=circleLabel τ l C D i j (factorCircle τ l g):=by
    rw [circleLabel_factorCircle,circleLabel_factorCircle]
    exact hc
  rw [hfc,hgc] at hn
  change (C b) c=(C b) e at hn
  have he:=(C b).injective hn
  apply factorRowCircle_injective τ l
  exact Prod.ext hr (hfc.trans ((congrArg (fun x=>(Sum.inl ⟨b,x⟩ : PhysicalCircle τ l)) he).trans hgc.symm))

 def H2AnyH1Receiver (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (f : ProductFactor τ l) (hf : productDegree τ k l f=2) : Prop :=
  ∃u : Fin 2,productDegree τ k l (P.val ⟨f,Fin.cast hf.symm u⟩).1=1

 theorem normal_h2_whole_factor_alignment
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (f : ProductFactor τ l) (hf : productDegree τ k l f=2)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l f)}=2)
    (hgood : ¬H2AnyH1Receiver τ k l W.val f hf) :
    ∃g : ProductFactor τ l,productDegree τ k l g=2 ∧g≠f ∧
      ∀u : Fin 2,(W.val.val ⟨f,Fin.cast hf.symm u⟩).1=g := by
  let z (u : Fin 2) : GlobalSlots (productDegree τ k l):=⟨f,Fin.cast hf.symm u⟩
  have hdeg (u : Fin 2) : productDegree τ k l (W.val.val (z u)).1=2 := by
    have hlo : 0< productDegree τ k l (W.val.val (z u)).1:=
      lt_of_le_of_lt (Nat.zero_le _) (W.val.val (z u)).2.isLt
    have hhi:=originalFactorDegree_le_two τ k l hshape (W.val.val (z u)).1
    have hn : productDegree τ k l (W.val.val (z u)).1≠1:=fun h=>hgood ⟨u,h⟩
    omega
  have hnum (u : Fin 2) :
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) (W.val.val (z u)).1).2=
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) f).2 := by
    exact congrArg Prod.snd (W.property (z u))
  have hne (u : Fin 2) : factorRow τ l (W.val.val (z u)).1≠factorRow τ l f := by
    intro he
    have hfac:=degree_two_factor_row_coordinate_injective τ k l S C A D i j
      (W.val.val (z u)).1 f (hdeg u) hf he (hnum u)
    exact W.val.property.2 (z u) hfac
  let R:=Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l f)
  let r:=factorRow τ l (W.val.val (z 0)).1
  have hr : Quotient.mk (generatedRowSetoid τ k l W.val) r=R:=Quotient.sound (generatedRowSetoid_mate τ k l W.val (z 0))
  let V:={a : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) a=R}
  let a0 : V:=⟨factorRow τ l f,rfl⟩
  let a1 : V:=⟨r,hr⟩
  have h10 : a1≠a0:=by intro h;exact hne 0 (congrArg Subtype.val h)
  obtain ⟨v,hv,hunique⟩:=(Nat.card_eq_two_iff' a0).mp hnormal
  have hrows (u : Fin 2) : factorRow τ l (W.val.val (z u)).1=r := by
    let a : V:=⟨factorRow τ l (W.val.val (z u)).1,Quotient.sound (generatedRowSetoid_mate τ k l W.val (z u))⟩
    have ha : a≠a0:=by intro h;exact hne u (congrArg Subtype.val h)
    exact congrArg Subtype.val ((hunique a ha).trans (hunique a1 h10).symm)
  refine ⟨(W.val.val (z 0)).1,hdeg 0,W.val.property.2 (z 0),?_⟩
  intro u
  exact degree_two_factor_row_coordinate_injective τ k l S C A D i j
    (W.val.val (z u)).1 (W.val.val (z 0)).1 (hdeg u) (hdeg 0) (hrows u)
    ((hnum u).trans (hnum 0).symm)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
