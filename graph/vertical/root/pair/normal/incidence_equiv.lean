import graph.vertical.root.pair.backbone.slot_chart

/-! # Exact original incidence fibers of a normal matched source run

The actual Wick map identifies each source incidence with the complete
physical receiver-row/circle incidence. Full four-slot row transport
supplies surjectivity; injectivity of the original coordinate labels
forces its inverse back to the specified source column. No target edge
multiplicity or incidence-preserving decoder is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit

variable {B : Type*}

abbrev PhysicalIncidenceSlots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (a : PhysicalRow τ l) (c : PhysicalCircle τ l):=
  {z : GlobalSlots (productDegree τ k l) // factorRow τ l z.1=a ∧ factorCircle τ l z.1=c}

variable [Fintype B] {d m : ℕ}

/-- The true source incidence is equivalent to the full original target
incidence, with the original mates in both directions. -/
theorem exists_normal_backbone_incidence_equiv
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (a : Fin (r b+1)) (c : Fin ((stemFamily σ r b).interior+2))
    (y : StemReceiverRow r l) (t : PhysicalCircle (stemFamily σ r) l)
    (hr : TwoPhysicalRowFiber (stemFamily σ r) l S A (Sum.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩)
      (stemReceiverPhysical σ r l y))
    (ht : TwoPhysicalCircleFiber (stemFamily σ r) l C D i j
      (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩) t) :
    ∃e : Fin ((stemFamily σ r b).edge (stemBackboneRow (σ b) (r b) a) c)≃
      PhysicalIncidenceSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y) t,
      (∀u,(e u).val=W.val.val (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) ⟨c,u⟩)) ∧
      (∀z,W.val.val z.val=sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) ⟨c,e.symm z⟩) := by
  obtain ⟨E,hE,hEr⟩:=normal_backbone_row_slot_equiv σ r k l S C A D i j hanchor W b a y hr
  let f : Fin ((stemFamily σ r b).edge (stemBackboneRow (σ b) (r b) a) c)→
      PhysicalIncidenceSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y) t:=
    fun u=>⟨W.val.val (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) ⟨c,u⟩),
      source_row_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j hanchor W
        ⟨b,stemBackboneRow (σ b) (r b) a⟩ _ hr ⟨c,u⟩,
      source_circle_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j W b
        (stemBackboneRow (σ b) (r b) a) ⟨c,u⟩ t ht⟩
  have hfinj : Function.Injective f := by
    intro u v he
    have hs:=sourceSlot_injective (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a)
      ((W.val.val).injective (congrArg Subtype.val he))
    have hv:=congrArg (fun z : SourceRowSlots (stemFamily σ r b) (stemBackboneRow (σ b) (r b) a)=>z.2.val) hs
    exact Fin.ext hv
  have hfsurj : Function.Surjective f := by
    intro z
    obtain ⟨u,hu⟩:=E.surjective ⟨z.val,z.property.1⟩
    have hmate : W.val.val (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) u)=z.val:=
      (hE u).symm.trans (congrArg Subtype.val hu)
    have hlabel : circleLabel (stemFamily σ r) l C D i j t=
        circleLabel (stemFamily σ r) l C D i j (sourcePhysicalCircle (stemFamily σ r) l ⟨b,u.1⟩) := by
      have hh:=(circleLabel_factorCircle (stemFamily σ r) l S C A D i j
        (W.val.val (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) u)).1).trans
          (congrArg Prod.snd (W.property (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) u)))
      rw [hmate,z.property.2] at hh
      exact hh
    have hc : u.1=c := by
      have hh:=hlabel.symm.trans ht.sameLabel.symm
      change (C b) u.1.succ.succ=(C b) c.succ.succ at hh
      have hv:=congrArg Fin.val ((C b).injective hh)
      apply Fin.ext
      change u.1.val+1+1=c.val+1+1 at hv
      omega
    rcases u with ⟨cu,ou⟩
    change cu=c at hc
    subst cu
    exact ⟨ou,Subtype.ext hmate⟩
  let e:=Equiv.ofBijective f ⟨hfinj,hfsurj⟩
  refine ⟨e,(fun _=>rfl),?_⟩
  intro z
  have he:=congrArg Subtype.val (e.apply_symm_apply z)
  change W.val.val (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) ⟨c,e.symm z⟩)=z.val at he
  have hh:=congrArg W.val.val he
  rw [W.val.property.1] at hh
  exact hh.symm

/-- Actual target incidence multiplicity equals the original source index. -/
theorem normal_backbone_incidence_card
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (a : Fin (r b+1)) (c : Fin ((stemFamily σ r b).interior+2))
    (y : StemReceiverRow r l) (t : PhysicalCircle (stemFamily σ r) l)
    (hr : TwoPhysicalRowFiber (stemFamily σ r) l S A (Sum.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩)
      (stemReceiverPhysical σ r l y))
    (ht : TwoPhysicalCircleFiber (stemFamily σ r) l C D i j
      (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩) t) :
    Nat.card (PhysicalIncidenceSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y) t)=
      (stemFamily σ r b).edge (stemBackboneRow (σ b) (r b) a) c := by
  obtain ⟨e,he,her⟩:=exists_normal_backbone_incidence_equiv σ r k l S C A D i j hanchor W b a c y t hr ht
  rw [←Nat.card_congr e]
  exact Nat.card_fin _

end EllipsoidFitting.Graph.VerticalRootPairGramWick
