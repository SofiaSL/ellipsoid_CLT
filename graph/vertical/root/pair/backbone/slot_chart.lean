import graph.vertical.root.pair.stem.neighbor_transport

/-! # Full four-port charts on actual introduced source rows

Each introduced row has four original first-Hermite slots, regardless of
the horizontal source attached beyond the stem. This local fact avoids a
regularity premise on unrelated original source rows. A genuine normal
Wick row map onto any allowed receiver is therefore a full equivalence.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload

/-- The four actual column addresses at an introduced source depth. -/
def backboneColumn (σ : FramedShape) (r : ℕ) (a : Fin (r+1)) (u : Fin 4) :
    Fin ((FramedShape.stem r σ.wrap).interior+2):=
  ⟨2*a.val+u.val,by
    have ha:=a.isLt
    have hu:=u.isLt
    have hs:=stem_wrap_eq_succ σ r
    have hc : 2*a.val+u.val<(FramedShape.stem (r+1) σ).interior+2:=by
      rw [stem_circle_count]
      omega
    exact lt_of_lt_of_eq hc (congrArg (fun T : FramedShape=>T.interior+2) hs).symm⟩

theorem backboneColumn_edge (σ : FramedShape) (r : ℕ) (a : Fin (r+1)) (u : Fin 4) :
    (FramedShape.stem r σ.wrap).edge (stemBackboneRow σ r a) (backboneColumn σ r a u)=1 := by
  have hs:=stem_wrap_eq_succ σ r
  have hc : 2*a.val+u.val<(FramedShape.stem (r+1) σ).interior+2:=by
    rw [←hs]
    exact (backboneColumn σ r a u).isLt
  have he:=stem_backbone_edge_eq σ (r+1) a.val (2*a.val+u.val) a.isLt hc
  have hu:=u.isLt
  have hnew : (FramedShape.stem (r+1) σ).edge a.val (2*a.val+u.val)=1:=by
    rw [he]
    split_ifs <;> omega
  change (FramedShape.stem r σ.wrap).edge a.val (2*a.val+u.val)=1
  exact (congrArg (fun T : FramedShape=>T.edge a.val (2*a.val+u.val)) hs).trans hnew

def backboneSourceSlot (σ : FramedShape) (r : ℕ) (a : Fin (r+1)) (u : Fin 4) :
    SourceRowSlots (FramedShape.stem r σ.wrap) (stemBackboneRow σ r a):=
  ⟨backboneColumn σ r a u,⟨0,by rw [backboneColumn_edge];omega⟩⟩

private theorem sourceRowSlot_ext {σ : FramedShape} {q : Fin σ.squares}
    (x y : SourceRowSlots σ q) (hc : x.1=y.1) (ho : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨c,o⟩
  rcases y with ⟨c',o'⟩
  change c=c' at hc
  subst c'
  have he : o=o':=Fin.ext ho
  subst o'
  rfl

theorem backboneSourceSlot_injective (σ : FramedShape) (r : ℕ) (a : Fin (r+1)) :
    Function.Injective (backboneSourceSlot σ r a) := by
  intro u v h
  have hh:=congrArg (fun z : SourceRowSlots (FramedShape.stem r σ.wrap) (stemBackboneRow σ r a)=>z.1.val) h
  change 2*a.val+u.val=2*a.val+v.val at hh
  apply Fin.ext
  omega

/-- The chart covers every original slot of the introduced source row. -/
theorem backboneSourceSlot_covers (σ : FramedShape) (r : ℕ) (a : Fin (r+1))
    (z : SourceRowSlots (FramedShape.stem r σ.wrap) (stemBackboneRow σ r a)) :
    ∃u : Fin 4,backboneSourceSlot σ r a u=z := by
  have hs:=stem_wrap_eq_succ σ r
  have hc : z.1.val<(FramedShape.stem (r+1) σ).interior+2:=by
    rw [←hs]
    exact z.1.isLt
  have he:=stem_backbone_edge_eq σ (r+1) a.val z.1.val a.isLt hc
  have hp : 0<(FramedShape.stem r σ.wrap).edge a.val z.1.val:=by
    have hz:=z.2.isLt
    change z.2.val<(FramedShape.stem r σ.wrap).edge a.val z.1.val at hz
    omega
  have hp' : 0<(FramedShape.stem (r+1) σ).edge a.val z.1.val:=
    lt_of_lt_of_eq hp (congrArg (fun T : FramedShape=>T.edge a.val z.1.val) hs)
  rw [he] at hp'
  have hb : 2*a.val≤ z.1.val ∧ z.1.val<2*a.val+4 := by
    by_contra hn
    simp only [hn,ite_false] at hp'
    omega
  let u : Fin 4:=⟨z.1.val-2*a.val,by omega⟩
  have hcol : backboneColumn σ r a u=z.1:=by
    apply Fin.ext
    change 2*a.val+(z.1.val-2*a.val)=z.1.val
    omega
  refine ⟨u,sourceRowSlot_ext _ _ hcol ?_⟩
  have hz:=z.2.isLt
  have hd : (FramedShape.stem r σ.wrap).edge (stemBackboneRow σ r a) z.1=1:=by
    rw [←hcol]
    exact backboneColumn_edge σ r a u
  have hz1 : z.2.val<1:=lt_of_lt_of_eq hz hd
  change 0=z.2.val
  omega

noncomputable def backboneSourceSlotsEquiv (σ : FramedShape) (r : ℕ) (a : Fin (r+1)) :
    Fin 4≃SourceRowSlots (FramedShape.stem r σ.wrap) (stemBackboneRow σ r a):=
  Equiv.ofBijective (backboneSourceSlot σ r a)
    ⟨backboneSourceSlot_injective σ r a,backboneSourceSlot_covers σ r a⟩

theorem backboneSourceSlots_card (σ : FramedShape) (r : ℕ) (a : Fin (r+1)) :
    Nat.card (SourceRowSlots (FramedShape.stem r σ.wrap) (stemBackboneRow σ r a))=4 := by
  rw [←Nat.card_congr (backboneSourceSlotsEquiv σ r a)]
  exact Nat.card_fin 4

variable {B : Type*}

/-- Allowed receivers have four actual slots without any global source-row
regularity assumption. -/
theorem stemReceiverPhysicalSlots_card_four (σ : B→ FramedShape) (r : B→ℕ)
    (k : B→ Fin 3) (l : B→ℕ) (y : StemReceiverRow r l) :
    Nat.card (PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y))=4 := by
  cases y with
  | inl y=>
    rcases y with ⟨b,a⟩
    change Nat.card (PhysicalRowSlots (stemFamily σ r) k l (Sum.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩))=4
    rw [←Nat.card_congr (sourceRowSlotsEquiv (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a))]
    exact backboneSourceSlots_card (σ b) (r b) a
  | inr y=>
    rcases y with ⟨b,a⟩
    exact freeRowSlots_card (stemFamily σ r) k l b a

/-- Every original target-row slot is an actual mate of one source-run
slot. The reverse identity comes from the original Wick involution. -/
theorem normal_backbone_row_slot_equiv [Fintype B] {d m : ℕ}
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (a : Fin (r b+1)) (y : StemReceiverRow r l)
    (hr : TwoPhysicalRowFiber (stemFamily σ r) l S A (Sum.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩)
      (stemReceiverPhysical σ r l y)) :
    ∃e : SourceRowSlots (stemFamily σ r b) (stemBackboneRow (σ b) (r b) a)≃
      PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y),
      (∀u,(e u).val=W.val.val (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) u)) ∧
      (∀z,W.val.val z.val=sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) (e.symm z)) := by
  let f : SourceRowSlots (stemFamily σ r b) (stemBackboneRow (σ b) (r b) a)→
      PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y):=
    fun u=>⟨W.val.val (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) u),
      source_row_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j hanchor W
        ⟨b,stemBackboneRow (σ b) (r b) a⟩ _ hr u⟩
  have hinj : Function.Injective f := by
    intro u v he
    exact sourceSlot_injective (stemFamily σ r) k l b _ ((W.val.val).injective (congrArg Subtype.val he))
  have hcard : Fintype.card (SourceRowSlots (stemFamily σ r b) (stemBackboneRow (σ b) (r b) a))=
      Fintype.card (PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y)) := by
    have hh:=(backboneSourceSlots_card (σ b) (r b) a).trans
      (stemReceiverPhysicalSlots_card_four σ r k l y).symm
    simpa only [Nat.card_eq_fintype_card] using hh
  let e:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hcard⟩)
  refine ⟨e,(fun _=>rfl),?_⟩
  intro z
  have he:=congrArg Subtype.val (e.apply_symm_apply z)
  change W.val.val (sourceSlot (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) (e.symm z))=z.val at he
  have hh:=congrArg W.val.val he
  rw [W.val.property.1] at hh
  exact hh.symm

end EllipsoidFitting.Graph.VerticalRootPairGramWick
