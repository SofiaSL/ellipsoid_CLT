import graph.vertical.root.pair.geometry.gram_slot_transport
import graph.vertical.root.pair.backbone.slot_chart

/-!
# Angular

This module collects the following parts, each in its own section:

- `angular_partition`: The two genuine incoming backbone columns are exactly the exterior side of the introduced row. This is proved on the actual wrapped graph, using root deletion and the exact exterior-side transport thr
- `angular_flip`: The genuine source angular transition exchanges the two literal ports within the incoming or outgoing backbone half. The proof uses the actual parent/descendant slot chart and intrinsic exterior parti
-/

/-! ## `angular_partition` -/

section

/-! The two genuine incoming backbone columns are exactly the exterior
side of the introduced row. This is proved on the actual wrapped graph,
using root deletion and the exact exterior-side transport through wraps;
no horizontal-shape assertion is imposed on an introduced stem. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit BipartiteShape

private theorem backbone_zero_exterior_iff (σ : FramedShape) (r : ℕ) (u : Fin 4) :
    (FramedShape.stem r σ.wrap).toShape.ExteriorVertex (stemBackboneRow σ r 0)
      (Sum.inr (backboneColumn σ r 0 u)) ↔ u.val < 2 := by
  let τ := FramedShape.stem r σ.wrap
  have hs : 0 < τ.squares := by
    dsimp only [τ]
    rw [FramedShape.stem_squares]
    change 0 < r + (σ.squares + 1)
    omega
  have hr : stemBackboneRow σ r 0 = FramedShape.rootSquare τ hs := Fin.ext rfl
  change τ.toShape.ExteriorVertex (stemBackboneRow σ r 0)
    (Sum.inr (backboneColumn σ r 0 u)) ↔ u.val < 2
  rw [hr]
  refine (FramedShape.root_exteriorCircle_iff τ
    (FramedShape.stem_rootedBoundary r (FramedShape.wrap_rootedBoundary σ)) hs
    (backboneColumn σ r 0 u)).trans ?_
  constructor
  · rintro (h | h)
    · have hv := congrArg Fin.val h
      change 2 * 0 + u.val = 0 at hv
      omega
    · have hv := congrArg Fin.val h
      change 2 * 0 + u.val = 1 at hv
      omega
  · intro hu
    have hcases : u.val = 0 ∨ u.val = 1 := by omega
    rcases hcases with h | h
    · left
      apply Fin.ext
      change 2 * 0 + u.val = 0
      omega
    · right
      apply Fin.ext
      change 2 * 0 + u.val = 1
      omega

private theorem backbone_wrap_exterior_iff (σ : FramedShape) (r : ℕ)
    (a : Fin (r + 1)) (u : Fin 4) :
    (FramedShape.stem (r + 1) σ.wrap).toShape.ExteriorVertex
      (stemBackboneRow σ (r + 1) a.succ)
      (Sum.inr (backboneColumn σ (r + 1) a.succ u)) ↔
    (FramedShape.stem r σ.wrap).toShape.ExteriorVertex (stemBackboneRow σ r a)
      (Sum.inr (backboneColumn σ r a u)) := by
  let τ := FramedShape.stem r σ.wrap
  have hr : τ.wrapEmbedding.square (stemBackboneRow σ r a) =
      stemBackboneRow σ (r + 1) a.succ := by
    apply Fin.ext
    change a.val + 1 = a.val + 1
    rfl
  have hc : τ.wrapEmbedding.circle (backboneColumn σ r a u) =
      backboneColumn σ (r + 1) a.succ u := by
    apply Fin.ext
    change (2 * a.val + u.val) + 2 = 2 * (a.val + 1) + u.val
    omega
  have h := FramedShape.wrap_exteriorVertex_iff τ (stemBackboneRow σ r a)
    (Sum.inr (backboneColumn σ r a u))
  change τ.wrap.toShape.ExteriorVertex (τ.wrapEmbedding.square (stemBackboneRow σ r a))
    (Sum.inr (τ.wrapEmbedding.circle (backboneColumn σ r a u))) ↔
      τ.toShape.ExteriorVertex (stemBackboneRow σ r a) (Sum.inr (backboneColumn σ r a u)) at h
  rw [hr, hc] at h
  exact h

/-- The actual parent/descendant partition of every introduced four-slot
row is its literal first/last pair of columns. -/
theorem backboneColumn_exterior_iff (σ : FramedShape) (r : ℕ)
    (a : Fin (r + 1)) (u : Fin 4) :
    (FramedShape.stem r σ.wrap).toShape.ExteriorVertex (stemBackboneRow σ r a)
      (Sum.inr (backboneColumn σ r a u)) ↔ u.val < 2 := by
  induction r with
  | zero =>
    have ha : a = 0 := Fin.ext (by omega)
    subst a
    exact backbone_zero_exterior_iff σ 0 u
  | succ r ih =>
    refine Fin.cases (backbone_zero_exterior_iff σ (r + 1) u) (fun a => ?_) a
    exact (backbone_wrap_exterior_iff σ r a u).trans (ih a)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `angular_flip` -/

section

/-! The genuine source angular transition exchanges the two literal
ports within the incoming or outgoing backbone half. The proof uses the
actual parent/descendant slot chart and intrinsic exterior partition. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit BipartiteShape RootPairAngular
namespace RootPairTrace
variable {B : Type} [Fintype B]

omit [Fintype B] in
private theorem oldSlots_source_side (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (q : Fin (τ b).squares) (e u : Fin 2) :
    (τ b).toShape.ExteriorVertex q (Sum.inr
      ((sourceRowSlotsEquiv τ κ l b q).symm (oldSlotsEquiv τ κ l G b q (e,u))).1) ↔ e = 0 := by
  have hcases : e = 0 ∨ e = 1 := by
    have h := e.isLt
    by_cases hz : e.val = 0
    · exact Or.inl (Fin.ext hz)
    · exact Or.inr (Fin.ext (by omega))
  rcases hcases with rfl | rfl
  · have he : (sourceRowSlotsEquiv τ κ l b q).symm (oldSlotsEquiv τ κ l G b q (0,u)) =
        (SourceGeometry.parentSlotsEquiv (G b) q u).val := by
      apply (sourceRowSlotsEquiv τ κ l b q).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact oldSlotsEquiv_parent τ κ l G b q u
    rw [he]
    exact iff_of_true (SourceGeometry.parentSlotsEquiv (G b) q u).property rfl
  · have he : (sourceRowSlotsEquiv τ κ l b q).symm (oldSlotsEquiv τ κ l G b q (1,u)) =
        (SourceGeometry.descendantSlotsEquiv (G b) q u).val := by
      apply (sourceRowSlotsEquiv τ κ l b q).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact oldSlotsEquiv_descendant τ κ l G b q u
    rw [he]
    exact iff_of_false (SourceGeometry.descendantSlotsEquiv (G b) q u).property (by decide)

omit [Fintype B] in
/-- On an old source row the genuine angular transition stays on its
actual parent/descendant side, moves the slot, and retains the row. -/
theorem matching_source_side (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (q : Fin (τ b).squares)
    (z : SourceRowSlots (τ b) q) :
    ∃w : SourceRowSlots (τ b) q,
      (matching τ κ l G).val (sourceSlot τ κ l b q z) = sourceSlot τ κ l b q w ∧
      w ≠ z ∧ ((τ b).toShape.ExteriorVertex q (Sum.inr w.1) ↔
        (τ b).toShape.ExteriorVertex q (Sum.inr z.1)) := by
  let F := sourceRowSlotsEquiv τ κ l b q
  let E := oldSlotsEquiv τ κ l G b q
  let x := E.symm (F z)
  let w := F.symm (E (x.1,Equiv.swap (0 : Fin 2) 1 x.2))
  have he : (E x).val = sourceSlot τ κ l b q z := congrArg Subtype.val (E.apply_symm_apply (F z))
  have hw : sourceSlot τ κ l b q w = (E (x.1,Equiv.swap (0 : Fin 2) 1 x.2)).val :=
    congrArg Subtype.val (F.apply_symm_apply (E (x.1,Equiv.swap (0 : Fin 2) 1 x.2)))
  have hm : (matching τ κ l G).val (sourceSlot τ κ l b q z) = sourceSlot τ κ l b q w := by
    have h := matching_row_chart τ κ l G (Sum.inl ⟨b,q⟩) x.1 x.2
    change (matching τ κ l G).val (E x).val = (E (x.1,Equiv.swap (0 : Fin 2) 1 x.2)).val at h
    rw [he,←hw] at h
    exact h
  refine ⟨w,hm,?_,?_⟩
  · intro h
    exact (matching τ κ l G).property.2 (sourceSlot τ κ l b q z)
      (hm.trans (congrArg (sourceSlot τ κ l b q) h))
  · have hz : F.symm (E x) = z := by
      rw [show E x = F z from E.apply_symm_apply (F z),Equiv.symm_apply_apply]
    have h0 := oldSlots_source_side τ κ l G b q x.1 x.2
    have h1 := oldSlots_source_side τ κ l G b q x.1 (Equiv.swap (0 : Fin 2) 1 x.2)
    change (τ b).toShape.ExteriorVertex q (Sum.inr w.1) ↔ x.1 = 0 at h1
    change (τ b).toShape.ExteriorVertex q (Sum.inr (F.symm (E x)).1) ↔ x.1 = 0 at h0
    rw [hz] at h0
    exact h1.trans h0.symm

def backbonePortFlip (u : Fin 4) : Fin 4 :=
  ⟨if u.val % 2 = 0 then u.val + 1 else u.val - 1,by
    have h := u.isLt
    split_ifs <;> omega⟩

omit [Fintype B] in
/-- The canonical angular involution acts on actual introduced ports,
independently of either arbitrary enumeration of its two-element sides. -/
theorem matching_backboneSourceSlot
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (stemFamily σ r b)) (b : B) (a : Fin (r b + 1)) (u : Fin 4) :
    (matching (stemFamily σ r) κ l G).val
      (sourceSlot (stemFamily σ r) κ l b (stemBackboneRow (σ b) (r b) a)
        (backboneSourceSlot (σ b) (r b) a u)) =
      sourceSlot (stemFamily σ r) κ l b (stemBackboneRow (σ b) (r b) a)
        (backboneSourceSlot (σ b) (r b) a (backbonePortFlip u)) := by
  obtain ⟨w,hm,hn,hs⟩ := matching_source_side (stemFamily σ r) κ l G b
    (stemBackboneRow (σ b) (r b) a) (backboneSourceSlot (σ b) (r b) a u)
  obtain ⟨v,hv⟩ := backboneSourceSlot_covers (σ b) (r b) a w
  have hvne : v ≠ u := by
    intro he
    apply hn
    exact hv.symm.trans (congrArg (backboneSourceSlot (σ b) (r b) a) he)
  rw [←hv] at hs
  change (FramedShape.stem (r b) (σ b).wrap).toShape.ExteriorVertex (stemBackboneRow (σ b) (r b) a)
    (Sum.inr (backboneColumn (σ b) (r b) a v)) ↔
    (FramedShape.stem (r b) (σ b).wrap).toShape.ExteriorVertex (stemBackboneRow (σ b) (r b) a)
      (Sum.inr (backboneColumn (σ b) (r b) a u)) at hs
  rw [backboneColumn_exterior_iff,backboneColumn_exterior_iff] at hs
  have hval : v = backbonePortFlip u := by
    apply Fin.ext
    have hu := u.isLt
    have hv' := v.isLt
    have hne : v.val ≠ u.val := fun he => hvne (Fin.ext he)
    change v.val = if u.val % 2 = 0 then u.val + 1 else u.val - 1
    split_ifs <;> omega
  exact hm.trans (congrArg
    (sourceSlot (stemFamily σ r) κ l b (stemBackboneRow (σ b) (r b) a))
    (hv.symm.trans (congrArg (backboneSourceSlot (σ b) (r b) a) hval)))

end RootPairTrace
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
