import roadmap.critical_fixed_head_contact
import roadmap.critical_head_shared_left

/-! # Saturation at a physical column shared with a fixed-partner head

A head sends every Wick slot at this column to its fixed partner. When it
fills the partner's available degree, any third group needs a fourth partner. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins
open private slot_groups from graph.polynomial.horizontal.chain_pairs
open private native_col_card filtered_column_card circleMap_block from graph.polynomial.horizontal.chain

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

private abbrev columnFiber (flip : Fin 4 → Bool) (u : ProfileGroup) (t : Quotient p.circle) :=
  {a : FourierSlotOccurrence (Shapes ts) // chainSlotGroup flip a=u ∧ chainColumn (p:=p) a=t}

private theorem columnFiber_nonempty {u : ProfileGroup} {t : Quotient p.circle} (hu : u ∈ nativeColGroups flip t) :
    Nonempty (columnFiber flip u t) := by
  obtain ⟨⟨k,c⟩,ht,hg⟩ := (mem_vertexGroups ..).mp hu
  obtain ⟨r,hr⟩ := Cactus.encode_circle_not_isolated (ts k) c
  exact ⟨⟨⟨⟨k,r,c⟩,⟨0,Nat.pos_of_ne_zero hr⟩⟩,hg,ht⟩⟩

private theorem four_at_saturated_column (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    {t : Quotient p.circle} {u v g : ProfileGroup} (huv : u ≠ v) (hgu : g ≠ u) (hgv : g ≠ v)
    (hu : u ∈ nativeColGroups flip t) (hv : v ∈ nativeColGroups flip t) (hg : g ∈ nativeColGroups flip t)
    (hfixed : ∀ a : columnFiber flip u t, chainSlotGroup flip (W.mate a.val) = v)
    (hsat : Nat.card (columnFiber flip v t) ≤ Nat.card (columnFiber flip u t)) :
    4 ≤ (nativeColGroups flip t).card := by
  let A := columnFiber flip u t
  let B := columnFiber flip v t
  let matchSlot (a : A) : B := ⟨W.mate a.val,hfixed a,(W.mate_circle_class a.val).trans a.property.2⟩
  have hinj : Function.Injective matchSlot := fun x y he =>
    Subtype.ext (W.mate_involutive.injective (congrArg Subtype.val he))
  have hsur : Function.Surjective matchSlot := by
    apply (Fintype.bijective_iff_injective_and_card matchSlot).mpr ⟨hinj,?_⟩ |>.2
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective _ hinj).antisymm hsat
  obtain ⟨a⟩ := columnFiber_nonempty hg
  let w := chainSlotGroup flip (W.mate a.val)
  have hwg : w ≠ g := fun he => recoveredPatternSector_mate_group_ne h W a.val (he.trans a.property.1.symm)
  have hcol : chainColumn (p:=p) (W.mate a.val) = t := (W.mate_circle_class a.val).trans a.property.2
  have hwu : w ≠ u := by
    intro he
    have hh := hfixed ⟨W.mate a.val,he,hcol⟩
    change chainSlotGroup flip (W.mate (W.mate a.val))=v at hh
    rw [W.mate_involutive a.val] at hh
    exact hgv (a.property.1.symm.trans hh)
  have hwv : w ≠ v := by
    intro he
    obtain ⟨b,hb⟩ := hsur ⟨W.mate a.val,he,hcol⟩
    have he := W.mate_involutive.injective (show W.mate b.val = W.mate a.val from congrArg Subtype.val hb)
    exact hgu (a.property.1.symm.trans (he ▸ b.property.1))
  have hw : w ∈ nativeColGroups flip t := hcol ▸ (slot_groups (p:=p) (flip:=flip) (W.mate a.val)).2
  have sub : ({w,g,u,v} : Finset ProfileGroup) ⊆ nativeColGroups flip t :=
    Finset.insert_subset hw (Finset.insert_subset hg (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
  simpa [hwg,hwu,hwv,hgu,hgv,huv] using Finset.card_le_card sub

private theorem head_circle_unique (h : recoveredPatternSector ts C flip p) (i : Fin 4)
    (a : Fin (horizontalSourceShape ts flip i).toShape.circles) (b : CircleOccurrence (Shapes ts))
    (hg : horizontalChainGroup flip b.1=(i,true)) (ht : Quotient.mk p.circle b = horizontalSourceCircleClasses h i a) :
    b = horizontalCopyCircleEquiv ts flip ⟨i,⟨0,a⟩⟩ := by
  obtain ⟨⟨j,⟨k,c⟩⟩,rfl⟩ := (horizontalCopyCircleEquiv ts flip).surjective b
  rw [horizontalCopyCircle_group] at hg
  obtain ⟨rfl,hk⟩ := Prod.mk.inj hg
  have hk' : k=0 := of_decide_eq_true hk
  subst k
  have hc : c=a := (horizontalSourceCircleClasses h j).injective ht
  subst c
  rfl

/-- Exact column degree of a complete head at its own oriented column. -/
theorem source_column_fiber_card (h : recoveredPatternSector ts C flip p) (i : Fin 4)
    (a : Fin (horizontalSourceShape ts flip i).toShape.circles) :
    Nat.card (columnFiber flip (i,true) (horizontalSourceCircleClasses h i a)) = if a.val < 2 then 1 else 2 := by
  let t := horizontalSourceCircleClasses h i a
  let z := horizontalCopyCircleEquiv ts flip ⟨i,⟨0,a⟩⟩
  let P := fun b : CircleOccurrence (Shapes ts) => horizontalChainGroup flip b.1=(i,true) ∧ Quotient.mk p.circle b=t
  change Nat.card {x : FourierSlotOccurrence (Shapes ts) // P (slotCircle ts x)} = _
  rw [filtered_column_card ts P,Finset.sum_eq_single z]
  · have hz : P z := ⟨by simp [z,horizontalCopyCircle_group],rfl⟩
    rw [ite_eq_left hz]
    exact native_col_card ts flip i ⟨0,a⟩
  · intro b _ hn
    exact ite_eq_right (fun hb => hn (head_circle_unique h i a b hb.1 hb.2))
  · simp

private theorem sends_head_to_partner (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (i : Fin 4) (v : ProfileGroup)
    (hp : ∀ r : Fin (Shapes ts (nativeHeadBlock flip i)).squares,
      nativeRowGroups flip (Quotient.mk p.square ⟨nativeHeadBlock flip i,r⟩) = {(i,true),v})
    (a : Fin (horizontalSourceShape ts flip i).toShape.circles) :
    ∀ x : columnFiber flip (i,true) (horizontalSourceCircleClasses h i a), chainSlotGroup flip (W.mate x.val)=v := by
  intro x
  have hu := head_circle_unique h i a (slotCircle ts x.val) x.property.1 x.property.2
  have hpos : x.val.1.1 = nativeHeadBlock flip i := by
    apply (congrArg Sigma.fst hu).trans
    rw [circleMap_block]
    cases hh : flip i <;> simp [nativeHeadBlock,hh]
  have hr (x : SquareOccurrence (Shapes ts)) (hx : x.1 = nativeHeadBlock flip i) :
      nativeRowGroups flip (Quotient.mk p.square x) = {(i,true),v} := by
    rcases x with ⟨k,r⟩
    cases hx
    exact hp r
  have hset : nativeRowGroups flip (chainRow (p:=p) x.val) = {(i,true),v} := hr (slotSquare ts x.val) hpos
  have hm := (slot_groups (p:=p) (flip:=flip) (W.mate x.val)).1
  change chainSlotGroup flip (W.mate x.val) ∈ nativeRowGroups flip (chainRow (W.mate x.val)) at hm
  rw [show chainRow (W.mate x.val) = chainRow x.val from W.mate_square_class x.val,
    hset,Finset.mem_insert,Finset.mem_singleton] at hm
  exact hm.resolve_left (fun he => recoveredPatternSector_mate_group_ne h W x.val (he.trans x.property.1.symm))

/-- A nonfresh second contact between a fixed foreign-partner head and its own
tail belongs to at least four native groups. In the interior the head fills
both slots of its partner. At the outer seam it shares a degree-one column
with another head, which either supplies a fourth group or is itself full. -/
theorem fixed_head_nonfresh_column_four (h : recoveredPatternSector ts C (alternatingFlip 2) p)
    (W : OverlapWickWitness p) (i : Fin 4) (v : ProfileGroup) (hu : v ≠ (i,true)) (ht : v ≠ (i,false))
    (hp : ∀ r : Fin (Shapes ts (nativeHeadBlock (alternatingFlip 2) i)).squares,
      nativeRowGroups (alternatingFlip 2) (Quotient.mk p.square ⟨nativeHeadBlock (alternatingFlip 2) i,r⟩) = {(i,true),v})
    (a : Fin (horizontalSourceShape ts (alternatingFlip 2) i).toShape.circles)
    (ha : a ≠ (horizontalSourceShape ts (alternatingFlip 2) i).toShape.right)
    (hT : (i,false) ∈ nativeColGroups (alternatingFlip 2) (horizontalSourceCircleClasses h i a)) :
    4 ≤ (nativeColGroups (alternatingFlip 2) (horizontalSourceCircleClasses h i a)).card := by
  let flip := alternatingFlip 2
  let σ (i : Fin 4) := horizontalSourceShape ts flip i
  let t := horizontalSourceCircleClasses h i a
  obtain ⟨hH,hV⟩ := fixed_head_column_partner h W i v hp a
  have saturated : Nat.card (columnFiber flip v t) ≤ Nat.card (columnFiber flip (i,true) t) →
      4 ≤ (nativeColGroups flip t).card :=
    four_at_saturated_column h W hu.symm (by simp : (i,false) ≠ (i,true)) ht.symm hH hV hT
      (sends_head_to_partner h W i v hp a)
  change 4 ≤ (nativeColGroups flip t).card
  by_cases hl : a = (σ i).toShape.left
  · obtain ⟨j,hij,he⟩ := source_left_companion h i
    have hjt : t = horizontalSourceCircleClasses h j (σ j).toShape.left := by dsimp only [t]; rw [hl]; exact he
    have hj : (j,true) ∈ nativeColGroups flip t := by
      rw [hjt]
      apply (mem_vertexGroups ..).mpr
      exact ⟨horizontalCopyCircleEquiv ts flip ⟨j,⟨0,(σ j).toShape.left⟩⟩,rfl,by simp [horizontalCopyCircle_group]⟩
    by_cases hvj : v=(j,true)
    · apply saturated
      rw [hvj,hjt,source_column_fiber_card,←hjt]
      change _ ≤ Nat.card (columnFiber flip (i,true) (horizontalSourceCircleClasses h i a))
      rw [source_column_fiber_card,hl]
      rfl
    · have sub : ({(i,true),(i,false),v,(j,true)} : Finset ProfileGroup) ⊆ nativeColGroups flip t :=
        Finset.insert_subset hH (Finset.insert_subset hT (Finset.insert_subset hV (Finset.singleton_subset_iff.mpr hj)))
      simpa [hij,hvj,hu.symm,ht.symm] using Finset.card_le_card sub
  · have hlarge : ¬ a.val < 2 := by
      have h0 : (σ i).toShape.left.val = 0 := rfl
      have h1 : (σ i).toShape.right.val = 1 := rfl
      have hz : a.val ≠ 0 := fun he => hl (Fin.ext (he.trans h0.symm))
      have ho : a.val ≠ 1 := fun he => ha (Fin.ext (he.trans h1.symm))
      omega
    apply saturated
    change _ ≤ Nat.card (columnFiber flip (i,true) (horizontalSourceCircleClasses h i a))
    rw [source_column_fiber_card,ite_eq_right hlarge]
    exact recoveredPatternSector_group_column_slots_le_two h v t

end EllipsoidFitting.Graph.OriginalEstimatesProof
