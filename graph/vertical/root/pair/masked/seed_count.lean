import graph.vertical.root.pair.geometry.masked_angles
import graph.matching.root_internal_edge_join
import graph.matching.anchored

/-!
# Seed count

This module collects the following parts, each in its own section:

- `row_kernel`: The actual large-mask cut preserves the anchored source union
- `seed_recovery`: Literal original-mate replay from the computed masked anchored seed
- `seed_count`: Computed-mask root seed alphabet with its original factorial
-/

/-! ## `row_kernel` -/

section

/-! # The actual large-mask cut preserves the anchored source union

The whole original row kernel is exactly the join of the retained and
removed original matchings. Every removed endpoint lies in the computed
root/touched-row set. Consequently the full anchored union is unchanged
and the induced root component interval has the true half-mask width.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.MaskPartition
open MatchingFiber FiniteIncidence QuotientAnchorLedger
open VerticalRootPairGramWick.RootPairTrace
variable {X R : Type} [Fintype X] [Fintype R]

abbrev LargeSlot (L : Finset X):={x : X//x∈L}
noncomputable def large (P : Wick.Pairing (id : X→ X)) (L : Finset X)
    (hP : ∀x,P.val x∈L ↔ x∈L) : Wick.Pairing (id : LargeSlot L→ LargeSlot L):=by
  let F : LargeSlot L→ LargeSlot L:=fun x=>⟨P.val x.val,(hP x.val).mpr x.property⟩
  have hi : Function.Involutive F:=fun x=> Subtype.ext (P.property.1 x.val)
  exact ⟨hi.toPerm F,hi,fun x h=> P.property.2 x.val (congrArg Subtype.val h)⟩

noncomputable def smallRow (f : X→ R) (L : Finset X) (x : MaskedSeed.Slot L) : R:=f x.val
omit [Fintype X] [Fintype R] in
omit [Fintype X] in
noncomputable def largeRow (f : X→ R) (L : Finset X) (x : LargeSlot L) : R:=f x.val

 omit [Fintype X] [Fintype R] in
 theorem whole_imageSetoid_eq (P : Wick.Pairing (id : X→ X)) (f : X→ R) (L : Finset X)
    (hP : ∀x,P.val x∈L ↔ x∈L) :
    imageSetoid P f=imageSetoid (MaskedSeed.restrict P L hP) (smallRow f L)⊔
      imageSetoid (large P L hP) (largeRow f L):=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>
      by_cases hx : x∈L
      · exact (le_sup_right : imageSetoid (large P L hP) (largeRow f L)≤ _)
          (Relation.EqvGen.rel _ _ (EdgeStep.edge (⟨x,hx⟩ : LargeSlot L)))
      · exact (le_sup_left : imageSetoid (MaskedSeed.restrict P L hP) (smallRow f L)≤ _)
          (Relation.EqvGen.rel _ _ (EdgeStep.edge (⟨x,hx⟩ : MaskedSeed.Slot L)))
  · apply sup_le
    · apply Setoid.eqvGen_le
      intro a b hg
      cases hg with
      | edge x=> exact Relation.EqvGen.rel _ _ (EdgeStep.edge x.val)
    · apply Setoid.eqvGen_le
      intro a b hg
      cases hg with
      | edge x=> exact Relation.EqvGen.rel _ _ (EdgeStep.edge x.val)

 omit [Fintype X] in
 theorem anchoredSupport_eq (P : Wick.Pairing (id : X→ X)) (f : X→ R) (L : Finset X)
    (hP : ∀x,P.val x∈L ↔ x∈L) (B : Finset R) (hB : ∀x∈L,f x∈B) :
    anchoredSupport (imageSetoid P f) B=
      anchoredSupport (imageSetoid (MaskedSeed.restrict P L hP) (smallRow f L)) B:=by
  rw [whole_imageSetoid_eq]
  exact RootInternalJoin.anchoredSupport_eq _ (large P L hP) (largeRow f L) B (fun x=> hB x.val x.property)

 omit [Fintype X] in
 theorem root_component_loss_le (P : Wick.Pairing (id : X→ X)) (f : X→ R) (L : Finset X)
    (hP : ∀x,P.val x∈L ↔ x∈L) (B : Finset R) (hB : ∀x∈L,f x∈B) :
    Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R)
      (imageSetoid (MaskedSeed.restrict P L hP) (smallRow f L))))≤
    Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid P f)))+L.card/2:=by
  have h:=RootInternalJoin.root_component_loss_le
    (imageSetoid (MaskedSeed.restrict P L hP) (smallRow f L)) (large P L hP)
    (largeRow f L) B (fun x=> hB x.val x.property)
  rw [←whole_imageSetoid_eq] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

 omit [Fintype X] in
 theorem root_component_mono (P : Wick.Pairing (id : X→ X)) (f : X→ R) (L : Finset X)
    (hP : ∀x,P.val x∈L ↔ x∈L) (B : Finset R) :
    Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid P f)))≤
    Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R)
      (imageSetoid (MaskedSeed.restrict P L hP) (smallRow f L)))):=by
  have hs : imageSetoid (MaskedSeed.restrict P L hP) (smallRow f L)≤ imageSetoid P f:=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge x=>exact Relation.EqvGen.rel _ _ (EdgeStep.edge x.val)
  let F : Quotient (Setoid.comap (Subtype.val : B→ R)
      (imageSetoid (MaskedSeed.restrict P L hP) (smallRow f L)))→
      Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid P f)):=
    Quotient.map id (fun _ _ h=> hs h)
  have hf : Function.Surjective F:=by
    intro C
    induction C using Quotient.inductionOn with
    | h b=> exact ⟨Quotient.mk _ b,rfl⟩
  exact Nat.card_le_card_of_surjective F hf

end EllipsoidFitting.Graph.MatchingEdges.MaskPartition

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
variable {B : Type} [Fintype B]

noncomputable def actualMask (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) :=
  largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)

 theorem actual_mask_raw_closed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (rawSlotMatching τ k l P).val z∈actualMask τ k l G P ↔ z∈actualMask τ k l G P:=
  SmallAngularNetwork.large_mate_iff _ _ z

noncomputable def actualRaw (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) :=
  restrict (rawSlotMatching τ k l P) (actualMask τ k l G P) (actual_mask_raw_closed τ k l G P)

 theorem actual_commute (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) (z : Slot (actualMask τ k l G P)) :
    (actualRaw τ k l G P).val ((angular τ k l G (actualMask τ k l G P)
      (actual_mask_angular_closed τ k l G P)).val z)=
    (angular τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)).val
      ((actualRaw τ k l G P).val z):=
  Subtype.ext (pairMatchings_commute_of_not_mem_largePairSlots _ _ hn z.val z.property)

noncomputable def actualAngleMatching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) :=
  AngularQuotient.pairing (actualRaw τ k l G P)
    (angular τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P))
    (actual_commute τ k l G P hn) (fun x he=> hn x.val (congrArg Subtype.val he))

 theorem actual_angle_row_kernel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) :
    imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P))=
    imageSetoid (actualRaw τ k l G P) (row τ k l (actualMask τ k l G P)):=
  AngularQuotient.rowSetoid_eq _ _ _ _ _ (angular_row τ k l G _ _)

 theorem actual_anchored_union_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) :
    anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P))=
    anchoredSupport (imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P)):=by
  rw [actual_angle_row_kernel]
  exact MaskPartition.anchoredSupport_eq (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
    (actualMask τ k l G P) (actual_mask_raw_closed τ k l G P) _
    (fun x hx=> Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))

 theorem actual_root_component_interval (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) :
    let A:=imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P))
    let S:=imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
    let C:=roots τ k l (actualMask τ k l G P)
    Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) S))≤
      Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) A)) ∧
    Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) A))≤
      Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) S))+(actualMask τ k l G P).card/2:=by
  dsimp only
  rw [actual_angle_row_kernel]
  constructor
  · exact MaskPartition.root_component_mono (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
      _ (actual_mask_raw_closed τ k l G P) _
  · exact MaskPartition.root_component_loss_le (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
      _ (actual_mask_raw_closed τ k l G P) _
      (fun x hx=> Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed

end

/-! ## `seed_recovery` -/

section

/-! # Literal original-mate replay from the computed masked anchored seed

The independent carrier consists of the unordered anchored row union,
its actual small-angle matching, endpoint bits only on that union, and
original mates on the removed mask. Equal records recover every original
mate on the full anchored union. Empty masked roots are retained as
isolated root-kernel labels; no second closure record is introduced.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
variable {B : Type} [Fintype B]
noncomputable local instance seedEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

noncomputable def smallAngle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (P : RawPairing τ k l)
    (hP : ∀x,P.val x∈L ↔ x∈L)
    (hc : ∀x,(restrict (rawSlotMatching τ k l P) L hP).val ((angular τ k l G L hT).val x)=
      (angular τ k l G L hT).val ((restrict (rawSlotMatching τ k l P) L hP).val x))
    (hn : ∀x,P.val x≠(matching τ k l G).val x) :=
  AngularQuotient.pairing (restrict (rawSlotMatching τ k l P) L hP) (angular τ k l G L hT)
    hc (fun x he=>hn x.val (congrArg Subtype.val he))

abbrev Seed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (H : Finset (PhysicalRow τ l)) (c : ℕ) :=
  AnchoredSubset.Family (angleRow τ k l G L hT) (roots τ k l L) H c ×
    (RowRestriction.Slots (angleRow τ k l G L hT) H→ Fin 2) ×
    (L→ GlobalSlots (productDegree τ k l))

abbrev UnionSeed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (M c : ℕ) :=
  ΣH : AnchoredNetwork.AnchoredRowSubset (roots τ k l L) M,Seed τ k l G L hT H.val c

noncomputable def code (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (P : RawPairing τ k l)
    (hP : ∀x,P.val x∈L ↔ x∈L)
    (hc : ∀x,(restrict (rawSlotMatching τ k l P) L hP).val ((angular τ k l G L hT).val x)=
      (angular τ k l G L hT).val ((restrict (rawSlotMatching τ k l P) L hP).val x))
    (hn : ∀x,P.val x≠(matching τ k l G).val x)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ k l L⊆H)
    (hA : RowRestriction.ClosedRows (smallAngle τ k l G L hT P hP hc hn) (angleRow τ k l G L hT) H)
    (c : ℕ) (hcount : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l L→ PhysicalRow τ l)
      (imageSetoid (smallAngle τ k l G L hT P hP hc hn) (angleRow τ k l G L hT))))=c) :
    Seed τ k l G L hT H c :=
  (AnchoredSubset.code (smallAngle τ k l G L hT P hP hc hn) (angleRow τ k l G L hT)
    (roots τ k l L) H hH hA c hcount,
   (fun e=>AngularQuotient.portBit (restrict (rawSlotMatching τ k l P) L hP) (angular τ k l G L hT) e.val),
   (fun x=>P.val x.val))

noncomputable def decode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (H : Finset (PhysicalRow τ l)) (c : ℕ)
    (C : Seed τ k l G L hT H c) (z : GlobalSlots (productDegree τ k l)) :
    Option (GlobalSlots (productDegree τ k l)) :=
  if hz : z∈L then some (C.2.2 ⟨z,hz⟩) else
    let x : Slot L:=⟨z,hz⟩
    let e:=edgeOf (angular τ k l G L hT) x
    if he : angleRow τ k l G L hT e∈H then
      let er : RowRestriction.Slots (angleRow τ k l G L hT) H:=⟨e,he⟩
      let y:=endpoint (angular τ k l G L hT) ((C.1.val.val er).val) (C.2.1 er)
      some ((if x=endpoint0 (angular τ k l G L hT) e then y else (angular τ k l G L hT).val y).val)
    else none

 theorem code_decode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (P : RawPairing τ k l)
    (hP : ∀x,P.val x∈L ↔ x∈L)
    (hc : ∀x,(restrict (rawSlotMatching τ k l P) L hP).val ((angular τ k l G L hT).val x)=
      (angular τ k l G L hT).val ((restrict (rawSlotMatching τ k l P) L hP).val x))
    (hn : ∀x,P.val x≠(matching τ k l G).val x)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ k l L⊆H)
    (hA : RowRestriction.ClosedRows (smallAngle τ k l G L hT P hP hc hn) (angleRow τ k l G L hT) H)
    (c : ℕ) (hcount : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l L→ PhysicalRow τ l)
      (imageSetoid (smallAngle τ k l G L hT P hP hc hn) (angleRow τ k l G L hT))))=c)
    (z : GlobalSlots (productDegree τ k l)) (hzH : AnchoredSeed.slotRow τ k l z∈H) :
    decode τ k l G L hT H c (code τ k l G L hT P hP hc hn H hH hA c hcount) z=some (P.val z):=by
  let T : Wick.Pairing (id : Slot L→ Slot L):=angular τ k l G L hT
  let R : Wick.Pairing (id : Slot L→ Slot L):=restrict (rawSlotMatching τ k l P) L hP
  have hcR : ∀x,R.val (T.val x)=T.val (R.val x):=hc
  have hnR : ∀x,R.val x≠T.val x:=fun x hh=>hn x.val (congrArg Subtype.val hh)
  let A:=AngularQuotient.pairing R T hcR hnR
  have hMate (e : RowRestriction.Slots (angleRow τ k l G L hT) H) :
      (((code τ k l G L hT P hP hc hn H hH hA c hcount).1.val.val e).val)=A.val e.val:=rfl
  have hBit (e : RowRestriction.Slots (angleRow τ k l G L hT) H) :
      (code τ k l G L hT P hP hc hn H hH hA c hcount).2.1 e=AngularQuotient.portBit R T e.val:=rfl
  by_cases hz : z∈L
  · simp only [decode,dite_eq_left hz,code]
  · let x : Slot L:=⟨z,hz⟩
    have he : angleRow τ k l G L hT (edgeOf (angular τ k l G L hT) x)∈H:=by
      change AngularQuotient.row (angular τ k l G L hT) (row τ k l L)
        (edgeOf (angular τ k l G L hT) x)∈H
      rw [AngularQuotient.row_edge _ _ (angular_row τ k l G L hT)]
      exact hzH
    dsimp only [decode]
    rw [dite_eq_right hz,dite_eq_left he]
    simp only [hMate,hBit]
    have hRawValue : (R.val x).val=P.val z:=rfl
    have hh:=congrArg some (congrArg Subtype.val (AnchoredSeed.decodeAngleMate_actual R T hcR hnR x))
    rw [hRawValue] at hh
    by_cases hx : (⟨z,hz⟩ : Slot L)=endpoint0 (angular τ k l G L hT)
        (edgeOf (angular τ k l G L hT) (⟨z,hz⟩ : Slot L))
    · simpa only [AnchoredSeed.decodeAngleMate,A,T,x,ite_eq_left hx] using hh
    · simpa only [AnchoredSeed.decodeAngleMate,A,T,x,ite_eq_right hx] using hh

noncomputable def actualCode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) (M c : ℕ)
    (hM : addedRows (imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P))=M)
    (hcount : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l (actualMask τ k l G P)→ PhysicalRow τ l)
      (imageSetoid (actualAngleMatching τ k l G P hn)
        (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))))=c) :
    UnionSeed τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P) M c :=
  let H:=anchoredSupport (imageSetoid (actualAngleMatching τ k l G P hn)
    (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
    (roots τ k l (actualMask τ k l G P))
  let hH:=roots_subset_anchoredSupport (imageSetoid (actualAngleMatching τ k l G P hn)
    (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
    (roots τ k l (actualMask τ k l G P))
  ⟨⟨H,hH,by
    have h:=anchoredSupport_card_eq_root_add_added (imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P))
    simpa only [H,hM] using h⟩,
   code τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P) P
     (actual_mask_raw_closed τ k l G P) (actual_commute τ k l G P hn) hn H hH
     (RowRestriction.anchoredSupport_closed _ _ _) c hcount⟩

 theorem actualCode_decode_full (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) (M c : ℕ)
    (hM : addedRows (imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P))=M)
    (hcount : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l (actualMask τ k l G P)→ PhysicalRow τ l)
      (imageSetoid (actualAngleMatching τ k l G P hn)
        (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))))=c)
    (z : GlobalSlots (productDegree τ k l))
    (hz : AnchoredSeed.slotRow τ k l z∈anchoredSupport
      (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P))) :
    decode τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)
      (actualCode τ k l G P hn M c hM hcount).1.val c
      (actualCode τ k l G P hn M c hM hcount).2 z=some (P.val z):=by
  rw [actual_anchored_union_eq τ k l G P hn] at hz
  exact code_decode τ k l G _ _ P (actual_mask_raw_closed τ k l G P) (actual_commute τ k l G P hn)
    hn _ _ _ c hcount z hz

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed

end

/-! ## `seed_count` -/

section

/-! # Computed-mask root seed alphabet with its original factorial

The root degree exceptions are computed from literal retained angle
fibers. They widen only the true terminal-component interval. The selected
row union is unordered and keeps M!. Removed-slot mate words cost only
the actual mask size. The final exponent uses the FULL original anchored
continuation identity, retaining isolated masked roots exactly.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
variable {B : Type} [Fintype B]
noncomputable local instance countEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

noncomputable def unionSeedEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (M c : ℕ) :
    UnionSeed τ k l G L hT M c≃
      AnchoredSubset.UnionFamily (angleRow τ k l G L hT) (roots τ k l L) M c ×
        (L→ GlobalSlots (productDegree τ k l)) where
  toFun C:=(⟨C.1,C.2.1,C.2.2.1⟩,C.2.2.2)
  invFun C:=⟨C.1.1,C.1.2.1,C.1.2.2,C.2⟩
  left_inv C:=by rcases C with ⟨H,A,bits,mates⟩;rfl
  right_inv C:=by rcases C with ⟨⟨H,A,bits⟩,mates⟩;rfl

 theorem unionSeed_card_mul_factorial_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (hB : 0<(roots τ k l L).card) (M c : ℕ) :
    Nat.card (UnionSeed τ k l G L hT M c)*M.factorial≤
      (Fintype.card (PhysicalRow τ l)-(roots τ k l L).card)^M*
        AnchoredSubset.alphabet (angleRow τ k l G L hT) (roots τ k l L) M c *
        Nat.card (GlobalSlots (productDegree τ k l))^L.card:=by
  have hc:=AnchoredSubset.union_family_card_mul_factorial_le (angleRow τ k l G L hT) (roots τ k l L)
    (nonroot_angle_row_card_two τ k l G L hT) (angle_row_card_le_four τ k l G L hT) hB M c
  rw [Nat.card_congr (unionSeedEquiv τ k l G L hT M c),Nat.card_prod,Nat.card_fun,
    Nat.card_eq_fintype_card (α:=L),Fintype.card_coe]
  calc
    _=(Nat.card (AnchoredSubset.UnionFamily (angleRow τ k l G L hT) (roots τ k l L) M c)*M.factorial)*
        Nat.card (GlobalSlots (productDegree τ k l))^L.card:=by ac_rfl
    _≤ _:=Nat.mul_le_mul_right _ hc

noncomputable def noncubicRootEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) :
    {r : roots τ k l L//Nat.card {e : Edge (angular τ k l G L hT)//angleRow τ k l G L hT e=r.val}≠3}≃
      noncubicRoots τ k l G L hT where
  toFun r:=⟨r.val.val,Finset.mem_filter.mpr ⟨r.val.property,r.property⟩⟩
  invFun r:=⟨⟨r.val,(Finset.mem_filter.mp r.property).1⟩,(Finset.mem_filter.mp r.property).2⟩
  left_inv r:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv r:=by apply Subtype.ext;rfl

 theorem noncubicCount_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) :
    AnchoredSubset.noncubicCount (angleRow τ k l G L hT) (roots τ k l L)=
      (noncubicRoots τ k l G L hT).card:=by
  exact (Nat.card_congr (noncubicRootEquiv τ k l G L hT)).trans
    (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])

 theorem actual_addedRows_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) :
    addedRows (imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P))=
    addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P)):=by
  unfold addedRows
  rw [actual_anchored_union_eq τ k l G P hn]

 theorem full_anchored_class_identity (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card) :
    let S:=imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
    let C:=roots τ k l (actualMask τ k l G P)
    anchoredContinuationCost S C+2*Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) S))=
      C.card+addedRows S C:=by
  dsimp only
  have h:=anchoredContinuationCost_identity
    (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
    (roots τ k l (actualMask τ k l G P)) (fun C hC=>hrows C)
  have hc :
      Nat.card (Quotient (Setoid.comap
        (Subtype.val : roots τ k l (actualMask τ k l G P)→ PhysicalRow τ l)
        (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)))) =
      (anchorClasses (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
        (roots τ k l (actualMask τ k l G P))).card :=
    rootClassQuotient_card _ _
  rw [←hc] at h
  exact h

 theorem alphabet_exponent_le {K M c cs κ e : ℕ} (hκ : κ+2*c=K+M) (hcs : c≤ cs) :
    3*(K+e)/2-2*(cs-e)≤ K/2+κ-M+4*e:=by omega

 theorem actual_exponent_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card) :
    let A:=imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P))
    let S:=imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
    let C:=roots τ k l (actualMask τ k l G P)
    let e:=AnchoredSubset.noncubicCount (angleRow τ k l G (actualMask τ k l G P)
      (actual_mask_angular_closed τ k l G P)) C
    3*(C.card+e)/2-2*(Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) A))-e)≤
      C.card/2+anchoredContinuationCost S C-addedRows A C+4*e:=by
  dsimp only
  have hi:=full_anchored_class_identity τ k l G P hrows
  dsimp only at hi
  have hc:=(actual_root_component_interval τ k l G P hn).1
  have hM:=actual_addedRows_eq τ k l G P hn
  rw [←hM] at hi
  exact alphabet_exponent_le hi hc

 theorem actual_noncubicCount_le_twenty_two_excess {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m) (hq : 0< q) :
    (AnchoredSubset.noncubicCount (angleRow τ k l G (actualMask τ k l G P)
      (actual_mask_angular_closed τ k l G P)) (roots τ k l (actualMask τ k l G P)) : ℤ)≤
      22*(generatedClassDeficit τ k l nextIndex P-(q : ℤ)):=by
  have hc := noncubicCount_eq τ k l G
    (largePairSlots (rawSlotMatching τ k l P) (matching τ k l G))
    (actual_mask_angular_closed τ k l G P)
  have hb := actual_noncubicRoots_le_twenty_two_excess τ k l G P Y hq
  exact (congrArg (fun n : ℕ => (n : ℤ)) hc).le.trans hb

 theorem actual_addedRows_le_anchored_cost (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card) :
    let S:=imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
    let C:=roots τ k l (actualMask τ k l G P)
    let e:=AnchoredSubset.noncubicCount (angleRow τ k l G (actualMask τ k l G P)
      (actual_mask_angular_closed τ k l G P)) C
    addedRows S C≤ anchoredContinuationCost S C+3*e:=by
  let A:=imageSetoid (actualAngleMatching τ k l G P hn)
    (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P))
  let C:=roots τ k l (actualMask τ k l G P)
  let M:=addedRows A C
  let c:=Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) A))
  let W:=actualCode τ k l G P hn M c rfl rfl
  have hp:=AnchoredSubset.family_components_le
    (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)) C W.1.val
    W.1.property.1 (nonroot_angle_row_card_two τ k l G _ _) (angle_row_card_le_four τ k l G _ _) c W.2.1
  have hi:=full_anchored_class_identity τ k l G P hrows
  dsimp only at hi
  have hc:=(actual_root_component_interval τ k l G P hn).1
  change 2*c≤ C.card+3*AnchoredSubset.noncubicCount
    (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)) C at hp
  dsimp only
  dsimp only [c,C,A] at hp
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed

end
