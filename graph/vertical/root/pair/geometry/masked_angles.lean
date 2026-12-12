import graph.vertical.root.pair.actual.zero_excess_seed
import graph.cubic.matching_physical_degree_padding

/-! # Actual source geometry after the computed large-angle mask

The mask carrier is fixed original-slot data. Its angular matching and
row map depend only on that mask and proved SourceGeometry. Every
remaining physical angle degree is at most four; away from original
roots and touched rows it is exactly two. All noncubic root rows are
among the actual root8 copies or rows touched by the mask.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular
namespace MaskedSeed
variable {B : Type} [Fintype B]

abbrev Slot {X : Type} (L : Finset X):={x : X//x∉L}
noncomputable def restrict {X : Type} (P : Wick.Pairing (id : X→ X)) (L : Finset X)
    (hL : ∀x,P.val x∈L ↔ x∈L) : Wick.Pairing (id : Slot L→ Slot L):=by
  let F : Slot L→ Slot L:=fun x=>⟨P.val x.val,fun h=> x.property ((hL x.val).mp h)⟩
  have hi : Function.Involutive F:=fun x=> Subtype.ext (P.property.1 x.val)
  exact ⟨hi.toPerm F,hi,fun x h=> P.property.2 x.val (congrArg Subtype.val h)⟩
 theorem restrict_val {X : Type} (P : Wick.Pairing (id : X→ X)) (L : Finset X)
    (hL : ∀x,P.val x∈L ↔ x∈L) (x : Slot L) : ((restrict P L hL).val x).val=P.val x.val:=rfl

noncomputable def row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (L : Finset (GlobalSlots (productDegree τ k l))) (x : Slot L) : PhysicalRow τ l:=factorRow τ l x.val.1
noncomputable def touchedRows (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (L : Finset (GlobalSlots (productDegree τ k l))) : Finset (PhysicalRow τ l):=
  L.image (AnchoredSeed.slotRow τ k l)
noncomputable def roots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (L : Finset (GlobalSlots (productDegree τ k l))) : Finset (PhysicalRow τ l):=
  AnchoredSeed.roots τ l∪touchedRows τ k l L

 theorem roots_card_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (L : Finset (GlobalSlots (productDegree τ k l))) : (roots τ k l L).card≤ Fintype.card B+L.card:=by
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (AnchoredSeed.roots_card τ l).le (Finset.card_image_le))

noncomputable def angular (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) := restrict (matching τ k l G) L hT

 omit [Fintype B] in
 theorem angular_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (x : Slot L) :
    row τ k l L ((angular τ k l G L hT).val x)=row τ k l L x:=matching_row τ k l G x.val

noncomputable def angleRow (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) := AngularQuotient.row (angular τ k l G L hT) (row τ k l L)

noncomputable def untouchedFiberEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (L : Finset (GlobalSlots (productDegree τ k l))) (r : PhysicalRow τ l)
    (hr : r∉touchedRows τ k l L) :
    {x : Slot L//row τ k l L x=r}≃{x : GlobalSlots (productDegree τ k l)//AnchoredSeed.slotRow τ k l x=r} where
  toFun x:=⟨x.val.val,x.property⟩
  invFun x:=⟨⟨x.val,fun h=> hr (Finset.mem_image.mpr ⟨x.val,h,x.property⟩)⟩,x.property⟩
  left_inv x:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv x:=by apply Subtype.ext;rfl

 theorem original_row_card_le_eight (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : PhysicalRow τ l) :
    Nat.card {x : GlobalSlots (productDegree τ k l)//AnchoredSeed.slotRow τ k l x=r}≤8:=by
  by_cases hr : r∈AnchoredSeed.roots τ l
  · obtain ⟨b,rfl⟩:=(AnchoredSeed.mem_roots τ l r).mp hr
    have h : Nat.card {x : GlobalSlots (productDegree τ k l)//
        AnchoredSeed.slotRow τ k l x=AnchoredSeed.rootRow τ l b}=if k b=0 then 8 else 6:=
      anchoredRootSlots_card τ k l b
    split_ifs at h <;> omega
  · rw [AnchoredSeed.nonroot_slot_card τ k l G r hr]
    decide

 theorem angle_row_card_le_four (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (r : PhysicalRow τ l) :
    Nat.card {e : Edge (angular τ k l G L hT)//angleRow τ k l G L hT e=r}≤4:=by
  let F : {x : Slot L//row τ k l L x=r}→
      {x : GlobalSlots (productDegree τ k l)//AnchoredSeed.slotRow τ k l x=r}:=fun x=>⟨x.val.val,x.property⟩
  have hi : Function.Injective F:=by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z=> z.val) he
  have hle:=Nat.card_le_card_of_injective F hi
  have hs:=AngularQuotient.rowSlot_card (angular τ k l G L hT) (row τ k l L) (angular_row τ k l G L hT) r
  have he:=original_row_card_le_eight τ k l G r
  change Nat.card {x : Slot L//row τ k l L x=r}=2*Nat.card {e : Edge (angular τ k l G L hT)//angleRow τ k l G L hT e=r} at hs
  omega

 theorem nonroot_angle_row_card_two (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (r : PhysicalRow τ l) (hr : r∉roots τ k l L) :
    Nat.card {e : Edge (angular τ k l G L hT)//angleRow τ k l G L hT e=r}=2:=by
  have hr0 : r∉AnchoredSeed.roots τ l:=fun h=> hr (Finset.mem_union_left _ h)
  have hrL : r∉touchedRows τ k l L:=fun h=> hr (Finset.mem_union_right _ h)
  have he:=Nat.card_congr (untouchedFiberEquiv τ k l L r hrL)
  rw [AnchoredSeed.nonroot_slot_card τ k l G r hr0] at he
  have hs:=AngularQuotient.rowSlot_card (angular τ k l G L hT) (row τ k l L) (angular_row τ k l G L hT) r
  change Nat.card {x : Slot L//row τ k l L x=r}=2*Nat.card {e : Edge (angular τ k l G L hT)//angleRow τ k l G L hT e=r} at hs
  omega

 theorem six_root_angle_card_three (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (b : B) (hk : k b≠0)
    (hrL : AnchoredSeed.rootRow τ l b∉touchedRows τ k l L) :
    Nat.card {e : Edge (angular τ k l G L hT)//angleRow τ k l G L hT e=AnchoredSeed.rootRow τ l b}=3:=by
  have he:=Nat.card_congr (untouchedFiberEquiv τ k l L (AnchoredSeed.rootRow τ l b) hrL)
  have h6 : Nat.card {x : GlobalSlots (productDegree τ k l)//
      AnchoredSeed.slotRow τ k l x=AnchoredSeed.rootRow τ l b}=6:=
    (anchoredRootSlots_card τ k l b).trans (ite_eq_right hk)
  rw [h6] at he
  have hs:=AngularQuotient.rowSlot_card (angular τ k l G L hT) (row τ k l L) (angular_row τ k l G L hT)
    (AnchoredSeed.rootRow τ l b)
  change Nat.card {x : Slot L//row τ k l L x=AnchoredSeed.rootRow τ l b}=
    2*Nat.card {e : Edge (angular τ k l G L hT)//angleRow τ k l G L hT e=AnchoredSeed.rootRow τ l b} at hs
  omega

noncomputable def root8Rows (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) : Finset (PhysicalRow τ l):=
  (Finset.univ.filter (fun b=> k b=0)).image (AnchoredSeed.rootRow τ l)
noncomputable def noncubicRoots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) : Finset (PhysicalRow τ l):=
  (roots τ k l L).filter (fun r=> Nat.card {e : Edge (angular τ k l G L hT)//angleRow τ k l G L hT e=r}≠3)

 theorem noncubicRoots_subset (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) :
    noncubicRoots τ k l G L hT⊆root8Rows τ k l∪touchedRows τ k l L:=by
  intro r hr
  obtain ⟨hr,hne⟩:=Finset.mem_filter.mp hr
  by_cases ht : r∈touchedRows τ k l L
  · exact Finset.mem_union_right _ ht
  · have hr0 : r∈AnchoredSeed.roots τ l:=(Finset.mem_union.mp hr).resolve_right ht
    obtain ⟨b,rfl⟩:=(AnchoredSeed.mem_roots τ l r).mp hr0
    have hk : k b=0:=by
      by_contra hn
      exact hne (six_root_angle_card_three τ k l G L hT b hn ht)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩)

 theorem noncubicRoots_card_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) :
    (noncubicRoots τ k l G L hT).card≤(Finset.univ.filter (fun b=> k b=0)).card+L.card:=by
  have h:=Finset.card_le_card (noncubicRoots_subset τ k l G L hT)
  have hr : (root8Rows τ k l).card=(Finset.univ.filter (fun b=> k b=0)).card:=
    Finset.card_image_of_injective _ (AnchoredSeed.rootRow_injective τ l)
  exact h.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hr.le (Finset.card_image_le)))

 theorem actual_mask_angular_closed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (matching τ k l G).val z∈largePairSlots (rawSlotMatching τ k l P) (matching τ k l G) ↔
      z∈largePairSlots (rawSlotMatching τ k l P) (matching τ k l G):=
  SmallAngularNetwork.large_angular_iff _ _ z

 theorem actual_noncubicRoots_le_twenty_two_excess {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m) (hq : 0< q) :
    ((noncubicRoots τ k l G (largePairSlots (rawSlotMatching τ k l P) (matching τ k l G))
      (actual_mask_angular_closed τ k l G P)).card : ℤ)≤
        22*(generatedClassDeficit τ k l nextIndex P-(q : ℤ)):=by
  have hc:=noncubicRoots_card_le τ k l G _ (actual_mask_angular_closed τ k l G P)
  have hr:=root8_copies_card_le_twice_excess τ k l G P Y hq
  have hL:=large_pair_slots_card_le_twenty_excess τ k l G P Y hq
  change ((Finset.univ.filter (fun b=> k b=0)).card : ℤ)≤ _ at hr
  omega

end MaskedSeed
end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
