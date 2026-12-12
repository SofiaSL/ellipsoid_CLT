import graph.local_middle_support_recovery
import graph.joint.reference
import graph.core.prefix_atomic_event

/-!
# Dictionary exceptional slot reader

This module collects the following parts, each in its own section:

- `canonical_raw_support_enumeration`: Canonical raw support enumerations and source-free initialization
- `dictionary_exceptional_slot_reader`: The literal exceptional row-slot reader from initialized tree bytes
-/

/-! ## `canonical_raw_support_enumeration` -/

section

/-! # Canonical raw support enumerations and source-free initialization

Middle and saved-source numbering depends only on the corresponding raw
support set. Before source trees have been read, the initialization blockset
is already determined by E, the S word, and the saved target vector.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def rawSupportEquiv {A B : Type*} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (f : A → B) (hf : Function.Injective f) : X ≃ X.image f :=
  Equiv.ofBijective (fun a => ⟨f a.val,Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩⟩)
    ⟨by intro a b hab; exact Subtype.ext (hf (congrArg Subtype.val hab)),by
      intro b
      obtain ⟨a,ha,hab⟩ := Finset.mem_image.mp b.property
      exact ⟨⟨a,ha⟩,Subtype.ext hab⟩⟩

noncomputable def canonicalRawSupportValues {A : Type*} [DecidableEq A]
    (X : Finset A) (n : ℕ) (hcard : X.card = n) : Fin n → A :=
  fun j => ((Finset.equivFinOfCardEq hcard).symm j).val

/-- The value enumeration is literally common whenever the raw support
sets are common; proof arguments carry no additional metadata. -/
theorem canonicalRawSupportValues_eq {A : Type*} [DecidableEq A]
    (X Y : Finset A) (n : ℕ) (hX : X.card = n) (hY : Y.card = n) (hXY : X = Y) :
    canonicalRawSupportValues X n hX = canonicalRawSupportValues Y n hY := by
  subst Y
  rfl

noncomputable def canonicalActualSupportEnum {A B : Type*} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (f : A → B) (hf : Function.Injective f)
    (n : ℕ) (hcard : X.card = n) : Fin n ≃ X :=
  (Finset.equivFinOfCardEq ((Finset.card_image_of_injective X hf).trans hcard)).symm.trans
    (rawSupportEquiv X f hf).symm

theorem canonicalActualSupportEnum_raw {A B : Type*} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (f : A → B) (hf : Function.Injective f)
    (n : ℕ) (hcard : X.card = n) (j : Fin n) :
    f (canonicalActualSupportEnum X f hf n hcard j).val =
      canonicalRawSupportValues (X.image f) n ((Finset.card_image_of_injective X hf).trans hcard) j := by
  exact congrArg Subtype.val ((rawSupportEquiv X f hf).apply_symm_apply _)

/-- This is the exact synchronization property required by both joint
packet middle numbering and saved-target lookup numbering. -/
theorem canonicalActualSupportEnum_raw_eq {A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (X : Finset A) (Y : Finset B) (f : A → C) (g : B → C)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (n : ℕ) (hX : X.card = n) (hY : Y.card = n)
    (hraw : X.image f = Y.image g) :
    ∀ j, f (canonicalActualSupportEnum X f hf n hX j).val =
      g (canonicalActualSupportEnum Y g hg n hY j).val := by
  intro j
  exact (canonicalActualSupportEnum_raw X f hf n hX j).trans
    ((congrFun (canonicalRawSupportValues_eq _ _ n _ _ hraw) j).trans
      (canonicalActualSupportEnum_raw Y g hg n hY j).symm)

/-- Source blocks are all S, and each S is covered by E or a reference
source. Hence source addresses need not be decoded before initial reads. -/
theorem initialReferenceTreeBlocks_eq_source_free {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (Fin k))
    (hS : ∀ i, i ∈ S ↔ MiddleBlockStep p i) :
    initialReferenceTreeBlocks ts W =
      initialExceptionalTreeBlocks ts p ∪ S ∪ referenceMateTreeBlocks ts W := by
  apply Finset.Subset.antisymm
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((hS _).mpr (Finset.mem_filter.mp hx).2.1))
    · exact Finset.mem_union_right _ hi
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
      · exact middle_block_mem_initialReferenceTreeBlocks ts d h W i ((hS i).mp hi)
    · exact Finset.mem_union_right _ hi

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition
open CorePhysical

/-- This blockset reader omits reference SOURCE slots. It is available
from the joint row packet, fixed S word, and reference target vector. -/
noncomputable def jointRecordSourceFreeInitialBlocks {k M Nrow R Nslot B : ℕ}
    (middle : Fin M → RawRow k) (readRow : Fin Nrow → RawRow k)
    (S : Finset (Fin k)) (readTarget : Fin Nslot → RawSlot k)
    (Z : JointReferenceSparseAlphabet M Nrow R Nslot B) : Finset (Fin k) :=
  (packetRawExceptionalRows middle readRow Z.1).image Prod.fst ∪ S ∪
    Finset.univ.image (fun r => (readTarget (Z.2.1 r)).1)

theorem jointRecordSourceFreeInitialBlocks_actual {k M Nrow R Nslot B : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    {X : Finset (SquareOccurrence (Shapes ts))} (e : Fin M ≃ X)
    (hX : middleOccurrences p.square Sigma.fst = X)
    (rowAddress : SquareOccurrence (Shapes ts) → Fin Nrow) (W : OverlapWickWitness p)
    (refs : Fin R ≃ criticalReferenceSlots p)
    (slotAddress : FourierSlotOccurrence (Shapes ts) → Fin Nslot) (directions : Fin B → Bool)
    (middle : Fin M → RawRow k) (readRow : Fin Nrow → RawRow k)
    (S : Finset (Fin k)) (readTarget : Fin Nslot → RawSlot k)
    (he : ∀ i, middle i = rawRow (e i).val)
    (ha : ∀ b, readRow (rowAddress b) = rawRow b)
    (hS : ∀ i, i ∈ S ↔ MiddleBlockStep p i)
    (hs : ∀ x, readTarget (slotAddress x) = rawSlot x) :
    jointRecordSourceFreeInitialBlocks middle readRow S readTarget
      (actualJointReferenceSparseRecord ts p e hX rowAddress W refs slotAddress directions) =
      initialReferenceTreeBlocks ts W := by
  rw [initialReferenceTreeBlocks_eq_source_free ts d h W S hS]
  dsimp only [jointRecordSourceFreeInitialBlocks,actualJointReferenceSparseRecord,actualReferenceTargetCode]
  rw [packetRawExceptionalRows_actual ts p e hX rowAddress W middle readRow he ha]
  congr 1
  · apply congrArg (fun A => A ∪ S)
    rw [Finset.image_image]
    rfl
  · ext i
    constructor
    · intro hi
      obtain ⟨r,_,hri⟩ := Finset.mem_image.mp hi
      apply Finset.mem_image.mpr
      refine ⟨(refs r).val,(refs r).property,?_⟩
      exact (congrArg Prod.fst (hs (W.mate (refs r).val))).symm.trans hri
    · intro hi
      obtain ⟨x,hx,hxi⟩ := Finset.mem_image.mp hi
      obtain ⟨r,hr⟩ := refs.surjective ⟨x,hx⟩
      apply Finset.mem_image.mpr
      refine ⟨r,Finset.mem_univ _,?_⟩
      have hrval : (refs r).val = x := congrArg Subtype.val hr
      exact (congrArg Prod.fst (hs (W.mate (refs r).val))).trans
        ((congrArg (fun z => (W.mate z).1.1) hrval).trans hxi)

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end

/-! ## `dictionary_exceptional_slot_reader` -/

section

/-!
# The literal exceptional row-slot reader from initialized tree bytes

A row's four original slot coordinates depend only on its containing tree
and literal numeric row. The initialized exceptional source blocks already
contain every tree needed by this reader. No future word equality or slot
transport is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

open CorePhysical

private theorem treeRowNumbering_symm_raw {t u : Quantitative.DerivationTree} (htu : t = u)
    {a : Fin (Cactus.encode t).toShape.squares} {b : Fin (Cactus.encode u).toShape.squares}
    (hrow : a.val = b.val) (n : Fin 4) :
    ((PrefixLocal.treeRowNumbering t a).symm n).1.val =
        ((PrefixLocal.treeRowNumbering u b).symm n).1.val ∧
      ((PrefixLocal.treeRowNumbering t a).symm n).2.val =
        ((PrefixLocal.treeRowNumbering u b).symm n).2.val := by
  subst u
  have hab : a = b := Fin.ext hrow
  subst b
  exact ⟨rfl,rfl⟩

theorem raw_literalRowSlot_eq_of_local_tree {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hblock : a.1 = b.1) (htree : ts a.1 = us b.1) (hrow : a.2.val = b.2.val) (n : Fin 4) :
    rawSlot (literalRowSlot ts a n) = rawSlot (literalRowSlot us b n) := by
  have hh := treeRowNumbering_symm_raw htree hrow n
  exact Prod.ext hblock (Prod.ext hrow (Prod.ext hh.1 hh.2))

noncomputable def dictionaryLiteralRowSlot {k : ℕ}
    (ds : Fin k → Quantitative.DerivationTree) (b : RawRow k) (n : Fin 4) : RawSlot k :=
  if h : b.2 < (Shapes ds b.1).squares then
    rawSlot (literalRowSlot ds ⟨b.1,⟨b.2,h⟩⟩ n)
  else (b.1,0,0,0)

/-- One already revealed source tree is sufficient for all four ordinals. -/
theorem dictionaryLiteralRowSlot_at_known_row {k : ℕ}
    (ts ds : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts))
    (ht : ds b.1 = ts b.1) (n : Fin 4) :
    dictionaryLiteralRowSlot ds (rawRow b) n = rawSlot (literalRowSlot ts b n) := by
  have hb : b.2.val < (Shapes ds b.1).squares := by
    simpa only [Shapes,ht] using b.2.isLt
  unfold dictionaryLiteralRowSlot
  split_ifs with h
  · exact raw_literalRowSlot_eq_of_local_tree ds ts ⟨b.1,⟨b.2.val,h⟩⟩ b rfl ht rfl n
  · exact False.elim (h hb)

/-- This is the actual exceptional slotreader specification required by
joint packet recovery, derived from exactly the initialized tree bytes. -/
theorem dictionaryLiteralRowSlot_exceptional_spec {k : ℕ}
    (ts ds : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p)
    (hds : ∀ i ∈ initialReferenceTreeBlocks ts W, ds i = ts i) :
    ∀ b ∈ exceptionalSquareOccurrences p, ∀ n : Fin 4,
      dictionaryLiteralRowSlot ds (rawRow b) n = rawSlot (literalRowSlot ts b n) := by
  intro b hb n
  apply dictionaryLiteralRowSlot_at_known_row ts ds b _ n
  apply hds b.1
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨b,hb,rfl⟩))

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end
