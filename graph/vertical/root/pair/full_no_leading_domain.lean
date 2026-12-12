import graph.vertical.root.pair.source.hit_marker_tags
import graph.vertical.root.pair.intrinsic.no_leading_chart
import graph.vertical.root.pair.open.no_leading_selected
import graph.vertical.root.pair.structural.clean_stream_equiv

/-!
# Full no leading domain

This module collects the following parts, each in its own section:

- `punctured_source_pairing`: The literal punctured original-source involution
- `full_no_leading_domain`: The full compact no-leading domain is exactly the original residual one. Source-walk intervals are excluded by actual protected source-row injection; they are never treated as independent free Gram in
-/

/-! ## `punctured_source_pairing` -/

section

/-! # The literal punctured original-source involution

Delete whole generated circle classes that meet any Gram coordinate. The
remaining original slots are all source slots and are closed under their
actual mates. The resulting source-only pairing retains the ORIGINAL
Hermite colors and exact mates, including split output/source samples.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

noncomputable def gramCoveredCircles (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : Finset (Quotient (generatedCircleSetoid τ k l next P)):=by
  classical
  exact Finset.univ.image (globalGramCircleClass τ k l next P)

omit [Fintype B] in
def originalSlotCircleClass (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : GlobalSlots (productDegree τ k l)) :
    Quotient (generatedCircleSetoid τ k l next P):=Quotient.mk _ (factorCircle τ l a.1)

 omit [Fintype B] in
 theorem originalSlotCircleClass_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : GlobalSlots (productDegree τ k l)) :
    originalSlotCircleClass τ k l next P (P.val a)=originalSlotCircleClass τ k l next P a:=
  Quotient.sound (generatedCircleSetoid_mate τ k l next P a)

abbrev PuncturedSourceSlots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l):=
  {a : GlobalSlots (productDegree τ k l) //
    originalSlotCircleClass τ k l next P a∉gramCoveredCircles τ k l next P}

abbrev GramBoundarySlots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l):=
  {a : GlobalSlots (productDegree τ k l) //
    originalSlotCircleClass τ k l next P a∈gramCoveredCircles τ k l next P}

 theorem puncturedSourceSlot_is_source (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : PuncturedSourceSlots τ k l next P) :
    ∃x : VerticalRootPairWick.Factor (τ a.val.1.1),a.val.1.2=Sum.inl x:=by
  rcases a with ⟨⟨⟨b,f⟩,u⟩,ha⟩
  cases f with
  | inl x=>exact ⟨x,rfl⟩
  | inr x=>
    apply False.elim
    apply ha
    have h : originalSlotCircleClass τ k l next P ⟨⟨b,Sum.inr x⟩,u⟩=
        globalGramCircleClass τ k l next P (globalGramFactorCoordinate l ⟨b,x⟩):=
      globalGramFactorCircleClass_eq τ k l next P ⟨b,x⟩
    rw [h]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

noncomputable def puncturedSourceMate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : PuncturedSourceSlots τ k l next P) :
    PuncturedSourceSlots τ k l next P:=⟨P.val a.val,by
      rw [originalSlotCircleClass_mate]
      exact a.property⟩

 theorem puncturedSourceMate_involutive (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : Function.Involutive (puncturedSourceMate τ k l next P):=by
  intro a
  exact Subtype.ext (P.property.1 a.val)

noncomputable def puncturedSourcePairing (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) :
    Wick.Pairing (fun a : PuncturedSourceSlots τ k l next P=>a.val.1):=
  ⟨⟨puncturedSourceMate τ k l next P,puncturedSourceMate τ k l next P,
      puncturedSourceMate_involutive τ k l next P,puncturedSourceMate_involutive τ k l next P⟩,
    puncturedSourceMate_involutive τ k l next P,fun a=>P.property.2 a.val⟩

 theorem puncturedSourcePairing_actual_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : PuncturedSourceSlots τ k l next P) :
    ((puncturedSourcePairing τ k l next P).val a).val=P.val a.val:=rfl

noncomputable def gramBoundaryMate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : GramBoundarySlots τ k l next P) :
    GramBoundarySlots τ k l next P:=⟨P.val a.val,by
      rw [originalSlotCircleClass_mate]
      exact a.property⟩

 theorem gramBoundaryMate_involutive (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : Function.Involutive (gramBoundaryMate τ k l next P):=by
  intro a
  exact Subtype.ext (P.property.1 a.val)

noncomputable def gramBoundaryPairing (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) :
    Wick.Pairing (fun a : GramBoundarySlots τ k l next P=>a.val.1):=
  ⟨⟨gramBoundaryMate τ k l next P,gramBoundaryMate τ k l next P,
      gramBoundaryMate_involutive τ k l next P,gramBoundaryMate_involutive τ k l next P⟩,
    gramBoundaryMate_involutive τ k l next P,fun a=>P.property.2 a.val⟩

 theorem original_mate_eq_punctured_source_or_boundary (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : GlobalSlots (productDegree τ k l)) :
    P.val a=if h : originalSlotCircleClass τ k l next P a∈gramCoveredCircles τ k l next P
      then ((gramBoundaryPairing τ k l next P).val ⟨a,h⟩).val
      else ((puncturedSourcePairing τ k l next P).val ⟨a,h⟩).val:=by
  classical
  split_ifs <;> rfl

 theorem puncturedSourcePairing_row_preserved (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : PuncturedSourceSlots τ k l next P) :
    (generatedRowSetoid τ k l P).r
      (factorRow τ l ((puncturedSourcePairing τ k l next P).val a).val.1)
      (factorRow τ l a.val.1):=generatedRowSetoid_mate τ k l P a.val

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `full_no_leading_domain` -/

section

/-! The full compact no-leading domain is exactly the original residual
one. Source-walk intervals are excluded by actual protected source-row
injection; they are never treated as independent free Gram intervals. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F I : Type}
noncomputable def AllNoLeading (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) : Prop:=
  ∀b : I,NoLeadingWalk r l P b

 theorem allNoLeading_lengthCast_iff [Fintype I] (r : F→ℕ) {l k : I→ℕ}
    (h : l=k) (P : RawPairing r l) : AllNoLeading r k (rawLengthCast r h P)↔AllNoLeading r l P := by
  cases h
  rfl

 theorem equivCast_rawLengthCast [Fintype I] (r : F→ℕ) {l k : I→ℕ}
    (h : l=k) (P : RawPairing r l) :
    Equiv.cast (congrArg (RawPairing r) h) P=rawLengthCast r h P := by
  cases h
  rfl
end EllipsoidFitting.Graph.MultiWalkSource

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite HorizontalSpaceSupport
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {B : Type} [Fintype B]

 theorem selfGramProper_of_structurallyAdmissible
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B⊕B) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (h : StructurallyAdmissibleAt σ κ L next P) :
    StationaryGramSource.LeadingInterval.GramProper
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b)
      (OpenCircles.retainedFactorCircle σ L b) (OpenCircles.retainedTrace σ L b next)
      (MultiWalkSource.OpenClean.selfRaw (retainedDegree σ κ) L b P) := by
  let hL:=EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore L b
  let Q:=MultiWalkSource.OpenClean.selfRaw (retainedDegree σ κ) L b P
  have he : MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b (L b) Q=
      MultiWalkSource.rawLengthCast (retainedDegree σ κ) hL.symm P:=
    (MultiWalkSource.OpenClean.selfRaw_rebuild (retainedDegree σ κ) L b P).trans
      (MultiWalkSource.equivCast_rawLengthCast (retainedDegree σ κ) hL.symm P)
  have hc : StructurallyAdmissibleAt σ κ (setLength L b (L b)) next
      (MultiWalkSource.rawLengthCast (retainedDegree σ κ) hL.symm P):=
    (structurallyAdmissibleAt_lengthCast_iff σ κ hL.symm next P).mpr h
  have hQ : StructurallyAdmissibleAt σ κ (setLength L b (L b)) next
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b (L b) Q):=
    (structurallyAdmissibleAt_rawEq_iff σ κ _ next he).mp hc
  exact OpenCircles.gramProper_of_structurallyAdmissible σ κ L b (L b) next Q hQ

 theorem sourceWalk_noLeading_of_structurallyAdmissible
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (h : StructurallyAdmissibleAt σ κ L next P) (b : B) :
    MultiWalkSource.NoLeadingWalk (retainedDegree σ κ) L P (Sum.inr b) := by
  let hp:=selfGramProper_of_structurallyAdmissible σ κ L (Sum.inr b) next P h
  exact (MultiWalkSource.noLeadingWalk_iff (retainedDegree σ κ) L P (Sum.inr b)
    (OpenCircles.retainedFactorCircle σ L (Sum.inr b)) (OpenCircles.retainedTrace σ L (Sum.inr b) next) hp).mpr
      (MultiWalkSource.OpenClean.self_noLeading_of_rowClass_injective
        (retainedDegree σ κ) (retainedAttachment σ) L (Sum.inr b) P
        (structurallyAdmissibleAt_sourceRow_injective σ κ L next P h b)
        (OpenCircles.retainedFactorCircle σ L (Sum.inr b)) (OpenCircles.retainedTrace σ L (Sum.inr b) next) hp)

 theorem allNoLeading_iff_original (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) {d m : ℕ}
    (X : SameRawNumericLabels (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) d m) :
    MultiWalkSource.AllNoLeading (retainedDegree σ κ) (walkLength r l) P ↔
      ∀J : FreeInterval.LinearSite l,¬FreeLinearInterval.LeadingAt (stemFamily σ r) κ next
        (rawPairingEquiv σ r κ l hσ P) X J := by
  constructor
  · intro h J hJ
    exact (IntrinsicIntervals.noLeadingWalk_iff_original σ r κ l hσ J.1 next P X).mp
      (h (Sum.inl J.1)) J rfl hJ
  · intro h j
    cases j with
    | inl b=>
      exact (IntrinsicIntervals.noLeadingWalk_iff_original σ r κ l hσ b next P X).mpr (fun J _=>h J)
    | inr b=>
      have hs : StructurallyAdmissibleAt σ κ (walkLength r l) next P:=
        (structurallyAdmissibleAt_iff_original σ r κ l hσ next P).mpr
          (SourceCollision.structurallyAdmissible_of_original_labels (stemFamily σ r) κ l next
            (rawPairingEquiv σ r κ l hσ P) X.toGenerated)
      exact sourceWalk_noLeading_of_structurallyAdmissible σ κ (walkLength r l) next P hs b
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
