import graph.offdiag.schur.row.circle_even_incidence
import graph.offdiag.schur.source.two_h2_circles
import Mathlib.Data.ZMod.Basic
import graph.matching.fiber_uncut_row_label

/-!
# Uncut row label

This module collects the following parts, each in its own section:

- `circle_row_cut_parity`: Actual physical circle crossings of a generated row cut are even
- `uncut_row_label`: Actual uncut Schur circle classes are monochromatic in generated rows
-/

/-! ## `circle_row_cut_parity` -/

section

/-! # Actual physical circle crossings of a generated row cut are even

A physical circle has its two original Gaussian ports. Inside a fixed
mate-generated circle class, count the circles with exactly one port in
a selected generated row class. The SAME original matching pairs all
selected ports, so the crossing-circle count is even. In particular one
actual crossing forces a second distinct physical crossing circle.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurRowCutParityQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def circleRowSlotCount (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (R : Quotient (rowSetoid τ l s P)) (c : Circle τ l) : ℕ:=
  Nat.card {z : GlobalSlots (sectorDegree τ l s) // factorCircle τ l z.1=c ∧
    Quotient.mk (rowSetoid τ l s P) (factorRow τ l z.1)=R}

 theorem circleRowSlotCount_le_two (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P)) (c : Circle τ l) :
    circleRowSlotCount τ l (fun _=>0) P R c≤2:=by
  have h:=Nat.card_le_card_of_injective
    (fun z : {z : GlobalSlots (sectorDegree τ l (fun _=>0)) //
      factorCircle τ l z.1=c ∧Quotient.mk (rowSetoid τ l (fun _=>0) P) (factorRow τ l z.1)=R}=>
      (⟨z.val,z.property.1⟩ : {z : GlobalSlots (sectorDegree τ l (fun _=>0)) // factorCircle τ l z.1=c}))
    (by
      intro z w he
      apply Subtype.ext
      exact congrArg (fun a : {z : GlobalSlots (sectorDegree τ l (fun _=>0)) //
        factorCircle τ l z.1=c}=>a.val) he)
  exact h.trans_eq (physicalCircleFiber_card_two τ l hshape c)

 theorem generatedJointSlotFiber_card_eq_sum_circleRowSlotCount
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (R : Quotient (rowSetoid τ l s P)) (C : Quotient (circleSetoid τ l s P)) :
    Nat.card (GeneratedJointSlotFiber τ l s P R C)=
      ∑c : Circle τ l,if Quotient.mk (circleSetoid τ l s P) c=C then
        circleRowSlotCount τ l s P R c else 0:=by
  classical
  let A : Finset (GlobalSlots (sectorDegree τ l s)):=
    Finset.univ.filter (fun z=>generatedJointSlotLabel τ l s P z=(R,C))
  have hpoint (c : Circle τ l) :
      (A.filter (fun z=>factorCircle τ l z.1=c)).card=
        if Quotient.mk (circleSetoid τ l s P) c=C then circleRowSlotCount τ l s P R c else 0:=by
    by_cases hc : Quotient.mk (circleSetoid τ l s P) c=C
    · rw [ite_eq_left hc]
      simp only [circleRowSlotCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
      congr 1
      ext z
      simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,
        generatedJointSlotLabel,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hr,_⟩,hz⟩
        exact ⟨hz,hr⟩
      · rintro ⟨hz,hr⟩
        exact ⟨⟨hr,by rw [hz];exact hc⟩,hz⟩
    · have he : A.filter (fun z=>factorCircle τ l z.1=c)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzA,hzc⟩:=Finset.mem_filter.mp hz
        have hzC:=congrArg Prod.snd (Finset.mem_filter.mp hzA).2
        change Quotient.mk (circleSetoid τ l s P) (factorCircle τ l z.1)=C at hzC
        exact hc ((congrArg (Quotient.mk (circleSetoid τ l s P)) hzc).symm.trans hzC)
      rw [he,Finset.card_empty,ite_eq_right hc]
  have hs:=Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset (Circle τ l))
    (fun z=>factorCircle τ l z.1)
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  have hA : Nat.card (GeneratedJointSlotFiber τ l s P R C)=A.card:=by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,A,GeneratedJointSlotFiber]
  rw [hA]
  simpa only [hpoint] using hs.symm

noncomputable def circleRowCutBoundary (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (R : Quotient (rowSetoid τ l s P))
    (C : Quotient (circleSetoid τ l s P)) : Finset (Circle τ l):=
  Finset.univ.filter (fun c=>Quotient.mk (circleSetoid τ l s P) c=C ∧
    circleRowSlotCount τ l s P R c=1)

 theorem circleRowCutBoundary_even (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P))
    (C : Quotient (circleSetoid τ l (fun _=>0) P)) :
    Even (circleRowCutBoundary τ l (fun _=>0) P R C).card:=by
  classical
  have hcast (c : Circle τ l) :
      (circleRowSlotCount τ l (fun _=>0) P R c : ZMod 2)=
        if circleRowSlotCount τ l (fun _=>0) P R c=1 then 1 else 0:=by
    have h:=circleRowSlotCount_le_two τ l hshape P R c
    have hc : circleRowSlotCount τ l (fun _=>0) P R c=0 ∨
        circleRowSlotCount τ l (fun _=>0) P R c=1 ∨
        circleRowSlotCount τ l (fun _=>0) P R c=2:=by omega
    rcases hc with h | h | h
    · simp only [h,Nat.cast_zero,show (0 : ℕ)≠1 by decide,ite_false]
    · simp only [h,Nat.cast_one,ite_true]
    · simp only [h,Nat.cast_ofNat,show (2 : ℕ)≠1 by decide,ite_false]
      exact ZMod.natCast_self 2
  have he:=ZMod.natCast_eq_zero_iff_even.mpr (generatedJointSlotFiber_even τ l (fun _=>0) P R C)
  rw [generatedJointSlotFiber_card_eq_sum_circleRowSlotCount] at he
  have hid : ((circleRowCutBoundary τ l (fun _=>0) P R C).card : ZMod 2)=
      ((∑c : Circle τ l,if Quotient.mk (circleSetoid τ l (fun _=>0) P) c=C then
        circleRowSlotCount τ l (fun _=>0) P R c else 0 : ℕ) : ZMod 2):=by
    simp only [circleRowCutBoundary,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,hcast]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : Quotient.mk (circleSetoid τ l (fun _=>0) P) c=C <;>
      simp only [hc,true_and,false_and,ite_true,ite_false]
  exact ZMod.natCast_eq_zero_iff_even.mp (hid.trans he)

 theorem circleRowCutBoundary_has_other (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (rowSetoid τ l (fun _=>0) P))
    (C : Quotient (circleSetoid τ l (fun _=>0) P)) (c : Circle τ l)
    (hc : c∈circleRowCutBoundary τ l (fun _=>0) P R C) :
    ∃c'∈circleRowCutBoundary τ l (fun _=>0) P R C,c'≠c:=by
  have he:=circleRowCutBoundary_even τ l hshape P R C
  have hp:=Finset.card_pos.mpr ⟨c,hc⟩
  obtain ⟨n,hn⟩:=he
  have htwo : 1<(circleRowCutBoundary τ l (fun _=>0) P R C).card:=by omega
  exact Finset.exists_mem_ne htwo c

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `uncut_row_label` -/

section

/-! # Actual uncut Schur circle classes are monochromatic in generated rows

This uses the original colored Gaussian matching on all source and Gram
slots. Physical two-port fibers and actual mate-preserved generated row
labels instantiate the finite uncut-class theorem directly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber FiniteIncidence
variable {I : Type*} [Fintype I]

omit [Fintype I] in
noncomputable def rawSlotMatching (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) : Wick.Pairing (id : GlobalSlots (sectorDegree τ l s) → _):=
  ⟨P.val,⟨P.property.1,fun z h => P.property.2 z (congrArg Sigma.fst h)⟩⟩

 omit [Fintype I] in
 theorem rawSlotMatching_imageSetoid (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) :
    imageSetoid (rawSlotMatching τ l s P)
      (fun z : GlobalSlots (sectorDegree τ l s) => factorCircle τ l z.1)=circleSetoid τ l s P := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro c d h
    cases h with
    | edge z => exact circleSetoid_mate τ l s P z
  · apply Setoid.eqvGen_le
    intro c d h
    cases h with
    | mate z => exact Relation.EqvGen.rel _ _ (EdgeStep.edge z)

 theorem uncutCircleClass_original_slot_row_eq
    (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _ => 0))
    (K : Quotient (circleSetoid τ l (fun _ => 0) P))
    (hK : ∀c : Circle τ l,Quotient.mk (circleSetoid τ l (fun _ => 0) P) c=K →
      ∀R : Quotient (rowSetoid τ l (fun _ => 0) P),circleRowSlotCount τ l (fun _ => 0) P R c≠1)
    (x y : GlobalSlots (sectorDegree τ l (fun _ => 0)))
    (hx : Quotient.mk (circleSetoid τ l (fun _ => 0) P) (factorCircle τ l x.1)=K)
    (hy : Quotient.mk (circleSetoid τ l (fun _ => 0) P) (factorCircle τ l y.1)=K) :
    Quotient.mk (rowSetoid τ l (fun _ => 0) P) (factorRow τ l x.1)=
      Quotient.mk (rowSetoid τ l (fun _ => 0) P) (factorRow τ l y.1) := by
  let s : I → Fin 2:=fun _ => 0
  let f : GlobalSlots (sectorDegree τ l s) → Circle τ l:=fun z => factorCircle τ l z.1
  let r : GlobalSlots (sectorDegree τ l s) → Quotient (rowSetoid τ l s P):=
    fun z => Quotient.mk _ (factorRow τ l z.1)
  have hf (c : Circle τ l) : Nat.card {z : GlobalSlots (sectorDegree τ l s) // f z=c}≤2:=
    (physicalCircleFiber_card_two τ l hshape c).le
  have hr (z : GlobalSlots (sectorDegree τ l s)) : r ((rawSlotMatching τ l s P).val z)=r z:=
    Quotient.sound (rowSetoid_mate τ l s P z)
  have hm:=MatchingFiber.image_class_row_label_eq (rawSlotMatching τ l s P) f r hf hr
  have hs : imageSetoid (rawSlotMatching τ l s P) f=circleSetoid τ l s P:=
    rawSlotMatching_imageSetoid τ l s P
  rw [hs] at hm
  exact hm K hK x y hx hy

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
