import graph.offdiag.schur.source.two_h2_circles
import graph.projection_obstruction
import graph.wick.matching_edge_chart
import graph.offdiag.schur.source.slot_connectivity
import graph.matching.fiber_uncut_row_label
import graph.offdiag.schur.source.ordinary_source_budget
import graph.offdiag.schur.endpoint.pt_count
import graph.three
import graph.offdiag.schur.normal.h2_factor_alignment

/-!
# Generated circle commutation

This module collects the following parts, each in its own section:

- `physical_circle_matching`: The actual two-port physical-circle matching of the all-zero Schur sector
- `physical_circle_quotient`: Exact PQ class count for the actual all-zero Schur sector
- `angular_jacket_euler`: The literal Schur jacket Euler inequality in actual join form
- `generated_circle_commutation`: A true two-physical-circle generated class transports both original ports together. Thus its actual Wick matching commutes with the literal physical-circle other-port involution. No receiver or crossi
-/

/-! ## `physical_circle_matching` -/

section

/-! # The actual two-port physical-circle matching of the all-zero Schur sector

Every physical source, Gram, and output circle has exactly two original
Gaussian slots. Its literal other port defines a fixed-point-free
involution, with matching relation exactly equality of physical circles.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
open VerticalRootPairGramWick (normalFiberPartner normalFiberPartner_spec normalFiberPartner_involutive)
variable {I : Type*} [Fintype I]

noncomputable def physicalCircleMate (τ : I→ FramedShape) (l : I→ℕ) :
    GlobalSlots (sectorDegree τ l (fun _=>0))→ GlobalSlots (sectorDegree τ l (fun _=>0)):=
  normalFiberPartner (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorCircle τ l z.1)

 theorem physicalCircleMate_spec (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    factorCircle τ l (physicalCircleMate τ l z).1=factorCircle τ l z.1 ∧
      physicalCircleMate τ l z≠z ∧
      ∀w : GlobalSlots (sectorDegree τ l (fun _=>0)),factorCircle τ l w.1=factorCircle τ l z.1→
        w=z ∨ w=physicalCircleMate τ l z:=
  normalFiberPartner_spec _ z (physicalCircleFiber_card_two τ l hshape (factorCircle τ l z.1))

 theorem physicalCircleMate_involutive (τ : I→ FramedShape) (l : I→ℕ) :
    Function.Involutive (physicalCircleMate τ l):=
  normalFiberPartner_involutive _

noncomputable def physicalCircleMatching (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Wick.Pairing (id : GlobalSlots (sectorDegree τ l (fun _=>0))→_):=
  ⟨(physicalCircleMate_involutive τ l).toPerm _,
    ⟨physicalCircleMate_involutive τ l,fun z=>(physicalCircleMate_spec τ l hshape z).2.1⟩⟩

 theorem physicalCircleMatching_circle (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    factorCircle τ l ((physicalCircleMatching τ l hshape).val z).1=factorCircle τ l z.1:=
  (physicalCircleMate_spec τ l hshape z).1

 theorem physicalCircleMatching_setoid_eq (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    matchingSetoid (physicalCircleMatching τ l hshape)=
      Setoid.ker (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorCircle τ l z.1):=by
  apply Setoid.ext
  intro x y
  have h:=physicalCircleMate_spec τ l hshape y
  constructor
  · rintro (rfl|he)
    · rfl
    · exact (congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorCircle τ l z.1) he).trans h.1
  · exact h.2.2 x

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `physical_circle_quotient` -/

section

/-! # Exact PQ class count for the actual all-zero Schur sector

Every physical circle is occupied by its two original slots. Thus the
actual two-matching quotient is the genuine generated-circle quotient,
with no absent-fiber correction or independent class-count premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type*} [Fintype I]

 theorem physicalCircle_matching_join_card (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) :
    Nat.card (Quotient (circleSetoid τ l (fun _=>0) P))=
      Nat.card (Quotient (matchingSetoid (rawSlotMatching τ l (fun _=>0) P) ⊔
        matchingSetoid (physicalCircleMatching τ l hshape))):=by
  let f : GlobalSlots (sectorDegree τ l (fun _=>0))→ Circle τ l:=fun z=>factorCircle τ l z.1
  have hf (x y : GlobalSlots (sectorDegree τ l (fun _=>0))) :
      f x=f y ↔ (matchingSetoid (physicalCircleMatching τ l hshape)).r x y:=by
    have he:=congrArg (fun r : Setoid (GlobalSlots (sectorDegree τ l (fun _=>0)))=>r.r x y)
      (physicalCircleMatching_setoid_eq τ l hshape)
    exact Iff.of_eq he.symm
  have h:=imageQuotient_card (rawSlotMatching τ l (fun _=>0) P)
    (physicalCircleMatching τ l hshape) f hf
  have he : IsEmpty {c : Circle τ l //c∉Set.range f}:=⟨by
    intro c
    obtain ⟨z,hz⟩:=schurPhysicalCircle_has_slot τ l hshape c.val
    exact c.property ⟨z,hz⟩⟩
  have hz : Nat.card {c : Circle τ l //c∉Set.range f}=0:=Nat.card_eq_zero.mpr (Or.inl he)
  rw [hz,Nat.add_zero] at h
  change Nat.card (Quotient (imageSetoid (rawSlotMatching τ l (fun _=>0) P)
    (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorCircle τ l z.1)))=_ at h
  rw [rawSlotMatching_imageSetoid] at h
  exact h

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `angular_jacket_euler` -/

section

/-! # The literal Schur jacket Euler inequality in actual join form

The three matching quotients retain original slots throughout. The PQ
quotient is exactly the generated circle quotient; the QT quotient is
the genuine angular face quotient. No component estimate is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph
namespace ThreeMatching
open MatchingEdges MatchingFiber
variable {V : Type*}

end ThreeMatching

namespace CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber ThreeMatching
variable {I : Type*} [Fintype I]

 theorem schurAngular_jacket_euler (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) :
    Nat.card (Quotient (circleSetoid τ l (fun _=>0) P))+
      Nat.card (Quotient (matchingSetoid (rawSlotMatching τ l (fun _=>0) P) ⊔
        matchingSetoid (sourceAngularMatching τ l hshape)))+
      Nat.card (Quotient (angularPhysicalFaceSetoid τ l hshape))≤
      2*Nat.card (Row τ l)+2*Nat.card (Quotient
        ((matchingSetoid (rawSlotMatching τ l (fun _=>0) P) ⊔
          matchingSetoid (sourceAngularMatching τ l hshape)) ⊔
            matchingSetoid (physicalCircleMatching τ l hshape))):=by
  have h:=pair_components_euler (rawSlotMatching τ l (fun _=>0) P)
    (physicalCircleMatching τ l hshape) (sourceAngularMatching τ l hshape)
  have hc:=physicalCircle_matching_join_card τ l hshape P
  have hs:=schurOriginalSlots_card τ l hshape
  have hf : matchingSetoid (physicalCircleMatching τ l hshape) ⊔
      matchingSetoid (sourceAngularMatching τ l hshape)=angularPhysicalFaceSetoid τ l hshape:=by
    rw [physicalCircleMatching_setoid_eq]
    rfl
  change Nat.card (Quotient (matchingSetoid (rawSlotMatching τ l (fun _=>0) P) ⊔
      matchingSetoid (physicalCircleMatching τ l hshape)))+
    Nat.card (Quotient (matchingSetoid (rawSlotMatching τ l (fun _=>0) P) ⊔
      matchingSetoid (sourceAngularMatching τ l hshape)))+
    Nat.card (Quotient (matchingSetoid (physicalCircleMatching τ l hshape) ⊔
      matchingSetoid (sourceAngularMatching τ l hshape)))≤_ at h
  rw [←hc,hf,globalSetoid_triple_eq_row_joins,hs] at h
  omega

end CompressedLiftGram.SchurSourcePhysical
end EllipsoidFitting.Graph

end

/-! ## `generated_circle_commutation` -/

section

/-! A true two-physical-circle generated class transports both original
ports together. Thus its actual Wick matching commutes with the literal
physical-circle other-port involution. No receiver or crossing address is
supplied, and no numerical normality is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I]

 theorem generatedNormalCircle_mate_circle_eq (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (c : Circle τ l)
    (hnormal : Nat.card {d : Circle τ l //Quotient.mk (circleSetoid τ l (fun _=>0) P) d=
      Quotient.mk (circleSetoid τ l (fun _=>0) P) c}=2)
    (z w : GlobalSlots (sectorDegree τ l (fun _=>0)))
    (hz : factorCircle τ l z.1=c) (hw : factorCircle τ l w.1=c) :
    factorCircle τ l (P.val z).1=factorCircle τ l (P.val w).1:=by
  let r:=circleSetoid τ l (fun _=>0) P
  let V:={d : Circle τ l //Quotient.mk r d=Quotient.mk r c}
  let a0 : V:=⟨c,rfl⟩
  let a1 : V:=⟨factorCircle τ l (P.val z).1,
    (Quotient.sound (circleSetoid_mate τ l (fun _=>0) P z)).trans (congrArg (Quotient.mk r) hz)⟩
  let a2 : V:=⟨factorCircle τ l (P.val w).1,
    (Quotient.sound (circleSetoid_mate τ l (fun _=>0) P w)).trans (congrArg (Quotient.mk r) hw)⟩
  have hfin : (generatedPhysicalCircleSupport τ l (fun _=>0) P c).card=2:=by
    simpa only [generatedPhysicalCircleSupport,Nat.card_eq_fintype_card,Fintype.card_subtype] using hnormal
  have h1 : a1≠a0:=by
    intro h
    exact generated_two_circle_class_forces_mate_crossing τ l hshape P c hfin z hz (congrArg Subtype.val h)
  have h2 : a2≠a0:=by
    intro h
    exact generated_two_circle_class_forces_mate_crossing τ l hshape P c hfin w hw (congrArg Subtype.val h)
  obtain ⟨a,ha,hu⟩:=(Nat.card_eq_two_iff' a0).mp hnormal
  exact congrArg Subtype.val ((hu a1 h1).trans (hu a2 h2).symm)

 theorem generatedNormalCircle_matching_commute (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (z : GlobalSlots (sectorDegree τ l (fun _=>0)))
    (hnormal : Nat.card {d : Circle τ l //Quotient.mk (circleSetoid τ l (fun _=>0) P) d=
      Quotient.mk (circleSetoid τ l (fun _=>0) P) (factorCircle τ l z.1)}=2) :
    P.val ((physicalCircleMatching τ l hshape).val z)=
      (physicalCircleMatching τ l hshape).val (P.val z):=by
  let Q:=physicalCircleMatching τ l hshape
  have hc : factorCircle τ l (P.val (Q.val z)).1=factorCircle τ l (P.val z).1:=
    (generatedNormalCircle_mate_circle_eq τ l hshape P (factorCircle τ l z.1)
      hnormal z (Q.val z) rfl (physicalCircleMatching_circle τ l hshape z)).symm
  have he:=((physicalCircleMate_spec τ l hshape (P.val z)).2.2 (P.val (Q.val z)) hc)
  rcases he with h|h
  · exact False.elim (Q.property.2 z (P.val.injective h))
  · exact h

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
