import graph.offdiag.gram.canonical.noncrossing_euler
import graph.finite.permutation

/-!
# Twisted raw pairing

This module collects the following parts, each in its own section:

- `port_gauge`: Literal coordinate-port gauges on the original Gram Wick slots
- `twisted_raw_pairing`: Actual Gram Wick pairings with coordinate gauge twists
-/

/-! ## `port_gauge` -/

section

/-! # Literal coordinate-port gauges on the original Gram Wick slots

The same edge bit flips both source and target coordinate ports. This is
an actual involution of original factor colors and slots, preserving sample
indices. Conjugating the canonical pairing introduces only the edge
coboundary twists, while retaining its exact generated quotient geometry.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable def gramPortFlip (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else Equiv.refl _

theorem gramPortFlip_involutive (b : Bool) : Function.Involutive (gramPortFlip b) := by
  cases b <;> intro u <;> fin_cases u <;> simp [gramPortFlip]

theorem gramPortFlip_xor (b c : Bool) (u : Fin 2) :
    gramPortFlip b (gramPortFlip c u)=gramPortFlip (Bool.xor b c) u := by
  cases b <;> cases c <;> fin_cases u <;> simp [gramPortFlip]

theorem gramPortFlip_zero_injective : Function.Injective (fun b => gramPortFlip b 0) := by
  intro b c h
  cases b <;> cases c <;> simp_all [gramPortFlip]

noncomputable def gramFactorGauge {k : ℕ} (t : Fin k → Bool) (x : GramTraceFactor k) : GramTraceFactor k :=
  (x.1,if t x.1 then ![1,0,3,2] x.2 else x.2)

theorem gramFactorGauge_involutive {k : ℕ} (t : Fin k → Bool) :
    Function.Involutive (gramFactorGauge t) := by
  rintro ⟨i,u⟩
  cases ht : t i <;> fin_cases u <;> simp [gramFactorGauge,ht]

theorem gramFactorGauge_injective {k : ℕ} (t : Fin k → Bool) : Function.Injective (gramFactorGauge t) :=
  (gramFactorGauge_involutive t).injective

@[simp] theorem gramFactorGauge_sample {k : ℕ} (t : Fin k → Bool) (x : GramTraceFactor k) :
    gramFactorSample (gramFactorGauge t x)=gramFactorSample x := by
  rcases x with ⟨i,u⟩
  cases ht : t i <;> fin_cases u <;> simp [gramFactorGauge,gramFactorSample,ht]

noncomputable def gramCoordinateGauge {k : ℕ} (t : Fin k → Bool)
    (a : GramCoordinateOccurrence k) : GramCoordinateOccurrence k :=
  (a.1,gramPortFlip (t a.1) a.2)

theorem gramCoordinateGauge_involutive {k : ℕ} (t : Fin k → Bool) :
    Function.Involutive (gramCoordinateGauge t) := by
  rintro ⟨i,u⟩
  exact Prod.ext rfl (gramPortFlip_involutive (t i) u)

noncomputable def gramCoordinateGaugeEquiv {k : ℕ} (t : Fin k → Bool) :
    Equiv.Perm (GramCoordinateOccurrence k) := (gramCoordinateGauge_involutive t).toPerm _

@[simp] theorem gramFactorGauge_coordinate {k : ℕ} (t : Fin k → Bool) (x : GramTraceFactor k) :
    gramFactorCoordinate (gramFactorGauge t x)=gramCoordinateGauge t (gramFactorCoordinate x) := by
  rcases x with ⟨i,u⟩
  cases ht : t i <;> fin_cases u <;> simp [gramFactorGauge,gramFactorCoordinate,gramCoordinateGauge,gramPortFlip,ht]

noncomputable def gramSlotGauge {k : ℕ} (t : Fin k → Bool) : Equiv.Perm (GramWickSlot k) where
  toFun x := gramFactorSlot (gramFactorGauge t x.1)
  invFun x := gramFactorSlot (gramFactorGauge t x.1)
  left_inv x := by
    change gramFactorSlot (gramFactorGauge t (gramFactorGauge t x.1))=x
    rw [gramFactorGauge_involutive t x.1]
    rcases x with ⟨f,j⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl
  right_inv x := by
    change gramFactorSlot (gramFactorGauge t (gramFactorGauge t x.1))=x
    rw [gramFactorGauge_involutive t x.1]
    rcases x with ⟨f,j⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl

@[simp] theorem gramSlotGauge_involutive {k : ℕ} (t : Fin k → Bool) (x : GramWickSlot k) :
    gramSlotGauge t (gramSlotGauge t x)=x := (gramSlotGauge t).left_inv x

@[simp] theorem gramSlotGauge_factor {k : ℕ} (t : Fin k → Bool) (x : GramWickSlot k) :
    (gramSlotGauge t x).1=gramFactorGauge t x.1 := rfl

@[simp] theorem gramSlotGauge_outgoing {k : ℕ} (t : Fin k → Bool) (i : Fin k) (u : Fin 2) :
    gramSlotGauge t (gramOutgoingSlot i u)=gramOutgoingSlot i (gramPortFlip (t i) u) := by
  cases ht : t i <;> fin_cases u <;> simp [gramSlotGauge,gramFactorGauge,gramPortFlip,ht,
    gramOutgoingSlot,gramFactorSlot,gramCoordinateLeftFactor]

@[simp] theorem gramSlotGauge_incoming {k : ℕ} (t : Fin k → Bool) (i : Fin k) (u : Fin 2) :
    gramSlotGauge t (gramIncomingSlot i u)=gramIncomingSlot i (gramPortFlip (t i) u) := by
  cases ht : t i <;> fin_cases u <;> simp [gramSlotGauge,gramFactorGauge,gramPortFlip,ht,
    gramIncomingSlot,gramFactorSlot,gramCoordinateRightFactor,gramCoordinateFlipFactor,gramCoordinateLeftFactor]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `twisted_raw_pairing` -/

section

/-! # Actual Gram Wick pairings with coordinate gauge twists

Conjugation acts on literal original slots and original factor colors.
The generated sample kernel is unchanged; the outgoing coordinate port
receives precisely the edge coboundary twist.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof FinitePartitionCycles

noncomputable def gramTwistedRawPairing {k : ℕ} (r : Setoid (Fin k)) (t : Fin k → Bool) :
    GramRawPairing k := by
  let G := gramSlotGauge t
  let P := gramCanonicalRawPairing r
  refine ⟨G.trans (P.val.trans G),?_,?_⟩
  · intro x
    change G (P.val (G (G (P.val (G x)))))=x
    rw [gramSlotGauge_involutive,P.property.1,gramSlotGauge_involutive]
  · intro x h
    change (G (P.val (G x))).1=x.1 at h
    have hh := congrArg (gramFactorGauge t) h
    change gramFactorGauge t (gramFactorGauge t (P.val (G x)).1)=gramFactorGauge t x.1 at hh
    rw [gramFactorGauge_involutive] at hh
    exact P.property.2 (G x) hh

@[simp] theorem gramTwistedRawPairing_apply {k : ℕ} (r : Setoid (Fin k))
    (t : Fin k → Bool) (x : GramWickSlot k) :
    (gramTwistedRawPairing r t).val x=
      gramSlotGauge t ((gramCanonicalRawPairing r).val (gramSlotGauge t x)) := rfl

@[simp] theorem gramTwistedRawPairing_outgoing {k : ℕ} (r : Setoid (Fin k))
    (t : Fin k → Bool) (i : Fin k) (u : Fin 2) :
    (gramTwistedRawPairing r t).val (gramOutgoingSlot i u)=
      gramIncomingSlot (gramCanonicalEdgePerm r i)
        (gramPortFlip (t (gramCanonicalEdgePerm r i)) (gramPortFlip (t i) u)) := by
  rw [gramTwistedRawPairing_apply,gramSlotGauge_outgoing,gramCanonicalRawPairing_outgoing,
    gramSlotGauge_incoming]

@[simp] theorem gramTwistedRawPairing_conjugate {k : ℕ} (r : Setoid (Fin k))
    (t : Fin k → Bool) (x : GramWickSlot k) :
    (gramTwistedRawPairing r t).val (gramSlotGauge t x)=
      gramSlotGauge t ((gramCanonicalRawPairing r).val x) := by
  rw [gramTwistedRawPairing_apply,gramSlotGauge_involutive]

theorem gramTwistedRawPairing_sample_rel {k : ℕ} (r : Setoid (Fin k))
    (t : Fin k → Bool) (x : GramWickSlot k) :
    r.r (gramFactorSample ((gramTwistedRawPairing r t).val x).1) (gramFactorSample x.1) := by
  simpa only [gramTwistedRawPairing_apply,gramSlotGauge_factor,gramFactorGauge_sample] using
    gramCanonicalRawPairing_sample_rel r (gramSlotGauge t x)

/-- The actual generated sample relation is exactly the original one. -/
theorem gramSampleSetoid_twisted_eq {k : ℕ} (r : Setoid (Fin k)) (t : Fin k → Bool) :
    gramSampleSetoid (gramTwistedRawPairing r t)=r := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate x => exact gramTwistedRawPairing_sample_rel r t x
  · have hle : classSuccessorSetoid r≤ gramSampleSetoid (gramTwistedRawPairing r t) := by
      apply Setoid.eqvGen_le
      intro a b h
      subst a
      change Relation.EqvGen (GramSampleStep (gramTwistedRawPairing r t)) (classSuccessor r b) b
      have hh := Relation.EqvGen.rel _ _
        (GramSampleStep.mate (P := gramTwistedRawPairing r t) (gramOutgoingSlot b 0))
      simpa only [gramTwistedRawPairing_outgoing,gramIncomingSlot_sample,
        gramOutgoingSlot_sample,gramCanonicalEdgePerm_next] using hh
    simpa only [classSuccessorSetoid_eq] using hle

theorem gramTwistedRawPairing_coordinate_gauge {k : ℕ} (r : Setoid (Fin k))
    (t : Fin k → Bool) (x : GramWickSlot k) :
    gramCoordinateGauge t (gramFactorCoordinate ((gramTwistedRawPairing r t).val x).1)=
      gramFactorCoordinate ((gramCanonicalRawPairing r).val (gramSlotGauge t x)).1 := by
  rw [gramTwistedRawPairing_apply,gramSlotGauge_factor,gramFactorGauge_coordinate,
    gramCoordinateGauge_involutive]

end EllipsoidFitting.Graph.CompressedLiftGram

end
