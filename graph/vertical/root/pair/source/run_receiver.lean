import graph.vertical.root.pair.rooted.receiver
import graph.vertical.root.pair.polynomial_trace_moment

/-!
# Run receiver

This module collects the following parts, each in its own section:

- `run_receiver_exhaustion`: The literal payload fills the WHOLE receiver row.  A receiver Gram row paired to a source run is consequently outside the Gram-only clean cell carrier; source-run interiors must be joined before cap c
- `run_receiver_boundary`: Intrinsic original-slot boundaries of a genuine receiver run. A boundary circle occurs at only one receiver row.  The two endpoint port-pairs, including actual outer-H1 ports at depth zero, exhaust it
-/

/-! ## `run_receiver_exhaustion` -/

section

/-! The literal payload fills the WHOLE receiver row.  A receiver Gram
row paired to a source run is consequently outside the Gram-only clean
cell carrier; source-run interiors must be joined before cap counting. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite RootedStemPayload
variable {B : Type}

section Payload
variable {σ : B→ FramedShape} {r : B→ℕ} {k : B→ Fin 3} {l : B→ℕ}
  {N : ℕ} {hN : 2≤ N} {entry : GlobalSlots (productDegree (stemFamily σ r) k l)}
  (p : RootedReceiverLadderPayload σ r k l N hN entry)

theorem rootedReceiverPayloadMate_injective (i : Fin N) :
    Function.Injective (rootedReceiverPayloadMate p i) := by
  intro u v h
  have hc:=congrArg (fun z : GlobalSlots (productDegree (stemFamily σ r) k l)=>
    factorCircle (stemFamily σ r) l z.1) h
  rw [rootedReceiverPayloadMate_circle,rootedReceiverPayloadMate_circle] at hc
  have he:=receiverLadderCircle_injective σ r l p.1 hc
  have hv:=congrArg Fin.val (p.2.2.2.val.val.2.injective he)
  change 2*i.val+u.val=2*i.val+v.val at hv
  exact Fin.ext (by omega)

/-- No receiver port is omitted by the original four source mates. -/
theorem rootedReceiverPayload_row_exhaustion (i : Fin N)
    (z : GlobalSlots (productDegree (stemFamily σ r) k l))
    (hz : factorRow (stemFamily σ r) l z.1=
      stemReceiverPhysical σ r l (receiverLadderRow r l p.1 (p.2.2.2.val.val.1 i))) :
    ∃u : Fin 4,rootedReceiverPayloadMate p i u=z := by
  let e:=receiverLadderRowSlotsEquiv σ r k l p.1 (p.2.2.2.val.val.1 i)
  let f : Fin 4→ Fin 4:=fun u=>e.symm
    ⟨rootedReceiverPayloadMate p i u,rootedReceiverPayloadMate_row p i u⟩
  have hi : Function.Injective f:=by
    intro u v h
    apply rootedReceiverPayloadMate_injective p i
    have he:=congrArg (fun a : Fin 4=>(e a).val) h
    dsimp only [f] at he
    simpa only [Equiv.apply_symm_apply] using he
  obtain ⟨u,hu⟩:=Finite.surjective_of_injective hi (e.symm ⟨z,hz⟩)
  refine ⟨u,?_⟩
  have he:=congrArg (fun a : Fin 4=>(e a).val) hu
  dsimp only [f] at he
  simpa only [Equiv.apply_symm_apply] using he
end Payload

section ActualRun
variable {σ : B→ FramedShape} {r : B→ℕ} {k : B→ Fin 3} {l : B→ℕ}
  (P : RawPairing (stemFamily σ r) k l) (b : B) (offset n : ℕ)
  (hbudget : offset+(n+1)≤ r b+1) (hN : 2≤ n+1)
  {entry : GlobalSlots (productDegree (stemFamily σ r) k l)}
  (p : RootedReceiverLadderPayload σ r k l (n+1) hN entry)
  (hP : ∀i u,P.val (literalStemRunSlot σ r k l b offset n hbudget i u)=
    rootedReceiverPayloadMate p i u)

include hP

/-- Full-row exhaustion and the SAME original involution recover every
receiver mate in the source run, including boundary and outer ports. -/
theorem sourceRun_receiver_mate (i : Fin (n+1))
    (z : GlobalSlots (productDegree (stemFamily σ r) k l))
    (hz : factorRow (stemFamily σ r) l z.1=
      stemReceiverPhysical σ r l (receiverLadderRow r l p.1 (p.2.2.2.val.val.1 i))) :
    ∃u : Fin 4,P.val z=literalStemRunSlot σ r k l b offset n hbudget i u := by
  obtain ⟨u,hu⟩:=rootedReceiverPayload_row_exhaustion p i z hz
  refine ⟨u,?_⟩
  have he:=congrArg P.val ((hP i u).trans hu)
  rw [P.property.1] at he
  exact he.symm

/-- A genuine Gram endpoint at this receiver row cannot belong to a
Gram-only clean pair.  This does not classify the mixed transition edge
as a fault: its source stream is retained in the joint endpoint carrier. -/
theorem sourceRun_receiver_no_gram_clean (i : Fin (n+1))
    (a : MultiWalkSource.Edge l) (t : Fin 2)
    (hz : factorRow (stemFamily σ r) l
      (MultiWalkChart.originalGramSlot (stemFamily σ r) k l a 0 t).1=
      stemReceiverPhysical σ r l (receiverLadderRow r l p.1 (p.2.2.2.val.val.1 i))) :
    ¬∃a',MultiWalkChart.OriginalCleanPartner (stemFamily σ r) k l P a a' := by
  rintro ⟨a',hne,π,η,hm⟩
  obtain ⟨u,hu⟩:=sourceRun_receiver_mate P b offset n hbudget hN p hP i
    (MultiWalkChart.originalGramSlot (stemFamily σ r) k l a 0 t) hz
  have hf:=congrArg (fun z : GlobalSlots (productDegree (stemFamily σ r) k l)=>
      match z.1.2 with | .inr _=>true | .inl _=>false)
    ((hm 0 t).symm.trans hu)
  change true=false at hf
  cases hf
end ActualRun

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `run_receiver_boundary` -/

section

/-! Intrinsic original-slot boundaries of a genuine receiver run.
A boundary circle occurs at only one receiver row.  The two endpoint
port-pairs, including actual outer-H1 ports at depth zero, exhaust it. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite RootedStemPayload
variable {B : Type}

section Boundary
variable {σ : B→ FramedShape} {r : B→ℕ} {k : B→ Fin 3} {l : B→ℕ}
  {N : ℕ} {hN : 2≤ N} {entry : GlobalSlots (productDegree (stemFamily σ r) k l)}
  (p : RootedReceiverLadderPayload σ r k l N hN entry)

/-- The actual circle of z has an original Gaussian slot at receiver row j. -/
def rootedReceiverPayloadCircleAt (j : Fin N)
    (z : GlobalSlots (productDegree (stemFamily σ r) k l)) : Prop :=
  ∃w : GlobalSlots (productDegree (stemFamily σ r) k l),
    factorRow (stemFamily σ r) l w.1=
      stemReceiverPhysical σ r l (receiverLadderRow r l p.1 (p.2.2.2.val.val.1 j)) ∧
    factorCircle (stemFamily σ r) l w.1=factorCircle (stemFamily σ r) l z.1

/-- The criterion is on original receiver slots, not numerical labels. -/
theorem rootedReceiverPayloadCircleAt_mate_iff (i : Fin N) (u : Fin 4) (j : Fin N) :
    rootedReceiverPayloadCircleAt p j (rootedReceiverPayloadMate p i u) ↔
      LadderIncidence j.val (2*i.val+u.val) := by
  let c : Fin (2*N+2):=⟨2*i.val+u.val,by have hi:=i.isLt;have hu:=u.isLt;omega⟩
  constructor
  · rintro ⟨w,hr,hc⟩
    obtain ⟨v,hv⟩:=receiverLadderRowSlot_covers σ r k l p.1 (p.2.2.2.val.val.1 j) ⟨w,hr⟩
    change receiverLadderRowSlot σ r k l p.1 (p.2.2.2.val.val.1 j) v=w at hv
    rw [←hv,receiverLadderRowSlot_circle,rootedReceiverPayloadMate_circle] at hc
    have he:=receiverLadderCircle_injective σ r l p.1 hc
    have hpos : LadderIncidence (p.2.2.2.val.val.1 j).val (p.2.2.2.val.val.2 c).val := by
      rw [←he]
      unfold LadderIncidence
      dsimp only [receiverLadderPortCircle]
      have hv:=v.isLt
      omega
    exact (p.2.2.2.val.property.2.2.1 j c).mp hpos
  · intro hi
    have hpos : LadderIncidence (p.2.2.2.val.val.1 j).val (p.2.2.2.val.val.2 c).val :=
      (p.2.2.2.val.property.2.2.1 j c).mpr hi
    refine ⟨receiverLadderIncidenceSlot σ r k l p.1
      (p.2.2.2.val.val.1 j) (p.2.2.2.val.val.2 c) hpos,
      receiverLadderIncidenceSlot_row σ r k l p.1 _ _ hpos,?_⟩
    rw [receiverLadderIncidenceSlot_circle,rootedReceiverPayloadMate_circle]

def rootedReceiverPayloadBoundaryAt (i : Fin N)
    (z : GlobalSlots (productDegree (stemFamily σ r) k l)) : Prop :=
  ∀j : Fin N,rootedReceiverPayloadCircleAt p j z→ j=i

private theorem ladder_boundary_ports (i : Fin N) (u : Fin 4) :
    (∀j : Fin N,LadderIncidence j.val (2*i.val+u.val)→ j=i) ↔
      (i.val=0 ∧ u.val<2) ∨ (i.val+1=N ∧ 2≤ u.val) := by
  constructor
  · intro h
    by_cases hu : u.val<2
    · left
      refine ⟨?_,hu⟩
      by_contra hi
      let j : Fin N:=⟨i.val-1,by have hi':=i.isLt;omega⟩
      have hp : LadderIncidence j.val (2*i.val+u.val):=by
        unfold LadderIncidence
        dsimp only [j]
        omega
      have he:=congrArg Fin.val (h j hp)
      dsimp only [j] at he
      omega
    · right
      refine ⟨?_,by omega⟩
      by_contra hi
      let j : Fin N:=⟨i.val+1,by have hi':=i.isLt;omega⟩
      have hp : LadderIncidence j.val (2*i.val+u.val):=by
        unfold LadderIncidence
        dsimp only [j]
        have hu':=u.isLt
        omega
      have he:=congrArg Fin.val (h j hp)
      dsimp only [j] at he
      omega
  · rintro (⟨hi,hu⟩|⟨hi,hu⟩) j hj
    · apply Fin.ext
      unfold LadderIncidence at hj
      omega
    · apply Fin.ext
      unfold LadderIncidence at hj
      have hj':=j.isLt
      omega

/-- Global reversal is already in the payload; the true boundary still
consists of exactly the first incoming and last outgoing source pairs. -/
theorem rootedReceiverPayloadBoundaryAt_mate_iff (i : Fin N) (u : Fin 4) :
    rootedReceiverPayloadBoundaryAt p i (rootedReceiverPayloadMate p i u) ↔
      (i.val=0 ∧ u.val<2) ∨ (i.val+1=N ∧ 2≤ u.val) := by
  unfold rootedReceiverPayloadBoundaryAt
  simp_rw [rootedReceiverPayloadCircleAt_mate_iff]
  exact ladder_boundary_ports i u

/-- Every actual receiver boundary slot is one of the four literal end
ports. No receiver-address tuple or auxiliary-depth multiplicity occurs. -/
theorem rootedReceiverPayload_boundary_exhaustion (i : Fin N)
    (z : GlobalSlots (productDegree (stemFamily σ r) k l))
    (hz : factorRow (stemFamily σ r) l z.1=
      stemReceiverPhysical σ r l (receiverLadderRow r l p.1 (p.2.2.2.val.val.1 i)))
    (hb : rootedReceiverPayloadBoundaryAt p i z) :
    ∃u : Fin 4,rootedReceiverPayloadMate p i u=z ∧
      ((i.val=0 ∧ u.val<2) ∨ (i.val+1=N ∧ 2≤ u.val)) := by
  obtain ⟨u,hu⟩:=rootedReceiverPayload_row_exhaustion p i z hz
  refine ⟨u,hu,(rootedReceiverPayloadBoundaryAt_mate_iff p i u).mp ?_⟩
  rw [hu]
  exact hb
end Boundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
