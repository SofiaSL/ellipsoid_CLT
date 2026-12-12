import graph.vertical.root.pair.receiver.slot_faithfulness
import graph.rooted.ladder
import graph.vertical.root.pair.literal_run_circles

/-!
# Receiver

This module collects the following parts, each in its own section:

- `receiver_payload`: A real entering mate pins the complete receiver ladder alphabet
- `receiver_decoder`: Literal original-mate decoder for the rooted receiver payload
-/

/-! ## `receiver_payload` -/

section

/-! # A real entering mate pins the complete receiver ladder alphabet

The anchor is one original Gaussian slot, not an independently counted
kind/copy/depth and circle tuple. Its true row and circle uniquely recover
all three anchor coordinates. The complete variable-receiver vertex-map
alphabet therefore still has at most2^N records and aspect mass gamma^N.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite RootedStemPayload

variable {B : Type*}

theorem stemReceiverPhysical_injective (σ : B→ FramedShape) (r l : B→ℕ) :
    Function.Injective (stemReceiverPhysical σ r l) := by
  intro x y he
  cases x with
  | inl x=>
    cases y with
    | inl y=>
      rcases x with ⟨b,a⟩
      rcases y with ⟨b',a'⟩
      have hs:=Sum.inl.inj he
      have hb:=congrArg Sigma.fst hs
      change b=b' at hb
      subst b'
      have hv:=congrArg (fun x : SourceRows (stemFamily σ r)=>x.2.val) hs
      change a.val=a'.val at hv
      have ha : a=a':=Fin.ext hv
      subst a'
      rfl
    | inr y=>cases he
  | inr x=>
    cases y with
    | inl y=>cases he
    | inr y=>
      rcases x with ⟨b,a⟩
      rcases y with ⟨b',a'⟩
      have hs:=Sum.inr.inj he
      have hb:=congrArg Sigma.fst hs
      change b=b' at hb
      subst b'
      have hv:=congrArg (fun x : WalkRows l=>x.2.val) hs
      change a.val=a'.val at hv
      have ha : a=a':=Fin.ext hv
      subst a'
      rfl

theorem receiverLadderRow_tag (r l : B→ℕ) (t : B⊕B) (a : Fin (receiverLadderLength r l t)) :
    stemReceiverTag r l (receiverLadderRow r l t a)=t := by cases t <;> rfl

theorem receiverLadderRow_depth (r l : B→ℕ) (t : B⊕B) (a : Fin (receiverLadderLength r l t)) :
    stemReceiverDepth r l (receiverLadderRow r l t a)=a.val := by cases t <;> rfl

abbrev RootedReceiverLadderPayload (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (N : ℕ) (hN : 2≤ N) (entry : GlobalSlots (productDegree (stemFamily σ r) k l)):=
  Σt : B⊕B,Σa : Fin (receiverLadderLength r l t),Σc : Fin (2*receiverLadderLength r l t+2),
    {_p : RootedLadderMaps N (receiverLadderLength r l t) hN a c //
      factorRow (stemFamily σ r) l entry.1=stemReceiverPhysical σ r l (receiverLadderRow r l t a) ∧
      factorCircle (stemFamily σ r) l entry.1=receiverLadderCircle σ r l t c}

noncomputable instance rootedReceiverLadderPayloadFintype [Fintype B]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N : ℕ) (hN : 2≤ N)
    (entry : GlobalSlots (productDegree (stemFamily σ r) k l)) :
    Fintype (RootedReceiverLadderPayload σ r k l N hN entry):=by
  classical
  unfold RootedReceiverLadderPayload
  infer_instance

def rootedReceiverPayloadBits {σ : B→ FramedShape} {r : B→ℕ} {k : B→ Fin 3} {l : B→ℕ}
    {N : ℕ} {hN : 2≤ N} {entry : GlobalSlots (productDegree (stemFamily σ r) k l)}
    (p : RootedReceiverLadderPayload σ r k l N hN entry) : Fin N→ Fin 2:=
  rootedLadderMapBits p.2.2.2.val

/-- The genuine entering original slot removes all separate receiver-anchor
entropy, even when source and free-Gram receiver lengths vary by copy. -/
theorem rootedReceiverPayloadBits_injective
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N : ℕ) (hN : 2≤ N)
    (entry : GlobalSlots (productDegree (stemFamily σ r) k l)) :
    Function.Injective (@rootedReceiverPayloadBits B σ r k l N hN entry) := by
  intro e f he
  rcases e with ⟨t,a,c,p⟩
  rcases f with ⟨t',a',c',p'⟩
  have hr : stemReceiverPhysical σ r l (receiverLadderRow r l t a)=
      stemReceiverPhysical σ r l (receiverLadderRow r l t' a'):=p.property.1.symm.trans p'.property.1
  have hrow:=stemReceiverPhysical_injective σ r l hr
  have ht:=congrArg (stemReceiverTag r l) hrow
  rw [receiverLadderRow_tag,receiverLadderRow_tag] at ht
  subst t'
  have ha:=congrArg (stemReceiverDepth r l) hrow
  rw [receiverLadderRow_depth,receiverLadderRow_depth] at ha
  have hae : a=a':=Fin.ext ha
  subst a'
  have hc : c=c':=receiverLadderCircle_injective σ r l t (p.property.2.symm.trans p'.property.2)
  subst c'
  change rootedLadderMapBits p.val=rootedLadderMapBits p'.val at he
  have hp:=rootedLadderMapBits_injective N (receiverLadderLength r l t) hN a c he
  have hpp : p=p':=Subtype.ext hp
  subst p'
  rfl

theorem rootedReceiverLadderPayload_card_le [Fintype B]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N : ℕ) (hN : 2≤ N)
    (entry : GlobalSlots (productDegree (stemFamily σ r) k l)) :
    Nat.card (RootedReceiverLadderPayload σ r k l N hN entry)≤2^N := by
  have h:=Fintype.card_le_of_injective (@rootedReceiverPayloadBits B σ r k l N hN entry)
    (rootedReceiverPayloadBits_injective σ r k l N hN entry)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using h

noncomputable def rootedReceiverLadderPayloadMass [Fintype B]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N : ℕ) (hN : 2≤ N)
    (entry : GlobalSlots (productDegree (stemFamily σ r) k l)) (γ : ℝ) : ℝ:=
  (Nat.card (RootedReceiverLadderPayload σ r k l N hN entry) : ℝ)*(γ/2)^N

theorem rootedReceiverLadderPayloadMass_le [Fintype B]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N : ℕ) (hN : 2≤ N)
    (entry : GlobalSlots (productDegree (stemFamily σ r) k l)) {γ : ℝ} (hγ : 0≤γ) :
    rootedReceiverLadderPayloadMass σ r k l N hN entry γ≤γ^N := by
  unfold rootedReceiverLadderPayloadMass
  calc
    _≤((2^N : ℕ) : ℝ)*(γ/2)^N:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast rootedReceiverLadderPayload_card_le σ r k l N hN entry)
        (pow_nonneg (div_nonneg hγ (by norm_num)) N)
    _=γ^N:=by
      rw [Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
      congr 1
      ring

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `receiver_decoder` -/

section

/-! # Literal original-mate decoder for the rooted receiver payload

A payload specifies actual row and circle vertices in the fixed receiver
ladder. Their first-Hermite incidence gives a unique original Gaussian
slot. The source chart covers all four original slots at each run row.
-/

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload

variable {B : Type*}

def receiverLadderIncidenceSlot (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t)) (c : Fin (2*receiverLadderLength r l t+2))
    (hpos : LadderIncidence a.val c.val) : GlobalSlots (productDegree (stemFamily σ r) k l):=
  receiverLadderRowSlot σ r k l t a ⟨c.val-2*a.val,by have h:=hpos;unfold LadderIncidence at h;omega⟩

theorem receiverLadderIncidenceSlot_row (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t)) (c : Fin (2*receiverLadderLength r l t+2))
    (hpos : LadderIncidence a.val c.val) :
    factorRow (stemFamily σ r) l (receiverLadderIncidenceSlot σ r k l t a c hpos).1=
      stemReceiverPhysical σ r l (receiverLadderRow r l t a):=
  receiverLadderRowSlot_row σ r k l t a _

theorem receiverLadderIncidenceSlot_circle (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (t : B⊕B) (a : Fin (receiverLadderLength r l t)) (c : Fin (2*receiverLadderLength r l t+2))
    (hpos : LadderIncidence a.val c.val) :
    factorCircle (stemFamily σ r) l (receiverLadderIncidenceSlot σ r k l t a c hpos).1=
      receiverLadderCircle σ r l t c := by
  rw [receiverLadderIncidenceSlot,receiverLadderRowSlot_circle]
  apply congrArg (receiverLadderCircle σ r l t)
  apply Fin.ext
  change 2*a.val+(c.val-2*a.val)=c.val
  have h:=hpos.1
  omega

def rootedReceiverPayloadMate {σ : B→ FramedShape} {r : B→ℕ} {k : B→ Fin 3} {l : B→ℕ}
    {N : ℕ} {hN : 2≤ N} {entry : GlobalSlots (productDegree (stemFamily σ r) k l)}
    (p : RootedReceiverLadderPayload σ r k l N hN entry) (a : Fin N) (u : Fin 4) :
    GlobalSlots (productDegree (stemFamily σ r) k l):=by
  let c : Fin (2*N+2):=⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩
  let R:=p.2.2.2.val.val.1
  let E:=p.2.2.2.val.val.2
  have hsource : LadderIncidence a.val c.val:=by
    unfold LadderIncidence
    dsimp [c]
    have hu:=u.isLt
    omega
  exact receiverLadderIncidenceSlot σ r k l p.1 (R a) (E c)
    ((p.2.2.2.val.property.2.2.1 a c).mpr hsource)

private theorem rootedReceiverPayload_incidence {σ : B→ FramedShape} {r : B→ℕ} {k : B→ Fin 3} {l : B→ℕ}
    {N : ℕ} {hN : 2≤ N} {entry : GlobalSlots (productDegree (stemFamily σ r) k l)}
    (p : RootedReceiverLadderPayload σ r k l N hN entry) (a : Fin N) (u : Fin 4) :
    LadderIncidence (p.2.2.2.val.val.1 a).val
      (p.2.2.2.val.val.2 ⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩).val := by
  apply (p.2.2.2.val.property.2.2.1 a _).mpr
  unfold LadderIncidence
  dsimp
  have hu:=u.isLt
  omega

theorem rootedReceiverPayloadMate_row {σ : B→ FramedShape} {r : B→ℕ} {k : B→ Fin 3} {l : B→ℕ}
    {N : ℕ} {hN : 2≤ N} {entry : GlobalSlots (productDegree (stemFamily σ r) k l)}
    (p : RootedReceiverLadderPayload σ r k l N hN entry) (a : Fin N) (u : Fin 4) :
    factorRow (stemFamily σ r) l (rootedReceiverPayloadMate p a u).1=
      stemReceiverPhysical σ r l (receiverLadderRow r l p.1 (p.2.2.2.val.val.1 a)):=
  receiverLadderIncidenceSlot_row σ r k l p.1 _ _ (rootedReceiverPayload_incidence p a u)

theorem rootedReceiverPayloadMate_circle {σ : B→ FramedShape} {r : B→ℕ} {k : B→ Fin 3} {l : B→ℕ}
    {N : ℕ} {hN : 2≤ N} {entry : GlobalSlots (productDegree (stemFamily σ r) k l)}
    (p : RootedReceiverLadderPayload σ r k l N hN entry) (a : Fin N) (u : Fin 4) :
    factorCircle (stemFamily σ r) l (rootedReceiverPayloadMate p a u).1=
      receiverLadderCircle σ r l p.1
        (p.2.2.2.val.val.2 ⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩):=
  receiverLadderIncidenceSlot_circle σ r k l p.1 _ _ (rootedReceiverPayload_incidence p a u)

/-- Complete source-row chart retaining original factor colors and ordinals. -/
def literalStemRunSlot (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin (n+1)) (u : Fin 4) :
    GlobalSlots (productDegree (stemFamily σ r) k l):=
  sourceSlot (stemFamily σ r) k l b (literalStemRunRow σ r b offset n hbudget a)
    (backboneSourceSlot (σ b) (r b) ⟨offset+a.val,by have ha:=a.isLt;omega⟩ u)

theorem literalStemRunSlot_circle (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin (n+1)) (u : Fin 4) :
    factorCircle (stemFamily σ r) l (literalStemRunSlot σ r k l b offset n hbudget a u).1=
      sourcePhysicalCircle (stemFamily σ r) l ⟨b,literalStemRunCircle σ r b offset n hbudget
        ⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩⟩ := by
  change sourcePhysicalCircle (stemFamily σ r) l
    ⟨b,backboneColumn (σ b) (r b) ⟨offset+a.val,by have ha:=a.isLt;omega⟩ u⟩=_
  apply congrArg (fun c : Fin ((stemFamily σ r b).interior+2)=>sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)
  apply Fin.ext
  change 2*(offset+a.val)+u.val=2*offset+(2*a.val+u.val)
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
