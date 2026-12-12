import graph.vertical.initial.global.pairing
import Mathlib.Data.Setoid.Basic

/-! A common original-color carrier for arbitrary retained Hermite sources
and all Gram walks at once. Retained factors attach to literal old rows or
to actual walk endpoints. All source mates generate the row relation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
variable {F R I : Type}

abbrev Edge (l : I → ℕ) := Σ b : I, Fin (l b)
abbrev Factor (F I : Type) (l : I → ℕ) := F ⊕ (Σ b : I, Fin (l b) × Fin 4)
abbrev WalkRow (l : I → ℕ) := Σ b : I, Fin (l b+1)
abbrev Row (R I : Type) (l : I → ℕ) := R ⊕ WalkRow l
abbrev Attachment (R I : Type) := R ⊕ (I × Fin 2)

def degree (r : F → ℕ) (l : I → ℕ) : Factor F I l → ℕ :=
  Sum.elim r (fun _ => 1)
abbrev RawPairing (r : F → ℕ) (l : I → ℕ) :=
  Wick.Pairing (fun z : GlobalSlots (degree r l) => z.1)

def attachRow (l : I → ℕ) : Attachment R I → Row R I l
  | .inl a => .inl a
  | .inr (b,t) => .inr ⟨b,if t=0 then 0 else Fin.last (l b)⟩

def factorRow (a : F → Attachment R I) (l : I → ℕ) : Factor F I l → Row R I l
  | .inl f => attachRow l (a f)
  | .inr ⟨b,(e,u)⟩ => .inr ⟨b,if u.val<2 then e.castSucc else e.succ⟩

def gramSlot (r : F → ℕ) (l : I → ℕ) (e : Edge l) (u t : Fin 2) :
    GlobalSlots (degree r l) :=
  ⟨.inr ⟨e.1,(e.2,⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩)⟩,⟨0,by change 0<1;omega⟩⟩

def endpointRow (l : I → ℕ) (e : Edge l) (t : Fin 2) : Row R I l :=
  .inr ⟨e.1,if t=0 then e.2.castSucc else e.2.succ⟩

theorem gramSlot_row (r : F → ℕ) (a : F → Attachment R I) (l : I → ℕ)
    (e : Edge l) (u t : Fin 2) :
    factorRow a l (gramSlot r l e u t).1=endpointRow l e t := by
  fin_cases u <;> fin_cases t <;> rfl

inductive RowStep (r : F → ℕ) (a : F → Attachment R I) (l : I → ℕ)
    (P : RawPairing r l) : Row R I l → Row R I l → Prop
  | mate (z : GlobalSlots (degree r l)) : RowStep r a l P
      (factorRow a l (P.val z).1) (factorRow a l z.1)

def rowSetoid (r : F → ℕ) (a : F → Attachment R I) (l : I → ℕ)
    (P : RawPairing r l) : Setoid (Row R I l) := Relation.EqvGen.setoid (RowStep r a l P)

theorem rowSetoid_mate (r : F → ℕ) (a : F → Attachment R I) (l : I → ℕ)
    (P : RawPairing r l) (z : GlobalSlots (degree r l)) :
    (rowSetoid r a l P).r (factorRow a l (P.val z).1) (factorRow a l z.1) :=
  Relation.EqvGen.rel _ _ (RowStep.mate z)

theorem rowSetoid_le_label {X : Type} (r : F → ℕ) (a : F → Attachment R I)
    (l : I → ℕ) (P : RawPairing r l) (label : Row R I l → X)
    (h : ∀ z : GlobalSlots (degree r l),
      label (factorRow a l (P.val z).1)=label (factorRow a l z.1)) :
    rowSetoid r a l P ≤ Setoid.ker label := by
  apply Setoid.eqvGen_le
  intro x y hxy
  cases hxy with
  | mate z => exact h z

end EllipsoidFitting.Graph.MultiWalkSource

namespace EllipsoidFitting.Graph.OriginalColorChart
open InitialWrapHermite
variable {F G : Type} (r : F → ℕ) (s : G → ℕ) (e : F ≃ G)
  (hd : ∀ f,s (e f)=r f)

noncomputable def slotEquiv : GlobalSlots r ≃ GlobalSlots s :=
  Equiv.sigmaCongr e (fun f => finCongr (hd f).symm)

theorem slotEquiv_factor (z : GlobalSlots r) : (slotEquiv r s e hd z).1=e z.1 := rfl

noncomputable def rawColorEquiv :
    Wick.Pairing (fun z : GlobalSlots r => z.1) ≃
      Wick.Pairing (fun z : GlobalSlots r => (slotEquiv r s e hd z).1) := by
  apply Equiv.subtypeEquivRight
  intro P
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    exact hn z (e.injective hz)
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    intro z hz
    exact hn z (congrArg e hz)

noncomputable def rawPairingEquiv :
    Wick.Pairing (fun z : GlobalSlots r => z.1) ≃
      Wick.Pairing (fun z : GlobalSlots s => z.1) :=
  (rawColorEquiv r s e hd).trans
    (Wick.slotPairingEquiv (slotEquiv r s e hd) (fun z => z.1))

theorem rawPairingEquiv_mate (P : Wick.Pairing (fun z : GlobalSlots r => z.1))
    (z : GlobalSlots r) :
    (rawPairingEquiv r s e hd P).val (slotEquiv r s e hd z)=
      slotEquiv r s e hd (P.val z) :=
  Wick.slotPairingEquiv_apply (slotEquiv r s e hd) (fun z => z.1)
    (rawColorEquiv r s e hd P) z

end EllipsoidFitting.Graph.OriginalColorChart
