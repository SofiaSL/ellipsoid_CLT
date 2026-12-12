import graph.multi.walk.source_model
import graph.finite.quotient.boundary_merge

/-!
# Ends

This module collects the following parts, each in its own section:

- `cells`: Genuine full four-slot clean cells with an arbitrary retained source. The original mate computes the receiving edge; no source factor is removed from the raw pairing, and self/source/noncell branches 
- `ends`: Actual paired endpoint incidences and their complete physical row fibers, with arbitrary retained sources and no deletion of source mates.
-/

/-! ## `cells` -/

section

/-! Genuine full four-slot clean cells with an arbitrary retained source.
The original mate computes the receiving edge; no source factor is removed
from the raw pairing, and self/source/noncell branches remain outside this
subtype. The cell mate is a fixed-point-free involution. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
variable {F I : Type}

def edgeOfFactor (l : I → ℕ) : Factor F I l → Option (Edge l)
  | .inl _ => none
  | .inr ⟨b,(e,_)⟩ => some ⟨b,e⟩

def gramPortCode (l : I → ℕ) : Factor F I l → ℕ
  | .inl _ => 0
  | .inr ⟨_,(_,u)⟩ => u.val

theorem gramSlot_injective (r : F → ℕ) (l : I → ℕ)
    {a b : Edge l} {u v t z : Fin 2}
    (h : gramSlot r l a u t=gramSlot r l b v z) : a=b ∧ u=v ∧ t=z := by
  have he:=congrArg (fun x : GlobalSlots (degree r l) => edgeOfFactor l x.1) h
  have hab : a=b:=Option.some.inj he
  have hc:=congrArg (fun x : GlobalSlots (degree r l) => gramPortCode l x.1) h
  change u.val+2*t.val=v.val+2*z.val at hc
  have hu:=u.isLt
  have hv:=v.isLt
  have ht:=t.isLt
  have hz:=z.isLt
  exact ⟨hab,Fin.ext (by omega),Fin.ext (by omega)⟩

noncomputable def mateTarget (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a : Edge l) : Option (Edge l) :=
  edgeOfFactor l (P.val (gramSlot r l a 0 0)).1

def CleanPartner (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a b : Edge l) : Prop :=
  a≠b ∧ ∃ π η : Equiv.Perm (Fin 2), ∀ u t : Fin 2,
    P.val (gramSlot r l a u t)=gramSlot r l b (π u) (η t)

theorem mateTarget_of_mates (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a b : Edge l) (π η : Equiv.Perm (Fin 2))
    (h : ∀ u t : Fin 2,P.val (gramSlot r l a u t)=gramSlot r l b (π u) (η t)) :
    mateTarget r l P a=some b := by
  unfold mateTarget
  rw [h 0 0]
  rfl

theorem CleanPartner.target (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    {a b : Edge l} (h : CleanPartner r l P a b) : mateTarget r l P a=some b := by
  obtain ⟨hne,π,η,hm⟩:=h
  exact mateTarget_of_mates r l P a b π η hm

theorem CleanPartner.symm (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    {a b : Edge l} (h : CleanPartner r l P a b) : CleanPartner r l P b a := by
  obtain ⟨hne,π,η,hm⟩:=h
  refine ⟨hne.symm,π.symm,η.symm,?_⟩
  intro u t
  have hh:=congrArg P.val (hm (π.symm u) (η.symm t))
  rw [P.property.1,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
  exact hh.symm

theorem CleanPartner.unique (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    {a b c : Edge l} (h : CleanPartner r l P a b) (h' : CleanPartner r l P a c) : b=c :=
  Option.some.inj ((CleanPartner.target r l P h).symm.trans (CleanPartner.target r l P h'))

theorem cleanPartner_data_unique (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a b c : Edge l) (π η σ θ : Equiv.Perm (Fin 2))
    (h : ∀ u t : Fin 2,P.val (gramSlot r l a u t)=gramSlot r l b (π u) (η t))
    (h' : ∀ u t : Fin 2,P.val (gramSlot r l a u t)=gramSlot r l c (σ u) (θ t)) :
    b=c ∧ π=σ ∧ η=θ := by
  have hb : b=c := (gramSlot_injective r l ((h 0 0).symm.trans (h' 0 0))).1
  have hp : π=σ := Equiv.ext (fun u =>
    (gramSlot_injective r l ((h u 0).symm.trans (h' u 0))).2.1)
  have he : η=θ := Equiv.ext (fun t =>
    (gramSlot_injective r l ((h 0 t).symm.trans (h' 0 t))).2.2)
  exact ⟨hb,hp,he⟩

abbrev CleanEdge (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l) :=
  {a : Edge l // ∃ b,CleanPartner r l P a b}

noncomputable def cleanMate (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a : CleanEdge r l P) : CleanEdge r l P :=
  ⟨Classical.choose a.property,⟨a.val,CleanPartner.symm r l P (Classical.choose_spec a.property)⟩⟩

theorem cleanMate_relation (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a : CleanEdge r l P) : CleanPartner r l P a.val (cleanMate r l P a).val :=
  Classical.choose_spec a.property

theorem cleanMate_ne (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a : CleanEdge r l P) : cleanMate r l P a≠a := by
  intro h
  exact (cleanMate_relation r l P a).1 (congrArg Subtype.val h).symm

theorem cleanMate_involutive (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l) :
    Function.Involutive (cleanMate r l P) := by
  intro a
  apply Subtype.ext
  exact CleanPartner.unique r l P (cleanMate_relation r l P (cleanMate r l P a))
    (CleanPartner.symm r l P (cleanMate_relation r l P a))

noncomputable def cleanCellData (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a : CleanEdge r l P) : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) :=
  let π:=Classical.choose (cleanMate_relation r l P a).2
  (π,Classical.choose (Classical.choose_spec (cleanMate_relation r l P a).2))

theorem cleanCellData_mates (r : F → ℕ) (l : I → ℕ) (P : RawPairing r l)
    (a : CleanEdge r l P) (u t : Fin 2) :
    P.val (gramSlot r l a.val u t)=
      gramSlot r l (cleanMate r l P a).val ((cleanCellData r l P a).1 u)
        ((cleanCellData r l P a).2 t) :=
  Classical.choose_spec (Classical.choose_spec (cleanMate_relation r l P a).2) u t

end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `ends` -/

section

/-! Actual paired endpoint incidences and their complete physical row
fibers, with arbitrary retained sources and no deletion of source mates. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
section Ends
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)

omit [Fintype I] in
theorem cleanCellData_reverse (a : CleanEdge r l P) :
    (cleanCellData r l P (cleanMate r l P a)).1=(cleanCellData r l P a).1.symm ∧
    (cleanCellData r l P (cleanMate r l P a)).2=(cleanCellData r l P a).2.symm := by
  let b:=cleanMate r l P a
  let π:=(cleanCellData r l P a).1
  let η:=(cleanCellData r l P a).2
  have hrev (u t : Fin 2) : P.val (gramSlot r l b.val u t)=
      gramSlot r l a.val (π.symm u) (η.symm t) := by
    have hh:=congrArg P.val (cleanCellData_mates r l P a (π.symm u) (η.symm t))
    rw [P.property.1,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
    exact hh.symm
  have hdata (u t : Fin 2) : P.val (gramSlot r l b.val u t)=
      gramSlot r l a.val ((cleanCellData r l P b).1 u) ((cleanCellData r l P b).2 t) := by
    have h:=cleanCellData_mates r l P b u t
    have hi:=congrArg Subtype.val (cleanMate_involutive r l P a)
    change (cleanMate r l P b).val=a.val at hi
    rw [hi] at h
    exact h
  exact (cleanPartner_data_unique r l P b.val a.val a.val
    (cleanCellData r l P b).1 (cleanCellData r l P b).2 π.symm η.symm hdata hrev).2

abbrev CleanCellEnd := CleanEdge r l P×Fin 2

noncomputable def cleanCellEndMate (z : CleanCellEnd r l P) : CleanCellEnd r l P :=
  (cleanMate r l P z.1,(cleanCellData r l P z.1).2 z.2)

omit [Fintype I] in
theorem cleanCellEndMate_involutive : Function.Involutive (cleanCellEndMate r l P) := by
  rintro ⟨a,t⟩
  apply Prod.ext
  · exact cleanMate_involutive r l P a
  · change (cleanCellData r l P (cleanMate r l P a)).2
      ((cleanCellData r l P a).2 t)=t
    rw [(cleanCellData_reverse r l P a).2,Equiv.symm_apply_apply]

omit [Fintype I] in
theorem cleanCellEndMate_ne (z : CleanCellEnd r l P) : cleanCellEndMate r l P z≠z := by
  intro h
  exact cleanMate_ne r l P z.1 (congrArg Prod.fst h)

def cleanCellEndRow (z : CleanCellEnd r l P) : Row R I l :=endpointRow l z.1.val z.2

omit [Fintype R] [Fintype I] in
theorem cleanCellEndRow_related (z : CleanCellEnd r l P) :
    (rowSetoid r α l P).r (cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z))
      (cleanCellEndRow (R:=R) r l P z) := by
  have h:=rowSetoid_mate r α l P (gramSlot r l z.1.val 0 z.2)
  rw [cleanCellData_mates,gramSlot_row,gramSlot_row] at h
  exact h

def CleanCellEndRegular (z : CleanCellEnd r l P) : Prop :=
  (quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ (cleanCellEndRow (R:=R) r l P z))).card=2 ∧
    cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z)≠cleanCellEndRow (R:=R) r l P z

theorem cleanCellEndRegular_mate_iff (z : CleanCellEnd r l P) :
    CleanCellEndRegular r α l P (cleanCellEndMate r l P z)↔CleanCellEndRegular r α l P z := by
  have hq:=Quotient.sound (cleanCellEndRow_related r α l P z)
  have hs:=congrArg (quotientPhysicalSupport (rowSetoid r α l P)) hq
  unfold CleanCellEndRegular
  rw [hs,cleanCellEndMate_involutive]
  exact and_congr Iff.rfl ne_comm

theorem cleanCellEnd_support_pair (z : CleanCellEnd r l P)
    (h : CleanCellEndRegular r α l P z) :
    quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ (cleanCellEndRow (R:=R) r l P z))=
      {cleanCellEndRow (R:=R) r l P z,cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z)} := by
  have hsub : ({cleanCellEndRow (R:=R) r l P z,
      cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z)} : Finset _)⊆
      quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ (cleanCellEndRow (R:=R) r l P z)) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using ha) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound (cleanCellEndRow_related r α l P z)⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h.1,Finset.card_pair h.2.symm])).symm
end Ends
end EllipsoidFitting.Graph.MultiWalkSource

end
