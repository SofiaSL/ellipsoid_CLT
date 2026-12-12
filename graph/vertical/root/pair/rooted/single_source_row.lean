import graph.vertical.root.pair.selected.run_assignment
import graph.component.transport_code

/-! A genuine one-row source run has six rooted slot maps. The entering
mate fixes its actual receiver kind, copy and row; the six-valued record
stores only the remaining original slot permutation. This is the explicit
one-row exception to the two-to-the-N ladder alphabet. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof
variable {K d m : ℕ}

abbrev RootedSingleSourceRow (σ : Fin K→ FramedShape) (r : Fin K→ℕ)
    (κ : Fin K→ Fin 3) (l : Fin K→ℕ) (entry : GlobalSlots (productDegree (stemFamily σ r) κ l)):=
  Σt : Fin K⊕Fin K,Σa : Fin (receiverLadderLength r l t),
    {ρ : Equiv.Perm (Fin 4) //receiverLadderRowSlot σ r κ l t a (ρ 0)=entry}
noncomputable instance rootedSingleSourceRowFintype (σ : Fin K→ FramedShape) (r : Fin K→ℕ)
    (κ : Fin K→ Fin 3) (l : Fin K→ℕ) (entry : GlobalSlots (productDegree (stemFamily σ r) κ l)) :
    Fintype (RootedSingleSourceRow σ r κ l entry):=Fintype.ofFinite _
noncomputable def sourceRowFourSlotEquiv : Fin 4≃FourSlot.Slot:=
  Fintype.equivOfCardEq (by simp [FourSlot.Slot])
noncomputable def sourceRowFourPermutation (ρ : Equiv.Perm (Fin 4)) : FourSlot.Slot≃FourSlot.Slot:=
  sourceRowFourSlotEquiv.symm.trans (ρ.trans sourceRowFourSlotEquiv)
 theorem sourceRowFourPermutation_apply (ρ : Equiv.Perm (Fin 4)) (u : Fin 4) :
    sourceRowFourPermutation ρ (sourceRowFourSlotEquiv u)=sourceRowFourSlotEquiv (ρ u) := by
  simp only [sourceRowFourPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
 theorem sourceRowFourPermutation_injective : Function.Injective sourceRowFourPermutation := by
  intro ρ η he
  apply Equiv.ext
  intro u
  apply sourceRowFourSlotEquiv.injective
  exact (sourceRowFourPermutation_apply ρ u).symm.trans
    ((Equiv.congr_fun he (sourceRowFourSlotEquiv u)).trans (sourceRowFourPermutation_apply η u))
noncomputable def rootedSingleSourceRowCode {σ : Fin K→ FramedShape} {r : Fin K→ℕ}
    {κ : Fin K→ Fin 3} {l : Fin K→ℕ} {entry : GlobalSlots (productDegree (stemFamily σ r) κ l)}
    (p : RootedSingleSourceRow σ r κ l entry) : Fin 6:=
  FourSlot.rootedCode (sourceRowFourSlotEquiv 0) (sourceRowFourPermutation p.2.2.val)

 theorem rootedSingleSourceRowCode_injective (σ : Fin K→ FramedShape) (r : Fin K→ℕ)
    (κ : Fin K→ Fin 3) (l : Fin K→ℕ) (entry : GlobalSlots (productDegree (stemFamily σ r) κ l)) :
    Function.Injective (@rootedSingleSourceRowCode K σ r κ l entry) := by
  rintro ⟨t,a,ρ,hρ⟩ ⟨t',a',η,hη⟩ hc
  have hr : stemReceiverPhysical σ r l (receiverLadderRow r l t a)=
      stemReceiverPhysical σ r l (receiverLadderRow r l t' a'):=
    (receiverLadderRowSlot_row σ r κ l t a (ρ 0)).symm.trans
      ((congrArg (fun z : GlobalSlots (productDegree (stemFamily σ r) κ l)=>
        factorRow (stemFamily σ r) l z.1) (hρ.trans hη.symm)).trans
          (receiverLadderRowSlot_row σ r κ l t' a' (η 0)))
  have hh:=stemReceiverPhysical_injective σ r l hr
  have ht:=congrArg (stemReceiverTag r l) hh
  rw [receiverLadderRow_tag,receiverLadderRow_tag] at ht
  subst t'
  have ha:=congrArg (stemReceiverDepth r l) hh
  rw [receiverLadderRow_depth,receiverLadderRow_depth] at ha
  have haa : a=a':=Fin.ext ha
  subst a'
  have hi : ρ 0=η 0:=receiverLadderRowSlot_injective σ r κ l t a (hρ.trans hη.symm)
  have hp : sourceRowFourPermutation ρ=sourceRowFourPermutation η:=
    FourSlot.rootedCode_determines (sourceRowFourSlotEquiv 0) _ _
      ((sourceRowFourPermutation_apply ρ 0).trans
        ((congrArg sourceRowFourSlotEquiv hi).trans (sourceRowFourPermutation_apply η 0).symm)) hc
  have hρη:=sourceRowFourPermutation_injective hp
  subst η
  rfl
 theorem rootedSingleSourceRow_card_le_six (σ : Fin K→ FramedShape) (r : Fin K→ℕ)
    (κ : Fin K→ Fin 3) (l : Fin K→ℕ) (entry : GlobalSlots (productDegree (stemFamily σ r) κ l)) :
    Nat.card (RootedSingleSourceRow σ r κ l entry)≤6 := by
  have h:=Fintype.card_le_of_injective (@rootedSingleSourceRowCode K σ r κ l entry)
    (rootedSingleSourceRowCode_injective σ r κ l entry)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h

namespace NormalStemRows
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)
 theorem good_other_receiver (z : Index r) (hz : NormalStemRuns.GoodDepth σ r κ l P z.1 z.2) :
    ∃t : Fin K⊕Fin K,∃a : Fin (receiverLadderLength r l t),
      stemReceiverPhysical σ r l (receiverLadderRow r l t a)=other σ r κ l P (physical σ r l z) := by
  cases he : other σ r κ l P (physical σ r l z) with
  | inl y=>
    rcases y with ⟨c,q⟩
    obtain ⟨a,ha⟩:=source_partner_introduced σ r κ l P z hz c q he
    exact ⟨.inl c,a,ha.symm.trans he⟩
  | inr y=>
    rcases y with ⟨c,a⟩
    have hlast : a≠Fin.last (l c) := by
      intro ha
      have hclass:=other_class σ r κ l P (physical σ r l z)
      rw [he,ha] at hclass
      apply hz.2.1
      change rowClass σ r κ l P (physical σ r l z)∈protectedStemBaseGeneratedRows σ r κ l P
      rw [←hclass]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩)
    let a' : Fin (l c):=⟨a.val,by
      have ha:=a.isLt
      have hn : a.val≠l c:=fun h=>hlast (Fin.ext h)
      omega⟩
    refine ⟨.inr c,a',?_⟩
    change (Sum.inr ⟨c,a'.castSucc⟩ : PhysicalRow (stemFamily σ r) l)=Sum.inr ⟨c,a⟩
    congr 2

 theorem exists_rooted_single_source_row
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)
    (z : Index r) (hz : NormalStemRuns.GoodDepth σ r κ l P z.1 z.2) :
    ∃p : RootedSingleSourceRow σ r κ l
      (P.val (sourceSlot (stemFamily σ r) κ l z.1 (stemBackboneRow (σ z.1) (r z.1) z.2)
        (backboneSourceSlot (σ z.1) (r z.1) z.2 0))),
      ∀u : Fin 4,P.val (sourceSlot (stemFamily σ r) κ l z.1
        (stemBackboneRow (σ z.1) (r z.1) z.2) (backboneSourceSlot (σ z.1) (r z.1) z.2 u))=
        receiverLadderRowSlot σ r κ l p.1 p.2.1 (p.2.2.val u) := by
  obtain ⟨t,a,ha⟩:=good_other_receiver σ r κ l P z hz
  let H:=receiverLadderRowSlotsEquiv σ r κ l t a
  let f : Fin 4→ Fin 4:=fun u=>H.symm ⟨P.val (sourceSlot (stemFamily σ r) κ l z.1
      (stemBackboneRow (σ z.1) (r z.1) z.2) (backboneSourceSlot (σ z.1) (r z.1) z.2 u)),by
      rw [ha]
      exact source_mate_row σ r κ l P X z (good_normal σ r κ l P z hz) _⟩
  have hi : Function.Injective f := by
    intro u v he
    have hh:=congrArg (fun u : Fin 4=>(H u).val) he
    simp only [f,Equiv.apply_symm_apply] at hh
    exact backboneSourceSlot_injective (σ z.1) (r z.1) z.2
      (sourceSlot_injective (stemFamily σ r) κ l z.1
        (stemBackboneRow (σ z.1) (r z.1) z.2) (P.val.injective hh))
  let ρ : Equiv.Perm (Fin 4):=Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  have hρ (u : Fin 4) : receiverLadderRowSlot σ r κ l t a (ρ u)=
      P.val (sourceSlot (stemFamily σ r) κ l z.1
        (stemBackboneRow (σ z.1) (r z.1) z.2) (backboneSourceSlot (σ z.1) (r z.1) z.2 u)) := by
    exact congrArg Subtype.val (H.apply_symm_apply _)
  exact ⟨⟨t,a,ρ,hρ 0⟩,fun u=>(hρ u).symm⟩
end NormalStemRows
end EllipsoidFitting.Graph.VerticalRootPairGramWick
