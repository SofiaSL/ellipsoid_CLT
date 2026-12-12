import graph.multi.walk.open.clean_extrema
import graph.multi.walk.clean.active_pair
import graph.multi.walk.gap_no_leading
import graph.multi.walk.open.clean_slot_rows

/-!
# Other no leading

This module collects the following parts, each in its own section:

- `clean_units`: The actual ALL-label map preserves every source/target copy and increments exactly the selected real component's excess-cell unit.
- `clean_permuted_units`: Deterministic endpoint sorting preserves the external ALL-label orientation. Its actual anchor fiber still increments exactly one unit.
- `other_no_leading`: All positive intervals in every unselected walk are literally retained by OPEN insertion. The whole no-leading iff follows from actual old slots and their original mates, independent of source geometr
-/

/-! ## `clean_units` -/

section

/-! The actual ALL-label map preserves every source/target copy and
increments exactly the selected real component's excess-cell unit. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
section Units
variable (ρ : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree ρ l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree ρ l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv ρ l b n P
local notation "Q" => rawInsert ρ l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv ρ l b B.layout B.side π P₀
variable (anchor : Fin 2→ CleanEdge ρ (setLength l b n)
    (rawPairingEquiv ρ l b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanEdge ρ (setLength l b n)
      (rawPairingEquiv ρ l b n P)),
    ¬(CleanGoodEnd ρ α (setLength l b n)
        (rawPairingEquiv ρ l b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
variable (hrows : NoSingletonRows ρ α (setLength l b n)
    (rawPairingEquiv ρ l b n P))
include hP ha hstop hrows
local notation "C" => cleanPendantStrandEquiv ρ α l b B π P hP anchor ha hstop hrows

variable {N : ℕ} (A : CleanRunLabels ρ α (setLength l b n)
  (rawPairingEquiv ρ l b n P) N)
local notation "Aup" => cleanPendantRunLabelsEquiv ρ α l b B π P hP anchor ha hstop hrows N A

theorem clean_pendant_labeledStrand (j : Fin N) (t : Fin 2) :
    C (cleanLabeledStrand ρ α up Q Aup j t)=cleanLabeledStrand ρ α low P₀ A j t:=by
  apply A.val.injective
  have he:=cleanPendantRunLabelsEquiv_apply ρ α l b B π P hP anchor ha hstop hrows
    A (cleanLabeledStrand ρ α up Q Aup j t)
  exact he.symm.trans ((Aup).val.apply_symm_apply (j,t) |>.trans (A.val.apply_symm_apply (j,t)).symm)

theorem cleanPendantStrandEquiv_copy (z : CleanStrandClass ρ α up Q) :
    cleanStrandCopy ρ α up Q z=cleanStrandCopy ρ α low P₀ (C z):=by
  refine Quotient.inductionOn z ?_
  intro a
  obtain ⟨x,rfl⟩:=(E).surjective a
  cases x with
  | inl a=>
    rw [cleanPendantStrandEquiv_old]
    change (openCleanOldEdge l b B.layout a.val).1=a.val.1
    rfl
  | inr j=>
    rw [cleanPendantStrandEquiv_fresh]
    change b=(anchor j).val.1
    exact (congrArg (fun a : Edge low=>a.1) (ha j)).symm

theorem cleanPendantRunLabelsEquiv_source (j : Fin N) :
    cleanRunSource ρ α up Q Aup j=cleanRunSource ρ α low P₀ A j:=
  (cleanPendantStrandEquiv_copy ρ α l b B π P hP anchor ha hstop hrows
    (cleanLabeledStrand ρ α up Q Aup j 0)).trans
      (congrArg (cleanStrandCopy ρ α low P₀)
        (clean_pendant_labeledStrand ρ α l b B π P hP anchor ha hstop hrows A j 0))

theorem cleanPendantRunLabelsEquiv_target (j : Fin N) :
    cleanRunTarget ρ α up Q Aup j=cleanRunTarget ρ α low P₀ A j:=
  (cleanPendantStrandEquiv_copy ρ α l b B π P hP anchor ha hstop hrows
    (cleanLabeledStrand ρ α up Q Aup j 1)).trans
      (congrArg (cleanStrandCopy ρ α low P₀)
        (clean_pendant_labeledStrand ρ α l b B π P hP anchor ha hstop hrows A j 1))

variable (i : Fin N) (hlabels : ∀t,A.val (Quotient.mk _ (anchor t))=(i,t))

include π hlabels in
private theorem anchor_related_iff (a : CleanEdge ρ low P₀) (j : Fin N)
    (hA : A.val (Quotient.mk _ a)=(j,0)) (t : Fin 2) :
    (cleanStrandSetoid ρ α low P₀).r a (anchor t)↔i=j ∧t=0:=by
  constructor
  · intro h
    have he : (j,(0 : Fin 2))=(i,t):=
      hA.symm.trans ((congrArg A.val (Quotient.sound h)).trans (hlabels t))
    exact ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  · rintro ⟨hij,ht⟩
    apply Quotient.exact
    apply A.val.injective
    exact hA.trans ((Prod.ext hij.symm ht.symm).trans (hlabels t).symm)

include π hlabels in
private theorem eligible_anchor_card (a : CleanEdge ρ low P₀) (j : Fin N)
    (hA : A.val (Quotient.mk _ a)=(j,0)) :
    Nat.card {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}=
      if i=j then 1 else 0:=by
  by_cases hij : i=j
  · let : Unique {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:={
      default:=⟨0,(anchor_related_iff ρ α l b B π P hP anchor ha hstop hrows A i hlabels a j hA 0).mpr ⟨hij,rfl⟩⟩
      uniq:=fun t=>Subtype.ext ((anchor_related_iff ρ α l b B π P hP anchor ha hstop hrows A i hlabels a j hA t.val).mp t.property).2 }
    rw [ite_eq_left hij]
    exact Nat.card_unique
  · let : IsEmpty {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:=
      ⟨fun t=>hij ((anchor_related_iff ρ α l b B π P hP anchor ha hstop hrows A i hlabels a j hA t.val).mp t.property).1⟩
    simp [hij]

include π hlabels in
theorem cleanPendantRunLabelsEquiv_units (j : Fin N) :
    cleanRunUnits ρ α up Q Aup j=cleanRunUnits ρ α low P₀ A j+if i=j then 1 else 0:=by
  let a:=cleanLabeledRepresentative ρ α low P₀ A j 0
  have hA : A.val (Quotient.mk _ a)=(j,0):=by
    rw [cleanLabeledRepresentative_class]
    exact A.val.apply_symm_apply _
  have hOldLabel : (Aup).val (Quotient.mk _ (E (.inl a)))=(j,0):=
    (cleanPendantRunLabelsEquiv_apply ρ α l b B π P hP anchor ha hstop hrows A _).trans
      ((congrArg A.val (cleanPendantStrandEquiv_old ρ α l b B π P hP anchor ha hstop hrows a)).trans hA)
  have hUpper : cleanLabeledStrand ρ α up Q Aup j 0=Quotient.mk _ (E (.inl a)):=
    (Aup).val.injective (((Aup).val.apply_symm_apply (j,0)).trans hOldLabel.symm)
  have hUpLen : cleanStrandClassLength ρ α up Q (cleanLabeledStrand ρ α up Q Aup j 0)=
      cleanStrandLength ρ α up Q (E (.inl a)):=
    (congrArg (cleanStrandClassLength ρ α up Q) hUpper).trans
      (cleanStrandClassLength_mk ρ α up Q (E (.inl a)))
  have hLowLen : cleanStrandClassLength ρ α low P₀ (cleanLabeledStrand ρ α low P₀ A j 0)=
      cleanStrandLength ρ α low P₀ a:=
    (congrArg (cleanStrandClassLength ρ α low P₀)
      (cleanLabeledRepresentative_class ρ α low P₀ A j 0).symm).trans
        (cleanStrandClassLength_mk ρ α low P₀ a)
  have hc:=clean_pendant_component_card ρ α l b B π P hP anchor ha hstop hrows a
  rw [eligible_anchor_card ρ α l b B π P hP anchor ha hstop hrows A i hlabels a j hA] at hc
  have hp:=cleanStrandLength_pos ρ α low P₀ a
  change cleanStrandClassLength ρ α up Q (cleanLabeledStrand ρ α up Q Aup j 0)-1=
    cleanStrandClassLength ρ α low P₀ (cleanLabeledStrand ρ α low P₀ A j 0)-1+if i=j then 1 else 0
  rw [hUpLen,hLowLen]
  omega
end Units
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_permuted_units` -/

section

/-! Deterministic endpoint sorting preserves the external ALL-label
orientation. Its actual anchor fiber still increments exactly one unit. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
section Units
variable (ρ : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree ρ l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree ρ l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv ρ l b n P
local notation "Q" => rawInsert ρ l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv ρ l b B.layout B.side π P₀
variable (anchor : Fin 2→ CleanEdge ρ (setLength l b n)
    (rawPairingEquiv ρ l b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanEdge ρ (setLength l b n)
      (rawPairingEquiv ρ l b n P)),
    ¬(CleanGoodEnd ρ α (setLength l b n)
        (rawPairingEquiv ρ l b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
variable (hrows : NoSingletonRows ρ α (setLength l b n)
    (rawPairingEquiv ρ l b n P))
include hP ha hstop hrows
local notation "C" => cleanPendantStrandEquiv ρ α l b B π P hP anchor ha hstop hrows

variable {N : ℕ} (A : CleanRunLabels ρ α (setLength l b n)
  (rawPairingEquiv ρ l b n P) N)
local notation "Aup" => cleanPendantRunLabelsEquiv ρ α l b B π P hP anchor ha hstop hrows N A

variable (i : Fin N) (σ : Equiv.Perm (Fin 2))
  (hlabels : ∀t,A.val (Quotient.mk _ (anchor t))=(i,σ t))

include π hlabels in
private theorem permuted_anchor_related_iff (a : CleanEdge ρ low P₀) (j : Fin N)
    (hA : A.val (Quotient.mk _ a)=(j,0)) (t : Fin 2) :
    (cleanStrandSetoid ρ α low P₀).r a (anchor t)↔i=j ∧σ t=0:=by
  constructor
  · intro h
    have he : (j,(0 : Fin 2))=(i,σ t):=
      hA.symm.trans ((congrArg A.val (Quotient.sound h)).trans (hlabels t))
    exact ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  · rintro ⟨hij,ht⟩
    apply Quotient.exact
    apply A.val.injective
    exact hA.trans ((Prod.ext hij.symm ht.symm).trans (hlabels t).symm)

include π hlabels in
private theorem permuted_eligible_anchor_card (a : CleanEdge ρ low P₀) (j : Fin N)
    (hA : A.val (Quotient.mk _ a)=(j,0)) :
    Nat.card {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}=
      if i=j then 1 else 0:=by
  by_cases hij : i=j
  · let : Unique {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:={
      default:=⟨σ.symm 0,(permuted_anchor_related_iff ρ α l b B π P hP anchor ha hstop hrows A i σ hlabels a j hA (σ.symm 0)).mpr ⟨hij,σ.apply_symm_apply 0⟩⟩
      uniq:=by
        intro t
        apply Subtype.ext
        apply σ.injective
        have ht:=(permuted_anchor_related_iff ρ α l b B π P hP anchor ha hstop hrows A i σ hlabels a j hA t.val).mp t.property
        exact ht.2.trans (σ.apply_symm_apply 0).symm }
    rw [ite_eq_left hij]
    exact Nat.card_unique
  · let : IsEmpty {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:=
      ⟨fun t=>hij ((permuted_anchor_related_iff ρ α l b B π P hP anchor ha hstop hrows A i σ hlabels a j hA t.val).mp t.property).1⟩
    simp [hij]

include π hlabels in
theorem cleanPendantRunLabelsEquiv_permuted_units (j : Fin N) :
    cleanRunUnits ρ α up Q Aup j=cleanRunUnits ρ α low P₀ A j+if i=j then 1 else 0:=by
  let a:=cleanLabeledRepresentative ρ α low P₀ A j 0
  have hA : A.val (Quotient.mk _ a)=(j,0):=by
    rw [cleanLabeledRepresentative_class]
    exact A.val.apply_symm_apply _
  have hOldLabel : (Aup).val (Quotient.mk _ (E (.inl a)))=(j,0):=
    (cleanPendantRunLabelsEquiv_apply ρ α l b B π P hP anchor ha hstop hrows A _).trans
      ((congrArg A.val (cleanPendantStrandEquiv_old ρ α l b B π P hP anchor ha hstop hrows a)).trans hA)
  have hUpper : cleanLabeledStrand ρ α up Q Aup j 0=Quotient.mk _ (E (.inl a)):=
    (Aup).val.injective (((Aup).val.apply_symm_apply (j,0)).trans hOldLabel.symm)
  have hUpLen : cleanStrandClassLength ρ α up Q (cleanLabeledStrand ρ α up Q Aup j 0)=
      cleanStrandLength ρ α up Q (E (.inl a)):=
    (congrArg (cleanStrandClassLength ρ α up Q) hUpper).trans
      (cleanStrandClassLength_mk ρ α up Q (E (.inl a)))
  have hLowLen : cleanStrandClassLength ρ α low P₀ (cleanLabeledStrand ρ α low P₀ A j 0)=
      cleanStrandLength ρ α low P₀ a:=
    (congrArg (cleanStrandClassLength ρ α low P₀)
      (cleanLabeledRepresentative_class ρ α low P₀ A j 0).symm).trans
        (cleanStrandClassLength_mk ρ α low P₀ a)
  have hc:=clean_pendant_component_card ρ α l b B π P hP anchor ha hstop hrows a
  rw [permuted_eligible_anchor_card ρ α l b B π P hP anchor ha hstop hrows A i σ hlabels a j hA] at hc
  have hp:=cleanStrandLength_pos ρ α low P₀ a
  change cleanStrandClassLength ρ α up Q (cleanLabeledStrand ρ α up Q Aup j 0)-1=
    cleanStrandClassLength ρ α low P₀ (cleanLabeledStrand ρ α low P₀ A j 0)-1+if i=j then 1 else 0
  rw [hUpLen,hLowLen]
  omega
end Units
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `other_no_leading` -/

section

/-! All positive intervals in every unselected walk are literally
retained by OPEN insertion. The whole no-leading iff follows from actual
old slots and their original mates, independent of source geometry. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_other openCleanOldEdge_other)
variable {F I : Type} [Fintype I] {n : ℕ}

 omit [Fintype I] in
 theorem oldSlots_other_fourPort (r : F→ℕ) (L : I→ℕ) (b c : I) (hc : c≠b)
    (A : FiniteOpenDoubleGap.Layout n) (e : Fin (setLength L b n c)) (u : Fin 4) :
    oldSlots r L b A ⟨.inr ⟨c,(e,u)⟩,⟨0,by change 0<1;omega⟩⟩=
      ⟨.inr ⟨c,(Fin.cast ((setLength_other L b c n hc).trans
        (setLength_other L b c (n+2) hc).symm) e,u)⟩,⟨0,by change 0<1;omega⟩⟩ := by
  let hn:=(setLength_other L b c n hc).trans (setLength_other L b c (n+2) hc).symm
  let e0 : Fin (L c):=⟨e.val,by simpa only [setLength_other L b c n hc] using e.isLt⟩
  have he : CompressedLiftGram.SchurSourcePhysical.Stationary.openCleanOldEdge L b A ⟨c,e⟩=
      (⟨c,Fin.cast hn e⟩ : Edge (setLength L b (n+2))) :=
    openCleanOldEdge_other L b A c hc e0
  have h (v t : Fin 2) :
      oldSlots r L b A (gramSlot r (setLength L b n) ⟨c,e⟩ v t)=
        gramSlot r (setLength L b (n+2)) ⟨c,Fin.cast hn e⟩ v t :=
    (oldSlots_gramSlot r L b A ⟨c,e⟩ v t).trans
      (congrArg (fun a=>gramSlot r (setLength L b (n+2)) a v t) he)
  fin_cases u
  · exact h 0 0
  · exact h 1 0
  · exact h 0 1
  · exact h 1 1

 omit [Fintype I] in
 theorem clean_other_noLeadingWalk_iff (r : F→ℕ) (L : I→ℕ) (b c : I) (hc : c≠b)
    (A : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : MultiWalkSource.RawPairing r (setLength L b n)) :
    MultiWalkSource.NoLeadingWalk r (setLength L b (n+2)) (rawInsert r L b A side π P) c ↔
      MultiWalkSource.NoLeadingWalk r (setLength L b n) P c := by
  let lo:=setLength L b n
  let up:=setLength L b (n+2)
  let hn : lo c=up c:=(setLength_other L b c n hc).trans (setLength_other L b c (n+2) hc).symm
  apply noLeadingWalk_transport_iff r lo up c c P (rawInsert r L b A side π P)
    (oldSlots r L b A) hn ?_ (oldSlots_mate r L b A side π P)
  intro J z
  let K:=siteLengthEquiv hn J
  let hK:=siteLengthEquiv_length hn J
  let E:=gramWickSlotLengthCast hK
  have he : edge K z.1.1=Fin.cast hn (edge J (E z).1.1) := by
    apply Fin.ext
    change K.start+z.1.1.val=J.start+(E z).1.1.val
    have hs : K.start=J.start:=siteLengthEquiv_start hn J
    rw [hs]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val hK z).symm
  have hp : z.1.2=(E z).1.2:=(gramWickSlotLengthCast_port hK z).symm
  have hleft : intervalSlot r up c K z=
      (⟨.inr ⟨c,(Fin.cast hn (edge J (E z).1.1),(E z).1.2)⟩,⟨0,by change 0<1;omega⟩⟩ : GlobalSlots (MultiWalkSource.degree r up)) :=
    congrArg (fun eu : Fin (up c)×Fin 4=>
      (⟨.inr ⟨c,eu⟩,⟨0,by change 0<1;omega⟩⟩ : GlobalSlots (MultiWalkSource.degree r up))) (Prod.ext he hp)
  exact hleft.trans (oldSlots_other_fourPort r L b c hc A (edge J (E z).1.1) (E z).1.2).symm
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
