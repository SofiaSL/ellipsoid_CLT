import graph.offdiag.schur.two.walk_clean_edge_partition
import graph.offdiag.schur.normal.clean
import graph.offdiag.schur.clean.partner_transport
import graph.offdiag.schur.two.walk
import graph.offdiag.schur.open.clean_rows_filter
import graph.offdiag.schur.actual.root_mass
import graph.offdiag.gram.core.path_finite_weight
import graph.offdiag.schur.mixed.row_join_euler

/-!
# Walk clean slot rows

This module collects the following parts, each in its own section:

- `walk_clean_carrier`: Exact clean-edge carrier of the genuine distinct-copy insertion. Every old clean cell survives, both fresh edges form their actual cell, and a retained edge cannot acquire a fresh partner.
- `walk_clean_cell_data`: The actual cell involution and its two original permutations commute with the full old/fresh carrier. No generated-support premise is used.
- `walk_clean_reduced_filter`: The actual common signed domain uses the exact all-copy leading and later-singleton selectors. Their transport is derived on the complete admissible numerical fibers, rather than replacing either sele
- `walk_clean_signed_weight`: Exact signed finite-label factor of a genuine distinct-copy clean cell. The complete source-admissible label family is reindexed before summing, and its original source/output labels remain literal.
- `walk_clean_dimension`: A literal clean two-walk cell adds two physical rows, one row class and two circle classes. The original raw dimension deficit is therefore exactly invariant, in every source/output sector.
- `walk_clean_reduced_signed_weight`: The complete admissible labels are summed with the exact actual common reduced selectors before taking any absolute value. The two literal orientations pay exactly the finite clean factor, including a
- `walk_clean_slot_rows`: Literal physical endpoint charts for every old and fresh original slot. The selected rows and every source row remain distinct in the physical coproduct, even when numerical labels coincide.
-/

/-! ## `walk_clean_carrier` -/

section

/-! Exact clean-edge carrier of the genuine distinct-copy insertion.
Every old clean cell survives, both fresh edges form their actual cell,
and a retained edge cannot acquire a fresh partner. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}

noncomputable def cleanNewSlots (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1)) :
    GramWickSlot 2↪GlobalSlots (sectorDegree τ (setLengths l b c (n+1) (k+1)) s) :=
  (Function.Embedding.inr.trans (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q).toEmbedding).trans
    (slotEquiv τ l s b c hbc (n+1) (k+1)).toEmbedding

omit [Fintype I] in
theorem oldSlots_ne_cleanNewSlots (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (z : GlobalSlots (sectorDegree τ (setLengths l b c n k) s)) (w : GramWickSlot 2) :
    oldSlots τ l s b c hbc p q z≠cleanNewSlots τ l s b c hbc p q w := by
  intro he
  change slotEquiv τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q
      (.inl ((slotEquiv τ l s b c hbc n k).symm z)))=
    slotEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q (.inr w)) at he
  have hh:=(StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q).injective
    ((slotEquiv τ l s b c hbc (n+1) (k+1)).injective he)
  cases hh

omit [Fintype I] in
theorem cleanNewSlots_state (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    cleanNewSlots τ l s b c hbc p q (gramCorePathNewSlotEquiv side ((j,t),u))=
      gramEdgeSlot τ (setLengths l b c (n+1) (k+1)) s (cleanFreshEdge l b c hbc p q j)
        u (gramCorePathSidePerm (side j) t) := by
  fin_cases j
  · change cleanNewSlots τ l s b c hbc p q (gramCorePathNewSlotEquiv side ((0,t),u))=
      gramEdgeSlot τ (setLengths l b c (n+1) (k+1)) s (cleanFreshEdge l b c hbc p q 0)
        u (gramCorePathSidePerm (side 0) t)
    rw [cleanFreshEdge_zero]
    exact freshSlot_left_circle τ l s b c hbc p q side t u
  · change cleanNewSlots τ l s b c hbc p q (gramCorePathNewSlotEquiv side ((1,t),u))=
      gramEdgeSlot τ (setLengths l b c (n+1) (k+1)) s (cleanFreshEdge l b c hbc p q 1)
        u (gramCorePathSidePerm (side 1) t)
    rw [cleanFreshEdge_one]
    exact freshSlot_right_circle τ l s b c hbc p q side t u

section Carrier
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "P₀" => rawPairingEquiv τ l s b c hbc n k P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)

omit [Fintype I] in
theorem clean_old_fresh_partner_false (a : OriginalGramEdge low) (j : Fin 2) :
    ¬CleanGramPartner τ up s Q (cleanOldEdge l b c hbc p q a) (cleanFreshEdge l b c hbc p q j) := by
  rintro ⟨hne,σ,η,h⟩
  let t:=(gramCorePathSidePerm (side j)).symm (η 0)
  have hf:=cleanNewSlots_state τ l s b c hbc p q side j t (σ 0)
  dsimp only [t] at hf
  rw [Equiv.apply_symm_apply] at hf
  have hm : oldSlots τ l s b c hbc p q ((P₀).val (gramEdgeSlot τ low s a 0 0))=
      gramEdgeSlot τ up s (cleanFreshEdge l b c hbc p q j) (σ 0) (η 0) := by
    calc
      oldSlots τ l s b c hbc p q ((P₀).val (gramEdgeSlot τ low s a 0 0))=
          (Q).val (oldSlots τ l s b c hbc p q (gramEdgeSlot τ low s a 0 0)):=
        (oldSlots_mate τ l s b c hbc p q side π P _).symm
      _=gramEdgeSlot τ up s (cleanFreshEdge l b c hbc p q j) (σ 0) (η 0):=by
        rw [oldSlots_edge]
        exact h 0 0
  exact oldSlots_ne_cleanNewSlots τ l s b c hbc p q _ _ (hm.trans hf.symm)

omit [Fintype I] in
theorem clean_old_clean_iff (a : OriginalGramEdge low) :
    (∃d,CleanGramPartner τ up s Q (cleanOldEdge l b c hbc p q a) d)↔
      ∃d,CleanGramPartner τ low s P₀ a d := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨x,rfl⟩:=(cleanOriginalEdgeEquiv l b c hbc p q).surjective d
    cases x with
    | inl e=>
      change CleanGramPartner τ up s Q (cleanOldEdge l b c hbc p q a)
        (cleanOldEdge l b c hbc p q e) at hd
      exact ⟨e,(clean_cleanGramPartner_iff τ l s b c hbc p q side π P a e).mp hd⟩
    | inr j=>
      change CleanGramPartner τ up s Q (cleanOldEdge l b c hbc p q a)
        (cleanFreshEdge l b c hbc p q j) at hd
      exact (clean_old_fresh_partner_false τ l s b c hbc p q side π P a j hd).elim
  · rintro ⟨d,hd⟩
    exact ⟨cleanOldEdge l b c hbc p q d,
      (clean_cleanGramPartner_iff τ l s b c hbc p q side π P a d).mpr hd⟩

omit [Fintype I] in
theorem clean_fresh_partner :
    CleanGramPartner τ up s Q (cleanFreshEdge l b c hbc p q 0) (cleanFreshEdge l b c hbc p q 1) := by
  refine ⟨fun he=>(show (0 : Fin 2)≠1 by decide) (cleanFreshEdge_injective l b c hbc p q he),
    π,(gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1)),?_⟩
  intro u t
  let t₀:=(gramCorePathSidePerm (side 0)).symm t
  have hm : (Q).val (cleanNewSlots τ l s b c hbc p q (gramCorePathNewSlotEquiv side ((0,t₀),u)))=
      cleanNewSlots τ l s b c hbc p q (gramCorePathNewSlotEquiv side ((1,t₀),π u)) := by
    change (Q).val (slotEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q
        (.inr (gramCorePathNewSlotEquiv side ((0,t₀),u)))))=_
    rw [rawPairingEquiv_mate,StationaryTwoWalkSource.rawInsert_new,gramCorePathNewRawPairing_apply]
    simp only [gramCorePathNewMate,ite_true]
    rfl
  rw [cleanNewSlots_state,cleanNewSlots_state] at hm
  dsimp only [t₀] at hm
  rw [Equiv.apply_symm_apply] at hm
  exact hm

noncomputable def cleanEdgeCarrierForward : CleanGramEdge τ low s P₀⊕Fin 2→ CleanGramEdge τ up s Q
  | .inl a=>⟨cleanOldEdge l b c hbc p q a.val,(clean_old_clean_iff τ l s b c hbc p q side π P a.val).mpr a.property⟩
  | .inr j=>⟨cleanFreshEdge l b c hbc p q j,by
      fin_cases j
      · change ∃d,CleanGramPartner τ up s Q (cleanFreshEdge l b c hbc p q 0) d
        exact ⟨_,clean_fresh_partner τ l s b c hbc p q side π P⟩
      · change ∃d,CleanGramPartner τ up s Q (cleanFreshEdge l b c hbc p q 1) d
        exact ⟨_,CleanGramPartner.symm τ up s Q (clean_fresh_partner τ l s b c hbc p q side π P)⟩⟩

omit [Fintype I] in
theorem cleanEdgeCarrierForward_injective : Function.Injective (cleanEdgeCarrierForward τ l s b c hbc p q side π P) := by
  intro x y he
  have hv:=congrArg Subtype.val he
  cases x with
  | inl a=>
    cases y with
    | inl d=>
      exact congrArg Sum.inl (Subtype.ext ((cleanOldEdge l b c hbc p q).injective hv))
    | inr j=>exact (cleanOldEdge_ne_fresh l b c hbc p q a.val j hv).elim
  | inr j=>
    cases y with
    | inl a=>exact (cleanOldEdge_ne_fresh l b c hbc p q a.val j hv.symm).elim
    | inr i=>exact congrArg Sum.inr (cleanFreshEdge_injective l b c hbc p q hv)

omit [Fintype I] in
theorem cleanEdgeCarrierForward_surjective : Function.Surjective (cleanEdgeCarrierForward τ l s b c hbc p q side π P) := by
  intro a
  obtain ⟨x,hx⟩:=(cleanOriginalEdgeEquiv l b c hbc p q).surjective a.val
  cases x with
  | inl e=>
    have he : cleanOldEdge l b c hbc p q e=a.val:=hx
    have hc : ∃d,CleanGramPartner τ up s Q (cleanOldEdge l b c hbc p q e) d:=by rw [he];exact a.property
    refine ⟨.inl ⟨e,(clean_old_clean_iff τ l s b c hbc p q side π P e).mp hc⟩,Subtype.ext he⟩
  | inr j=>exact ⟨.inr j,Subtype.ext hx⟩

noncomputable def cleanEdgeCarrierEquiv : CleanGramEdge τ low s P₀⊕Fin 2≃CleanGramEdge τ up s Q:=
  Equiv.ofBijective (cleanEdgeCarrierForward τ l s b c hbc p q side π P)
    ⟨cleanEdgeCarrierForward_injective τ l s b c hbc p q side π P,
      cleanEdgeCarrierForward_surjective τ l s b c hbc p q side π P⟩
end Carrier
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_cell_data` -/

section

/-! The actual cell involution and its two original permutations commute
with the full old/fresh carrier. No generated-support premise is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}
section Data
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "P₀" => rawPairingEquiv τ l s b c hbc n k P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)
local notation "E" => cleanEdgeCarrierEquiv τ l s b c hbc p q side π P

omit [Fintype I] in
@[simp] theorem cleanEdgeCarrier_mate_old (a : CleanGramEdge τ low s P₀) :
    cleanGramEdgeMate τ up s Q (E (.inl a))=E (.inl (cleanGramEdgeMate τ low s P₀ a)) := by
  apply Subtype.ext
  exact CleanGramPartner.unique τ up s Q
    (cleanGramEdgeMate_relation τ up s Q (E (.inl a)))
    ((clean_cleanGramPartner_iff τ l s b c hbc p q side π P a.val
      (cleanGramEdgeMate τ low s P₀ a).val).mpr (cleanGramEdgeMate_relation τ low s P₀ a))

omit [Fintype I] in
@[simp] theorem cleanEdgeCarrier_mate_fresh (j : Fin 2) :
    cleanGramEdgeMate τ up s Q (E (.inr j))=E (.inr j.rev) := by
  apply Subtype.ext
  fin_cases j
  · change (cleanGramEdgeMate τ up s Q (E (.inr 0))).val=cleanFreshEdge l b c hbc p q 1
    exact CleanGramPartner.unique τ up s Q
      (cleanGramEdgeMate_relation τ up s Q (E (.inr 0)))
      (clean_fresh_partner τ l s b c hbc p q side π P)
  · change (cleanGramEdgeMate τ up s Q (E (.inr 1))).val=cleanFreshEdge l b c hbc p q 0
    exact CleanGramPartner.unique τ up s Q
      (cleanGramEdgeMate_relation τ up s Q (E (.inr 1)))
      (CleanGramPartner.symm τ up s Q (clean_fresh_partner τ l s b c hbc p q side π P))

omit [Fintype I] in
theorem cleanEdgeCarrier_data_old (a : CleanGramEdge τ low s P₀) :
    cleanGramCellData τ up s Q (E (.inl a))=cleanGramCellData τ low s P₀ a := by
  have hm (u t : Fin 2) : (Q).val (gramEdgeSlot τ up s (E (.inl a)).val u t)=
      gramEdgeSlot τ up s (E (.inl (cleanGramEdgeMate τ low s P₀ a))).val
        ((cleanGramCellData τ low s P₀ a).1 u) ((cleanGramCellData τ low s P₀ a).2 t) := by
    change (Q).val (gramEdgeSlot τ up s (cleanOldEdge l b c hbc p q a.val) u t)=_
    rw [←oldSlots_edge,oldSlots_mate,cleanGramCellData_spec,oldSlots_edge]
    rfl
  have hdata:=cleanGramPartner_data_unique τ up s Q (E (.inl a)).val
    (cleanGramEdgeMate τ up s Q (E (.inl a))).val
    (E (.inl (cleanGramEdgeMate τ low s P₀ a))).val
    (cleanGramCellData τ up s Q (E (.inl a))).1 (cleanGramCellData τ up s Q (E (.inl a))).2
    (cleanGramCellData τ low s P₀ a).1 (cleanGramCellData τ low s P₀ a).2
    (cleanGramCellData_spec τ up s Q (E (.inl a))) hm
  exact Prod.ext hdata.2.1 hdata.2.2

omit [Fintype I] in
theorem cleanEdgeCarrier_fresh_mates (u t : Fin 2) :
    (Q).val (gramEdgeSlot τ up s (cleanFreshEdge l b c hbc p q 0) u t)=
      gramEdgeSlot τ up s (cleanFreshEdge l b c hbc p q 1) (π u)
        (((gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1))) t) := by
  let t₀:=(gramCorePathSidePerm (side 0)).symm t
  have hm : (Q).val (cleanNewSlots τ l s b c hbc p q (gramCorePathNewSlotEquiv side ((0,t₀),u)))=
      cleanNewSlots τ l s b c hbc p q (gramCorePathNewSlotEquiv side ((1,t₀),π u)) := by
    change (Q).val (slotEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q
        (.inr (gramCorePathNewSlotEquiv side ((0,t₀),u)))))=_
    rw [rawPairingEquiv_mate,StationaryTwoWalkSource.rawInsert_new,gramCorePathNewRawPairing_apply]
    simp only [gramCorePathNewMate,ite_true]
    rfl
  rw [cleanNewSlots_state,cleanNewSlots_state] at hm
  dsimp only [t₀] at hm
  rw [Equiv.apply_symm_apply] at hm
  exact hm

omit [Fintype I] in
theorem cleanEdgeCarrier_data_fresh_zero :
    cleanGramCellData τ up s Q (E (.inr 0))=
      (π,(gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1))) := by
  have hd:=cleanGramPartner_data_unique τ up s Q (E (.inr 0)).val
    (cleanGramEdgeMate τ up s Q (E (.inr 0))).val (cleanFreshEdge l b c hbc p q 1)
    (cleanGramCellData τ up s Q (E (.inr 0))).1 (cleanGramCellData τ up s Q (E (.inr 0))).2
    π ((gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1)))
    (cleanGramCellData_spec τ up s Q (E (.inr 0)))
    (cleanEdgeCarrier_fresh_mates τ l s b c hbc p q side π P)
  exact Prod.ext hd.2.1 hd.2.2
end Data
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_reduced_filter` -/

section

/-! The actual common signed domain uses the exact all-copy leading and
later-singleton selectors. Their transport is derived on the complete
admissible numerical fibers, rather than replacing either selector by a
stronger unsupported physical condition. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I] {n k d m : ℕ}
section Filter
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
local notation "lo" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "Plo" => rawPairingEquiv τ l s b c hbc n k P
local notation "Pup" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)

include hP in
theorem clean_noLeadingOn_univ_iff
    (hp : ∀j,Stationary.ActualCopyProper τ lo s Plo j)
    (hp' : ∀j,Stationary.ActualCopyProper τ up s Pup j) :
    Stationary.ActualNoLeadingOn τ up s Finset.univ Pup↔
      Stationary.ActualNoLeadingOn τ lo s Finset.univ Plo := by
  have hcopy (j : I) : Stationary.ActualCopyNoLeading τ up s Pup j (hp' j)↔
      Stationary.ActualCopyNoLeading τ lo s Plo j (hp j) := by
    by_cases hjb : j=b
    · subst j
      exact clean_left_noLeading_iff τ l s b c hbc e f side π P hP (hp b) (hp' b)
    by_cases hjc : j=c
    · subst j
      exact clean_right_noLeading_iff τ l s b c hbc e f side π P hP (hp c) (hp' c)
    exact clean_other_noLeading_iff τ l s b c hbc _ _ side π P j hjb hjc (hp j) (hp' j)
  constructor
  · intro h j hj hpj
    exact (hcopy j).mp (h j hj (hp' j))
  · intro h j hj hpj
    exact (hcopy j).mpr (h j hj (hp j))

include hP in
theorem clean_noLaterSingletonOn_univ_iff
    (X : GeneratedLabels τ up s Pup d m)
    (hshape : ∀j,ProperHorizontalShape (τ j)) :
    Stationary.ActualNoLaterSingletonOn τ up s Finset.univ Pup↔
      Stationary.ActualNoLaterSingletonOn τ lo s Finset.univ Plo := by
  let Y:=(cleanGeneratedLabelProductEquiv τ l s b c hbc e f side π P hP X).1
  rw [Stationary.GeneratedLabels.rows_domain_iff_noSingletonPhysicalRows τ up s Pup X hshape,
    Stationary.GeneratedLabels.rows_domain_iff_noSingletonPhysicalRows τ lo s Plo Y hshape]
  exact clean_noSingletonPhysicalRows_iff τ l s b c hbc e f side π P hP

include hP in
theorem clean_reduced_filter_iff
    (X : GeneratedLabels τ up s Pup d m)
    (hshape : ∀j,ProperHorizontalShape (τ j)) :
    (Stationary.ActualNoLeadingOn τ up s Finset.univ Pup ∧
      Stationary.ActualNoLaterSingletonOn τ up s Finset.univ Pup)↔
    (Stationary.ActualNoLeadingOn τ lo s Finset.univ Plo ∧
      Stationary.ActualNoLaterSingletonOn τ lo s Finset.univ Plo) := by
  let Y:=(cleanGeneratedLabelProductEquiv τ l s b c hbc e f side π P hP X).1
  exact and_congr
    (clean_noLeadingOn_univ_iff τ l s b c hbc e f side π P hP
      (Stationary.GeneratedLabels.actualCopyProper τ lo s Plo Y)
      (Stationary.GeneratedLabels.actualCopyProper τ up s Pup X))
    (clean_noLaterSingletonOn_univ_iff τ l s b c hbc e f side π P hP X hshape)

include hP in
theorem clean_reduced_indicator
    (X : GeneratedLabels τ up s Pup d m)
    (hshape : ∀j,ProperHorizontalShape (τ j)) :
    Stationary.actualNoLeadingIndicator τ up s Finset.univ Pup*
        Stationary.actualNoLaterSingletonIndicator τ up s Finset.univ Pup=
      Stationary.actualNoLeadingIndicator τ lo s Finset.univ Plo*
        Stationary.actualNoLaterSingletonIndicator τ lo s Finset.univ Plo := by
  have h:=clean_reduced_filter_iff τ l s b c hbc e f side π P hP X hshape
  unfold Stationary.actualNoLeadingIndicator Stationary.actualNoLaterSingletonIndicator
  split_ifs <;> simp_all
end Filter
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_signed_weight` -/

section

/-! Exact signed finite-label factor of a genuine distinct-copy clean
cell. The complete source-admissible label family is reindexed before
summing, and its original source/output labels remain literal. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type} [Fintype I] {n k d m : ℕ}
section Weight
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)

include hP in
omit [Fintype I] in
theorem cleanGeneratedLabels_source_row (X : GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m) (v : VerticalRootPairGramWick.SourceRows τ) :
    (cleanGeneratedLabelProductEquiv τ l s b c hbc e f side π P hP X).1.row (Quotient.mk _ (.inl v))=
      X.row (Quotient.mk _ (.inl v)) := by
  exact StationaryTwoWalkSource.cleanLabels_old_row (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) ⊥ e f side π P hP
    (numericalLabelsEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) (X.row,X.circle)) (.inl (.inl v))

include hP in
omit [Fintype I] in
theorem cleanGeneratedLabels_source_circle (X : GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m) (v : SourceCircles τ) :
    (cleanGeneratedLabelProductEquiv τ l s b c hbc e f side π P hP X).1.circle (Quotient.mk _ (.inl v))=
      X.circle (Quotient.mk _ (.inl v)) := by
  exact StationaryTwoWalkSource.cleanLabels_old_circle (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) ⊥ e f side π P hP
    (numericalLabelsEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) (X.row,X.circle)) (.inl (.inl v))

include hP in
omit [Fintype I] in
theorem cleanGeneratedLabels_output_circle (X : GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m) (j : I) :
    (cleanGeneratedLabelProductEquiv τ l s b c hbc e f side π P hP X).1.circle (Quotient.mk _ (.inr (.inr j)))=
      X.circle (Quotient.mk _ (.inr (.inr j))) := by
  exact StationaryTwoWalkSource.cleanLabels_old_circle (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) ⊥ e f side π P hP
    (numericalLabelsEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) (X.row,X.circle)) (.inl (.inr (.inr j)))

include hP in
omit [Fintype I] in
theorem cleanGeneratedLabels_card :
    Nat.card (GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m)=Nat.card (GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m)*m*d.descFactorial 2 := by
  have hemb : Nat.card (Fin 2↪Fin d)=d.descFactorial 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [Nat.card_congr (cleanGeneratedLabelProductEquiv τ l s b c hbc e f side π P hP),Nat.card_prod,Nat.card_prod,Nat.card_fin,hemb]
  ring

include hP in
theorem clean_signed_root_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑X : GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m,
      ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j)))))=
    ((m : ℝ)*(d.descFactorial 2 : ℝ))*
      (∑X : GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m,
        ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j))))) := by
  let E:=cleanGeneratedLabelProductEquiv τ l s b c hbc e f side π P hP (d:=d) (m:=m)
  let g : (GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m)×(Fin m×(Fin 2↪Fin d))→ℝ := fun X=>
    ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.1.circle (Quotient.mk _ (.inr (.inr j))))
  have he:=E.sum_comp g
  have hpoint (X : GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m) : g (E X)=
      ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j)))) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [cleanGeneratedLabels_output_circle]
  simp_rw [hpoint] at he
  rw [he,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp only [g,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_embedding_eq,Nat.cast_mul]

include hP in
theorem clean_normalized_signed_root_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑X : GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m,
      ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j)))))*
        (d : ℝ)⁻¹^(2*(N+2))=
    ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
      ((∑X : GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m,
        ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j)))))*
          (d : ℝ)⁻¹^(2*N)) := by
  rw [clean_signed_root_label_sum τ l s b c hbc e f side π P hP kind,Nat.mul_add,pow_add]
  ring

include hP in
theorem clean_normalized_signed_sum_orientations
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m,
        ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j)))))*
          (d : ℝ)⁻¹^(2*(N+2)))=
    ((2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
      ((∑X : GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m,
        ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j)))))*
          (d : ℝ)⁻¹^(2*N)) := by
  simp only [clean_normalized_signed_root_label_sum τ l s b c hbc e f side _ P hP kind N,
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Weight

 theorem clean_physical_rows_card (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) :
    Nat.card (Row τ (setLengths l b c (n+1) (k+1)))=
      Nat.card (Row τ (setLengths l b c n k))+2 := by
  have hu:=Nat.card_congr (rowEquiv τ l b c hbc (n+1) (k+1)).symm
  have hg:=Nat.card_congr (StationaryTwoWalkSource.rowEquiv (R:=RetainedRow τ l b c) e f).symm
  have hl:=Nat.card_congr (rowEquiv τ l b c hbc n k)
  have hs : Nat.card (StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n k ⊕ Fin 2)=
      Nat.card (StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n k)+2 := by
    rw [Nat.card_sum,Nat.card_fin]
  exact hu.trans (hg.trans (hs.trans (congrArg (fun a : ℕ=>a+2) hl)))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_dimension` -/

section

/-! A literal clean two-walk cell adds two physical rows, one row
class and two circle classes. The original raw dimension deficit is
therefore exactly invariant, in every source/output sector. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type} [Fintype I] {n k : ℕ}
section Dimension
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
local notation "lo" => rawPairingEquiv τ l s b c hbc n k P
local notation "up" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)

theorem clean_circle_classes_card :
    Nat.card (Quotient (circleSetoid τ (setLengths l b c (n+1) (k+1)) s up))=
      Nat.card (Quotient (circleSetoid τ (setLengths l b c n k) s lo))+2 := by
  rw [Nat.card_congr (insertedCircleQuotientEquiv τ l s b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P),Nat.card_sum,Nat.card_fin]

theorem clean_row_classes_card
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P) :
    Nat.card (Quotient (rowSetoid τ (setLengths l b c (n+1) (k+1)) s up))=
      Nat.card (Quotient (rowSetoid τ (setLengths l b c n k) s lo))+1 := by
  rw [Nat.card_congr (insertedRowQuotientEquiv τ l s b c hbc e f side π P hP),
    Nat.card_sum,Nat.card_fin]

theorem clean_raw_dimension_deficit
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P) :
    mixedRawDimensionDeficit τ (setLengths l b c (n+1) (k+1)) s up=
      mixedRawDimensionDeficit τ (setLengths l b c n k) s lo := by
  unfold mixedRawDimensionDeficit
  rw [clean_physical_rows_card τ l b c hbc e f,
    clean_row_classes_card τ l s b c hbc e f side π P hP,
    clean_circle_classes_card τ l s b c hbc e f side π P]
  push_cast
  ring
end Dimension
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_reduced_signed_weight` -/

section

/-! The complete admissible labels are summed with the exact actual
common reduced selectors before taking any absolute value. The two
literal orientations pay exactly the finite clean factor, including all
source and signed output weights. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I] {n k d m : ℕ}
section Weight
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
  (hshape : ∀j,ProperHorizontalShape (τ j))
local notation "lo" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "Plo" => rawPairingEquiv τ l s b c hbc n k P
local notation "Pup" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)
local notation "Flo" => Stationary.actualNoLeadingIndicator τ lo s Finset.univ Plo*
  Stationary.actualNoLaterSingletonIndicator τ lo s Finset.univ Plo
local notation "Fup" => Stationary.actualNoLeadingIndicator τ up s Finset.univ Pup*
  Stationary.actualNoLaterSingletonIndicator τ up s Finset.univ Pup

include hP hshape in
theorem clean_reduced_signed_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑X : GeneratedLabels τ up s Pup d m,Fup*
      (∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j))))))=
    ((m : ℝ)*(d.descFactorial 2 : ℝ))*
      (∑X : GeneratedLabels τ lo s Plo d m,Flo*
        (∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j)))))) := by
  calc
    _=∑X : GeneratedLabels τ up s Pup d m,Flo*
        (∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j))))) := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [clean_reduced_indicator τ l s b c hbc e f side π P hP X hshape]
    _=Flo*(∑X : GeneratedLabels τ up s Pup d m,
        ∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j))))) :=
      (Finset.mul_sum _ _ _).symm
    _=_ := by
      rw [clean_signed_root_label_sum τ l s b c hbc e f side π P hP kind]
      rw [←Finset.mul_sum]
      ring

include hP hshape in
theorem clean_reduced_normalized_signed_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑X : GeneratedLabels τ up s Pup d m,Fup*
      (∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j))))))*
        (d : ℝ)⁻¹^(2*(N+2))=
    ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
      ((∑X : GeneratedLabels τ lo s Plo d m,Flo*
        (∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j))))))*
          (d : ℝ)⁻¹^(2*N)) := by
  rw [clean_reduced_signed_label_sum τ l s b c hbc e f side π P hP hshape kind,Nat.mul_add,pow_add]
  ring

include hP hshape in
theorem clean_reduced_normalized_signed_sum_orientations
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ up s
        (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
          (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
            (StationaryTwoWalkSource.endpointIndex e (side 0))
            (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m,
        (Stationary.actualNoLeadingIndicator τ up s Finset.univ
          (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
            (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
              (StationaryTwoWalkSource.endpointIndex e (side 0))
              (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P))*
          Stationary.actualNoLaterSingletonIndicator τ up s Finset.univ
          (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
            (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
              (StationaryTwoWalkSource.endpointIndex e (side 0))
              (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)))*
          (∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j))))))*
            (d : ℝ)⁻¹^(2*(N+2)))=
    ((2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
      ((∑X : GeneratedLabels τ lo s Plo d m,Flo*
        (∏j : I,schurSourceProjectedRootWeight (kind j) (s j) (X.circle (Quotient.mk _ (.inr (.inr j))))))*
          (d : ℝ)⁻¹^(2*N)) := by
  simp only [clean_reduced_normalized_signed_label_sum τ l s b c hbc e f side _ P hP hshape kind N,
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring
end Weight
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_slot_rows` -/

section

/-! Literal physical endpoint charts for every old and fresh original
slot. The selected rows and every source row remain distinct in the
physical coproduct, even when numerical labels coincide. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}
section RowCharts
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)

noncomputable def cleanPhysicalRowEquiv : Row τ low⊕Fin 2≃Row τ up:=
  (Equiv.sumCongr (rowEquiv τ l b c hbc n k).symm (Equiv.refl _)).trans
    ((StationaryTwoWalkSource.rowEquiv e f).trans (rowEquiv τ l b c hbc (n+1) (k+1)))

omit [Fintype I] in
@[simp] theorem cleanPhysicalRowEquiv_old (v : Row τ low) :
    cleanPhysicalRowEquiv τ l b c hbc e f (.inl v)=oldRowMap τ l b c hbc e f v:=rfl
omit [Fintype I] in
@[simp] theorem cleanPhysicalRowEquiv_fresh (j : Fin 2) :
    cleanPhysicalRowEquiv τ l b c hbc e f (.inr j)=freshRow τ l b c hbc e f j:=rfl

omit [Fintype I] in
theorem clean_oldRowMap_injective : Function.Injective (oldRowMap τ l b c hbc e f) := by
  intro v w h
  exact Sum.inl.inj ((cleanPhysicalRowEquiv τ l b c hbc e f).injective h)
omit [Fintype I] in
theorem clean_freshRow_injective : Function.Injective (freshRow τ l b c hbc e f) := by
  intro i j h
  exact Sum.inr.inj ((cleanPhysicalRowEquiv τ l b c hbc e f).injective h)
omit [Fintype I] in
theorem clean_oldRowMap_ne_fresh (v : Row τ low) (j : Fin 2) :
    oldRowMap τ l b c hbc e f v≠freshRow τ l b c hbc e f j := by
  intro h
  change cleanPhysicalRowEquiv τ l b c hbc e f (.inl v)=
    cleanPhysicalRowEquiv τ l b c hbc e f (.inr j) at h
  have he:=(cleanPhysicalRowEquiv τ l b c hbc e f).injective h
  cases he

omit [Fintype I] in
theorem clean_old_slot_row_selected (j u : Fin 2) :
    factorRow τ up (oldSlots τ l s b c hbc p q
      (slotEquiv τ l s b c hbc n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j u))).1=
      freshRow τ l b c hbc e f j := by
  change factorRow τ up (slotEquiv τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q
      (.inl ((slotEquiv τ l s b c hbc n k).symm
        (slotEquiv τ l s b c hbc n k (StationaryTwoWalkSource.selectedSlot
          (retainedDegree τ l s b c) e f side j u)))))).1=_
  rw [Equiv.symm_apply_apply,←slotRow_chart,StationaryTwoWalkSource.slotRow_old_selected]
  rfl

omit [Fintype I] in
theorem clean_old_slot_row_not_selected
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n k))
    (hz : ¬StationaryTwoWalkSource.Selected (retainedDegree τ l s b c) e f side z) :
    factorRow τ up (oldSlots τ l s b c hbc p q (slotEquiv τ l s b c hbc n k z)).1=
      oldRowMap τ l b c hbc e f (factorRow τ low (slotEquiv τ l s b c hbc n k z).1) := by
  change factorRow τ up (slotEquiv τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q
      (.inl ((slotEquiv τ l s b c hbc n k).symm (slotEquiv τ l s b c hbc n k z))))).1=_
  rw [Equiv.symm_apply_apply,←slotRow_chart,StationaryTwoWalkSource.slotRow_old_not_selected
    (retainedDegree τ l s b c) (retainedAttachment τ l b c) e f side z hz,←slotRow_chart]
  simp only [oldRowMap,Equiv.symm_apply_apply]

omit [Fintype I] in
theorem clean_new_slot_row_state (j t u : Fin 2) :
    factorRow τ up (cleanNewSlots τ l s b c hbc p q (gramCorePathNewSlotEquiv side ((j,t),u))).1=
      if t=0 then oldRowMap τ l b c hbc e f
        (factorRow τ low (slotEquiv τ l s b c hbc n k
          (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j u)).1)
      else freshRow τ l b c hbc e f j := by
  change factorRow τ up (slotEquiv τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q
      (.inr (gramCorePathNewSlotEquiv side ((j,t),u))))).1=_
  rw [←slotRow_chart,StationaryTwoWalkSource.slotRow_new_state]
  by_cases ht : t=0
  · rw [ite_eq_left ht,ite_eq_left ht,←slotRow_chart]
    simp only [oldRowMap,Equiv.symm_apply_apply]
  · rw [ite_eq_right ht,ite_eq_right ht]
    rfl
end RowCharts

omit [Fintype I] in
theorem gramEdgeSlot_endpoint_row (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (a : OriginalGramEdge l) (u t : Fin 2) :
    factorRow τ l (gramEdgeSlot τ l s a u t).1=gramEdgeEndpointRow τ l a t := by
  exact gramCircleSlot_row τ l s a.1 a.2 u t
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
