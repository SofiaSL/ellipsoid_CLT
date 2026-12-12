import graph.offdiag.schur.two.walk_clean_pendant_components
import graph.finite.involution
import graph.offdiag.schur.clean.run_units

/-!
# Walk clean pendant

This module collects the following parts, each in its own section:

- `walk_clean_pendant_mate`: The actual strand quotient equivalence preserves the original mate pairing, including both freshly attached original cells.
- `walk_clean_pendant_extrema`: Actual computed writer addresses. The fresh primary cell is the true maximum original edge of its whole component, and the retained selected cell is the true penultimate. No address is stored.
-/

/-! ## `walk_clean_pendant_mate` -/

section

/-! The actual strand quotient equivalence preserves the original
mate pairing, including both freshly attached original cells. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}
section Mate
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv τ l s b c hbc n k P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)
local notation "E" => cleanEdgeCarrierEquiv τ l s b c hbc p q side π P
variable (anchor : Fin 2→ CleanGramEdge τ (setLengths l b c n k) s
    (rawPairingEquiv τ l s b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanGramEdge τ (setLengths l b c n k) s
      (rawPairingEquiv τ l s b c hbc n k P)),
    ¬(CleanGramGoodEnd τ (setLengths l b c n k) s
        (rawPairingEquiv τ l s b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))
include hP ha hstop
local notation "C" => cleanPendantStrandEquiv τ l s b c hbc e f side π P hP anchor ha hstop

@[simp] theorem cleanPendantStrandEquiv_old (a : CleanGramEdge τ low s P₀) :
    C (Quotient.mk _ (E (.inl a)))=Quotient.mk _ a := by
  change PendantComponent.quotientEquiv (CleanGramStrandStep τ low s P₀) anchor
    ((cleanPendantCarrierQuotientEquiv τ l s b c hbc e f side π P hP anchor ha hstop).symm
      (Quotient.mk _ (E (.inl a))))=_
  rw [show (cleanPendantCarrierQuotientEquiv τ l s b c hbc e f side π P hP anchor ha hstop).symm
      (Quotient.mk _ (E (.inl a)))=Quotient.mk _ (.inl a) from
    (cleanPendantCarrierQuotientEquiv τ l s b c hbc e f side π P hP anchor ha hstop).symm_apply_apply (Quotient.mk _ (.inl a))]; rfl

@[simp] theorem cleanPendantStrandEquiv_fresh (j : Fin 2) :
    C (Quotient.mk _ (E (.inr j)))=Quotient.mk _ (anchor j) := by
  change PendantComponent.quotientEquiv (CleanGramStrandStep τ low s P₀) anchor
    ((cleanPendantCarrierQuotientEquiv τ l s b c hbc e f side π P hP anchor ha hstop).symm
      (Quotient.mk _ (E (.inr j))))=_
  rw [show (cleanPendantCarrierQuotientEquiv τ l s b c hbc e f side π P hP anchor ha hstop).symm
      (Quotient.mk _ (E (.inr j)))=Quotient.mk _ (.inr j) from
    (cleanPendantCarrierQuotientEquiv τ l s b c hbc e f side π P hP anchor ha hstop).symm_apply_apply (Quotient.mk _ (.inr j))]; rfl

omit hstop in
omit [Fintype I] in
theorem clean_pendant_anchor_mate (j : Fin 2) :
    cleanGramEdgeMate τ low s P₀ (anchor j)=anchor j.rev := by
  obtain ⟨v,hv⟩:=hP j 0
  have hrev : (if j=0 then (1 : Fin 2) else 0)=j.rev:=by fin_cases j <;> rfl
  have hm:=rawPairingEquiv_mate τ l s b c hbc n k P
    (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side j 0)
  rw [hv,hrev,clean_selectedSlot_actual,clean_selectedSlot_actual,←ha j,←ha j.rev,
    cleanGramCellData_spec] at hm
  exact Subtype.ext (gramEdgeSlot_all_injective τ low s hm).1

/-- The component bijection commutes with the true Wick mate. Hence
all oriented finite run labels transport without relabeling indices. -/
theorem cleanPendantStrandEquiv_mate (z : CleanGramStrandClass τ up s Q) :
    C (cleanGramStrandMate τ up s Q z)=cleanGramStrandMate τ low s P₀ (C z) := by
  refine Quotient.inductionOn z ?_
  intro a
  obtain ⟨x,rfl⟩:=(E).surjective a
  cases x with
  | inl a=>
    change C (Quotient.mk _ (cleanGramEdgeMate τ up s Q (E (.inl a)) ))=_
    rw [cleanEdgeCarrier_mate_old,cleanPendantStrandEquiv_old,cleanPendantStrandEquiv_old]
    rfl
  | inr j=>
    change C (Quotient.mk _ (cleanGramEdgeMate τ up s Q (E (.inr j)) ))=_
    rw [cleanEdgeCarrier_mate_fresh,cleanPendantStrandEquiv_fresh,cleanPendantStrandEquiv_fresh]
    change Quotient.mk _ (anchor j.rev)=Quotient.mk _ (cleanGramEdgeMate τ low s P₀ (anchor j))
    rw [clean_pendant_anchor_mate τ l s b c hbc e f side P hP anchor ha j]

/-- All oriented run labels, with the same external finite carrier,
are transported by the genuine component/mate equivalence. -/
noncomputable def cleanPendantRunLabelsEquiv (N : ℕ) :
    CleanGramRunLabels τ low s P₀ N≃CleanGramRunLabels τ up s Q N:=
  (FinitePairedInvolution.involutionTagTransportEquiv
    (cleanGramStrandMate τ up s Q) (cleanGramStrandMate τ low s P₀) C
    (cleanPendantStrandEquiv_mate τ l s b c hbc e f side π P hP anchor ha hstop)).symm

@[simp] theorem cleanPendantRunLabelsEquiv_apply {N : ℕ} (A : CleanGramRunLabels τ low s P₀ N)
    (z : CleanGramStrandClass τ up s Q) :
    (cleanPendantRunLabelsEquiv τ l s b c hbc e f side π P hP anchor ha hstop N A).val z=A.val (C z):=rfl
end Mate
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_pendant_extrema` -/

section

/-! Actual computed writer addresses. The fresh primary cell is the
true maximum original edge of its whole component, and the retained
selected cell is the true penultimate. No address is stored. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}
section Extrema
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv τ l s b c hbc n k P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)
local notation "E" => cleanEdgeCarrierEquiv τ l s b c hbc p q side π P
variable (anchor : Fin 2→ CleanGramEdge τ (setLengths l b c n k) s
    (rawPairingEquiv τ l s b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanGramEdge τ (setLengths l b c n k) s
      (rawPairingEquiv τ l s b c hbc n k P)),
    ¬(CleanGramGoodEnd τ (setLengths l b c n k) s
        (rawPairingEquiv τ l s b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))
variable (a : CleanGramEdge τ (setLengths l b c n k) s
    (rawPairingEquiv τ l s b c hbc n k P))
  (hprimary : anchor 0=(cleanGramStrandLast τ (setLengths l b c n k) s
    (rawPairingEquiv τ l s b c hbc n k P) a).val)
  (hside : side 0=1)
include π hP ha hstop hprimary hside

private theorem primary_pivot : p=e.succ := by
  simp only [StationaryTwoWalkSource.endpointIndex,hside,show (1 : Fin 2)≠0 by decide,ite_false]

private theorem primary_old_position : (E (.inl (anchor 0))).val.2.val=e.val := by
  change (cleanOldEdge l b c hbc p q (anchor 0).val).2.val=e.val
  rw [ha 0,cleanSelectedOriginalEdge_zero,cleanOldEdge_left,
    primary_pivot τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside,
    Fin.succAbove_succ_of_le e e (le_refl e)]; rfl

private theorem primary_fresh_position : (E (.inr 0)).val.2.val=e.val+1 := by
  change (cleanFreshEdge l b c hbc p q 0).2.val=e.val+1
  rw [cleanFreshEdge_zero,primary_pivot τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside]
  rfl

private theorem old_primary_component_image_lt (d : CleanGramEdge τ low s P₀)
    (hd : (cleanGramStrandSetoid τ low s P₀).r (anchor 0) d) :
    (E (.inl d)).val.2.val<(E (.inr 0)).val.2.val := by
  have hc:=cleanGramStrand_related_copy τ low s P₀ hd
  rw [ha 0,cleanSelectedOriginalEdge_zero] at hc
  have hda : (cleanGramStrandSetoid τ low s P₀).r a d:=
    (cleanGramStrandSetoid τ low s P₀).trans
      (by rw [hprimary];exact (cleanGramStrandLast τ low s P₀ a).property) hd
  have hp:=cleanGramStrand_position_le_last τ low s P₀ a ⟨d,hda⟩
  rw [←hprimary,ha 0,cleanSelectedOriginalEdge_zero] at hp
  rcases d with ⟨⟨i,d⟩,hdc⟩
  change b=i at hc
  subst i
  let d0 : Fin n:=⟨d.val,by simpa only [setLengths_left l b c hbc n k] using d.isLt⟩
  change (cleanOldEdge l b c hbc p q (⟨b,d⟩ : OriginalGramEdge low)).2.val<_
  have he : (⟨b,d⟩ : OriginalGramEdge low)=
      ⟨b,⟨d0.val,by simpa only [setLengths_left l b c hbc n k] using d0.isLt⟩⟩:=rfl
  rw [primary_fresh_position τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside,
    he,cleanOldEdge_left,primary_pivot τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside]
  have hde : d0≤ e:=hp
  rw [Fin.succAbove_succ_of_le e d0 hde]
  change d0.val< e.val+1
  exact Nat.lt_succ_of_le hp

/-- The genuine upper last cell is exactly the fresh primary original
edge. This is the canonical writer address recovered by the reader. -/
theorem clean_pendant_actual_last :
    (cleanGramStrandLast τ up s Q (E (.inl (anchor 0)))).val=E (.inr 0) := by
  have hnew : (cleanGramStrandSetoid τ up s Q).r (E (.inl (anchor 0))) (E (.inr 0)):=
    Relation.EqvGen.rel _ _
      ((clean_pendant_fresh_old_step_iff τ l s b c hbc e f side π P hP anchor ha hstop 0 (anchor 0)).mpr rfl).symm
  let z : CleanGramStrandComponent τ up s Q (E (.inl (anchor 0))):=⟨E (.inr 0),hnew⟩
  have hmax (y : CleanGramStrandComponent τ up s Q (E (.inl (anchor 0)))) :
      y.val.val.2.val≤(E (.inr 0)).val.2.val := by
    obtain ⟨x,hx⟩:=(E).surjective y.val
    have hr : (PendantComponent.upperSetoid (CleanGramStrandStep τ low s P₀) anchor).r (.inl (anchor 0)) x:=
      (clean_pendant_related_iff τ l s b c hbc e f side π P hP anchor ha hstop _ _).mp
        (by
          change Relation.EqvGen (CleanGramStrandStep τ up s Q) (E (.inl (anchor 0))) (E x)
          rw [hx]
          exact y.property)
    have hl:=PendantComponent.upper_le_collapse (CleanGramStrandStep τ low s P₀) anchor hr
    change (cleanGramStrandSetoid τ low s P₀).r (anchor 0) (PendantComponent.collapse anchor x) at hl
    rw [←hx]
    cases x with
    | inl d=>exact (old_primary_component_image_lt τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside d hl).le
    | inr j=>
      fin_cases j
      · exact le_refl _
      · have hc:=cleanGramStrand_related_copy τ low s P₀ hl
        change (anchor 0).val.1=(anchor 1).val.1 at hc
        rw [ha 0,ha 1] at hc
        change (cleanSelectedOriginalEdge l b c hbc e f 0).1=(cleanSelectedOriginalEdge l b c hbc e f 1).1 at hc
        rw [cleanSelectedOriginalEdge_zero,cleanSelectedOriginalEdge_one] at hc
        exact (hbc hc).elim
  have hpos : cleanGramStrandPosition τ up s Q (cleanGramStrandLast τ up s Q (E (.inl (anchor 0)))).val=
      cleanGramStrandPosition τ up s Q z.val:=
    Nat.le_antisymm (hmax _) (cleanGramStrand_position_le_last τ up s Q (E (.inl (anchor 0))) z)
  exact congrArg Subtype.val (cleanGramStrandPosition_component_injective τ up s Q (E (.inl (anchor 0))) hpos)

theorem clean_pendant_primary_length_gt_one :
    1< cleanGramStrandLength τ up s Q (E (.inl (anchor 0))) := by
  rw [clean_pendant_selected_component_card τ l s b c hbc e f side π P hP anchor ha hstop 0]
  have h:=cleanGramStrandLength_pos τ low s P₀ (anchor 0)
  omega

/-- The reader's computed upper penultimate is the original selected
cell. Together with the last-cell formula this recovers the actual
local insertion chart from the output component. -/
theorem clean_pendant_actual_penultimate :
    (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor 0)))
      (clean_pendant_primary_length_gt_one τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside)).val=
        E (.inl (anchor 0)) := by
  let hlen : 1< cleanGramStrandLength τ up s Q (E (.inl (anchor 0))):=
    clean_pendant_primary_length_gt_one τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside
  change (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor 0))) hlen).val=E (.inl (anchor 0))
  let z : CleanGramStrandComponent τ up s Q (E (.inl (anchor 0))):=
    ⟨E (.inl (anchor 0)),(cleanGramStrandSetoid τ up s Q).refl _⟩
  have hn:=(cleanGramStrandPenultimate_last_step τ up s Q (E (.inl (anchor 0))) hlen).2
  have hi:=(gramChronologicalNeighbor_spec up
    (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor 0))) hlen).val.val
    (cleanGramStrandLast τ up s Q (E (.inl (anchor 0)))).val.val 1 hn).2
  rw [clean_pendant_actual_last τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside] at hi
  have hi' : (E (.inr 0)).val.2.val=
      (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor 0))) hlen).val.val.2.val+1:=by
    simpa only [show (1 : Fin 2)≠0 by decide,ite_false] using hi
  have h0:=primary_old_position τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside
  have h1:=primary_fresh_position τ l s b c hbc e f side π P hP anchor ha hstop a hprimary hside
  have hpos : cleanGramStrandPosition τ up s Q
      (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor 0))) hlen).val=
        cleanGramStrandPosition τ up s Q z.val := by
    change (cleanGramStrandPenultimate τ up s Q (E (.inl (anchor 0))) hlen).val.val.2.val=
      (E (.inl (anchor 0))).val.2.val
    omega
  exact congrArg Subtype.val (cleanGramStrandPosition_component_injective τ up s Q (E (.inl (anchor 0))) hpos)
end Extrema
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
