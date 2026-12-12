import proof.retained.geometry
import graph.multi.walk.stopped_clean_row_charge
import graph.multi.walk.open.clean_extrema
import graph.multi.walk.two.walk
import graph.multi.walk.clean.active_pair

/-!
# Open unit

This module collects the following parts, each in its own section:

- `clean_ends`
- `distinct_unit`
- `open_unit`: The actual ALL-label map preserves every source/target copy and increments exactly the selected real component's excess-cell unit.
-/

/-! ## `clean_ends` -/

section

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained
open MultiWalkSource InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical
  (gramChronologicalNeighbor gramChronologicalNeighbor_spec)

variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype R] [Fintype I] in
/-- A genuine chronological edge adjacency lies at a strict interior row;
source slots attached to protected endpoints cannot create this adjacency. -/
theorem chronologicalNeighbor_strictInterior (l : I → ℕ) (a b : Edge l) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a t = some b) :
    ∃ (i : I) (j : Fin (l i+1)), 0 < j.val ∧ j.val < l i ∧
      (endpointRow l a t : Row R I l) = .inr ⟨i,j⟩ := by
  have hs := gramChronologicalNeighbor_spec l a b t hn
  rcases a with ⟨i,e⟩
  rcases b with ⟨k,f⟩
  have hk : k=i := hs.1
  subst k
  fin_cases t
  · have hef : f.val+1=e.val := by
      have hh := hs.2
      change (if (0 : Fin 2)=0 then f.val+1=e.val else f.val=e.val+1) at hh
      simpa only [ite_true] using hh
    exact ⟨i,e.castSucc,by change 0< e.val; omega,e.isLt,rfl⟩
  · have hef : f.val=e.val+1 := by
      have hh := hs.2
      change (if (1 : Fin 2)=0 then f.val+1=e.val else f.val=e.val+1) at hh
      simpa only [show (1 : Fin 2)≠0 by decide,ite_false] using hh
    exact ⟨i,e.succ,by change 0< e.val+1; omega,by change e.val+1< l i; omega,rfl⟩

omit [Fintype R] [Fintype I] in
theorem shared_endpoint_strictInterior (l : I → ℕ) (a b : Edge l) (t u : Fin 2)
    (he : (endpointRow l a t : Row R I l)=endpointRow l b u) (hne : a≠b) :
    ∃ (i : I) (j : Fin (l i+1)), 0 < j.val ∧ j.val < l i ∧
      (endpointRow l a t : Row R I l) = .inr ⟨i,j⟩ :=
  chronologicalNeighbor_strictInterior l a b t (endpointRow_eq_other_edge l a b t u he hne).1

omit [Fintype R] [Fintype I] in
theorem shared_endpoint_not_protected (l : I → ℕ) (a b : Edge l) (t u : Fin 2)
    (he : (endpointRow l a t : Row R I l)=endpointRow l b u) (hne : a≠b) :
    ¬protectedRow l (endpointRow l a t : Row R I l) := by
  obtain ⟨i,j,hj0,hj1,hj⟩ := shared_endpoint_strictInterior l a b t u he hne
  rw [hj]
  change ¬(j=0 ∨ j=Fin.last (l i))
  rintro (hz|hz)
  · have hh := congrArg Fin.val hz
    change j.val=0 at hh
    omega
  · have hh := congrArg Fin.val hz
    change j.val=l i at hh
    omega

omit [Fintype R] [Fintype I] in
/-- The complete global mask suffices for every mate-end separation used
by the clean primitive. Equality would force an unprotected singleton. -/
theorem cleanCellEndRow_mate_ne_of_protected
    (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P) (z : CleanCellEnd r l P) :
    cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z) ≠
      cleanCellEndRow (R:=R) r l P z := by
  intro he
  have hne : z.1.val ≠ (cleanMate r l P z.1).val := by
    intro hh
    exact cleanMate_ne r l P z.1 (Subtype.ext hh.symm)
  have hp := shared_endpoint_not_protected l z.1.val (cleanMate r l P z.1).val z.2
    ((cleanCellData r l P z.1).2 z.2) he.symm hne
  obtain ⟨w,hw,hr⟩ := hrows (cleanCellEndRow (R:=R) r l P z) hp
  exact hw (cleanCellEnd_shared_row_singleton r α l P z he.symm w hr)

omit [Fintype R] [Fintype I] in
theorem cleanAdjacentEnd_noReturn_of_protected
    (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P)
    (a b : CleanEdge r l P) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val) :
    CleanCellEndNoReturn r α l P (a,t) := by
  intro z hz
  have hrow : (endpointRow l b.val t.rev : Row R I l)=endpointRow l a.val t :=
    (chronologicalNeighbor_endpointRow l a.val b.val t hn).symm
  rcases chronologicalNeighbor_slot_covers r α l a.val b.val t hn z hz with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [cleanCellData_mates,gramSlot_row]
    exact cleanCellEndRow_mate_ne_of_protected r α l P hrows (a,t)
  · rw [cleanCellData_mates,gramSlot_row]
    intro he
    have hh : cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P (b,t.rev))=
        cleanCellEndRow (R:=R) r l P (b,t.rev) := he.trans hrow.symm
    exact cleanCellEndRow_mate_ne_of_protected r α l P hrows (b,t.rev) hh

theorem cleanGoodEnd_of_adjacent_clean_row_two_of_protected
    (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P)
    (a b : CleanEdge r l P) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val)
    (hcard : (quotientPhysicalSupport (rowSetoid r α l P)
      (Quotient.mk _ (cleanCellEndRow (R:=R) r l P (a,t)))).card=2) :
    CleanGoodEnd r α l P (a,t) := by
  have hregular : CleanCellEndRegular r α l P (a,t) :=
    ⟨hcard,cleanCellEndRow_mate_ne_of_protected r α l P hrows (a,t)⟩
  have hinput := cleanAdjacentEnd_noReturn_of_protected r α l P hrows a b t hn
  have hp := clean_cell_neighbor_partners r α l P a b t hn hregular hinput
  have hreceiver := cleanAdjacentEnd_noReturn_of_protected r α l P hrows
    (cleanMate r l P a) (cleanMate r l P b) ((cleanCellData r l P a).2 t) hp.1
  exact ⟨hregular,hinput,hreceiver⟩

theorem stopped_clean_adjacency_nonregular_of_protected
    (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P)
    (a b : CleanEdge r l P) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val)
    (hs : ¬CleanStrandStep r α l P a b) :
    (quotientPhysicalSupport (rowSetoid r α l P)
      (Quotient.mk _ (cleanCellEndRow (R:=R) r l P (a,t)))).card ≠ 2 := by
  intro hcard
  exact hs (Or.inl ⟨t,cleanGoodEnd_of_adjacent_clean_row_two_of_protected r α l P hrows
    a b t hn hcard,hn⟩)

namespace OpenCleanProtected
open MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)

omit [Fintype R] in
omit [Fintype I] in
theorem clean_distinct_gaps_of_protected {n : ℕ}
    (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n)
    (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
    (hrows : NoSingletonOutsideProtected r α (setLength l b n) (rawPairingEquiv r l b n P))
    (a : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n P))
    (ha : a.val=openCleanSelectedOriginalEdge l b B 0) :
    B.layout.leftGap ≠ B.layout.rightGap := by
  change FiniteOpenDoubleGap.endpointIndex (B.endpoint 0) ≠
    FiniteOpenDoubleGap.endpointIndex (B.endpoint 1)
  intro he
  have hr := clean_selected_end_row_charts r α l b B (Equiv.refl _) P hP a 0 ha
  simp only [show (0 : Fin 2).rev=1 by decide] at hr
  have hn := cleanCellEndRow_mate_ne_of_protected r α (setLength l b n)
    (rawPairingEquiv r l b n P) hrows (a,B.side 0)
  apply hn
  rw [hr.1,hr.2.1,clean_selectedRow_eq_physical,clean_selectedRow_eq_physical]
  rw [he]

end OpenCleanProtected


end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained

end

/-! ## `distinct_unit` -/

section

open scoped Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.DistinctCleanProtected
open MultiWalkSource MultiWalkSource.TwoWalk InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanSelectedOriginalEdge)

variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}
section Writer
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r l b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv r l b c hbc n k P
local notation "Q" => rawInsert r l b c hbc p q side π P₀
variable (anchor : Fin 2→ CleanEdge r (setLengths l b c n k)
    (rawPairingEquiv r l b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanEdge r (setLengths l b c n k)
      (rawPairingEquiv r l b c hbc n k P)),
    ¬(CleanGoodEnd r α (setLengths l b c n k)
        (rawPairingEquiv r l b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))
  (hrows : NoSingletonOutsideProtected r α (setLengths l b c n k)
    (rawPairingEquiv r l b c hbc n k P))
  {N : ℕ} (A : CleanRunLabels r α (setLengths l b c n k)
    (rawPairingEquiv r l b c hbc n k P) N)

/-- The actual DISTINCT unit has its existing literal strand-label map;
the protected row domain is supplied by its exact old/fresh row chart. -/
noncomputable def insertProtectedState : actualProtectedCleanState r α N where
  length := up
  raw := Q
  labels := cleanPendantRunLabelsEquiv r α l b c hbc e f side π P hP anchor ha hstop N A
  rows := (DistinctTransport.rawInsert_domain_iff r α l b c hbc e f side π P hP).mpr hrows

theorem insertProtectedState_units (i : Fin N)
    (hlabels : ∀t,A.val (Quotient.mk _ (anchor t))=(i,t)) (j : Fin N) :
    (insertProtectedState r α l b c hbc e f side π P hP anchor ha hstop hrows A).units j =
      cleanRunUnits r α low P₀ A j+if i=j then 1 else 0 :=
  cleanPendantRunLabelsEquiv_units r α l b c hbc e f side π P hP anchor ha hstop A i hlabels j

theorem insertProtectedState_source (j : Fin N) :
    (insertProtectedState r α l b c hbc e f side π P hP anchor ha hstop hrows A).source j =
      cleanRunSource r α low P₀ A j :=
  cleanPendantRunLabelsEquiv_source r α l b c hbc e f side π P hP anchor ha hstop A j

theorem insertProtectedState_target (j : Fin N) :
    (insertProtectedState r α l b c hbc e f side π P hP anchor ha hstop hrows A).target j =
      cleanRunTarget r α low P₀ A j :=
  cleanPendantRunLabelsEquiv_target r α l b c hbc e f side π P hP anchor ha hstop A j
end Writer


end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.DistinctCleanProtected

end

/-! ## `open_unit` -/

section

open scoped Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected
open MultiWalkSource MultiWalkSource.OpenClean InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)

variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}

private theorem finTwo_zero_or_one (u : Fin 2) : u=0 ∨ u=1 := by
  fin_cases u <;> simp

section Pendant
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b B.layout B.side π P₀
local notation "rel" => CleanStrandStep r α low P₀

variable (anchor : Fin 2 → CleanEdge r (setLength l b n) (rawPairingEquiv r l b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n P)),
    ¬(CleanGoodEnd r α (setLength l b n) (rawPairingEquiv r l b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
  (hrows : NoSingletonOutsideProtected r α (setLength l b n) (rawPairingEquiv r l b n P))

include hP ha hrows
omit [Fintype R] in
omit [Fintype I] in
private theorem selectedRow_injective_of_protected :
    Function.Injective (cleanSelectedRow r α l b B) := by
  have hg := clean_distinct_gaps_of_protected r α l b B P hP hrows (anchor 0) (ha 0)
  change FiniteOpenDoubleGap.endpointIndex (B.endpoint 0)≠
    FiniteOpenDoubleGap.endpointIndex (B.endpoint 1) at hg
  intro i j h
  rw [clean_selectedRow_eq_physical,clean_selectedRow_eq_physical] at h
  have he := Sum.inr.inj ((rowEquiv (R:=R) l b n).injective h)
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hg he).elim
  · exact (hg he.symm).elim
  · rfl

private theorem pendant_fresh_step_false_of_protected (i j : Fin 2) :
    ¬CleanStrandStep r α up Q (E (.inr i)) (E (.inr j)) := by
  intro h
  obtain ⟨t,s,hG,hr,hne⟩ := (cleanStrandStep_iff_endpoint_row r α up Q _ _).mp h
  let u : Fin 2 := (gramCorePathSidePerm (B.side i)).symm t
  let v : Fin 2 := (gramCorePathSidePerm (B.side j)).symm s
  have ht : t=gramCorePathSidePerm (B.side i) u := (Equiv.apply_symm_apply _ _).symm
  have hs : s=gramCorePathSidePerm (B.side j) v := (Equiv.apply_symm_apply _ _).symm
  rw [ht,hs,clean_fresh_end_row_state r α l b B π P i u,
    clean_fresh_end_row_state r α l b B π P j v] at hr
  have hij : i≠j := fun he => hne (congrArg (fun z=>E (.inr z)) he)
  have hu : u=0 ∨ u=1 := finTwo_zero_or_one u
  have hv : v=0 ∨ v=1 := finTwo_zero_or_one v
  rcases hu with hu|hu <;> rcases hv with hv|hv
    <;> simp only [hu,hv,ite_true,show (1 : Fin 2)≠0 by decide,ite_false] at hr
  · exact hij (selectedRow_injective_of_protected r α l b B P hP anchor ha hrows
      (oldRowMap_injective (R:=R) l b B hr))
  · exact oldRowMap_ne_fresh (R:=R) l b B _ _ hr
  · exact oldRowMap_ne_fresh (R:=R) l b B _ _ hr.symm
  · exact hij (freshRow_injective (R:=R) l b B hr)

include hstop
/-- The actual OPEN old/fresh carrier has exactly the pendant generated
relation under the endpoint-protected domain. No decoder is a premise. -/
theorem pendant_related_iff_of_protected (x y : CleanEdge r low P₀ ⊕ Fin 2) :
    (cleanStrandSetoid r α up Q).r (E x) (E y) ↔
      (PendantComponent.upperSetoid rel anchor).r x y := by
  have hgen : ∀ x y : CleanEdge r low P₀ ⊕ Fin 2,
      CleanStrandStep r α up Q (E x) (E y) →
        (PendantComponent.upperSetoid rel anchor).r x y := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl d => exact Relation.EqvGen.rel _ _ (PendantComponent.Step.old
          ((clean_pendant_old_step_iff r α l b B π P hP anchor ha hstop a d).mp h))
      | inr j =>
        have he := (clean_pendant_fresh_old_step_iff r α l b B π P hP anchor ha hstop j a).mp h.symm
        subst a
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j))
    | inr j =>
      cases y with
      | inl a =>
        have he := (clean_pendant_fresh_old_step_iff r α l b B π P hP anchor ha hstop j a).mp h
        subst a
        exact Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j)
      | inr i => exact (pendant_fresh_step_false_of_protected r α l b B π P hP anchor ha hrows j i h).elim
  have hupper : cleanStrandSetoid r α up Q ≤
      Setoid.comap (E).symm (PendantComponent.upperSetoid rel anchor) := by
    apply Setoid.eqvGen_le
    intro x y h
    exact hgen ((E).symm x) ((E).symm y) (by simpa only [Equiv.apply_symm_apply] using h)
  have hlower : PendantComponent.upperSetoid rel anchor ≤
      Setoid.comap E (cleanStrandSetoid r α up Q) := by
    apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | old h =>
      exact Relation.EqvGen.rel _ _
        ((clean_pendant_old_step_iff r α l b B π P hP anchor ha hstop _ _).mpr h)
    | attach j =>
      exact Relation.EqvGen.rel _ _
        ((clean_pendant_fresh_old_step_iff r α l b B π P hP anchor ha hstop j (anchor j)).mpr rfl)
  constructor
  · intro h
    have hh := hupper h
    change (PendantComponent.upperSetoid rel anchor).r ((E).symm (E x)) ((E).symm (E y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · exact fun h => hlower h

noncomputable def pendantStrandEquivOfProtected :
    CleanStrandClass r α up Q ≃ CleanStrandClass r α low P₀ :=
  PendantComponent.carrierClassEquiv rel anchor (cleanStrandSetoid r α up Q) E
    (pendant_related_iff_of_protected r α l b B π P hP anchor ha hstop hrows)

@[simp] theorem pendantStrandEquivOfProtected_old (a : CleanEdge r low P₀) :
    pendantStrandEquivOfProtected r α l b B π P hP anchor ha hstop hrows
      (Quotient.mk _ (E (.inl a))) = Quotient.mk _ a :=
  PendantComponent.carrierClassEquiv_old rel anchor (cleanStrandSetoid r α up Q) E
    (pendant_related_iff_of_protected r α l b B π P hP anchor ha hstop hrows) a

@[simp] theorem pendantStrandEquivOfProtected_fresh (j : Fin 2) :
    pendantStrandEquivOfProtected r α l b B π P hP anchor ha hstop hrows
      (Quotient.mk _ (E (.inr j))) = Quotient.mk _ (anchor j) :=
  PendantComponent.carrierClassEquiv_fresh rel anchor (cleanStrandSetoid r α up Q) E
    (pendant_related_iff_of_protected r α l b B π P hP anchor ha hstop hrows) j

theorem pendant_component_card_of_protected (a : CleanEdge r low P₀) :
    cleanStrandLength r α up Q (E (.inl a)) = cleanStrandLength r α low P₀ a +
      Nat.card {j : Fin 2 // (cleanStrandSetoid r α low P₀).r a (anchor j)} := by
  have hc := PendantComponent.carrierComponent_card rel anchor (cleanStrandSetoid r α up Q) E
    (pendant_related_iff_of_protected r α l b B π P hP anchor ha hstop hrows) a
  change Nat.card (CleanStrandComponent r α up Q (E (.inl a))) =
    Nat.card (CleanStrandComponent r α low P₀ a)+
      Nat.card {j : Fin 2 // (cleanStrandSetoid r α low P₀).r a (anchor j)} at hc
  simpa only [cleanStrandComponent_card] using hc

theorem pendant_selected_component_card_of_protected (i : Fin 2) :
    cleanStrandLength r α up Q (E (.inl (anchor i))) =
      cleanStrandLength r α low P₀ (anchor i)+1 := by
  have hc := PendantComponent.carrierComponent_card_at_anchor rel anchor (cleanStrandSetoid r α up Q) E
    (pendant_related_iff_of_protected r α l b B π P hP anchor ha hstop hrows)
    (clean_selected_anchor_classes_injective r α l b B P hP anchor ha) i
  change Nat.card (CleanStrandComponent r α up Q (E (.inl (anchor i)))) =
    Nat.card (CleanStrandComponent r α low P₀ (anchor i))+1 at hc
  simpa only [cleanStrandComponent_card] using hc

theorem pendantStrandEquivOfProtected_mate (z : CleanStrandClass r α up Q) :
    pendantStrandEquivOfProtected r α l b B π P hP anchor ha hstop hrows
      (cleanStrandMate r α up Q z) = cleanStrandMate r α low P₀
        (pendantStrandEquivOfProtected r α l b B π P hP anchor ha hstop hrows z) := by
  apply PendantComponent.carrierClassEquiv_mate rel anchor (cleanStrandSetoid r α up Q) E
    (pendant_related_iff_of_protected r α l b B π P hP anchor ha hstop hrows)
    (cleanMate r low P₀) Fin.rev (cleanStrandMate r α low P₀) (cleanStrandMate r α up Q)
    (fun _=>rfl) ?_ ?_ ?_ z
  · intro a
    change Quotient.mk _ (cleanMate r up Q (E (.inl a))) = _
    rw [cleanEdgeCarrier_mate_old]
  · intro j
    change Quotient.mk _ (cleanMate r up Q (E (.inr j))) = _
    rw [cleanEdgeCarrier_mate_fresh]
  · intro j
    change Quotient.mk _ (cleanMate r low P₀ (anchor j)) = _
    rw [(clean_selected_anchor_mate r l b B P hP anchor ha j).1]
    rfl

noncomputable def pendantRunLabelsEquivOfProtected (N : ℕ) :
    CleanRunLabels r α low P₀ N ≃ CleanRunLabels r α up Q N :=
  PendantComponent.carrierAllLabelsEquiv rel anchor (cleanStrandSetoid r α up Q) E
    (pendant_related_iff_of_protected r α l b B π P hP anchor ha hstop hrows)
    (cleanStrandMate r α low P₀) (cleanStrandMate r α up Q)
    (pendantStrandEquivOfProtected_mate r α l b B π P hP anchor ha hstop hrows)

@[simp] theorem pendantRunLabelsEquivOfProtected_apply {N : ℕ}
    (A : CleanRunLabels r α low P₀ N) (z : CleanStrandClass r α up Q) :
    (pendantRunLabelsEquivOfProtected r α l b B π P hP anchor ha hstop hrows N A).val z =
      A.val (pendantStrandEquivOfProtected r α l b B π P hP anchor ha hstop hrows z) := rfl

end Pendant


end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected

/-! The actual ALL-label map preserves every source/target copy and
increments exactly the selected real component's excess-cell unit. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected
open MultiWalkSource MultiWalkSource.OpenClean InitialWrapHermite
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
variable (hrows : NoSingletonOutsideProtected ρ α (setLength l b n)
    (rawPairingEquiv ρ l b n P))
include hP ha hstop hrows
local notation "C" => pendantStrandEquivOfProtected ρ α l b B π P hP anchor ha hstop hrows

variable {N : ℕ} (A : CleanRunLabels ρ α (setLength l b n)
  (rawPairingEquiv ρ l b n P) N)
local notation "Aup" => pendantRunLabelsEquivOfProtected ρ α l b B π P hP anchor ha hstop hrows N A

theorem clean_pendant_labeledStrand (j : Fin N) (t : Fin 2) :
    C (cleanLabeledStrand ρ α up Q Aup j t)=cleanLabeledStrand ρ α low P₀ A j t:=by
  apply A.val.injective
  have he:=pendantRunLabelsEquivOfProtected_apply ρ α l b B π P hP anchor ha hstop hrows
    A (cleanLabeledStrand ρ α up Q Aup j t)
  exact he.symm.trans ((Aup).val.apply_symm_apply (j,t) |>.trans (A.val.apply_symm_apply (j,t)).symm)

theorem pendantStrandEquivOfProtected_copy (z : CleanStrandClass ρ α up Q) :
    cleanStrandCopy ρ α up Q z=cleanStrandCopy ρ α low P₀ (C z):=by
  refine Quotient.inductionOn z ?_
  intro a
  obtain ⟨x,rfl⟩:=(E).surjective a
  cases x with
  | inl a=>
    rw [pendantStrandEquivOfProtected_old]
    change (openCleanOldEdge l b B.layout a.val).1=a.val.1
    rfl
  | inr j=>
    rw [pendantStrandEquivOfProtected_fresh]
    change b=(anchor j).val.1
    exact (congrArg (fun a : Edge low=>a.1) (ha j)).symm

theorem pendantRunLabelsEquivOfProtected_source (j : Fin N) :
    cleanRunSource ρ α up Q Aup j=cleanRunSource ρ α low P₀ A j:=
  (pendantStrandEquivOfProtected_copy ρ α l b B π P hP anchor ha hstop hrows
    (cleanLabeledStrand ρ α up Q Aup j 0)).trans
      (congrArg (cleanStrandCopy ρ α low P₀)
        (clean_pendant_labeledStrand ρ α l b B π P hP anchor ha hstop hrows A j 0))

theorem pendantRunLabelsEquivOfProtected_target (j : Fin N) :
    cleanRunTarget ρ α up Q Aup j=cleanRunTarget ρ α low P₀ A j:=
  (pendantStrandEquivOfProtected_copy ρ α l b B π P hP anchor ha hstop hrows
    (cleanLabeledStrand ρ α up Q Aup j 1)).trans
      (congrArg (cleanStrandCopy ρ α low P₀)
        (clean_pendant_labeledStrand ρ α l b B π P hP anchor ha hstop hrows A j 1))

variable (i : Fin N) (hlabels : ∀t,A.val (Quotient.mk _ (anchor t))=(i,t))

omit π hP ha hstop hrows in
include hlabels in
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

omit π hP ha hstop hrows in
include hlabels in
private theorem eligible_anchor_card (a : CleanEdge ρ low P₀) (j : Fin N)
    (hA : A.val (Quotient.mk _ a)=(j,0)) :
    Nat.card {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}=
      if i=j then 1 else 0:=by
  by_cases hij : i=j
  · let : Unique {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:={
      default:=⟨0,(anchor_related_iff ρ α l b P anchor A i hlabels a j hA 0).mpr ⟨hij,rfl⟩⟩
      uniq:=fun t=>Subtype.ext ((anchor_related_iff ρ α l b P anchor A i hlabels a j hA t.val).mp t.property).2 }
    rw [ite_eq_left hij]
    exact Nat.card_unique
  · let : IsEmpty {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:=
      ⟨fun t=>hij ((anchor_related_iff ρ α l b P anchor A i hlabels a j hA t.val).mp t.property).1⟩
    simp [hij]

include π hlabels in
theorem pendantRunLabelsEquivOfProtected_units (j : Fin N) :
    cleanRunUnits ρ α up Q Aup j=cleanRunUnits ρ α low P₀ A j+if i=j then 1 else 0:=by
  let a:=cleanLabeledRepresentative ρ α low P₀ A j 0
  have hA : A.val (Quotient.mk _ a)=(j,0):=by
    rw [cleanLabeledRepresentative_class]
    exact A.val.apply_symm_apply _
  have hOldLabel : (Aup).val (Quotient.mk _ (E (.inl a)))=(j,0):=
    (pendantRunLabelsEquivOfProtected_apply ρ α l b B π P hP anchor ha hstop hrows A _).trans
      ((congrArg A.val (pendantStrandEquivOfProtected_old ρ α l b B π P hP anchor ha hstop hrows a)).trans hA)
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
  have hc:=pendant_component_card_of_protected ρ α l b B π P hP anchor ha hstop hrows a
  rw [eligible_anchor_card ρ α l b P anchor A i hlabels a j hA] at hc
  have hp:=cleanStrandLength_pos ρ α low P₀ a
  change cleanStrandClassLength ρ α up Q (cleanLabeledStrand ρ α up Q Aup j 0)-1=
    cleanStrandClassLength ρ α low P₀ (cleanLabeledStrand ρ α low P₀ A j 0)-1+if i=j then 1 else 0
  rw [hUpLen,hLowLen]
  omega
end Units


section ProtectedWriter
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
variable (anchor : Fin 2→ CleanEdge r (setLength l b n) (rawPairingEquiv r l b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n P)),
    ¬(CleanGoodEnd r α (setLength l b n) (rawPairingEquiv r l b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
  (hrows : NoSingletonOutsideProtected r α (setLength l b n) (rawPairingEquiv r l b n P))
  {N : ℕ} (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n P) N)

/-- A genuine OPEN insertion into the actual protected state. The output
stores only the resulting raw word, labels, and protected row condition. -/
noncomputable def insertProtectedState : actualProtectedCleanState r α N where
  length := up
  raw := Q
  labels := pendantRunLabelsEquivOfProtected r α l b B π P hP anchor ha hstop hrows N A
  rows := (OpenTransport.rawInsert_domain_iff r α l b B π P hP).mpr hrows

theorem insertProtectedState_units (i : Fin N)
    (hlabels : ∀t,A.val (Quotient.mk _ (anchor t))=(i,t)) (j : Fin N) :
    (insertProtectedState r α l b B π P hP anchor ha hstop hrows A).units j =
      cleanRunUnits r α low P₀ A j+if i=j then 1 else 0 :=
  pendantRunLabelsEquivOfProtected_units r α l b B π P hP anchor ha hstop hrows A i hlabels j

theorem insertProtectedState_source (j : Fin N) :
    (insertProtectedState r α l b B π P hP anchor ha hstop hrows A).source j =
      cleanRunSource r α low P₀ A j :=
  pendantRunLabelsEquivOfProtected_source r α l b B π P hP anchor ha hstop hrows A j

theorem insertProtectedState_target (j : Fin N) :
    (insertProtectedState r α l b B π P hP anchor ha hstop hrows A).target j =
      cleanRunTarget r α low P₀ A j :=
  pendantRunLabelsEquivOfProtected_target r α l b B π P hP anchor ha hstop hrows A j
end ProtectedWriter

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected

end
