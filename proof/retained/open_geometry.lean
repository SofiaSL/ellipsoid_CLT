import proof.retained.open_unit
import graph.multi.walk.clean.unit_equiv
import graph.multi.walk.open.raw_index_naturality
import graph.multi.walk.open.clean_extrema

/-!
# Open geometry

This module collects the following parts, each in its own section:

- `state`
- `open_geometry`: Deterministic endpoint sorting preserves the external ALL-label orientation. Its actual anchor fiber still increments exactly one unit.
-/

/-! ## `state` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype R] [Fintype I] in
theorem noSingletonOutsideProtected_rawEq_iff (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) {P Q : RawPairing r l} (h : P=Q) :
    NoSingletonOutsideProtected r α l Q ↔NoSingletonOutsideProtected r α l P:=by
  cases h
  rfl

omit [Fintype R] [Fintype I] in
theorem noSingletonOutsideProtected_lengthCast_iff (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) :
    NoSingletonOutsideProtected r α k (rawLengthCast r h P) ↔NoSingletonOutsideProtected r α l P:=by
  cases h
  rfl

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ} (X : actualProtectedCleanState r α N)

noncomputable def last (i : Fin N) : CleanEdge r X.length X.raw:=
  cleanActiveLast r α X.length X.raw X.labels i
noncomputable def mate (i : Fin N) : CleanEdge r X.length X.raw:=
  cleanActiveMate r α X.length X.raw X.labels i
noncomputable def anchor (i : Fin N) (j : Fin 2) : CleanEdge r X.length X.raw:=
  cleanActiveAnchor r α X.length X.raw X.labels i j
noncomputable def side (i : Fin N) (j : Fin 2) : Fin 2:=
  cleanActiveSide r α X.length X.raw X.labels i j
noncomputable def DistinctAt (i : Fin N) : Prop:=X.source i≠X.target i

@[simp] theorem last_source (i : Fin N) : (X.last i).val.1=X.source i:=
  congrArg (cleanStrandCopy r α X.length X.raw)
    (cleanActiveLast_class r α X.length X.raw X.labels i)

@[simp] theorem mate_target (i : Fin N) : (X.mate i).val.1=X.target i:=
  congrArg (cleanStrandCopy r α X.length X.raw)
    (cleanActiveMate_class r α X.length X.raw X.labels i)

@[simp] theorem last_label (i : Fin N) :
    X.labels.val (Quotient.mk _ (X.last i))=(i,0):=
  cleanActiveLast_label r α X.length X.raw X.labels i

@[simp] theorem mate_label (i : Fin N) :
    X.labels.val (Quotient.mk _ (X.mate i))=(i,1):=
  cleanActiveMate_label r α X.length X.raw X.labels i

@[simp] theorem anchor_mate (i : Fin N) (j : Fin 2) :
    cleanMate r X.length X.raw (X.anchor i j)=X.anchor i j.rev:=
  cleanActiveAnchor_mate r α X.length X.raw X.labels i j

@[simp] theorem anchor_label (i : Fin N) (j : Fin 2) :
    X.labels.val (Quotient.mk _ (X.anchor i j))=(i,j):=by
  rw [show Quotient.mk _ (X.anchor i j)=cleanLabeledStrand r α X.length X.raw X.labels i j from
    cleanActiveAnchor_class r α X.length X.raw X.labels i j]
  exact X.labels.val.apply_symm_apply _

theorem anchor_no_enabled (i : Fin N) (j : Fin 2) (a : CleanEdge r X.length X.raw)
    (hG : CleanGoodEnd r α X.length X.raw (X.anchor i j,X.side i j)) :
    CompressedLiftGram.SchurSourcePhysical.gramChronologicalNeighbor X.length
      (X.anchor i j).val (X.side i j)≠some a.val:=
  cleanActiveAnchor_no_enabled r α X.length X.raw X.labels i j a hG

theorem distinctAt_iff (i : Fin N) :
    X.DistinctAt i↔(X.last i).val.1≠(X.mate i).val.1:=by
  change X.source i≠X.target i↔(X.last i).val.1≠(X.mate i).val.1
  rw [last_source,mate_target]
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem eq_of_length_raw_labels (X Y : actualProtectedCleanState r α N)
    (hl : X.length=Y.length) (hr : rawLengthCast r hl X.raw=Y.raw)
    (he : cleanRunLabelsRawEqEquiv r α Y.length hr N
      (cleanRunLabelsLengthCastEquiv r α hl X.raw N X.labels)=Y.labels) : X=Y:=by
  rcases X with ⟨l,P,E,hrows⟩
  rcases Y with ⟨k,Q,A,hrows'⟩
  change l=k at hl
  cases hl
  change P=Q at hr
  cases hr
  change E=A at he
  cases he
  rfl
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained
open MultiWalkSource CompressedLiftGram.SchurSourcePhysical.Stationary
variable {F R I : Type} [Fintype R] [Fintype I]
set_option linter.unusedVariables false in
theorem cleanActiveOpenWriter_rows (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1)
    (hrows : NoSingletonOutsideProtected r α l P) :
    NoSingletonOutsideProtected r α (setLength l (cleanActiveOpenWriterCopy r α l P E i)
      (l (cleanActiveOpenWriterCopy r α l P E i)))
      (OpenClean.rawPairingEquiv r l (cleanActiveOpenWriterCopy r α l P E i)
        (l (cleanActiveOpenWriterCopy r α l P E i)) (cleanActiveOpenWriterRaw r α l P E i)):=
  (noSingletonOutsideProtected_rawEq_iff r α _ (cleanActiveOpenWriterRaw_eq r α l P E i)).mpr
    ((noSingletonOutsideProtected_lengthCast_iff r α
      (setLength_current l (cleanActiveOpenWriterCopy r α l P E i)) P).mpr hrows)
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained

end

/-! ## `open_geometry` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected
open MultiWalkSource MultiWalkSource.OpenClean InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)

variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}

section ProtectedStopping
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b B.layout B.side π P₀
include hP in
theorem clean_lower_stopped_of_fresh_stopped
    (anchor : Fin 2→ CleanEdge r low P₀)
    (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
    (hrows : NoSingletonOutsideProtected r α low P₀)
    (hstop : ∀j (d : CleanEdge r up Q),
      ¬(CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (B.side j) 0) ∧
        gramChronologicalNeighbor up (E (.inr j)).val (B.side j)=some d.val)) :
    ∀j (d : CleanEdge r low P₀),
      ¬(CleanGoodEnd r α low P₀ (anchor j,B.side j) ∧
        gramChronologicalNeighbor low (anchor j).val (B.side j)=some d.val):=by
  have hg:=clean_distinct_gaps_of_protected r α l b B P hP hrows (anchor 0) (ha 0)
  intro j d h
  apply hstop j (E (.inl d))
  refine ⟨(clean_goodEnd_fresh_outer_selected_iff r α l b B π P hP
    (anchor j) j (ha j)).mpr h.1,?_⟩
  exact CompressedLiftGram.SchurSourcePhysical.Stationary.openClean_selected_neighbor_fresh_old
    l b B j hg d.val (by simpa only [ha j] using h.2)


end ProtectedStopping
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected


/-! Deterministic endpoint sorting preserves the external ALL-label
orientation. Its actual anchor fiber still increments exactly one unit. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected
open MultiWalkSource MultiWalkSource.OpenClean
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
variable (hrows : NoSingletonOutsideProtected ρ α (setLength l b n)
    (rawPairingEquiv ρ l b n P))
include hP ha hstop hrows
local notation "C" => pendantStrandEquivOfProtected ρ α l b B π P hP anchor ha hstop hrows

variable {N : ℕ} (A : CleanRunLabels ρ α (setLength l b n)
  (rawPairingEquiv ρ l b n P) N)
local notation "Aup" => pendantRunLabelsEquivOfProtected ρ α l b B π P hP anchor ha hstop hrows N A

variable (i : Fin N) (σ : Equiv.Perm (Fin 2))
  (hlabels : ∀t,A.val (Quotient.mk _ (anchor t))=(i,σ t))

omit π hP ha hstop hrows in
include hlabels in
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

omit π hP ha hstop hrows in
include hlabels in
private theorem permuted_eligible_anchor_card (a : CleanEdge ρ low P₀) (j : Fin N)
    (hA : A.val (Quotient.mk _ a)=(j,0)) :
    Nat.card {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}=
      if i=j then 1 else 0:=by
  by_cases hij : i=j
  · let : Unique {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:={
      default:=⟨σ.symm 0,(permuted_anchor_related_iff ρ α l b P anchor A i σ hlabels a j hA (σ.symm 0)).mpr ⟨hij,σ.apply_symm_apply 0⟩⟩
      uniq:=by
        intro t
        apply Subtype.ext
        apply σ.injective
        have ht:=(permuted_anchor_related_iff ρ α l b P anchor A i σ hlabels a j hA t.val).mp t.property
        exact ht.2.trans (σ.apply_symm_apply 0).symm }
    rw [ite_eq_left hij]
    exact Nat.card_unique
  · let : IsEmpty {t : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor t)}:=
      ⟨fun t=>hij ((permuted_anchor_related_iff ρ α l b P anchor A i σ hlabels a j hA t.val).mp t.property).1⟩
    simp [hij]

include π hlabels in
theorem pendantRunLabelsEquivOfProtected_permuted_units (j : Fin N) :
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
  rw [permuted_eligible_anchor_card ρ α l b P anchor A i σ hlabels a j hA] at hc
  have hp:=cleanStrandLength_pos ρ α low P₀ a
  change cleanStrandClassLength ρ α up Q (cleanLabeledStrand ρ α up Q Aup j 0)-1=
    cleanStrandClassLength ρ α low P₀ (cleanLabeledStrand ρ α low P₀ A j 0)-1+if i=j then 1 else 0
  rw [hUpLen,hLowLen]
  omega
end Units
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected


/-! Actual computed writer addresses. The fresh primary cell is the
true maximum original edge of its whole component, and the retained
selected cell is the true penultimate. No address is stored. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected
open MultiWalkSource MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same openCleanOldEdge
  openCleanFreshEdge openCleanOldEdge_selected openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
section Extrema
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b B.layout B.side π P₀
variable (anchor : Fin 2→ CleanEdge r (setLength l b n)
    (rawPairingEquiv r l b n P))
  (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
  (hstop : ∀j (d : CleanEdge r (setLength l b n)
      (rawPairingEquiv r l b n P)),
    ¬(CleanGoodEnd r α (setLength l b n)
        (rawPairingEquiv r l b n P) (anchor j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
variable (hrows : NoSingletonOutsideProtected r α (setLength l b n)
    (rawPairingEquiv r l b n P))
variable (i : Fin 2) (a : CleanEdge r (setLength l b n)
    (rawPairingEquiv r l b n P))
  (hprimary : anchor i=(cleanStrandLast r α (setLength l b n)
    (rawPairingEquiv r l b n P) a).val)
  (hside : B.side i=1)
include π hP ha hstop hrows hprimary hside

omit hP hstop hrows hprimary in
omit [Fintype I] in
private theorem primary_old_succ_fresh :
    (E (.inl (anchor i))).val.2.val+1=(E (.inr i)).val.2.val:=by
  change (openCleanOldEdge l b B.layout (anchor i).val).2.val+1=
    (openCleanFreshEdge l b B.layout i).2.val
  rw [ha i,openCleanSelectedOriginalEdge,openCleanOldEdge_selected]
  exact B.selected_old_succ_eq_fresh i hside

omit hP hstop hrows in
private theorem old_primary_component_image_lt (d : CleanEdge r low P₀)
    (hd : (cleanStrandSetoid r α low P₀).r (anchor i) d) :
    (E (.inl d)).val.2.val<(E (.inr i)).val.2.val:=by
  have hc:=cleanStrand_related_copy r α low P₀ hd
  rw [ha i] at hc
  have hda : (cleanStrandSetoid r α low P₀).r a d:=
    (cleanStrandSetoid r α low P₀).trans
      (by rw [hprimary];exact (cleanStrandLast r α low P₀ a).property) hd
  have hp:=cleanStrand_position_le_last r α low P₀ a ⟨d,hda⟩
  rw [←hprimary,ha i] at hp
  rcases d with ⟨⟨c,d⟩,hdc⟩
  change b=c at hc
  subst c
  let d0 : Fin n:=⟨d.val,by simpa only [setLength_same] using d.isLt⟩
  change (openCleanOldEdge l b B.layout (⟨b,d⟩ : Edge low)).2.val<_
  have he : (⟨b,d⟩ : Edge low)=
      ⟨b,⟨d0.val,by simpa only [setLength_same] using d0.isLt⟩⟩:=rfl
  rw [he,openCleanOldEdge_selected]
  exact B.old_le_selected_lt_fresh i hside d0 hp

/-- The genuine upper last cell is exactly the fresh primary original
edge. This is the canonical writer address recovered by the reader. -/
theorem clean_pendant_actual_last :
    (cleanStrandLast r α up Q (E (.inl (anchor i)))).val=E (.inr i) := by
  have hnew : (cleanStrandSetoid r α up Q).r (E (.inl (anchor i))) (E (.inr i)):=
    Relation.EqvGen.rel _ _
      ((clean_pendant_fresh_old_step_iff r α l b B π P hP anchor ha hstop i (anchor i)).mpr rfl).symm
  let z : CleanStrandComponent r α up Q (E (.inl (anchor i))):=⟨E (.inr i),hnew⟩
  have hmax (y : CleanStrandComponent r α up Q (E (.inl (anchor i)))) :
      y.val.val.2.val≤(E (.inr i)).val.2.val := by
    obtain ⟨x,hx⟩:=(E).surjective y.val
    have hr : (PendantComponent.upperSetoid (CleanStrandStep r α low P₀) anchor).r (.inl (anchor i)) x:=
      (pendant_related_iff_of_protected r α l b B π P hP anchor ha hstop hrows _ _).mp
        (by
          change Relation.EqvGen (CleanStrandStep r α up Q) (E (.inl (anchor i))) (E x)
          rw [hx]
          exact y.property)
    have hl:=PendantComponent.upper_le_collapse (CleanStrandStep r α low P₀) anchor hr
    change (cleanStrandSetoid r α low P₀).r (anchor i) (PendantComponent.collapse anchor x) at hl
    rw [←hx]
    cases x with
    | inl d=>exact (old_primary_component_image_lt r α l b B π P anchor ha i a hprimary hside d hl).le
    | inr j=>
      have hij:=clean_selected_anchor_classes_injective r α l b B P hP anchor ha i j hl
      rw [←hij]
  have hpos : cleanStrandPosition r up Q (cleanStrandLast r α up Q (E (.inl (anchor i)))).val=
      cleanStrandPosition r up Q z.val:=
    Nat.le_antisymm (hmax _) (cleanStrand_position_le_last r α up Q (E (.inl (anchor i))) z)
  exact congrArg Subtype.val (cleanStrandPosition_component_injective r α up Q (E (.inl (anchor i))) hpos)

omit hprimary hside in
theorem clean_pendant_primary_length_gt_one :
    1< cleanStrandLength r α up Q (E (.inl (anchor i))) := by
  rw [pendant_selected_component_card_of_protected r α l b B π P hP anchor ha hstop hrows i]
  have h:=cleanStrandLength_pos r α low P₀ (anchor i)
  omega

/-- The reader's computed upper penultimate is the original selected
cell. Together with the last-cell formula this recovers the actual
local insertion chart from the output component. -/
theorem clean_pendant_actual_penultimate :
    (cleanStrandPenultimate r α up Q (E (.inl (anchor i)))
      (clean_pendant_primary_length_gt_one r α l b B π P hP anchor ha hstop hrows i)).val=
        E (.inl (anchor i)) := by
  let hlen : 1< cleanStrandLength r α up Q (E (.inl (anchor i))):=
    clean_pendant_primary_length_gt_one r α l b B π P hP anchor ha hstop hrows i
  change (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val=E (.inl (anchor i))
  let z : CleanStrandComponent r α up Q (E (.inl (anchor i))):=
    ⟨E (.inl (anchor i)),(cleanStrandSetoid r α up Q).refl _⟩
  have hn:=(cleanStrandPenultimate_last_step r α up Q (E (.inl (anchor i))) hlen).2
  have hi:=(gramChronologicalNeighbor_spec up
    (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val.val
    (cleanStrandLast r α up Q (E (.inl (anchor i)))).val.val 1 hn).2
  rw [clean_pendant_actual_last r α l b B π P hP anchor ha hstop hrows i a hprimary hside] at hi
  have hi' : (E (.inr i)).val.2.val=
      (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val.val.2.val+1:=by
    simpa only [show (1 : Fin 2)≠0 by decide,ite_false] using hi
  have hnext:=primary_old_succ_fresh r l b B π P anchor ha i hside
  have hpos : cleanStrandPosition r up Q
      (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val=
        cleanStrandPosition r up Q z.val := by
    change (cleanStrandPenultimate r α up Q (E (.inl (anchor i))) hlen).val.val.2.val=
      (E (.inl (anchor i))).val.2.val
    omega
  exact congrArg Subtype.val (cleanStrandPosition_component_injective r α up Q (E (.inl (anchor i))) hpos)
end Extrema
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected


/-! The complete pendant ALL-label map is natural under genuine OPEN
reference change and lower raw normalization. Every upper class has a
retained representative; no fresh-class label choices are added. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected
open MultiWalkSource MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
/-- The existing actual OPEN primitive packaged as the complete original
raw/ALL-label state. All fields are the checked primitive constructions. -/
noncomputable def pendantState (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (b : I) (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (S : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B S)
    (anchor : Fin 2→ CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S))
    (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
    (hs : ∀j (d : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S)),
      ¬(CleanGoodEnd r α (setLength l b n) (rawPairingEquiv r l b n S) (anchor j,B.side j) ∧
        gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
    (hrows : NoSingletonOutsideProtected r α (setLength l b n) (rawPairingEquiv r l b n S))
    {N : ℕ} (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n S) N) :
    actualProtectedCleanState r α N where
  length:=setLength l b (n+2)
  raw:=rawInsert r l b B.layout B.side π (rawPairingEquiv r l b n S)
  labels:=pendantRunLabelsEquivOfProtected r α l b B π S hP anchor ha hs hrows N A
  rows:=(OpenTransport.rawInsert_domain_iff r α l b B π S hP).mpr hrows

section Reference
variable (r : F→ℕ) (α : F→ Attachment R I) (l k : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (S₁ : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (S₂ : StationaryGramSource.RawPairing (retainedDegree r k b) n)
  (hlow : setLength l b n=setLength k b n)
  (hup : setLength l b (n+2)=setLength k b (n+2))
  (hr : rawLengthCast r hlow (rawPairingEquiv r l b n S₁)=rawPairingEquiv r k b n S₂)
  (hP₁ : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B S₁)
  (hP₂ : StationaryGramSource.OpenClean.CrossMates (retainedDegree r k b) B S₂)
  (anchor₁ : Fin 2→ CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S₁))
  (anchor₂ : Fin 2→ CleanEdge r (setLength k b n) (rawPairingEquiv r k b n S₂))
  (ha₁ : ∀j,(anchor₁ j).val=openCleanSelectedOriginalEdge l b B j)
  (ha₂ : ∀j,(anchor₂ j).val=openCleanSelectedOriginalEdge k b B j)
  (hs₁ : ∀j (d : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S₁)),
    ¬(CleanGoodEnd r α (setLength l b n) (rawPairingEquiv r l b n S₁) (anchor₁ j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor₁ j).val (B.side j)=some d.val))
  (hs₂ : ∀j (d : CleanEdge r (setLength k b n) (rawPairingEquiv r k b n S₂)),
    ¬(CleanGoodEnd r α (setLength k b n) (rawPairingEquiv r k b n S₂) (anchor₂ j,B.side j) ∧
      gramChronologicalNeighbor (setLength k b n) (anchor₂ j).val (B.side j)=some d.val))
  (hrows₁ : NoSingletonOutsideProtected r α (setLength l b n) (rawPairingEquiv r l b n S₁))
  (hrows₂ : NoSingletonOutsideProtected r α (setLength k b n) (rawPairingEquiv r k b n S₂))
local notation "PL" => rawPairingEquiv r l b n S₁
local notation "PK" => rawPairingEquiv r k b n S₂
local notation "QL" => rawInsert r l b (FiniteOpenDoubleGap.Boundary.layout B) (FiniteOpenDoubleGap.Boundary.side B) π PL
local notation "QK" => rawInsert r k b (FiniteOpenDoubleGap.Boundary.layout B) (FiniteOpenDoubleGap.Boundary.side B) π PK
local notation "EL" => cleanEdgeCarrierEquiv r l b (FiniteOpenDoubleGap.Boundary.layout B) (FiniteOpenDoubleGap.Boundary.side B) π PL
local notation "EK" => cleanEdgeCarrierEquiv r k b (FiniteOpenDoubleGap.Boundary.layout B) (FiniteOpenDoubleGap.Boundary.side B) π PK
local notation "TL" => referenceCleanEquiv r hlow hr
local notation "hR" => rawInsert_reference_normalized r l k b (FiniteOpenDoubleGap.Boundary.layout B) hlow hup (FiniteOpenDoubleGap.Boundary.side B) π PL PK hr
local notation "TU" => referenceCleanEquiv r hup hR
local notation "LL" => pendantRunLabelsEquivOfProtected r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁
local notation "LK" => pendantRunLabelsEquivOfProtected r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
local notation "CK" => pendantStrandEquivOfProtected r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂

/-- Complete oriented labels commute with reference transport and the
actual lower raw normalization, on every upper original strand. -/
theorem pendantRunLabelsEquivOfProtected_reference_natural {N : ℕ}
    (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n S₁) N) :
    referenceLabelsEquiv r α hup hR N (LL N A)=
      LK N (referenceLabelsEquiv r α hlow hr N A):=by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  obtain ⟨a,haq⟩:=Quotient.exists_rep ((CK) z)
  have hz : z=Quotient.mk _ ((EK) (.inl a)):=
    (CK).injective (haq.symm.trans
      (pendantStrandEquivOfProtected_old r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂ a).symm)
  subst z
  obtain ⟨a,rfl⟩:=(TL).surjective a
  have hcell:=cleanEdgeCarrier_reference_old r l k b (B).layout hlow hup (B).side π PL PK hr a
  have hleft:=referenceLabelsEquiv_clean_apply r α hup hR (LL N A) ((EL) (.inl a))
  have hq:=congrArg (Quotient.mk (cleanStrandSetoid r α (setLength k b (n+2)) QK)) hcell
  have hval:=congrArg (referenceLabelsEquiv r α hup hR N (LL N A)).val hq
  have hL:=pendantRunLabelsEquivOfProtected_apply r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ A
    (Quotient.mk _ ((EL) (.inl a)))
  have hLC:=congrArg A.val
    (pendantStrandEquivOfProtected_old r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ a)
  have hK:=pendantRunLabelsEquivOfProtected_apply r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
    (referenceLabelsEquiv r α hlow hr N A) (Quotient.mk _ ((EK) (.inl ((TL) a))))
  have hKC:=congrArg (referenceLabelsEquiv r α hlow hr N A).val
    (pendantStrandEquivOfProtected_old r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂ ((TL) a))
  exact hval.symm.trans (hleft.trans (hL.trans (hLC.trans
    ((referenceLabelsEquiv_clean_apply r α hlow hr A a).symm.trans (hKC.symm.trans hK.symm)))))
/- Reference transport preserves the whole genuine primitive state,
including its raw pairing and every original oriented label. -/
include hup in
theorem pendantState_reference_natural {N : ℕ}
    (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n S₁) N) :
    pendantState r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ A=
      pendantState r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
        (referenceLabelsEquiv r α hlow hr N A):=by
  apply actualProtectedCleanState.eq_of_length_raw_labels
    (pendantState r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ A)
    (pendantState r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
      (referenceLabelsEquiv r α hlow hr N A)) hup hR
  exact pendantRunLabelsEquivOfProtected_reference_natural r α l k b B π S₁ S₂
    hlow hup hr hP₁ hP₂ anchor₁ anchor₂ ha₁ ha₂ hs₁ hs₂ hrows₁ hrows₂ A
end Reference
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected


/-! Literal index and normalization transport of the full OPEN primitive
state. Only actual copy/width/boundary equalities are eliminated. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected
open MultiWalkSource MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I]

/-- The complete actual primitive is independent of proved reference,
copy and width equalities, retaining every raw mate and oriented label. -/
theorem pendantState_index_natural {n m : ℕ}
    (r : F→ℕ) (α : F→ Attachment R I) (l k : I→ℕ) (b c : I)
    (hc : b=c) (hn : n=m) (B : FiniteOpenDoubleGap.Boundary n) (D : FiniteOpenDoubleGap.Boundary m)
    (hB : FiniteOpenDoubleGap.boundaryLengthCast hn B=D) (π : Equiv.Perm (Fin 2))
    (S₁ : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (S₂ : StationaryGramSource.RawPairing (retainedDegree r k c) m)
    (hlow : setLength l b n=setLength k c m)
    (hup : setLength l b (n+2)=setLength k c (m+2))
    (hr : rawLengthCast r hlow (rawPairingEquiv r l b n S₁)=rawPairingEquiv r k c m S₂)
    (hP₁ : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B S₁)
    (hP₂ : StationaryGramSource.OpenClean.CrossMates (retainedDegree r k c) D S₂)
    (anchor₁ : Fin 2→ CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S₁))
    (anchor₂ : Fin 2→ CleanEdge r (setLength k c m) (rawPairingEquiv r k c m S₂))
    (ha₁ : ∀j,(anchor₁ j).val=openCleanSelectedOriginalEdge l b B j)
    (ha₂ : ∀j,(anchor₂ j).val=openCleanSelectedOriginalEdge k c D j)
    (hs₁ : ∀j (d : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S₁)),
      ¬(CleanGoodEnd r α (setLength l b n) (rawPairingEquiv r l b n S₁) (anchor₁ j,B.side j) ∧
        gramChronologicalNeighbor (setLength l b n) (anchor₁ j).val (B.side j)=some d.val))
    (hs₂ : ∀j (d : CleanEdge r (setLength k c m) (rawPairingEquiv r k c m S₂)),
      ¬(CleanGoodEnd r α (setLength k c m) (rawPairingEquiv r k c m S₂) (anchor₂ j,D.side j) ∧
        gramChronologicalNeighbor (setLength k c m) (anchor₂ j).val (D.side j)=some d.val))
    (hrows₁ : NoSingletonOutsideProtected r α (setLength l b n) (rawPairingEquiv r l b n S₁))
    (hrows₂ : NoSingletonOutsideProtected r α (setLength k c m) (rawPairingEquiv r k c m S₂))
    {N : ℕ} (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n S₁) N) :
    pendantState r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ A=
      pendantState r α k c D π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
        (referenceLabelsEquiv r α hlow hr N A):=by
  cases hc
  cases hn
  change B=D at hB
  subst D
  exact pendantState_reference_natural r α l k b B π S₁ S₂ hlow hup hr
    hP₁ hP₂ anchor₁ anchor₂ ha₁ ha₂ hs₁ hs₂ hrows₁ hrows₂ A
end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.OpenCleanProtected

end
