import graph.offdiag.schur.endpoint.two_selected
import graph.offdiag.schur.two.walk
import graph.vertical.root.pair.clean.terminal_source_resources
import graph.offdiag.schur.endpoint.sector_dimension_mass
import Mathlib.Data.Fintype.CardEmbedding

/-! Native DISTINCT clean insertion for the actual cyclic H2 endpoint
word. Both selected paths use the same original raw pairing and the same
actual cyclic projector S. The full proper numerical fiber has an actual
inverse; all original endpoint mate groups and every path's leading
condition are retained. The last part compares the OWN row/circle classes
and OWN sector deficit, without a PT-slack invariance assumption. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointDistinct
open InitialWrapHermite
open EndpointTwoSelected
open SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right setLengths_other)
variable {j n k d m : ℕ}

noncomputable def rawInsert (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k) :
    SchurEndpointRawPairing (setLengths l b c (n+1) (k+1)) :=
  rawChart l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)

section Primitive
variable (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (S : Finset (Fin j))
  (e : Fin n) (f : Fin k) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P)

/-- Actual properness is exactly retained properness plus one ordered
unequal fresh pair. No source-label injection is inserted into the domain. -/
theorem clean_chartCircleProper_iff
    (X : ChartLabels l b c (n+1) (k+1) S
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m) :
    ChartCircleProper l b c (n+1) (k+1) S _ X.2 ↔
      ChartCircleProper l b c n k S P
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv
          (retainedDegree l b c) (retainedAttachment l b c)
          (retainedFactorCircle l b c) (retainedProjector l b c S) e f side π P hP X).old.2 ∧
      Function.Injective
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv
          (retainedDegree l b c) (retainedAttachment l b c)
          (retainedFactorCircle l b c) (retainedProjector l b c S) e f side π P hP X).freshCircle := by
  let Y := StationaryTwoWalkSource.cleanNumericalLabelsEquiv
    (retainedDegree l b c) (retainedAttachment l b c)
    (retainedFactorCircle l b c) (retainedProjector l b c S) e f side π P hP X
  let p := StationaryTwoWalkSource.endpointIndex e (side 0)
  let q := StationaryTwoWalkSource.endpointIndex f (side 1)
  have hret (z : RetainedCircle l b c) :
      Y.old.2 (Quotient.mk _ (.inl z))=X.2 (Quotient.mk _ (.inl z)) :=
    StationaryTwoWalkSource.cleanLabels_old_circle
      (retainedDegree l b c) (retainedAttachment l b c)
      (retainedFactorCircle l b c) (retainedProjector l b c S) e f side π P hP X (.inl z)
  have hold (ed : StationaryTwoWalkSource.Edge n k) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (ed,u)))=
        X.2 (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inl ed),u))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle
      (retainedDegree l b c) (retainedAttachment l b c)
      (retainedFactorCircle l b c) (retainedProjector l b c S) e f side π P hP X (.inr (ed,u))
  have hnew (a u : Fin 2) :
      Y.freshCircle (gramCorePathNewCoordinateLabel π (a,u))=
        X.2 (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr a),u))) :=
    StationaryTwoWalkSource.cleanLabels_new_circle
      (retainedDegree l b c) (retainedAttachment l b c)
      (retainedFactorCircle l b c) (retainedProjector l b c S) e f side π P hP X a u
  change ChartCircleProper l b c (n+1) (k+1) S _ X.2 ↔
    ChartCircleProper l b c n k S P Y.old.2 ∧ Function.Injective Y.freshCircle
  constructor
  · intro hX
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ed he
      exact hX.1 a ed ((hret (.inl ⟨a,ed,0⟩)).symm.trans
        (he.trans (hret (.inl ⟨a,ed,1⟩))))
    · intro ed he
      exact hX.2 (StationaryTwoWalkSource.edgeEquiv p q (.inl ed))
        ((hold ed 0).symm.trans (he.trans (hold ed 1)))
    · intro u v he
      have hh : Y.freshCircle (gramCorePathNewCoordinateLabel π (0,u))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (0,v)) := he
      have hx := (hnew 0 u).symm.trans (hh.trans (hnew 0 v))
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hX.2 (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) hx)
      · exact False.elim (hX.2 (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) hx.symm)
      · rfl
  · rintro ⟨hO,hF⟩
    constructor
    · intro a ed he
      exact hO.1 a ed ((hret (.inl ⟨a,ed,0⟩)).trans
        (he.trans (hret (.inl ⟨a,ed,1⟩)).symm))
    · intro ed he
      obtain ⟨z,rfl⟩ := (StationaryTwoWalkSource.edgeEquiv p q).surjective ed
      cases z with
      | inl ed => exact hO.2 ed ((hold ed 0).trans (he.trans (hold ed 1).symm))
      | inr a =>
        have hh := hF ((hnew a 0).trans (he.trans (hnew a 1).symm))
        fin_cases a
        · change (0 : Fin 2)=1 at hh
          norm_num at hh
        · change π.symm 0=π.symm 1 at hh
          have h01 := π.symm.injective hh
          norm_num at h01

noncomputable def cleanProperDataEquiv :
    {Y : StationaryTwoWalkSource.CleanNumericalLabels
      (retainedDegree l b c) (retainedAttachment l b c)
      (retainedFactorCircle l b c) (retainedProjector l b c S) n k P d m //
      ChartCircleProper l b c n k S P Y.old.2 ∧ Function.Injective Y.freshCircle} ≃
      {O : ChartLabels l b c n k S P d m // ChartCircleProper l b c n k S P O.2} ×
        (Fin m × (Fin 2 ↪ Fin d)) where
  toFun Y := (⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun X := ⟨⟨X.1.val,X.2.1,X.2.2⟩,X.1.property,X.2.2.injective⟩
  left_inv Y := by
    apply Subtype.ext
    apply StationaryTwoWalkSource.CleanNumericalLabels.ext <;> rfl
  right_inv X := rfl

noncomputable def cleanChartLabelProductEquiv :
    {X : ChartLabels l b c (n+1) (k+1) S
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m //
      ChartCircleProper l b c (n+1) (k+1) S _ X.2} ≃
      {O : ChartLabels l b c n k S P d m // ChartCircleProper l b c n k S P O.2} ×
        (Fin m × (Fin 2 ↪ Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryTwoWalkSource.cleanNumericalLabelsEquiv
      (retainedDegree l b c) (retainedAttachment l b c)
      (retainedFactorCircle l b c) (retainedProjector l b c S) e f side π P hP)
    (clean_chartCircleProper_iff l b c S e f side π P hP)).trans
      (cleanProperDataEquiv l b c S P)

/-- The complete original numerical word is reconstructed in the inverse.
Both selected paths and the original projector sector S are unchanged. -/
noncomputable def cleanNumericLabelProductEquiv :
    NumericSectorLabels (rawInsert l b c hbc e f side π P) S d m ≃
      NumericSectorLabels (rawChart l b c hbc n k P) S d m ×
        (Fin m × (Fin 2 ↪ Fin d)) :=
  (numericSectorLabelsChartEquiv l b c hbc (n+1) (k+1) S
    (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m).trans
      ((cleanChartLabelProductEquiv l b c S e f side π P hP).trans
        (Equiv.prodCongr (numericSectorLabelsChartEquiv l b c hbc n k S P d m).symm
          (Equiv.refl _)))

noncomputable def cleanOldNumeric
    (Y : NumericSectorLabels (rawInsert l b c hbc e f side π P) S d m) :
    NumericSectorLabels (rawChart l b c hbc n k P) S d m :=
  (cleanNumericLabelProductEquiv l b c hbc S e f side π P hP Y).1
end Primitive

section EndpointGroups
variable (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)

private def retainedGroup : RetainedFactor l b c → Option (Fin j) :=
  Sum.elim (fun a => some a.1) (fun _ => none)
private def stationaryGroup (n k : ℕ) :
    StationaryTwoWalkSource.Factor (RetainedFactor l b c) n k → Option (Fin j) :=
  Sum.elim (retainedGroup l b c) (fun _ => none)

private theorem slotChart_group (aN aK : ℕ)
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) aN aK)) :
    schurEndpointGroup (setLengths l b c aN aK) (slotChart l b c hbc aN aK z).1=
      stationaryGroup l b c aN aK z.1 := by
  change schurEndpointGroup (setLengths l b c aN aK) (factorChart l b c hbc aN aK z.1)=_
  rcases z with ⟨a,v⟩
  cases a with
  | inr a => rcases a with ⟨ed,u⟩;cases ed <;> rfl
  | inl a =>
    cases a with
    | inl a => rfl
    | inr a =>
      rcases a with ⟨a,ed,u⟩
      have hab : a≠b := by
        intro h
        subst a
        have hh : ed.val < 0 := by
          simpa only [setLengths_left l b c hbc 0 0] using ed.isLt
        omega
      have hac : a≠c := by
        intro h
        subst a
        have hh : ed.val < 0 := by
          simpa only [setLengths_right] using ed.isLt
        omega
      change schurEndpointGroup _ ((Equiv.sumComm _ _)
        (MultiWalkSource.TwoWalk.factorForward l b c hbc aN aK (.inl (.inr ⟨a,ed,u⟩))))=none
      rw [MultiWalkSource.TwoWalk.factorForward,dite_eq_right hab,dite_eq_right hac]
      rfl

private theorem clean_group_old
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k)) :
    stationaryGroup l b c (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) (.inl z)).1=
      stationaryGroup l b c n k z.1 := by
  rw [StationaryTwoWalkSource.slotEquiv_old_factor]
  rcases z with ⟨a,v⟩
  cases a <;> rfl

/-- Every original H2 color and ordinal retains its actual mate's original
endpoint group. This is stronger than preservation of the crossing flag. -/
theorem clean_endpoint_mate_group (a : Fin j) (t v : Fin 2) :
    schurEndpointGroup (setLengths l b c (n+1) (k+1))
      ((rawInsert l b c hbc e f side π P).val
        (endpointSlot (setLengths l b c (n+1) (k+1)) a t v)).1=
      schurEndpointGroup (setLengths l b c n k)
        ((rawChart l b c hbc n k P).val (endpointSlot (setLengths l b c n k) a t v)).1 := by
  let z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) n k) :=
    ⟨.inl (.inl (a,t)),v⟩
  have he : StationaryTwoWalkSource.slotEquiv (retainedDegree l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) (.inl z)=
        (⟨.inl (.inl (a,t)),v⟩ :
          GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree l b c) (n+1) (k+1))) :=
    StationaryTwoWalkSource.slotEquiv_source (retainedDegree l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1))
      (Sum.inl (a,t) : RetainedFactor l b c) v
  change schurEndpointGroup _
    ((rawChart l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)).val
          (endpointSlot (setLengths l b c (n+1) (k+1)) a t v)).1=_
  rw [←slotChart_endpoint l b c hbc (n+1) (k+1) a t v,rawChart_mate]
  rw [←he,StationaryTwoWalkSource.rawInsert_old,
    slotChart_group,clean_group_old]
  rw [←slotChart_endpoint l b c hbc n k a t v,rawChart_mate,slotChart_group]

private theorem crosses_iff_endpoint_mates (L : Fin j → ℕ) (Q : SchurEndpointRawPairing L) :
    EverySchurEndpointGroupCrosses Q ↔
      ∀a : Fin j,∃t v : Fin 2,
        schurEndpointGroup L (Q.val (endpointSlot L a t v)).1 ≠ some a := by
  constructor
  · intro h a
    obtain ⟨⟨z,v⟩,hz,hout⟩ := h a
    cases z with
    | inl z => change (none : Option (Fin j))=some a at hz;cases hz
    | inr z =>
      rcases z with ⟨c,t⟩
      change some c=some a at hz
      have hc : c=a := Option.some.inj hz
      subst c
      exact ⟨t,v,hout⟩
  · intro h a
    obtain ⟨t,v,hout⟩ := h a
    exact ⟨endpointSlot L a t v,rfl,hout⟩

theorem clean_everyCross_iff :
    EverySchurEndpointGroupCrosses (rawInsert l b c hbc e f side π P) ↔
      EverySchurEndpointGroupCrosses (rawChart l b c hbc n k P) := by
  rw [crosses_iff_endpoint_mates,crosses_iff_endpoint_mates]
  simp_rw [clean_endpoint_mate_group]
end EndpointGroups

section NoLeading
variable (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)

/-- The strict generic selected-and-other-path theorem applies through the
literal native raw chart. No independent properness oracle is introduced. -/
theorem clean_allNoLeading_iff
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P) :
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLengths l b c (n+1) (k+1))
      (multiWalkRawEquiv (setLengths l b c (n+1) (k+1))
        (rawInsert l b c hbc e f side π P)) ↔
      MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLengths l b c n k)
        (multiWalkRawEquiv (setLengths l b c n k) (rawChart l b c hbc n k P)) := by
  change MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLengths l b c (n+1) (k+1))
    (multiWalkRawEquiv _ (rawChart l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P))) ↔ _
  rw [multiWalk_rawChart,multiWalk_rawChart]
  exact MultiWalkSource.TwoWalk.clean_allNoLeading_iff
    (endpointSourceDegree j) l b c hbc e f side π P hP

/-- Projection from the genuine upper numerical fiber produces the lower
witness used together with the two checked predicate equivalences. -/
theorem clean_lower_gates (S : Finset (Fin j))
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P)
    (Y : NumericSectorLabels (rawInsert l b c hbc e f side π P) S d m)
    (hCross : EverySchurEndpointGroupCrosses (rawInsert l b c hbc e f side π P))
    (hLeading : MultiWalkSource.AllNoLeading (endpointSourceDegree j)
      (setLengths l b c (n+1) (k+1))
      (multiWalkRawEquiv _ (rawInsert l b c hbc e f side π P))) :
    ∃_X0 : NumericSectorLabels (rawChart l b c hbc n k P) S d m,
      EverySchurEndpointGroupCrosses (rawChart l b c hbc n k P) ∧
        MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLengths l b c n k)
          (multiWalkRawEquiv _ (rawChart l b c hbc n k P)) := by
  exact ⟨cleanOldNumeric l b c hbc S e f side π P hP Y,
    (clean_everyCross_iff l b c hbc e f side π P).mp hCross,
    (clean_allNoLeading_iff l b c hbc e f side π P hP).mp hLeading⟩
end NoLeading

section OwnDeficit
variable (l : Fin j → ℕ) (b c : Fin j) (hbc : b≠c) (S : Finset (Fin j))
  (e : Fin n) (f : Fin k) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree l b c) n k)

noncomputable def cleanRowQuotientEquiv
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P) :
    Quotient (rowSetoid (rawInsert l b c hbc e f side π P)) ≃
      Quotient (rowSetoid (rawChart l b c hbc n k P)) ⊕ Fin 1 :=
  (rowQuotientChartEquiv l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)).symm.trans
      ((StationaryTwoWalkSource.rowQuotientEquiv
        (retainedDegree l b c) (retainedAttachment l b c) e f side π P hP).trans
          (Equiv.sumCongr (rowQuotientChartEquiv l b c hbc n k P) (Equiv.refl _)))

noncomputable def cleanCircleQuotientEquiv :
    Quotient (sectorCircleSetoid (rawInsert l b c hbc e f side π P) S) ≃
      Quotient (sectorCircleSetoid (rawChart l b c hbc n k P) S) ⊕ Fin 2 :=
  (circleQuotientChartEquiv l b c hbc (n+1) (k+1) S
    (StationaryTwoWalkSource.rawInsert (retainedDegree l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)).symm.trans
      ((StationaryTwoWalkSource.circleQuotientEquiv
        (retainedDegree l b c) (retainedFactorCircle l b c) (retainedProjector l b c S)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P).trans
          (Equiv.sumCongr (circleQuotientChartEquiv l b c hbc n k S P) (Equiv.refl _)))

theorem cleanRowClasses_card
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P) :
    Nat.card (Quotient (rowSetoid (rawInsert l b c hbc e f side π P)))=
      Nat.card (Quotient (rowSetoid (rawChart l b c hbc n k P)))+1 := by
  rw [Nat.card_congr (cleanRowQuotientEquiv l b c hbc e f side π P hP),Nat.card_sum,Nat.card_fin]

theorem cleanCircleClasses_card :
    Nat.card (Quotient (sectorCircleSetoid (rawInsert l b c hbc e f side π P) S))=
      Nat.card (Quotient (sectorCircleSetoid (rawChart l b c hbc n k P) S))+2 := by
  rw [Nat.card_congr (cleanCircleQuotientEquiv l b c hbc S e f side π P),Nat.card_sum,Nat.card_fin]

theorem clean_total_length (hbc : b≠c) :
    (∑a : Fin j,setLengths l b c (n+1) (k+1) a)=
      (∑a : Fin j,setLengths l b c n k a)+2 := by
  have hpoint (a : Fin j) :
      setLengths l b c (n+1) (k+1) a=setLengths l b c n k a+
        (if a=b then 1 else 0)+(if a=c then 1 else 0) := by
    by_cases hab : a=b
    · subst a
      simp only [setLengths_left l b c hbc,ite_true,ite_false,hbc]
    · by_cases hac : a=c
      · subst a
        simp only [setLengths_right,ite_true,ite_false,Ne.symm hbc]
      · simp only [setLengths_other l b c a (n+1) (k+1) hab hac,
          setLengths_other l b c a n k hab hac,ite_false,hab,hac,Nat.add_zero]
  calc
    _=∑a : Fin j,(setLengths l b c n k a+
        (if a=b then 1 else 0)+(if a=c then 1 else 0)) :=
      Finset.sum_congr rfl (fun a _ => hpoint a)
    _=_ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib];simp

/-- Exact OWN sector deficit equality; no loop, centering, label-palette,
nonempty-fiber or PT-slack hypothesis is used in the class arithmetic. -/
theorem clean_endpointSectorTraceDeficit
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree l b c) e f side P) :
    endpointSectorTraceDeficit (rawInsert l b c hbc e f side π P) S=
      endpointSectorTraceDeficit (rawChart l b c hbc n k P) S := by
  have hR := cleanRowClasses_card l b c hbc e f side π P hP
  have hC := cleanCircleClasses_card l b c hbc S e f side π P
  have hL := clean_total_length (n:=n) (k:=k) l b c hbc
  unfold endpointSectorTraceDeficit
  rw [hR,hC,hL]
  push_cast
  omega
end OwnDeficit
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointDistinct
