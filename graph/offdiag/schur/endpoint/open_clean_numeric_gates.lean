import graph.offdiag.schur.endpoint.singleton
import graph.stationary.open_clean_row_fibers
import graph.stationary.open_clean_no_leading_iff
import graph.multi.walk.open.clean_extrema
import graph.multi.walk.open.other_no_leading
import graph.offdiag.schur.endpoint.sector_dimension_mass
import Mathlib.Data.Fintype.CardEmbedding

/-! Actual one-walk OPEN clean insertion in the native H2 endpoint
family. All proper labels, endpoint groups, active projector joins, and
own sector deficit are transported through the genuine stationary chart.
No framed source injection, numerical independence, or terminal gate is
supplied as a premise. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointOpen
open InitialWrapHermite
open EndpointSelected
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other openCleanSelectedOriginalEdge)
variable {j n d m : ℕ}

noncomputable def rawInsert (l : Fin j → ℕ) (b : Fin j)
    (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) :
    SchurEndpointRawPairing (setLength l b (n+2)) :=
  EndpointInterior.rawChart l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert
      (EndpointInterior.retainedDegree l b) B.layout B.side π P)

section Primitive
variable (l : Fin j → ℕ) (b : Fin j) (S : Finset (Fin j))
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (EndpointInterior.retainedDegree l b) B P)

/-- This is the native proper-pair restriction of the full numerical
split, with the ACTUAL U_S and no source-injectivity fields. -/
theorem clean_chartCircleProper_iff
    (X : ChartLabels l b (n+2) S
      (StationaryGramSource.OpenClean.cleanRawInsert
        (EndpointInterior.retainedDegree l b) B.layout B.side π P) d m) :
    ChartCircleProper l b (n+2) S _ X.2 ↔
      ChartCircleProper l b n S P
        (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv
          (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
          (retainedFactorCircle l b) (retainedProjector l b S) B π P hP X).old.2 ∧
      Function.Injective
        (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv
          (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
          (retainedFactorCircle l b) (retainedProjector l b S) B π P hP X).freshCircle := by
  let Y := StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv
    (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
    (retainedFactorCircle l b) (retainedProjector l b S) B π P hP X
  have hret (c : RetainedCircle l b) :
      Y.old.2 (Quotient.mk _ (.inl c))=X.2 (Quotient.mk _ (.inl c)) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S) B π P hP X (.inl c)
  have hold (e : Fin n) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (e,u)))=
        X.2 (Quotient.mk _ (.inr (FiniteOpenDoubleGap.edgeEquiv B.layout (.inl e),u))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S) B π P hP X (.inr (e,u))
  have hnew (a u : Fin 2) :
      Y.freshCircle (gramCorePathNewCoordinateLabel π (a,u))=
        X.2 (Quotient.mk _ (.inr (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr a),u))) :=
    StationaryGramSource.OpenClean.cleanLabels_new_circle
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S) B π P hP X a u
  change ChartCircleProper l b (n+2) S _ X.2 ↔
    ChartCircleProper l b n S P Y.old.2 ∧ Function.Injective Y.freshCircle
  constructor
  · intro hX
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro c e he
      exact hX.1 c e ((hret (.inl ⟨c,e,0⟩)).symm.trans
        (he.trans (hret (.inl ⟨c,e,1⟩))))
    · intro e he
      exact hX.2 (FiniteOpenDoubleGap.edgeEquiv B.layout (.inl e))
        ((hold e 0).symm.trans (he.trans (hold e 1)))
    · intro u v he
      have hh : Y.freshCircle (gramCorePathNewCoordinateLabel π (0,u))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (0,v)) := he
      have hx := (hnew 0 u).symm.trans (hh.trans (hnew 0 v))
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hX.2 (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr 0)) hx)
      · exact False.elim (hX.2 (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr 0)) hx.symm)
      · rfl
  · rintro ⟨hO,hF⟩
    constructor
    · intro c e he
      exact hO.1 c e ((hret (.inl ⟨c,e,0⟩)).trans
        (he.trans (hret (.inl ⟨c,e,1⟩)).symm))
    · intro e he
      obtain ⟨z,rfl⟩ := (FiniteOpenDoubleGap.edgeEquiv B.layout).surjective e
      cases z with
      | inl e => exact hO.2 e ((hold e 0).trans (he.trans (hold e 1).symm))
      | inr a =>
        have hh := hF ((hnew a 0).trans (he.trans (hnew a 1).symm))
        fin_cases a
        · change (0 : Fin 2)=1 at hh
          norm_num at hh
        · change π.symm 0=π.symm 1 at hh
          have h01 := π.symm.injective hh
          norm_num at h01

noncomputable def cleanProperDataEquiv :
    {Y : StationaryGramSource.OpenClean.CleanNumericalLabels
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S) n P d m //
      ChartCircleProper l b n S P Y.old.2 ∧ Function.Injective Y.freshCircle} ≃
      {O : ChartLabels l b n S P d m // ChartCircleProper l b n S P O.2} ×
        (Fin m × (Fin 2 ↪ Fin d)) where
  toFun Y := (⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun X := ⟨⟨X.1.val,X.2.1,X.2.2⟩,X.1.property,X.2.2.injective⟩
  left_inv Y := by
    apply Subtype.ext
    apply StationaryGramSource.OpenClean.CleanNumericalLabels.ext <;> rfl
  right_inv X := rfl

noncomputable def cleanChartLabelProductEquiv :
    {X : ChartLabels l b (n+2) S
      (StationaryGramSource.OpenClean.cleanRawInsert
        (EndpointInterior.retainedDegree l b) B.layout B.side π P) d m //
      ChartCircleProper l b (n+2) S _ X.2} ≃
      {O : ChartLabels l b n S P d m // ChartCircleProper l b n S P O.2} ×
        (Fin m × (Fin 2 ↪ Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S) B π P hP)
    (clean_chartCircleProper_iff l b S B π P hP)).trans
      (cleanProperDataEquiv l b S P)

/-- Genuine complete native label fiber, including its full inverse.
Fresh colors may coincide with any unrelated retained color. -/
noncomputable def cleanNumericLabelProductEquiv :
    NumericSectorLabels (rawInsert l b B π P) S d m ≃
      NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m ×
        (Fin m × (Fin 2 ↪ Fin d)) :=
  (numericSectorLabelsChartEquiv l b (n+2) S
    (StationaryGramSource.OpenClean.cleanRawInsert
      (EndpointInterior.retainedDegree l b) B.layout B.side π P) d m).trans
      ((cleanChartLabelProductEquiv l b S B π P hP).trans
        (Equiv.prodCongr (numericSectorLabelsChartEquiv l b n S P d m).symm (Equiv.refl _)))

/-- A surviving upper numerical fiber always provides an actual lower
witness. This direction requires NO nonemptiness of the color alphabets. -/
noncomputable def cleanOldNumeric
    (Y : NumericSectorLabels (rawInsert l b B π P) S d m) :
    NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m :=
  (cleanNumericLabelProductEquiv l b S B π P hP Y).1

end Primitive

section EndpointGroups
variable (l : Fin j → ℕ) (b : Fin j)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)

private theorem clean_group_old
    (z : GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) n)) :
    EndpointInterior.stationaryGroup l b (n+2)
      (StationaryGramSource.OpenClean.cleanSlotEquiv
        (EndpointInterior.retainedDegree l b) B.layout (.inl z)).1=
      EndpointInterior.stationaryGroup l b n z.1 := by
  rw [StationaryGramSource.OpenClean.cleanSlotEquiv_old_factor]
  rcases z with ⟨f,v⟩
  cases f <;> rfl

/-- Every original H2 ordinal keeps the actual mate's original group,
not merely an aggregate crossing flag. -/
theorem clean_endpoint_mate_group (a : Fin j) (t v : Fin 2) :
    schurEndpointGroup (setLength l b (n+2))
      ((rawInsert l b B π P).val (endpointSlot (setLength l b (n+2)) a t v)).1=
      schurEndpointGroup (setLength l b n)
        ((EndpointInterior.rawChart l b n P).val (endpointSlot (setLength l b n) a t v)).1 := by
  let z : GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) n) :=
    ⟨.inl (.inl (a,t)),v⟩
  have he : StationaryGramSource.OpenClean.cleanSlotEquiv
      (EndpointInterior.retainedDegree l b) B.layout (.inl z)=
        (⟨.inl (.inl (a,t)),v⟩ :
          GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) (n+2))) :=
    StationaryGramSource.OpenClean.cleanSlotEquiv_source
      (EndpointInterior.retainedDegree l b) B.layout (Sum.inl (a,t) : EndpointInterior.Retained l b) v
  change schurEndpointGroup _
    ((EndpointInterior.rawChart l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert
        (EndpointInterior.retainedDegree l b) B.layout B.side π P)).val
          (endpointSlot (setLength l b (n+2)) a t v)).1=_
  rw [←EndpointInterior.slotChart_endpoint l b (n+2) a t v,EndpointInterior.rawChart_mate]
  rw [←he,StationaryGramSource.OpenClean.cleanRawInsert_old,
    EndpointInterior.slotChart_group,clean_group_old]
  rw [←EndpointInterior.slotChart_endpoint l b n a t v,
    EndpointInterior.rawChart_mate,EndpointInterior.slotChart_group]

private theorem crosses_iff_endpoint_mates (L : Fin j → ℕ) (Q : SchurEndpointRawPairing L) :
    EverySchurEndpointGroupCrosses Q ↔
      ∀a : Fin j,∃t v : Fin 2,
        schurEndpointGroup L (Q.val (endpointSlot L a t v)).1 ≠ some a := by
  constructor
  · intro h a
    obtain ⟨⟨f,v⟩,hf,hout⟩ := h a
    cases f with
    | inl f => change (none : Option (Fin j))=some a at hf;cases hf
    | inr f =>
      rcases f with ⟨c,t⟩
      change some c=some a at hf
      have hc : c=a := Option.some.inj hf
      subst c
      exact ⟨t,v,hout⟩
  · intro h a
    obtain ⟨t,v,hout⟩ := h a
    exact ⟨endpointSlot L a t v,rfl,hout⟩

theorem clean_everyCross_iff :
    EverySchurEndpointGroupCrosses (rawInsert l b B π P) ↔
      EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b n P) := by
  rw [crosses_iff_endpoint_mates,crosses_iff_endpoint_mates]
  simp_rw [clean_endpoint_mate_group]
end EndpointGroups

section NoLeading
variable (l : Fin j → ℕ) (b : Fin j) (S : Finset (Fin j))
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)

/-- The true State rows and selected clean anchor derive the excluded
empty-cap condition. It is not supplied as a desired classifier. -/
theorem clean_gaps_ne
  (hP : StationaryGramSource.OpenClean.CrossMates (EndpointInterior.retainedDegree l b) B P)
  (hrows : MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
    (setLength l b n) (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P))
  (a : MultiWalkSource.CleanEdge (endpointSourceDegree j) (setLength l b n)
    (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P))
  (ha : a.val=openCleanSelectedOriginalEdge l b B 0) : B.layout.leftGap≠B.layout.rightGap :=
  MultiWalkSource.OpenClean.clean_distinct_gaps_of_noSingleton
    (endpointSourceDegree j) (endpointSourceAttachment j) l b B P hP hrows a ha

theorem clean_selected_noLeadingWalk_iff
  (hP : StationaryGramSource.OpenClean.CrossMates (EndpointInterior.retainedDegree l b) B P)
  (hrows : MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
    (setLength l b n) (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P))
  (a : MultiWalkSource.CleanEdge (endpointSourceDegree j) (setLength l b n)
    (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P))
  (ha : a.val=openCleanSelectedOriginalEdge l b B 0)
  (X : NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m)
  (Y : NumericSectorLabels (rawInsert l b B π P) S d m) :
    MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b (n+2))
      (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+2)
        (StationaryGramSource.OpenClean.cleanRawInsert
          (EndpointInterior.retainedDegree l b) B.layout B.side π P)) b ↔
      MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n)
        (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P) b := by
  let Q := StationaryGramSource.OpenClean.cleanRawInsert
    (EndpointInterior.retainedDegree l b) B.layout B.side π P
  let fc := retainedFactorCircle l b
  let U := retainedProjector l b S
  have hp := gramProper_of_numericSectorLabels l b n S P X
  have hp' := gramProper_of_numericSectorLabels l b (n+2) S Q Y
  have hg := clean_gaps_ne l b B P hP hrows a ha
  exact (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff
    (endpointSourceDegree j) l b (n+2) Q).trans
      ((StationaryGramSource.IntrinsicLeading.noLeading_iff
        (EndpointInterior.retainedDegree l b) fc U Q hp').trans
        ((StationaryGramSource.OpenClean.Interval.noLeading_cleanRawInsert_iff
          (EndpointInterior.retainedDegree l b) fc U B π P hP hp hp' hg).trans
          ((StationaryGramSource.IntrinsicLeading.noLeading_iff
            (EndpointInterior.retainedDegree l b) fc U P hp).symm.trans
            (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff
              (endpointSourceDegree j) l b n P).symm)))

/-- ALL original paths, using the checked selected iff and literal
other-path slot transport. Both properness proofs are genuine witnesses. -/
theorem clean_allNoLeading_iff
  (hP : StationaryGramSource.OpenClean.CrossMates (EndpointInterior.retainedDegree l b) B P)
  (hrows : MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
    (setLength l b n) (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P))
  (a : MultiWalkSource.CleanEdge (endpointSourceDegree j) (setLength l b n)
    (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P))
  (ha : a.val=openCleanSelectedOriginalEdge l b B 0)
  (X : NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m)
  (Y : NumericSectorLabels (rawInsert l b B π P) S d m) :
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b (n+2))
      (multiWalkRawEquiv (setLength l b (n+2)) (rawInsert l b B π P)) ↔
      MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b n)
        (multiWalkRawEquiv (setLength l b n) (EndpointInterior.rawChart l b n P)) := by
  change MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b (n+2))
    (multiWalkRawEquiv _ (EndpointInterior.rawChart l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert
        (EndpointInterior.retainedDegree l b) B.layout B.side π P))) ↔ _
  rw [EndpointInterior.multiWalk_rawChart,EndpointInterior.multiWalk_rawChart]
  have heach (c : Fin j) :
      MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b (n+2))
        (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+2)
          (StationaryGramSource.OpenClean.cleanRawInsert
            (EndpointInterior.retainedDegree l b) B.layout B.side π P)) c ↔
        MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n)
          (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P) c := by
    by_cases hc : c=b
    · subst c
      exact clean_selected_noLeadingWalk_iff l b S B π P hP hrows a ha X Y
    · let E0 := MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n
      let E1 := MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+2)
      have hother := MultiWalkSource.OpenClean.clean_other_noLeadingWalk_iff
        (endpointSourceDegree j) l b c hc B.layout B.side π (E0 P)
      have hraw : MultiWalkSource.OpenClean.rawInsert (endpointSourceDegree j)
          l b B.layout B.side π (E0 P)=E1
            (StationaryGramSource.OpenClean.cleanRawInsert
              (EndpointInterior.retainedDegree l b) B.layout B.side π P) := by
        change E1 (StationaryGramSource.OpenClean.cleanRawInsert
          (EndpointInterior.retainedDegree l b) B.layout B.side π (E0.symm (E0 P)))=_
        exact congrArg (fun R => E1 (StationaryGramSource.OpenClean.cleanRawInsert
          (EndpointInterior.retainedDegree l b) B.layout B.side π R)) (E0.symm_apply_apply P)
      exact (congrArg (fun R => MultiWalkSource.NoLeadingWalk (endpointSourceDegree j)
        (setLength l b (n+2)) R c) hraw) ▸ hother
  constructor
  · intro h c
    exact (heach c).mp (h c)
  · intro h c
    exact (heach c).mpr (h c)

/-- A genuine surviving upper term supplies all three LOWER gates.
The numerical witness is the actual product projection, not an assumed
lower eligibility certificate. Lower State.rows/anchor remain explicit. -/
theorem clean_lower_gates
  (hP : StationaryGramSource.OpenClean.CrossMates (EndpointInterior.retainedDegree l b) B P)
  (hrows : MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
    (setLength l b n) (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P))
  (a : MultiWalkSource.CleanEdge (endpointSourceDegree j) (setLength l b n)
    (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P))
  (ha : a.val=openCleanSelectedOriginalEdge l b B 0)
  (Y : NumericSectorLabels (rawInsert l b B π P) S d m)
    (hCross : EverySchurEndpointGroupCrosses (rawInsert l b B π P))
    (hLeading : MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b (n+2))
      (multiWalkRawEquiv (setLength l b (n+2)) (rawInsert l b B π P))) :
    ∃_X0 : NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m,
      EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b n P) ∧
        MultiWalkSource.AllNoLeading (endpointSourceDegree j) (setLength l b n)
          (multiWalkRawEquiv (setLength l b n) (EndpointInterior.rawChart l b n P)) := by
  let X0 := cleanOldNumeric l b S B π P hP Y
  exact ⟨X0,(clean_everyCross_iff l b B π P).mp hCross,
    (clean_allNoLeading_iff l b S B π P hP hrows a ha X0 Y).mp hLeading⟩
end NoLeading

section OwnDeficit
variable (l : Fin j → ℕ) (b : Fin j) (S : Finset (Fin j))
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (EndpointInterior.retainedDegree l b) B P)

/-- This is the actual native row quotient, not an assumed class count. -/
noncomputable def cleanRowQuotientEquiv :
    Quotient (rowSetoid (rawInsert l b B π P)) ≃
      Quotient (rowSetoid (EndpointInterior.rawChart l b n P)) ⊕ Fin 1 :=
  (rowQuotientChartEquiv l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert
      (EndpointInterior.retainedDegree l b) B.layout B.side π P)).symm.trans
      ((StationaryGramSource.OpenClean.rowQuotientEquiv
        (EndpointInterior.retainedDegree l b) (retainedAttachment l b) B π P hP).trans
          (Equiv.sumCongr (rowQuotientChartEquiv l b n P) (Equiv.refl _)))

/-- Full actual joined-circle quotient, with every U_S generator. -/
noncomputable def cleanCircleQuotientEquiv :
    Quotient (sectorCircleSetoid (rawInsert l b B π P) S) ≃
      Quotient (sectorCircleSetoid (EndpointInterior.rawChart l b n P) S) ⊕ Fin 2 :=
  (circleQuotientChartEquiv l b (n+2) S
    (StationaryGramSource.OpenClean.cleanRawInsert
      (EndpointInterior.retainedDegree l b) B.layout B.side π P)).symm.trans
      ((StationaryGramSource.OpenClean.circleQuotientEquiv
        (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
        (retainedProjector l b S) B.layout B.side π P).trans
          (Equiv.sumCongr (circleQuotientChartEquiv l b n S P) (Equiv.refl _)))

theorem cleanRowClasses_card
    (hP : StationaryGramSource.OpenClean.CrossMates
      (EndpointInterior.retainedDegree l b) B P) :
    Nat.card (Quotient (rowSetoid (rawInsert l b B π P)))=
      Nat.card (Quotient (rowSetoid (EndpointInterior.rawChart l b n P)))+1 := by
  rw [Nat.card_congr (cleanRowQuotientEquiv l b B π P hP),Nat.card_sum,Nat.card_fin]

theorem cleanCircleClasses_card :
    Nat.card (Quotient (sectorCircleSetoid (rawInsert l b B π P) S))=
      Nat.card (Quotient (sectorCircleSetoid (EndpointInterior.rawChart l b n P) S))+2 := by
  rw [Nat.card_congr (cleanCircleQuotientEquiv l b S B π P),Nat.card_sum,Nat.card_fin]

theorem clean_total_length :
    (∑c : Fin j,setLength l b (n+2) c)=(∑c : Fin j,setLength l b n c)+2 := by
  have hpoint (c : Fin j) :
      setLength l b (n+2) c=setLength l b n c+(if c=b then 2 else 0) := by
    by_cases hc : c=b
    · subst c
      simp only [setLength_same,ite_true]
    · simp only [setLength_other l b c (n+2) hc,setLength_other l b c n hc,ite_eq_right hc,Nat.add_zero]
  calc
    _=∑c : Fin j,(setLength l b n c+(if c=b then 2 else 0)) :=
      Finset.sum_congr rfl (fun c _ => hpoint c)
    _=_ := by rw [Finset.sum_add_distrib];simp

/-- OWN actual sector deficit is unchanged by the true clean unit.
Neither numerical eligibility nor a PT-slack invariance is assumed. -/
theorem clean_endpointSectorTraceDeficit
    (hP : StationaryGramSource.OpenClean.CrossMates
      (EndpointInterior.retainedDegree l b) B P) :
    endpointSectorTraceDeficit (rawInsert l b B π P) S=
      endpointSectorTraceDeficit (EndpointInterior.rawChart l b n P) S := by
  have hR := cleanRowClasses_card l b B π P hP
  have hC := cleanCircleClasses_card l b S B π P
  have hL := clean_total_length (n:=n) l b
  unfold endpointSectorTraceDeficit
  rw [hR,hC,hL]
  push_cast
  omega
end OwnDeficit
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointOpen
