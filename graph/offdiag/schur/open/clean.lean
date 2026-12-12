import graph.stationary.open_clean
import graph.stationary.open_clean_row_fibers
import graph.offdiag.schur.stationary.source
import Mathlib.Data.Fintype.CardEmbedding
import graph.offdiag.schur.two.walk

/-!
# Clean

This module collects the following parts, each in its own section:

- `clean_kernels`: Actual coupled Schur specialization of the genuine OPEN clean unit. Both terminal gaps are included. Eligibility is literal old endpoint cross-mates, and both generated kernels are consequences of the
- `clean_label_product`: Full admissible numerical labels of the actual open clean primitive: old admissible labels, one independent sample, and one independent ordered unequal coordinate pair. Original source/output labels r
- `clean_no_return`: Full original Schur no-return transport for an OPEN same-copy clean insertion. Every source slot remains quantified; selected old endpoints may share a physical row.
-/

/-! ## `clean_kernels` -/

section

/-! Actual coupled Schur specialization of the genuine OPEN clean unit.
Both terminal gaps are included. Eligibility is literal old endpoint
cross-mates, and both generated kernels are consequences of the actual
original raw constructor. No old intrinsic clean status is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanSlotEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n)⊕GramWickSlot 2≃
      GlobalSlots (sectorDegree τ (setLength l b (n+2)) s) :=
  (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ l s b) L).trans
    (slotEquiv τ l s b (n+2))

noncomputable def openCleanRaw (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    RawPairing τ (setLength l b (n+2)) s :=
  rawPairingEquiv τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) L side π P)

omit [Fintype I] in
theorem openCleanRaw_old (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n)) :
    (openCleanRaw τ l s b L side π P).val (openCleanSlotEquiv τ l s b L (.inl z))=
      openCleanSlotEquiv τ l s b L (.inl (P.val z)) := by
  exact (rawPairingEquiv_mate τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) L side π P)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ l s b) L (.inl z))).trans
      (congrArg (slotEquiv τ l s b (n+2))
        (StationaryGramSource.OpenClean.cleanRawInsert_old (retainedDegree τ l s b) L side π P z))

omit [Fintype I] in
theorem openCleanRaw_new (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) (z : GramWickSlot 2) :
    (openCleanRaw τ l s b L side π P).val (openCleanSlotEquiv τ l s b L (.inr z))=
      openCleanSlotEquiv τ l s b L (.inr ((gramCorePathNewRawPairing side π).val z)) := by
  exact (rawPairingEquiv_mate τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) L side π P)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ l s b) L (.inr z))).trans
      (congrArg (slotEquiv τ l s b (n+2))
        (StationaryGramSource.OpenClean.cleanRawInsert_new (retainedDegree τ l s b) L side π P z))

omit [Fintype I] in
theorem openCleanRaw_data_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) :
    Function.Injective (fun X : Equiv.Perm (Fin 2)×
        StationaryGramSource.RawPairing (retainedDegree τ l s b) n=>
      openCleanRaw τ l s b L side X.1 X.2) := by
  intro X Y h
  apply StationaryGramSource.OpenClean.cleanRawInsert_data_injective (retainedDegree τ l s b) L side
  exact (rawPairingEquiv τ l s b (n+2)).injective h

noncomputable def openCleanCircleQuotientEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Quotient (circleSetoid τ (setLength l b (n+2)) s (openCleanRaw τ l s b L side π P))≃
      Quotient (circleSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P))⊕Fin 2 :=
  (circleQuotientEquiv τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) L side π P)).symm.trans
      ((StationaryGramSource.OpenClean.circleQuotientEquiv (retainedDegree τ l s b)
        (retainedFactorCircle τ l b) ⊥ L side π P).trans
          (Equiv.sumCongr (circleQuotientEquiv τ l s b n P) (Equiv.refl _)))

noncomputable def openCleanRowQuotientEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P) :
    Quotient (rowSetoid τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P))≃
      Quotient (rowSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P))⊕Fin 1 :=
  (rowQuotientEquiv τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) B.layout B.side π P)).symm.trans
      ((StationaryGramSource.OpenClean.rowQuotientEquiv (retainedDegree τ l s b)
        (retainedAttachment τ l b) B π P hP).trans
          (Equiv.sumCongr (rowQuotientEquiv τ l s b n P) (Equiv.refl _)))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_label_product` -/

section

/-! Full admissible numerical labels of the actual open clean primitive:
old admissible labels, one independent sample, and one independent ordered
unequal coordinate pair. Original source/output labels retain their actual
values, including arbitrary coincidences outside the prescribed conflicts. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n d m : ℕ}
section Labels
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)

include hP in
omit [Fintype I] in
theorem openClean_chartAdmissible_iff
    (X : StationaryGramSource.NumericalLabels (retainedDegree τ l s b) (retainedAttachment τ l b)
      (retainedFactorCircle τ l b) ⊥ (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) B.layout B.side π P) d m) :
    ChartAdmissible τ l s b (n+2) _ X ↔
      ChartAdmissible τ l s b n P
        (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ l s b)
          (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ B π P hP X).old ∧
      Function.Injective
        (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ l s b)
          (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ B π P hP X).freshCircle := by
  let Y:=StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ l s b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ B π P hP X
  have hrow (c : I) (q : Fin (τ c).squares) :
      Y.old.1 (Quotient.mk _ (.inl (.inl ⟨c,q⟩)))=
        X.1 (Quotient.mk _ (.inl (.inl ⟨c,q⟩))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_row _ _ _ _ B π P hP X (.inl (.inl ⟨c,q⟩))
  have hsource (c : I) (q : Fin ((τ c).interior+2)) :
      Y.old.2 (Quotient.mk _ (.inl (.inl ⟨c,q⟩)))=
        X.2 (Quotient.mk _ (.inl (.inl ⟨c,q⟩))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle _ _ _ _ B π P hP X (.inl (.inl ⟨c,q⟩))
  have hother (c : {c : I // c≠b}) (e : Fin (l c.val)) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inl (.inr (.inl ⟨c,(e,u)⟩))))=
        X.2 (Quotient.mk _ (.inl (.inr (.inl ⟨c,(e,u)⟩)))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle _ _ _ _ B π P hP X
      (.inl (.inr (.inl ⟨c,(e,u)⟩)))
  have hold (e : Fin n) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (e,u)))=
        X.2 (Quotient.mk _ (.inr (FiniteOpenDoubleGap.edgeEquiv B.layout (.inl e),u))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle _ _ _ _ B π P hP X (.inr (e,u))
  have hnew (j u : Fin 2) :
      Y.freshCircle (gramCorePathNewCoordinateLabel π (j,u))=
        X.2 (Quotient.mk _ (.inr (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr j),u))) :=
    StationaryGramSource.OpenClean.cleanLabels_new_circle _ _ _ _ B π P hP X j u
  constructor
  · intro hX
    constructor
    · constructor
      · intro c q r h
        apply hX.sourceRow_injective c
        change Y.old.1 (Quotient.mk _ (.inl (.inl ⟨c,q⟩))) =
          Y.old.1 (Quotient.mk _ (.inl (.inl ⟨c,r⟩))) at h
        rw [hrow,hrow] at h
        exact h
      · intro c q r h
        apply hX.sourceCircle_injective c
        change Y.old.2 (Quotient.mk _ (.inl (.inl ⟨c,q⟩))) =
          Y.old.2 (Quotient.mk _ (.inl (.inl ⟨c,r⟩))) at h
        rw [hsource,hsource] at h
        exact h
      · intro c e h
        apply hX.otherGram_distinct c e
        rw [hother,hother] at h
        exact h
      · intro e h
        apply hX.selectedGram_distinct (FiniteOpenDoubleGap.edgeEquiv B.layout (.inl e))
        rw [hold,hold] at h
        exact h
    · intro u v h
      have h' : Y.freshCircle (gramCorePathNewCoordinateLabel π (0,u))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (0,v)) := h
      rw [hnew,hnew] at h'
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hX.selectedGram_distinct (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr 0)) h')
      · exact False.elim (hX.selectedGram_distinct (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr 0)) h'.symm)
      · rfl
  · rintro ⟨hY,hfresh⟩
    constructor
    · intro c q r h
      apply hY.sourceRow_injective c
      change Y.old.1 (Quotient.mk _ (.inl (.inl ⟨c,q⟩))) =
        Y.old.1 (Quotient.mk _ (.inl (.inl ⟨c,r⟩)))
      rw [hrow,hrow]
      exact h
    · intro c q r h
      apply hY.sourceCircle_injective c
      change Y.old.2 (Quotient.mk _ (.inl (.inl ⟨c,q⟩))) =
        Y.old.2 (Quotient.mk _ (.inl (.inl ⟨c,r⟩)))
      rw [hsource,hsource]
      exact h
    · intro c e h
      apply hY.otherGram_distinct c e
      rw [hother,hother]
      exact h
    · intro e h
      obtain ⟨z,rfl⟩:=(FiniteOpenDoubleGap.edgeEquiv B.layout).surjective e
      cases z with
      | inl e=>
        apply hY.selectedGram_distinct e
        rw [hold,hold]
        exact h
      | inr j=>
        have hh:=hfresh (show Y.freshCircle (gramCorePathNewCoordinateLabel π (j,0))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (j,1)) by rw [hnew,hnew];exact h)
        fin_cases j
        · change (0 : Fin 2)=1 at hh
          norm_num at hh
        · change π.symm 0=π.symm 1 at hh
          have h01:=π.symm.injective hh
          norm_num at h01

noncomputable def openCleanAdmissibleDataEquiv :
    {Y : StationaryGramSource.OpenClean.CleanNumericalLabels (retainedDegree τ l s b)
        (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ n P d m //
      ChartAdmissible τ l s b n P Y.old ∧ Function.Injective Y.freshCircle}≃
      {O : StationaryGramSource.NumericalLabels (retainedDegree τ l s b) (retainedAttachment τ l b)
        (retainedFactorCircle τ l b) ⊥ n P d m // ChartAdmissible τ l s b n P O}×
        (Fin m×(Fin 2↪Fin d)) where
  toFun Y:=(⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun X:=⟨⟨X.1.val,X.2.1,X.2.2⟩,X.1.property,X.2.2.injective⟩
  left_inv Y:=by
    apply Subtype.ext
    apply StationaryGramSource.OpenClean.CleanNumericalLabels.ext <;> rfl
  right_inv X:=rfl

noncomputable def openCleanChartLabelProductEquiv :
    {X : StationaryGramSource.NumericalLabels (retainedDegree τ l s b) (retainedAttachment τ l b)
      (retainedFactorCircle τ l b) ⊥ (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) B.layout B.side π P) d m //
        ChartAdmissible τ l s b (n+2) _ X}≃
      {O : StationaryGramSource.NumericalLabels (retainedDegree τ l s b) (retainedAttachment τ l b)
        (retainedFactorCircle τ l b) ⊥ n P d m // ChartAdmissible τ l s b n P O}×
        (Fin m×(Fin 2↪Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ l s b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ B π P hP)
    (openClean_chartAdmissible_iff τ l s b B π P hP)).trans
      (openCleanAdmissibleDataEquiv τ l s b P)

noncomputable def openCleanGeneratedLabelProductEquiv :
    GeneratedLabels τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P) d m≃
      GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×
        (Fin m×(Fin 2↪Fin d)) :=
  (generatedLabelsChartEquiv τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) B.layout B.side π P)).trans
      ((openCleanChartLabelProductEquiv τ l s b B π P hP).trans
        (Equiv.prodCongr (generatedLabelsChartEquiv τ l s b n P).symm (Equiv.refl _)))

omit [Fintype I] in
theorem openCleanGeneratedLabels_output_circle
    (X : GeneratedLabels τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P) d m)
    (c : I) :
    (openCleanGeneratedLabelProductEquiv τ l s b B π P hP X).1.circle
      (Quotient.mk _ (.inr (.inr c)))=X.circle (Quotient.mk _ (.inr (.inr c))) := by
  exact StationaryGramSource.OpenClean.cleanLabels_old_circle (retainedDegree τ l s b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ B π P hP
    (numericalLabelsEquiv τ l s b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) B.layout B.side π P)
      (X.row,X.circle)) (.inl (.inr (.inr c)))

end Labels
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_no_return` -/

section

/-! Full original Schur no-return transport for an OPEN same-copy clean
insertion. Every source slot remains quantified; selected old endpoints
may share a physical row. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanPhysicalRowEquiv (τ : I→ FramedShape) (l : I→ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) :
    Row τ (setLength l b n)⊕Fin 2≃Row τ (setLength l b (n+2)):=
  (Equiv.sumCongr (rowEquiv τ l b n).symm (Equiv.refl _)).trans
    ((StationaryGramSource.OpenClean.rowEquiv B).trans (rowEquiv τ l b (n+2)))

noncomputable def openCleanOldRowMap (τ : I→ FramedShape) (l : I→ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (v : Row τ (setLength l b n)) :
    Row τ (setLength l b (n+2)):=openCleanPhysicalRowEquiv τ l b B (.inl v)
noncomputable def openCleanFreshRow (τ : I→ FramedShape) (l : I→ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (j : Fin 2) :
    Row τ (setLength l b (n+2)):=openCleanPhysicalRowEquiv τ l b B (.inr j)

omit [Fintype I] in
theorem openClean_noReturnAt_chart (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (N : ℕ) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) N)
    (v : StationaryGramSource.PhysicalRow (RetainedRow τ l b) N) :
    RowSlotSubstitution.NoReturnAt
      (fun z : GlobalSlots (sectorDegree τ (setLength l b N) s)=>factorRow τ (setLength l b N) z.1)
      (rawPairingEquiv τ l s b N P).val (rowEquiv τ l b N v)↔
      RowSlotSubstitution.NoReturnAt
        (fun z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N)=>
          StationaryGramSource.factorRow (retainedAttachment τ l b) N z.1) P.val v:=
  RowSlotSubstitution.noReturnAt_equiv P.val (rawPairingEquiv τ l s b N P).val
    (slotEquiv τ l s b N) (rowEquiv τ l b N).toEmbedding _ _
    (rawPairingEquiv_mate τ l s b N P)
    (fun z=>(slotRow_chart τ l s b N z).symm) v

section Insertion
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "Q₀" => StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) B.layout B.side π P
local notation "Q" => openCleanRaw τ l s b B.layout B.side π P
include hP

omit [Fintype I] in
theorem openClean_noReturn_old_iff (v : Row τ low) :
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (sectorDegree τ up s)=>factorRow τ up z.1)
      (Q).val (openCleanOldRowMap τ l b B v)↔
      RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (sectorDegree τ low s)=>factorRow τ low z.1)
        (rawPairingEquiv τ l s b n P).val v:=by
  let v₀:=(rowEquiv τ l b n).symm v
  have hu:=openClean_noReturnAt_chart τ l s b (n+2) Q₀
    (StationaryGramSource.OpenClean.rowEquiv B (.inl v₀))
  have hg:=(StationaryGramSource.OpenClean.clean_noReturn_old_iff_and_fresh (retainedDegree τ l s b)
    (retainedAttachment τ l b) B π P hP).1 v₀
  have hl:=openClean_noReturnAt_chart τ l s b n P v₀
  simpa only [v₀,openCleanOldRowMap,openCleanPhysicalRowEquiv,Equiv.trans_apply,
    Equiv.sumCongr_apply,Sum.map_inl,openCleanRaw,Equiv.apply_symm_apply] using hu.trans (hg.trans hl.symm)

omit [Fintype I] in
theorem openClean_noReturn_fresh (j : Fin 2) :
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (sectorDegree τ up s)=>factorRow τ up z.1)
      (Q).val (openCleanFreshRow τ l b B j):=by
  apply (openClean_noReturnAt_chart τ l s b (n+2) Q₀
    (StationaryGramSource.OpenClean.rowEquiv B (.inr j))).mpr
  exact (StationaryGramSource.OpenClean.clean_noReturn_old_iff_and_fresh (retainedDegree τ l s b)
    (retainedAttachment τ l b) B π P hP).2 j
end Insertion
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
