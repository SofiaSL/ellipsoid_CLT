import graph.vertical.root.pair.stationary.full_kernels
import graph.stationary.open_clean_row_fibers
import graph.vertical.root.pair.generated.label_equiv
import Mathlib.Data.Fintype.CardEmbedding
import graph.vertical.root.pair.free.ear
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.core.path_finite_weight

/-!
# Clean

This module collects the following parts, each in its own section:

- `clean_label_chart`: Complete actual Fin3 numerical labels in the one-walk stationary chart. Every original source injection, both outer ports, and the true next trace relation are retained; unrelated numerical coincidenc
- `clean_label_product`: Genuine Fin3 OPEN clean numerical fibers. The complete actual label family splits into the old actual family, one free sample and one ordered unequal circle pair. Source/root/outer observables are ret
- `clean_weight`: Exact signed actual Fin3 OPEN clean weight. All original source and outer colors remain inside an arbitrary signed weight before any absolute value. Both orientations yield the true finite-feature fac
-/

/-! ## `clean_label_chart` -/

section

/-! Complete actual Fin3 numerical labels in the one-walk stationary
chart. Every original source injection, both outer ports, and the true
next trace relation are retained; unrelated numerical coincidences remain
unrestricted. The OPEN raw primitive is the actual slot conjugate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B] {n d m : ℕ}

noncomputable def protectedChartRow (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (n : ℕ) (j : B) (v : Fin ((τ j).squares+1)) :
    StationaryGramSource.PhysicalRow (RetainedRow τ l b) n :=
  Fin.cases (StationaryGramSource.factorRow (retainedAttachment τ l b) n
    (.inl ⟨j,.inl (.inr 2)⟩)) (fun q=>.inl (.inl ⟨j,q⟩)) v

omit [Fintype B] in
@[simp] theorem rowEquiv_protectedChartRow (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (n : ℕ) (j : B) (v : Fin ((τ j).squares+1)) :
    rowEquiv τ l b n (protectedChartRow τ l b n j v)=
      protectedSourcePhysicalRow τ (setLength l b n) j v := by
  refine Fin.cases ?_ (fun q=>?_) v
  · exact factorRow_chart τ l b n (.inl ⟨j,.inl (.inr 2)⟩)
  · rfl

abbrev ChartLabels (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (n : ℕ) (next : B→ B)
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n) (d m : ℕ) :=
  StationaryGramSource.NumericalLabels (retainedDegree τ k l b) (retainedAttachment τ l b)
    (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) n P d m

structure ChartAdmissible (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (n : ℕ) (next : B→ B)
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
    (X : ChartLabels τ k l b n next P d m) : Prop where
  sourceRow_injective : ∀j,Function.Injective (fun v : Fin ((τ j).squares+1)=>
    X.1 (Quotient.mk _ (protectedChartRow τ l b n j v)))
  sourceCircle_injective : ∀j,Function.Injective (fun v : Fin ((τ j).interior+4)=>
    X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))))
  outer_distinct : ∀j,X.2 (Quotient.mk _ (.inl (.inr (.inl (j,0)))))≠
    X.2 (Quotient.mk _ (.inl (.inr (.inl (j,1)))))
  otherGram_distinct : ∀j:{j:B // j≠b},∀e:Fin (setLength l b 0 j.val),
    X.2 (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(e,0)⟩))))≠
      X.2 (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(e,1)⟩))))
  selectedGram_distinct : ∀e:Fin n,
    X.2 (Quotient.mk _ (.inr (e,0)))≠X.2 (Quotient.mk _ (.inr (e,1)))

noncomputable def numericalLabelsEquiv (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (b : B) (n : ℕ) (next : B→ B)
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n) :
    ((Quotient (generatedRowSetoid τ k (setLength l b n) (rawPairingEquiv τ k l b n P))→ Fin m)×
      (Quotient (generatedCircleSetoid τ k (setLength l b n) next (rawPairingEquiv τ k l b n P))→ Fin d))≃
      ChartLabels τ k l b n next P d m where
  toFun X:=(fun q=>X.1 (rowQuotientChartEquiv τ k l b n P q),
    fun q=>X.2 (circleQuotientChartEquiv τ k l b n next P q))
  invFun X:=(fun q=>X.1 ((rowQuotientChartEquiv τ k l b n P).symm q),
    fun q=>X.2 ((circleQuotientChartEquiv τ k l b n next P).symm q))
  left_inv X:=by apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply]
  right_inv X:=by apply Prod.ext <;> funext q <;> simp only [Equiv.symm_apply_apply]

noncomputable def generatedLabelsToChart (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (b : B) (n : ℕ) (next : B→ B)
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
    (X : GeneratedClassLabels τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) d m) :
    {Y : ChartLabels τ k l b n next P d m // ChartAdmissible τ k l b n next P Y} := by
  refine ⟨numericalLabelsEquiv τ k l b n next P (X.row,X.circle),?_⟩
  constructor
  · intro j
    change Function.Injective (fun v : Fin ((τ j).squares+1)=>
      X.row (rowQuotientChartEquiv τ k l b n P (Quotient.mk _ (protectedChartRow τ l b n j v))))
    simpa only [rowQuotientChartEquiv_mk,rowEquiv_protectedChartRow,
      generatedSourceRowClass] using X.sourceRow_injective j
  · exact X.sourceCircle_injective
  · exact X.outer_distinct
  · intro j e
    let e' : Fin (setLength l b n j.val):=⟨e.val,by
      simpa only [setLength_other l b j.val 0 j.property,
        setLength_other l b j.val n j.property] using e.isLt⟩
    have hh:=X.gram_distinct j.val e'
    simpa [numericalLabelsEquiv,circleQuotientChartEquiv_mk,circleEquiv,circleForward,
      j.property,e'] using hh
  · intro e
    exact X.gram_distinct b ⟨e.val,by simpa only [setLength_same] using e.isLt⟩

noncomputable def chartToGenerated (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (b : B) (n : ℕ) (next : B→ B)
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
    (X : {Y : ChartLabels τ k l b n next P d m // ChartAdmissible τ k l b n next P Y}) :
    GeneratedClassLabels τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) d m where
  row:=((numericalLabelsEquiv τ k l b n next P).symm X.val).1
  circle:=((numericalLabelsEquiv τ k l b n next P).symm X.val).2
  sourceRow_injective:=by
    intro j v w hh
    apply X.property.sourceRow_injective j
    have hv:=rowQuotientChartEquiv_mk τ k l b n P (protectedChartRow τ l b n j v)
    have hw:=rowQuotientChartEquiv_mk τ k l b n P (protectedChartRow τ l b n j w)
    rw [rowEquiv_protectedChartRow] at hv hw
    change X.val.1 ((rowQuotientChartEquiv τ k l b n P).symm
      (Quotient.mk _ (protectedSourcePhysicalRow τ _ j v)))=
      X.val.1 ((rowQuotientChartEquiv τ k l b n P).symm
      (Quotient.mk _ (protectedSourcePhysicalRow τ _ j w))) at hh
    rw [←hv,←hw,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
    exact hh
  sourceCircle_injective:=X.property.sourceCircle_injective
  outer_distinct:=X.property.outer_distinct
  gram_distinct:=by
    intro j e
    by_cases hj : j=b
    · subst j
      have hh:=X.property.selectedGram_distinct ⟨e.val,by
        simpa only [setLength_same] using e.isLt⟩
      simpa [numericalLabelsEquiv,circleQuotientChartEquiv_symm_mk,circleEquiv,circleBackward] using hh
    · have hh:=X.property.otherGram_distinct ⟨j,hj⟩ ⟨e.val,by
        simpa only [setLength_other l b j 0 hj,setLength_other l b j n hj] using e.isLt⟩
      simpa [numericalLabelsEquiv,circleQuotientChartEquiv_symm_mk,circleEquiv,circleBackward,hj] using hh

noncomputable def generatedLabelsChartEquiv (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (b : B) (n : ℕ) (next : B→ B)
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n) :
    GeneratedClassLabels τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) d m≃
      {Y : ChartLabels τ k l b n next P d m // ChartAdmissible τ k l b n next P Y} where
  toFun:=generatedLabelsToChart τ k l b n next P
  invFun:=chartToGenerated τ k l b n next P
  left_inv X:=by
    apply GeneratedClassLabels.ext
    · exact congrArg Prod.fst ((numericalLabelsEquiv τ k l b n next P).symm_apply_apply (X.row,X.circle))
    · exact congrArg Prod.snd ((numericalLabelsEquiv τ k l b n next P).symm_apply_apply (X.row,X.circle))
  right_inv X:=by
    apply Subtype.ext
    exact (numericalLabelsEquiv τ k l b n next P).apply_symm_apply X.val

noncomputable def openCleanSlotEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (L : FiniteOpenDoubleGap.Layout n) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ k l b) n)⊕GramWickSlot 2≃
      GlobalSlots (productDegree τ k (setLength l b (n+2))) :=
  (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ k l b) L).trans
    (slotEquiv τ k l b (n+2))

noncomputable def openCleanRaw (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n) :
    RawPairing τ k (setLength l b (n+2)) :=
  rawPairingEquiv τ k l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) L side π P)

omit [Fintype B] in
theorem openCleanRaw_old (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ k l b) n)) :
    (openCleanRaw τ k l b L side π P).val (openCleanSlotEquiv τ k l b L (.inl z))=
      openCleanSlotEquiv τ k l b L (.inl (P.val z)) := by
  exact (rawPairingEquiv_mate τ k l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) L side π P)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ k l b) L (.inl z))).trans
      (congrArg (slotEquiv τ k l b (n+2))
        (StationaryGramSource.OpenClean.cleanRawInsert_old (retainedDegree τ k l b) L side π P z))

omit [Fintype B] in
theorem openCleanRaw_new (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n) (z : GramWickSlot 2) :
    (openCleanRaw τ k l b L side π P).val (openCleanSlotEquiv τ k l b L (.inr z))=
      openCleanSlotEquiv τ k l b L (.inr ((gramCorePathNewRawPairing side π).val z)) := by
  exact (rawPairingEquiv_mate τ k l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) L side π P)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ k l b) L (.inr z))).trans
      (congrArg (slotEquiv τ k l b (n+2))
        (StationaryGramSource.OpenClean.cleanRawInsert_new (retainedDegree τ k l b) L side π P z))

omit [Fintype B] in
theorem openCleanRaw_data_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) :
    Function.Injective (fun X : Equiv.Perm (Fin 2)×StationaryGramSource.RawPairing (retainedDegree τ k l b) n=>
      openCleanRaw τ k l b L side X.1 X.2) := by
  intro X Y h
  apply StationaryGramSource.OpenClean.cleanRawInsert_data_injective (retainedDegree τ k l b) L side
  exact (rawPairingEquiv τ k l b (n+2)).injective h
end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end

/-! ## `clean_label_product` -/

section

/-! Genuine Fin3 OPEN clean numerical fibers. The complete actual label
family splits into the old actual family, one free sample and one ordered
unequal circle pair. Source/root/outer observables are retained literally. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B] {n d m : ℕ}

omit [Fintype B] in
private theorem openClean_rowMap_protected (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (A : FiniteOpenDoubleGap.Boundary n) (j : B) (v : Fin ((τ j).squares+1)) :
    StationaryGramSource.OpenClean.rowMap A (protectedChartRow τ l b n j v)=
      protectedChartRow τ l b (n+2) j v := by
  refine Fin.cases ?_ (fun q=>rfl) v
  by_cases hj : j=b
  · subst j
    simp [protectedChartRow,retainedAttachment,StationaryGramSource.factorRow,
      StationaryGramSource.endpoint,StationaryGramSource.OpenClean.rowMap]
  · simp [protectedChartRow,retainedAttachment,StationaryGramSource.factorRow,
      StationaryGramSource.OpenClean.rowMap,hj]

section Labels
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (next : B→ B)
  (A : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ k l b) A P)

include hP in
omit [Fintype B] in
theorem openClean_chartAdmissible_iff
    (X : ChartLabels τ k l b (n+2) next
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) A.layout A.side π P) d m) :
    ChartAdmissible τ k l b (n+2) next _ X ↔
      ChartAdmissible τ k l b n next P
        (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ k l b)
          (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next)
          A π P hP X).old ∧
      Function.Injective
        (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ k l b)
          (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next)
          A π P hP X).freshCircle := by
  let Y:=StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ k l b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) A π P hP X
  have hrow (j : B) (v : Fin ((τ j).squares+1)) :
      Y.old.1 (Quotient.mk _ (protectedChartRow τ l b n j v))=
        X.1 (Quotient.mk _ (protectedChartRow τ l b (n+2) j v)) := by
    have hh:=StationaryGramSource.OpenClean.cleanLabels_old_row (retainedDegree τ k l b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next)
      A π P hP X (protectedChartRow τ l b n j v)
    simpa only [openClean_rowMap_protected] using hh
  have hsource (j : B) (v : Fin ((τ j).interior+4)) :
      Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩)))=
        X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle _ _ _ _ A π P hP X (.inl (.inl ⟨j,v⟩))
  have houter (j : B) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inl (.inr (.inl (j,u)))))=
        X.2 (Quotient.mk _ (.inl (.inr (.inl (j,u))))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle _ _ _ _ A π P hP X (.inl (.inr (.inl (j,u))))
  have hother (j : {j:B // j≠b}) (e : Fin (setLength l b 0 j.val)) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(e,u)⟩))))=
        X.2 (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(e,u)⟩)))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle _ _ _ _ A π P hP X
      (.inl (.inr (.inr ⟨j.val,(e,u)⟩)))
  have hold (e : Fin n) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (e,u)))=
        X.2 (Quotient.mk _ (.inr (FiniteOpenDoubleGap.edgeEquiv A.layout (.inl e),u))) :=
    StationaryGramSource.OpenClean.cleanLabels_old_circle _ _ _ _ A π P hP X (.inr (e,u))
  have hnew (j u : Fin 2) :
      Y.freshCircle (gramCorePathNewCoordinateLabel π (j,u))=
        X.2 (Quotient.mk _ (.inr (FiniteOpenDoubleGap.edgeEquiv A.layout (.inr j),u))) :=
    StationaryGramSource.OpenClean.cleanLabels_new_circle _ _ _ _ A π P hP X j u
  constructor
  · intro hX
    constructor
    · constructor
      · intro j v w h
        apply hX.sourceRow_injective j
        change Y.old.1 (Quotient.mk _ (protectedChartRow τ l b n j v))=
          Y.old.1 (Quotient.mk _ (protectedChartRow τ l b n j w)) at h
        rw [hrow,hrow] at h
        exact h
      · intro j v w h
        apply hX.sourceCircle_injective j
        change Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩)))=
          Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩))) at h
        rw [hsource,hsource] at h
        exact h
      · intro j h
        apply hX.outer_distinct j
        rw [houter,houter] at h
        exact h
      · intro j e h
        apply hX.otherGram_distinct j e
        rw [hother,hother] at h
        exact h
      · intro e h
        apply hX.selectedGram_distinct (FiniteOpenDoubleGap.edgeEquiv A.layout (.inl e))
        rw [hold,hold] at h
        exact h
    · intro u v h
      have h' : Y.freshCircle (gramCorePathNewCoordinateLabel π (0,u))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (0,v)) := h
      rw [hnew,hnew] at h'
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hX.selectedGram_distinct (FiniteOpenDoubleGap.edgeEquiv A.layout (.inr 0)) h')
      · exact False.elim (hX.selectedGram_distinct (FiniteOpenDoubleGap.edgeEquiv A.layout (.inr 0)) h'.symm)
      · rfl
  · rintro ⟨hY,hfresh⟩
    constructor
    · intro j v w h
      apply hY.sourceRow_injective j
      change Y.old.1 (Quotient.mk _ (protectedChartRow τ l b n j v))=
        Y.old.1 (Quotient.mk _ (protectedChartRow τ l b n j w))
      rw [hrow,hrow]
      exact h
    · intro j v w h
      apply hY.sourceCircle_injective j
      change Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩)))=
        Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩)))
      rw [hsource,hsource]
      exact h
    · intro j h
      apply hY.outer_distinct j
      rw [houter,houter]
      exact h
    · intro j e h
      apply hY.otherGram_distinct j e
      rw [hother,hother]
      exact h
    · intro e h
      obtain ⟨z,rfl⟩:=(FiniteOpenDoubleGap.edgeEquiv A.layout).surjective e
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
    {Y : StationaryGramSource.OpenClean.CleanNumericalLabels (retainedDegree τ k l b)
        (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) n P d m //
      ChartAdmissible τ k l b n next P Y.old ∧ Function.Injective Y.freshCircle}≃
      {O : ChartLabels τ k l b n next P d m // ChartAdmissible τ k l b n next P O}×
        (Fin m×(Fin 2↪Fin d)) where
  toFun Y:=(⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun X:=⟨⟨X.1.val,X.2.1,X.2.2⟩,X.1.property,X.2.2.injective⟩
  left_inv Y:=by
    apply Subtype.ext
    apply StationaryGramSource.OpenClean.CleanNumericalLabels.ext <;> rfl
  right_inv X:=rfl

noncomputable def openCleanChartLabelProductEquiv :
    {X : ChartLabels τ k l b (n+2) next
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) A.layout A.side π P) d m //
        ChartAdmissible τ k l b (n+2) next _ X}≃
      {O : ChartLabels τ k l b n next P d m // ChartAdmissible τ k l b n next P O}×
        (Fin m×(Fin 2↪Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ k l b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) A π P hP)
    (openClean_chartAdmissible_iff τ k l b next A π P hP)).trans
      (openCleanAdmissibleDataEquiv τ k l b next P)

noncomputable def openCleanGeneratedLabelProductEquiv :
    GeneratedClassLabels τ k (setLength l b (n+2)) next (openCleanRaw τ k l b A.layout A.side π P) d m≃
      GeneratedClassLabels τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) d m×
        (Fin m×(Fin 2↪Fin d)) :=
  (generatedLabelsChartEquiv τ k l b (n+2) next
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) A.layout A.side π P)).trans
      ((openCleanChartLabelProductEquiv τ k l b next A π P hP).trans
        (Equiv.prodCongr (generatedLabelsChartEquiv τ k l b n next P).symm (Equiv.refl _)))

include hP in
omit [Fintype B] in
theorem openCleanGeneratedLabels_protected_row
    (X : GeneratedClassLabels τ k (setLength l b (n+2)) next
      (openCleanRaw τ k l b A.layout A.side π P) d m) (j : B) (v : Fin ((τ j).squares+1)) :
    (openCleanGeneratedLabelProductEquiv τ k l b next A π P hP X).1.row
      (generatedSourceRowClass τ k (setLength l b n) (rawPairingEquiv τ k l b n P) j v)=
        X.row (generatedSourceRowClass τ k (setLength l b (n+2))
          (openCleanRaw τ k l b A.layout A.side π P) j v) := by
  let Y:=numericalLabelsEquiv τ k l b (n+2) next
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) A.layout A.side π P)
    (X.row,X.circle)
  change (StationaryGramSource.OpenClean.cleanNumericalLabelsEquiv (retainedDegree τ k l b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next)
    A π P hP Y).old.1 ((rowQuotientChartEquiv τ k l b n P).symm
      (generatedSourceRowClass τ k (setLength l b n) (rawPairingEquiv τ k l b n P) j v))=_
  have hq : rowQuotientChartEquiv τ k l b n P (Quotient.mk _ (protectedChartRow τ l b n j v))=
      generatedSourceRowClass τ k (setLength l b n) (rawPairingEquiv τ k l b n P) j v := by
    rw [rowQuotientChartEquiv_mk,rowEquiv_protectedChartRow]
    rfl
  rw [←hq,Equiv.symm_apply_apply]
  have hh:=StationaryGramSource.OpenClean.cleanLabels_old_row (retainedDegree τ k l b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next)
    A π P hP Y (protectedChartRow τ l b n j v)
  rw [openClean_rowMap_protected] at hh
  exact hh.trans (congrArg X.row (by
    rw [rowQuotientChartEquiv_mk,rowEquiv_protectedChartRow]
    rfl))

include hP in
omit [Fintype B] in
theorem openCleanGeneratedLabels_source_circle
    (X : GeneratedClassLabels τ k (setLength l b (n+2)) next
      (openCleanRaw τ k l b A.layout A.side π P) d m) (j : B) (v : Fin ((τ j).interior+4)) :
    (openCleanGeneratedLabelProductEquiv τ k l b next A π P hP X).1.circle
      (generatedSourceCircleClass τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) j v)=
        X.circle (generatedSourceCircleClass τ k (setLength l b (n+2)) next
          (openCleanRaw τ k l b A.layout A.side π P) j v) :=
  StationaryGramSource.OpenClean.cleanLabels_old_circle (retainedDegree τ k l b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) A π P hP
    (numericalLabelsEquiv τ k l b (n+2) next
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) A.layout A.side π P)
      (X.row,X.circle)) (.inl (.inl ⟨j,v⟩))

include hP in
omit [Fintype B] in
theorem openCleanGeneratedLabels_outer_circle
    (X : GeneratedClassLabels τ k (setLength l b (n+2)) next
      (openCleanRaw τ k l b A.layout A.side π P) d m) (j : B) (u : Fin 2) :
    (openCleanGeneratedLabelProductEquiv τ k l b next A π P hP X).1.circle
      (Quotient.mk _ (.inr (.inl (j,u))))=X.circle (Quotient.mk _ (.inr (.inl (j,u)))) :=
  StationaryGramSource.OpenClean.cleanLabels_old_circle (retainedDegree τ k l b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) A π P hP
    (numericalLabelsEquiv τ k l b (n+2) next
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ k l b) A.layout A.side π P)
      (X.row,X.circle)) (.inl (.inr (.inl (j,u))))
end Labels
end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end

/-! ## `clean_weight` -/

section

/-! Exact signed actual Fin3 OPEN clean weight. All original source and
outer colors remain inside an arbitrary signed weight before any absolute
value. Both orientations yield the true finite-feature factor. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B] {n d m : ℕ}
section Weight
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (next : B→ B)
  (A : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ k l b) A P)
local notation "lo"=>setLength l b n
local notation "up"=>setLength l b (n+2)
local notation "Plo"=>rawPairingEquiv τ k l b n P
local notation "Pup"=>openCleanRaw τ k l b A.layout A.side π P

include hP in
omit [Fintype B] in
theorem openCleanGeneratedLabels_originalData
    (X : GeneratedClassLabels τ k up next Pup d m) :
    let Y:=(openCleanGeneratedLabelProductEquiv τ k l b next A π P hP X).1
    (Y.sourceRows,Y.sourceCircles,Y.outerLeft,Y.outerRight)=
      (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight) := by
  dsimp only
  apply Prod.ext
  · funext j
    apply Function.Embedding.ext
    intro v
    exact openCleanGeneratedLabels_protected_row τ k l b next A π P hP X j v
  · apply Prod.ext
    · funext j
      apply Function.Embedding.ext
      intro v
      exact openCleanGeneratedLabels_source_circle τ k l b next A π P hP X j v
    · apply Prod.ext <;> funext j
      · exact openCleanGeneratedLabels_outer_circle τ k l b next A π P hP X j 0
      · exact openCleanGeneratedLabels_outer_circle τ k l b next A π P hP X j 1

include hP in
omit [Fintype B] in
theorem openCleanGeneratedLabels_card :
    Nat.card (GeneratedClassLabels τ k up next Pup d m)=
      Nat.card (GeneratedClassLabels τ k lo next Plo d m)*m*d.descFactorial 2 := by
  have hemb : Nat.card (Fin 2↪Fin d)=d.descFactorial 2:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [Nat.card_congr (openCleanGeneratedLabelProductEquiv τ k l b next A π P hP),
    Nat.card_prod,Nat.card_prod,Nat.card_fin,hemb]
  ring

include hP in
theorem openClean_signed_original_label_sum (w : ProtectedFreeEar.OriginalData τ d m→ℝ) :
    (∑X : GeneratedClassLabels τ k up next Pup d m,
      w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))=
      ((m : ℝ)*(d.descFactorial 2 : ℝ))*
        (∑X : GeneratedClassLabels τ k lo next Plo d m,
          w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight)) := by
  let E:=openCleanGeneratedLabelProductEquiv τ k l b next A π P hP (d:=d) (m:=m)
  let f : GeneratedClassLabels τ k lo next Plo d m×(Fin m×(Fin 2↪Fin d))→ℝ:=
    fun X=>w (X.1.sourceRows,X.1.sourceCircles,X.1.outerLeft,X.1.outerRight)
  have he:=E.sum_comp f
  have hpoint (X : GeneratedClassLabels τ k up next Pup d m) :
      f (E X)=w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight) :=
    congrArg w (openCleanGeneratedLabels_originalData τ k l b next A π P hP X)
  simp_rw [hpoint] at he
  rw [he,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_embedding_eq,Nat.cast_mul]

theorem openClean_edge_count :
    generatedClassEdgeCount τ up=generatedClassEdgeCount τ lo+2 := by
  have hl (j : B) : setLength l b (n+2) j=setLength l b n j+(if j=b then 2 else 0) := by
    by_cases hj : j=b
    · subst j
      simp only [setLength_same,ite_true]
    · simp only [setLength_other l b j _ hj,ite_eq_right hj,Nat.add_zero]
  calc
    _=∑j : B,(((τ j).squares+2+setLength l b n j)+(if j=b then 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hl]
      omega
    _=_:=by simp [Finset.sum_add_distrib,generatedClassEdgeCount]

include hP in
theorem openClean_normalized_signed_original_label_sum
    (w : ProtectedFreeEar.OriginalData τ d m→ℝ) (N : ℕ) :
    (∑X : GeneratedClassLabels τ k up next Pup d m,
      w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))*(d : ℝ)⁻¹^(2*(N+2))=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        ((∑X : GeneratedClassLabels τ k lo next Plo d m,
          w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))*(d : ℝ)⁻¹^(2*N)) := by
  rw [openClean_signed_original_label_sum τ k l b next A π P hP w,Nat.mul_add,pow_add]
  ring

include hP in
theorem openClean_actual_normalized_signed_original_label_sum
    (w : ProtectedFreeEar.OriginalData τ d m→ℝ) :
    (∑X : GeneratedClassLabels τ k up next Pup d m,
      w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))*
        (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ up)=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        ((∑X : GeneratedClassLabels τ k lo next Plo d m,
          w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))*
            (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ lo)) := by
  rw [openClean_edge_count τ l b]
  exact openClean_normalized_signed_original_label_sum τ k l b next A π P hP w _

include hP in
theorem openClean_normalized_signed_sum_orientations
    (w : ProtectedFreeEar.OriginalData τ d m→ℝ) (N : ℕ) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedClassLabels τ k up next (openCleanRaw τ k l b A.layout A.side π P) d m,
        w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))*(d : ℝ)⁻¹^(2*(N+2)))=
      ((2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        ((∑X : GeneratedClassLabels τ k lo next Plo d m,
          w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))*(d : ℝ)⁻¹^(2*N)) := by
  simp only [openClean_normalized_signed_original_label_sum τ k l b next A _ P hP w N,
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

include hP in
theorem openClean_normalized_signed_sum_eq_featureScale
    (w : ProtectedFreeEar.OriginalData τ d m→ℝ) (N : ℕ) (hd : 0< d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedClassLabels τ k up next (openCleanRaw τ k l b A.layout A.side π P) d m,
        w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))*(d : ℝ)⁻¹^(2*(N+2)))=
      (gramFiniteFeatureScale d*γ)*
        ((∑X : GeneratedClassLabels τ k lo next Plo d m,
          w (X.sourceRows,X.sourceCircles,X.outerLeft,X.outerRight))*(d : ℝ)⁻¹^(2*N)) := by
  rw [openClean_normalized_signed_sum_orientations τ k l b next A P hP w N]
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  have hdesc : d.descFactorial 2=d*(d-1):=by
    simp only [show 2=1+1 from rfl,Nat.descFactorial_succ,Nat.descFactorial_zero,
      mul_one,Nat.sub_zero]
    rw [Nat.mul_comm]
  have hf : (2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4=gramFiniteFeatureScale d*γ:=by
    rw [hdesc,Nat.cast_mul,Nat.cast_sub (by omega : 1≤ d),Nat.cast_one,←hcal]
    unfold gramFiniteFeatureScale
    field_simp [hd0]
  rw [hf]
end Weight
end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end
