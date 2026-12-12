import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean_row_fibers
import graph.offdiag.schur.source.label_equiv
import Mathlib.Data.Fintype.CardEmbedding
import graph.stationary.two_walk_clean_reverse
import graph.stationary.two_walk_clean
import graph.offdiag.schur.multi_walk_clean_chart

/-!
# Walk

This module collects the following parts, each in its own section:

- `walk_clean_class_charts`: Literal class evaluations of the actual clean unit. In particular all original source and output classes remain in the old coproduct part.
- `walk_clean_admissible`: Full original-source admissibility in the literal two-walk chart. No extra inequalities between unrelated numerical classes are imposed.
- `walk_clean_label_product`: An actual independent row and ordered unequal coordinate pair are exactly the full admissible label fiber of the distinct-copy clean unit. Original source and output values are retained before any sig
- `walk_clean_no_return`: Exact no-return transport in the original coupled source chart. The physical-row predicate, including every retained source slot, is transported by the full literal slot and row equivalences.
- `walk_reverse_eligibility`: Reverse eligibility of a literal arbitrary-upper Schur word. The physical support is transported through the actual chart and coordinate properness follows from its original admissible numerical label
- `walk_clean_row_nonsingleton`: The genuine full physical-row nonsingleton predicate is preserved by the distinct-copy clean cell. The sole new class contains exactly the two fresh positions; every old class has its exact old suppor
-/

/-! ## `walk_clean_class_charts` -/

section

/-! Literal class evaluations of the actual clean unit. In particular
all original source and output classes remain in the old coproduct part. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type}

noncomputable def oldRowMap (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c)
    {n m : ℕ} (e : Fin n) (f : Fin m) :
    Row τ (setLengths l b c n m)→ Row τ (setLengths l b c (n+1) (m+1)) := fun v=>
  rowEquiv τ l b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.rowEquiv e f (.inl ((rowEquiv τ l b c hbc n m).symm v)))

noncomputable def freshRow (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c)
    {n m : ℕ} (e : Fin n) (f : Fin m) (j : Fin 2) :
    Row τ (setLengths l b c (n+1) (m+1)) :=
  rowEquiv τ l b c hbc (n+1) (m+1) (StationaryTwoWalkSource.rowEquiv e f (.inr j))

noncomputable def oldCircleMap (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c)
    {n m : ℕ} (p : Fin (n+1)) (q : Fin (m+1)) :
    Circle τ (setLengths l b c n m)→ Circle τ (setLengths l b c (n+1) (m+1)) := fun v=>
  circleEquiv τ l b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.circleEquiv p q (.inl ((circleEquiv τ l b c hbc n m).symm v)))

noncomputable def freshCircle (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c)
    {n m : ℕ} (p : Fin (n+1)) (q : Fin (m+1)) (j u : Fin 2) :
    Circle τ (setLengths l b c (n+1) (m+1)) :=
  circleEquiv τ l b c hbc (n+1) (m+1) (StationaryTwoWalkSource.circleEquiv p q (.inr (j,u)))

@[simp] theorem oldRowMap_source (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c)
    {n m : ℕ} (e : Fin n) (f : Fin m) (v : VerticalRootPairGramWick.SourceRows τ) :
    oldRowMap τ l b c hbc e f (.inl v)=.inl v := rfl
@[simp] theorem oldCircleMap_source (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c)
    {n m : ℕ} (p : Fin (n+1)) (q : Fin (m+1)) (v : SourceCircles τ) :
    oldCircleMap τ l b c hbc p q (.inl v)=.inl v := rfl
@[simp] theorem oldCircleMap_output (τ : I→ FramedShape) (l : I→ℕ) (b c : I) (hbc : b≠c)
    {n m : ℕ} (p : Fin (n+1)) (q : Fin (m+1)) (j : I) :
    oldCircleMap τ l b c hbc p q (.inr (.inr j))=.inr (.inr j) := rfl

section QuotientCharts
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c) (n m : ℕ)
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m)

@[simp] theorem rowQuotientChartEquiv_mk
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n m) :
    rowQuotientChartEquiv τ l s b c hbc n m P (Quotient.mk _ v)=
      Quotient.mk _ (rowEquiv τ l b c hbc n m v) := rfl
@[simp] theorem rowQuotientChartEquiv_symm_mk (v : Row τ (setLengths l b c n m)) :
    (rowQuotientChartEquiv τ l s b c hbc n m P).symm (Quotient.mk _ v)=
      Quotient.mk _ ((rowEquiv τ l b c hbc n m).symm v) := rfl
@[simp] theorem circleQuotientChartEquiv_mk
    (v : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle τ l b c) n m) :
    circleQuotientChartEquiv τ l s b c hbc n m P (Quotient.mk _ v)=
      Quotient.mk _ (circleEquiv τ l b c hbc n m v) := rfl
@[simp] theorem circleQuotientChartEquiv_symm_mk (v : Circle τ (setLengths l b c n m)) :
    (circleQuotientChartEquiv τ l s b c hbc n m P).symm (Quotient.mk _ v)=
      Quotient.mk _ ((circleEquiv τ l b c hbc n m).symm v) := rfl
noncomputable def rowFiberChartEquiv
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n m) :
    StationaryTwoWalkSource.RowFiber (retainedDegree τ l s b c) (retainedAttachment τ l b c) P v≃
      {w : Row τ (setLengths l b c n m) //
        (rowSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)).r w
          (rowEquiv τ l b c hbc n m v)} :=
  Equiv.subtypeEquiv (rowEquiv τ l b c hbc n m)
    (fun w=>rowSetoid_chart_iff τ l s b c hbc n m P w v)

end QuotientCharts

section InsertedCharts
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c) {n m : ℕ}
  (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n m)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)

@[simp] theorem insertedRowQuotientEquiv_old (v : Row τ (setLengths l b c n m)) :
    insertedRowQuotientEquiv τ l s b c hbc e f side π P hP (Quotient.mk _ (oldRowMap τ l b c hbc e f v))=
      .inl (Quotient.mk _ v) := by
  simp only [insertedRowQuotientEquiv,oldRowMap,Equiv.trans_apply,rowQuotientChartEquiv_symm_mk,
    Equiv.symm_apply_apply,StationaryTwoWalkSource.rowQuotientEquiv_old,
    Equiv.sumCongr_apply,Sum.map_inl,rowQuotientChartEquiv_mk,Equiv.apply_symm_apply]

@[simp] theorem insertedRowQuotientEquiv_fresh (j : Fin 2) :
    insertedRowQuotientEquiv τ l s b c hbc e f side π P hP (Quotient.mk _ (freshRow τ l b c hbc e f j))=
      .inr 0 := by
  simp only [insertedRowQuotientEquiv,freshRow,Equiv.trans_apply,rowQuotientChartEquiv_symm_mk,
    Equiv.symm_apply_apply,StationaryTwoWalkSource.rowQuotientEquiv_fresh,
    Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply]

@[simp] theorem insertedCircleQuotientEquiv_old (v : Circle τ (setLengths l b c n m)) :
    insertedCircleQuotientEquiv τ l s b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P
      (Quotient.mk _ (oldCircleMap τ l b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) v))=.inl (Quotient.mk _ v) := by
  simp only [insertedCircleQuotientEquiv,oldCircleMap,Equiv.trans_apply,circleQuotientChartEquiv_symm_mk,
    Equiv.symm_apply_apply,StationaryTwoWalkSource.circleQuotientEquiv_old,
    Equiv.sumCongr_apply,Sum.map_inl,circleQuotientChartEquiv_mk,Equiv.apply_symm_apply]

@[simp] theorem insertedCircleQuotientEquiv_fresh (j u : Fin 2) :
    insertedCircleQuotientEquiv τ l s b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P
      (Quotient.mk _ (freshCircle τ l b c hbc (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) j u))=
      .inr (gramCorePathNewCoordinateLabel π (j,u)) := by
  simp only [insertedCircleQuotientEquiv,freshCircle,Equiv.trans_apply,circleQuotientChartEquiv_symm_mk,
    Equiv.symm_apply_apply,StationaryTwoWalkSource.circleQuotientEquiv_new,
    Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply]
include hP in
theorem inserted_old_rowFiber_card (v : Row τ (setLengths l b c n m)) :
    Nat.card {w : Row τ (setLengths l b c (n+1) (m+1)) //
      (rowSetoid τ (setLengths l b c (n+1) (m+1)) s
        (rawPairingEquiv τ l s b c hbc (n+1) (m+1)
          (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
            (StationaryTwoWalkSource.endpointIndex e (side 0))
            (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P))).r w
              (oldRowMap τ l b c hbc e f v)}=
    Nat.card {w : Row τ (setLengths l b c n m) //
      (rowSetoid τ (setLengths l b c n m) s (rawPairingEquiv τ l s b c hbc n m P)).r w v} := by
  let z:=(rowEquiv τ l b c hbc n m).symm v
  let Q:=StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P
  have hu:=Nat.card_congr (rowFiberChartEquiv τ l s b c hbc (n+1) (m+1) Q
    (StationaryTwoWalkSource.rowEquiv e f (.inl z)))
  have hl:=Nat.card_congr (rowFiberChartEquiv τ l s b c hbc n m P z)
  have hf:=StationaryTwoWalkSource.oldRowFiber_card (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) e f side π P hP z
  simpa only [Q,z,oldRowMap,Equiv.apply_symm_apply] using hu.symm.trans (hf.trans hl)

include hP in
theorem inserted_fresh_rowFiber_card (j : Fin 2) :
    Nat.card {w : Row τ (setLengths l b c (n+1) (m+1)) //
      (rowSetoid τ (setLengths l b c (n+1) (m+1)) s
        (rawPairingEquiv τ l s b c hbc (n+1) (m+1)
          (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
            (StationaryTwoWalkSource.endpointIndex e (side 0))
            (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P))).r w
              (freshRow τ l b c hbc e f j)}=2 := by
  let Q:=StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P
  have hu:=Nat.card_congr (rowFiberChartEquiv τ l s b c hbc (n+1) (m+1) Q
    (StationaryTwoWalkSource.rowEquiv e f (.inr j)))
  have hf:=StationaryTwoWalkSource.freshRowFiber_card (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) e f side π P hP j
  simpa only [Q,freshRow] using hu.symm.trans hf

end InsertedCharts

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_admissible` -/

section

/-! Full original-source admissibility in the literal two-walk chart.
No extra inequalities between unrelated numerical classes are imposed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
variable {F R C : Type}
abbrev NumericalLabels (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (fc : F→ C)
    (U : Setoid C) (n k : ℕ) (P : RawPairing r n k) (d m : ℕ) :=
  (Quotient (rowSetoid r a n k P)→ Fin m)×(Quotient (circleSetoid r fc n k U P)→ Fin d)
end EllipsoidFitting.Graph.StationaryTwoWalkSource

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type} [Fintype I] {d m : ℕ}

abbrev ChartLabels (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I)
    (n k : ℕ) (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k) (d m : ℕ) :=
  StationaryTwoWalkSource.NumericalLabels (retainedDegree τ l s b c) (retainedAttachment τ l b c)
    (retainedFactorCircle τ l b c) ⊥ n k P d m

structure ChartAdmissible (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (X : ChartLabels τ l s b c n k P d m) : Prop where
  sourceRow_injective : ∀j,Function.Injective (fun q : Fin (τ j).squares=>
    X.1 (Quotient.mk _ (.inl (.inl ⟨j,q⟩))))
  sourceCircle_injective : ∀j,Function.Injective (fun q : Fin ((τ j).interior+2)=>
    X.2 (Quotient.mk _ (.inl (.inl ⟨j,q⟩))))
  otherGram_distinct : ∀j:{j:I // j≠b ∧ j≠c},∀e:Fin (setLengths l b c 0 0 j.val),
    X.2 (Quotient.mk _ (.inl (.inr (.inl ⟨j.val,(e,0)⟩))))≠
      X.2 (Quotient.mk _ (.inl (.inr (.inl ⟨j.val,(e,1)⟩))))
  selectedGram_distinct : ∀ed:StationaryTwoWalkSource.Edge n k,
    X.2 (Quotient.mk _ (.inr (ed,0)))≠X.2 (Quotient.mk _ (.inr (ed,1)))

noncomputable def numericalLabelsEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k) :
    ((Quotient (rowSetoid τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P))→ Fin m)×
      (Quotient (circleSetoid τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P))→ Fin d))≃
      ChartLabels τ l s b c n k P d m where
  toFun X:=(fun q=>X.1 (rowQuotientChartEquiv τ l s b c hbc n k P q),
    fun q=>X.2 (circleQuotientChartEquiv τ l s b c hbc n k P q))
  invFun X:=(fun q=>X.1 ((rowQuotientChartEquiv τ l s b c hbc n k P).symm q),
    fun q=>X.2 ((circleQuotientChartEquiv τ l s b c hbc n k P).symm q))
  left_inv X:=by apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply]
  right_inv X:=by apply Prod.ext <;> funext q <;> simp only [Equiv.symm_apply_apply]

noncomputable def generatedLabelsToChart (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (X : GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m) :
    {Y : ChartLabels τ l s b c n k P d m // ChartAdmissible τ l s b c n k P Y} := by
  refine ⟨numericalLabelsEquiv τ l s b c hbc n k P (X.row,X.circle),?_⟩
  constructor
  · exact X.sourceRow_injective
  · exact X.sourceCircle_injective
  · intro j e
    let e' : Fin (setLengths l b c n k j.val):=⟨e.val,by
      simpa only [setLengths_other l b c j.val 0 0 j.property.1 j.property.2,
        setLengths_other l b c j.val n k j.property.1 j.property.2] using e.isLt⟩
    have h:=X.gram_distinct j.val e'
    simpa [numericalLabelsEquiv,circleQuotientChartEquiv_mk,circleEquiv,circleForward,
      j.property.1,j.property.2,e'] using h
  · intro ed
    cases ed with
    | inl e=>exact X.gram_distinct b ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩
    | inr e=>exact X.gram_distinct c ⟨e.val,by simpa only [setLengths_right] using e.isLt⟩

noncomputable def chartToGenerated (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (X : {Y : ChartLabels τ l s b c n k P d m // ChartAdmissible τ l s b c n k P Y}) :
    GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m where
  row:=((numericalLabelsEquiv τ l s b c hbc n k P).symm X.val).1
  circle:=((numericalLabelsEquiv τ l s b c hbc n k P).symm X.val).2
  sourceRow_injective:=X.property.sourceRow_injective
  sourceCircle_injective:=X.property.sourceCircle_injective
  gram_distinct:=by
    intro j e
    by_cases hjb : j=b
    · subst j
      have h:=X.property.selectedGram_distinct (.inl ⟨e.val,by
        simpa only [setLengths_left l b c hbc n k] using e.isLt⟩)
      simpa [numericalLabelsEquiv,circleQuotientChartEquiv_symm_mk,circleEquiv,circleBackward] using h
    · by_cases hjc : j=c
      · subst j
        have h:=X.property.selectedGram_distinct (.inr ⟨e.val,by
          simpa only [setLengths_right] using e.isLt⟩)
        simpa [numericalLabelsEquiv,circleQuotientChartEquiv_symm_mk,circleEquiv,circleBackward,Ne.symm hbc] using h
      · have h:=X.property.otherGram_distinct ⟨j,hjb,hjc⟩ ⟨e.val,by
          simpa only [setLengths_other l b c j 0 0 hjb hjc,
            setLengths_other l b c j n k hjb hjc] using e.isLt⟩
        simpa [numericalLabelsEquiv,circleQuotientChartEquiv_symm_mk,circleEquiv,circleBackward,hjb,hjc] using h

noncomputable def generatedLabelsChartEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k) :
    GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m≃
      {Y : ChartLabels τ l s b c n k P d m // ChartAdmissible τ l s b c n k P Y} where
  toFun:=generatedLabelsToChart τ l s b c hbc n k P
  invFun:=chartToGenerated τ l s b c hbc n k P
  left_inv X:=by
    apply GeneratedLabels.ext
    · exact congrArg Prod.fst ((numericalLabelsEquiv τ l s b c hbc n k P).symm_apply_apply (X.row,X.circle))
    · exact congrArg Prod.snd ((numericalLabelsEquiv τ l s b c hbc n k P).symm_apply_apply (X.row,X.circle))
  right_inv X:=by
    apply Subtype.ext
    exact (numericalLabelsEquiv τ l s b c hbc n k P).apply_symm_apply X.val

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_label_product` -/

section

/-! An actual independent row and ordered unequal coordinate pair are
exactly the full admissible label fiber of the distinct-copy clean unit.
Original source and output values are retained before any signed sum. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram
variable {F R C : Type} {n k d m : ℕ}

structure CleanNumericalLabels (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (fc : F→ C)
    (U : Setoid C) (n k : ℕ) (P : RawPairing r n k) (d m : ℕ) where
  old : NumericalLabels r a fc U n k P d m
  freshRow : Fin m
  freshCircle : Fin 2→ Fin d

@[ext] theorem CleanNumericalLabels.ext
    {r : F→ℕ} {a : F→ R ⊕ (Fin 2×Fin 2)} {fc : F→ C} {U : Setoid C} {P : RawPairing r n k}
    {X Y : CleanNumericalLabels r a fc U n k P d m}
    (ho : X.old=Y.old) (hr : X.freshRow=Y.freshRow) (hc : X.freshCircle=Y.freshCircle) : X=Y := by
  cases X;cases Y;cases ho;cases hr;cases hc;rfl

section Labels
variable (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (fc : F→ C) (U : Setoid C)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n k)
  (hP : CrossMates r e f side P)

noncomputable def cleanNumericalLabelsEquiv :
    NumericalLabels r a fc U (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) d m≃
      CleanNumericalLabels r a fc U n k P d m where
  toFun X:={
    old:=(fun q=>X.1 ((rowQuotientEquiv r a e f side π P hP).symm (.inl q)),
      fun q=>X.2 ((circleQuotientEquiv r fc U (endpointIndex e (side 0))
        (endpointIndex f (side 1)) side π P).symm (.inl q)))
    freshRow:=X.1 ((rowQuotientEquiv r a e f side π P hP).symm (.inr 0))
    freshCircle:=fun u=>X.2 ((circleQuotientEquiv r fc U (endpointIndex e (side 0))
      (endpointIndex f (side 1)) side π P).symm (.inr u)) }
  invFun X:=(
    fun q=>Sum.elim X.old.1 (fun _=>X.freshRow) (rowQuotientEquiv r a e f side π P hP q),
    fun q=>Sum.elim X.old.2 X.freshCircle (circleQuotientEquiv r fc U (endpointIndex e (side 0))
      (endpointIndex f (side 1)) side π P q))
  left_inv X:=by
    apply Prod.ext
    · funext q
      obtain ⟨z,rfl⟩:=(rowQuotientEquiv r a e f side π P hP).symm.surjective q
      cases z with
      | inl z=>simp only [Equiv.apply_symm_apply,Sum.elim_inl]
      | inr j=>
        have hj : j=0:=Subsingleton.elim _ _
        subst j
        simp only [Equiv.apply_symm_apply,Sum.elim_inr]
    · funext q
      obtain ⟨z,rfl⟩:=(circleQuotientEquiv r fc U (endpointIndex e (side 0))
        (endpointIndex f (side 1)) side π P).symm.surjective q
      cases z <;> simp only [Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr]
  right_inv X:=by
    apply CleanNumericalLabels.ext
    · apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply,Sum.elim_inl]
    · simp only [Equiv.apply_symm_apply,Sum.elim_inr]
    · funext u;simp only [Equiv.apply_symm_apply,Sum.elim_inr]

include hP in
theorem cleanLabels_old_row
    (X : NumericalLabels r a fc U (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) d m)
    (v : PhysicalRow R n k) :
    (cleanNumericalLabelsEquiv r a fc U e f side π P hP X).old.1 (Quotient.mk _ v)=
      X.1 (Quotient.mk _ (rowEquiv e f (.inl v))) := by
  change X.1 ((rowQuotientEquiv r a e f side π P hP).symm (.inl (Quotient.mk _ v)))=_
  have h:=rowQuotientEquiv_old r a e f side π P hP v
  rw [←h,Equiv.symm_apply_apply]

include hP in
theorem cleanLabels_old_circle
    (X : NumericalLabels r a fc U (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) d m)
    (v : PhysicalCircle C n k) :
    (cleanNumericalLabelsEquiv r a fc U e f side π P hP X).old.2 (Quotient.mk _ v)=
      X.2 (Quotient.mk _ (circleEquiv (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl v))) := by
  change X.2 ((circleQuotientEquiv r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P).symm (.inl (Quotient.mk _ v)))=_
  have h:=circleQuotientEquiv_old r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P v
  rw [←h,Equiv.symm_apply_apply]

include hP in
theorem cleanLabels_new_circle
    (X : NumericalLabels r a fc U (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) d m)
    (j u : Fin 2) :
    (cleanNumericalLabelsEquiv r a fc U e f side π P hP X).freshCircle
      (gramCorePathNewCoordinateLabel π (j,u))=
      X.2 (Quotient.mk _ (circleEquiv (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inr (j,u)))) := by
  change X.2 ((circleQuotientEquiv r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P).symm (.inr (gramCorePathNewCoordinateLabel π (j,u))))=_
  have h:=circleQuotientEquiv_new r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P (j,u)
  rw [←h,Equiv.symm_apply_apply]
end Labels
end EllipsoidFitting.Graph.StationaryTwoWalkSource

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type} [Fintype I] {n k d m : ℕ}
section Product
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)

include hP in
omit [Fintype I] in
theorem clean_chartAdmissible_iff
    (X : ChartLabels τ l s b c (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m) :
    ChartAdmissible τ l s b c (n+1) (k+1) _ X ↔
      ChartAdmissible τ l s b c n k P
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree τ l s b c)
          (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) ⊥ e f side π P hP X).old ∧
      Function.Injective
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree τ l s b c)
          (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) ⊥ e f side π P hP X).freshCircle := by
  let Y:=StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) ⊥ e f side π P hP X
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  have hrow (j : I) (v : Fin (τ j).squares) :
      Y.old.1 (Quotient.mk _ (.inl (.inl ⟨j,v⟩)))=X.1 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) :=
    StationaryTwoWalkSource.cleanLabels_old_row _ _ _ _ e f side π P hP X (.inl (.inl ⟨j,v⟩))
  have hsource (j : I) (v : Fin ((τ j).interior+2)) :
      Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩)))=X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle _ _ _ _ e f side π P hP X (.inl (.inl ⟨j,v⟩))
  have hother (j : {j:I // j≠b ∧ j≠c}) (v : Fin (setLengths l b c 0 0 j.val)) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inl (.inr (.inl ⟨j.val,(v,u)⟩))))=
        X.2 (Quotient.mk _ (.inl (.inr (.inl ⟨j.val,(v,u)⟩)))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle _ _ _ _ e f side π P hP X
      (.inl (.inr (.inl ⟨j.val,(v,u)⟩)))
  have hold (ed : StationaryTwoWalkSource.Edge n k) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (ed,u)))=
        X.2 (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inl ed),u))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle _ _ _ _ e f side π P hP X (.inr (ed,u))
  have hnew (j u : Fin 2) :
      Y.freshCircle (gramCorePathNewCoordinateLabel π (j,u))=
        X.2 (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr j),u))) :=
    StationaryTwoWalkSource.cleanLabels_new_circle _ _ _ _ e f side π P hP X j u
  constructor
  · intro hX
    constructor
    · constructor
      · intro j v w h
        apply hX.sourceRow_injective j
        change Y.old.1 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
          Y.old.1 (Quotient.mk _ (.inl (.inl ⟨j,w⟩))) at h
        change X.1 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
          X.1 (Quotient.mk _ (.inl (.inl ⟨j,w⟩)))
        exact (hrow j v).symm.trans (h.trans (hrow j w))
      · intro j v w h
        apply hX.sourceCircle_injective j
        change Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
          Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩))) at h
        change X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
          X.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩)))
        exact (hsource j v).symm.trans (h.trans (hsource j w))
      · intro j v h
        apply hX.otherGram_distinct j v
        rw [hother,hother] at h
        exact h
      · intro ed h
        apply hX.selectedGram_distinct (StationaryTwoWalkSource.edgeEquiv p q (.inl ed))
        rw [hold,hold] at h
        exact h
    · intro u v h
      have h' : Y.freshCircle (gramCorePathNewCoordinateLabel π (0,u))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (0,v)) := h
      rw [hnew,hnew] at h'
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hX.selectedGram_distinct (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) h')
      · exact False.elim (hX.selectedGram_distinct (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) h'.symm)
      · rfl
  · rintro ⟨hY,hfresh⟩
    constructor
    · intro j v w h
      apply hY.sourceRow_injective j
      change Y.old.1 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
        Y.old.1 (Quotient.mk _ (.inl (.inl ⟨j,w⟩)))
      change X.1 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
        X.1 (Quotient.mk _ (.inl (.inl ⟨j,w⟩))) at h
      exact (hrow j v).trans (h.trans (hrow j w).symm)
    · intro j v w h
      apply hY.sourceCircle_injective j
      change Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
        Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩)))
      change X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
        X.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩))) at h
      exact (hsource j v).trans (h.trans (hsource j w).symm)
    · intro j v h
      apply hY.otherGram_distinct j v
      rw [hother,hother]
      exact h
    · intro ed h
      obtain ⟨z,rfl⟩:=(StationaryTwoWalkSource.edgeEquiv p q).surjective ed
      cases z with
      | inl ed=>
        apply hY.selectedGram_distinct ed
        rw [hold,hold]
        exact h
      | inr j=>
        have hh:=hfresh (show Y.freshCircle (gramCorePathNewCoordinateLabel π (j,0))=
          Y.freshCircle (gramCorePathNewCoordinateLabel π (j,1)) by rw [hnew,hnew];exact h)
        fin_cases j
        · change (0:Fin 2)=1 at hh
          norm_num at hh
        · change π.symm 0=π.symm 1 at hh
          have h01:=π.symm.injective hh
          norm_num at h01

noncomputable def cleanAdmissibleDataEquiv :
    {Y : StationaryTwoWalkSource.CleanNumericalLabels (retainedDegree τ l s b c)
      (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) ⊥ n k P d m //
        ChartAdmissible τ l s b c n k P Y.old ∧ Function.Injective Y.freshCircle}≃
      {O : ChartLabels τ l s b c n k P d m // ChartAdmissible τ l s b c n k P O}×
        (Fin m×(Fin 2↪Fin d)) where
  toFun Y:=(⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun X:=⟨⟨X.1.val,X.2.1,X.2.2⟩,X.1.property,X.2.2.injective⟩
  left_inv Y:=by
    apply Subtype.ext
    apply StationaryTwoWalkSource.CleanNumericalLabels.ext <;> rfl
  right_inv X:=rfl

noncomputable def cleanChartLabelProductEquiv :
    {X : ChartLabels τ l s b c (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m //
      ChartAdmissible τ l s b c (n+1) (k+1) _ X}≃
      {O : ChartLabels τ l s b c n k P d m // ChartAdmissible τ l s b c n k P O}×
        (Fin m×(Fin 2↪Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree τ l s b c)
      (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) ⊥ e f side π P hP)
    (clean_chartAdmissible_iff τ l s b c e f side π P hP)).trans (cleanAdmissibleDataEquiv τ l s b c P)

noncomputable def cleanGeneratedLabelProductEquiv :
    GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m≃
      GeneratedLabels τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) d m×
        (Fin m×(Fin 2↪Fin d)) :=
  (generatedLabelsChartEquiv τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)).trans
      ((cleanChartLabelProductEquiv τ l s b c e f side π P hP).trans
        (Equiv.prodCongr (generatedLabelsChartEquiv τ l s b c hbc n k P).symm (Equiv.refl _)))
end Product
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_no_return` -/

section

/-! Exact no-return transport in the original coupled source chart.
The physical-row predicate, including every retained source slot, is
transported by the full literal slot and row equivalences. -/
namespace EllipsoidFitting.Graph.RowSlotSubstitution

theorem noReturnAt_equiv {A B R S : Type*} (P : A→ A) (Q : B→ B)
    (E : A≃B) (J : R↪S) (row : A→ R) (row' : B→ S)
    (hmate : ∀x,Q (E x)=E (P x)) (hrow : ∀x,row' (E x)=J (row x)) (v : R) :
    NoReturnAt row' Q (J v)↔NoReturnAt row P v := by
  constructor
  · intro h x hx he
    apply h (E x) ((hrow x).trans (congrArg J hx))
    rw [hmate,hrow]
    exact congrArg J he
  · intro h z hz he
    obtain ⟨x,rfl⟩:=E.surjective z
    apply h x (J.injective ((hrow x).symm.trans hz))
    have hh : row' (E (P x))=J v:=by simpa only [hmate] using he
    exact J.injective ((hrow (P x)).symm.trans hh)
end EllipsoidFitting.Graph.RowSlotSubstitution

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
theorem noReturnAt_chart (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (N K : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) N K)
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) N K) :
    RowSlotSubstitution.NoReturnAt
      (fun z : GlobalSlots (sectorDegree τ (setLengths l b c N K) s)=>factorRow τ (setLengths l b c N K) z.1)
      (rawPairingEquiv τ l s b c hbc N K P).val (rowEquiv τ l b c hbc N K v)↔
      RowSlotSubstitution.NoReturnAt
        (fun z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) N K)=>
          StationaryTwoWalkSource.factorRow (retainedAttachment τ l b c) N K z.1) P.val v :=
  RowSlotSubstitution.noReturnAt_equiv P.val (rawPairingEquiv τ l s b c hbc N K P).val
    (slotEquiv τ l s b c hbc N K) (rowEquiv τ l b c hbc N K).toEmbedding _ _
    (rawPairingEquiv_mate τ l s b c hbc N K P)
    (fun z=>(slotRow_chart τ l s b c hbc N K z).symm) v

section Insertion
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "Q₀" => StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
  (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P
local notation "Q" => rawPairingEquiv τ l s b c hbc (n+1) (k+1) Q₀

include hP in
omit [Fintype I] in
theorem clean_noReturn_old_iff (v : Row τ low) :
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (sectorDegree τ up s)=>factorRow τ up z.1)
      (Q).val (oldRowMap τ l b c hbc e f v)↔
      RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (sectorDegree τ low s)=>factorRow τ low z.1)
        (rawPairingEquiv τ l s b c hbc n k P).val v := by
  let v₀:=(rowEquiv τ l b c hbc n k).symm v
  have hu:=noReturnAt_chart τ l s b c hbc (n+1) (k+1) Q₀
    (StationaryTwoWalkSource.rowEquiv e f (.inl v₀))
  have hg:=(StationaryTwoWalkSource.clean_noReturn_old_iff_and_fresh (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) e f side π P hP).1 v₀
  have hl:=noReturnAt_chart τ l s b c hbc n k P v₀
  simpa only [v₀,oldRowMap,Equiv.apply_symm_apply] using hu.trans (hg.trans hl.symm)

include hP in
omit [Fintype I] in
theorem clean_noReturn_fresh (j : Fin 2) :
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (sectorDegree τ up s)=>factorRow τ up z.1)
      (Q).val (freshRow τ l b c hbc e f j) := by
  apply (noReturnAt_chart τ l s b c hbc (n+1) (k+1) Q₀
    (StationaryTwoWalkSource.rowEquiv e f (.inr j))).mpr
  exact (StationaryTwoWalkSource.clean_noReturn_old_iff_and_fresh (retainedDegree τ l s b c)
    (retainedAttachment τ l b c) e f side π P hP).2 j
end Insertion
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_reverse_eligibility` -/

section

/-! Reverse eligibility of a literal arbitrary-upper Schur word. The
physical support is transported through the actual chart and coordinate
properness follows from its original admissible numerical labels. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open CompressedLiftGram
variable {F R C : Type} [Fintype R] {n k : ℕ}

theorem erased_crossMates_of_fresh_support_two (r : F→ℕ)
    (a : F→ R ⊕ (Fin 2×Fin 2)) (fc : F→ C) (V : Setoid C)
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (U : RawPairing r (n+1) (k+1))
    (hnew : CleanFreshMates r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π U)
    (hcard : (quotientPhysicalSupport (rowSetoid r a (n+1) (k+1) U)
      (Quotient.mk _ (rowEquiv e f (.inr 0)))).card=2)
    (hp : ∀(ed : Edge (n+1) (k+1)) (u v : Fin 2),
      (circleSetoid r fc (n+1) (k+1) V U).r (.inr (ed,u)) (.inr (ed,v))→ u=v) :
    CrossMates r e f side
      (rawEraseClean r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π U hnew) := by
  apply crossMates_of_fresh_support_two r a fc V e f side π
  · rw [rawEraseClean_rebuild]
    exact hcard
  · rw [rawEraseClean_rebuild]
    exact hp
end EllipsoidFitting.Graph.StationaryTwoWalkSource

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type} [Fintype I] {d m n k : ℕ}
section Chart
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)

theorem row_support_card_chart (N K : ℕ)
    (Q : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) N K)
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) N K) :
    (quotientPhysicalSupport (StationaryTwoWalkSource.rowSetoid (retainedDegree τ l s b c)
      (retainedAttachment τ l b c) N K Q) (Quotient.mk _ v)).card=
    (quotientPhysicalSupport (rowSetoid τ (setLengths l b c N K) s
      (rawPairingEquiv τ l s b c hbc N K Q))
        (Quotient.mk _ (rowEquiv τ l b c hbc N K v))).card := by
  have hh:=Nat.card_congr (rowFiberChartEquiv τ l s b c hbc N K Q v)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,
    StationaryTwoWalkSource.RowFiber,quotientPhysicalSupport,Quotient.eq] using hh

omit [Fintype I] in
theorem generatedLabels_selected_coordinate_proper (N K : ℕ)
    (Q : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) N K)
    (X : GeneratedLabels τ (setLengths l b c N K) s (rawPairingEquiv τ l s b c hbc N K Q) d m)
    (ed : StationaryTwoWalkSource.Edge N K) (u v : Fin 2)
    (hr : (StationaryTwoWalkSource.circleSetoid (retainedDegree τ l s b c)
      (retainedFactorCircle τ l b c) N K ⊥ Q).r (.inr (ed,u)) (.inr (ed,v))) : u=v := by
  let Y:=generatedLabelsToChart τ l s b c hbc N K Q X
  have hh:=congrArg Y.val.2 (Quotient.sound hr)
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (Y.property.selectedGram_distinct ed hh)
  · exact False.elim (Y.property.selectedGram_distinct ed hh.symm)
  · rfl

theorem actual_erased_crossMates (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (π : Equiv.Perm (Fin 2))
    (Q : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) (n+1) (k+1))
    (X : GeneratedLabels τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1) Q) d m)
    (hnew : StationaryTwoWalkSource.CleanFreshMates (retainedDegree τ l s b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π Q)
    (hcard : (quotientPhysicalSupport (rowSetoid τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1) Q))
        (Quotient.mk _ (freshRow τ l b c hbc e f 0))).card=2) :
    StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side
      (StationaryTwoWalkSource.rawEraseClean (retainedDegree τ l s b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π Q hnew) := by
  apply StationaryTwoWalkSource.erased_crossMates_of_fresh_support_two
    (retainedDegree τ l s b c) (retainedAttachment τ l b c)
    (retainedFactorCircle τ l b c) ⊥ e f side π Q hnew
  · rw [row_support_card_chart τ l s b c hbc]
    exact hcard
  · exact generatedLabels_selected_coordinate_proper τ l s b c hbc (n+1) (k+1) Q X
end Chart
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_row_nonsingleton` -/

section

/-! The genuine full physical-row nonsingleton predicate is preserved
by the distinct-copy clean cell. The sole new class contains exactly
the two fresh positions; every old class has its exact old support. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
variable {F R : Type} {n k : ℕ}
section Rows
variable (r : F→ℕ) (a : F→ R⊕(Fin 2×Fin 2)) (e : Fin n) (f : Fin k)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n k)
  (hP : CrossMates r e f side P)
include hP

theorem noSingletonPhysicalRows_iff :
    (∀v : PhysicalRow R (n+1) (k+1),∃w,w≠v ∧
      (rowSetoid r a (n+1) (k+1)
        (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)).r w v)↔
    (∀v : PhysicalRow R n k,∃w,w≠v ∧ (rowSetoid r a n k P).r w v) := by
  constructor
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (rowEquiv e f (.inl v))
    obtain ⟨z,hz⟩:=(oldRowFiberEquiv r a e f side π P hP v).surjective ⟨w,hr⟩
    refine ⟨z.val,?_,z.property⟩
    intro he
    apply hw
    have hh:=congrArg Subtype.val hz
    change rowEquiv e f (.inl z.val)=w at hh
    rw [he] at hh
    exact hh.symm
  · intro h v
    obtain ⟨z,rfl⟩:=(rowEquiv e f).surjective v
    cases z with
    | inl v=>
      obtain ⟨w,hw,hr⟩:=h v
      refine ⟨rowEquiv e f (.inl w),?_,rowSetoid_old_lift r a e f side π P hP hr⟩
      intro he
      exact hw (Sum.inl.inj ((rowEquiv e f).injective he))
    | inr j=>
      refine ⟨rowEquiv e f (.inr j.rev),?_,fresh_rows_related r a e f side π P j.rev j⟩
      intro he
      have hh:=Sum.inr.inj ((rowEquiv e f).injective he)
      fin_cases j <;> norm_num at hh
end Rows
end EllipsoidFitting.Graph.StationaryTwoWalkSource

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
private theorem noSingletonPhysicalRows_chart_iff (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b c : I) (hbc : b≠c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k) :
    NoSingletonPhysicalRows τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P)↔
      ∀v : StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n k,∃w,w≠v ∧
        (StationaryTwoWalkSource.rowSetoid (retainedDegree τ l s b c)
          (retainedAttachment τ l b c) n k P).r w v := by
  let E:=rowEquiv τ l b c hbc n k
  constructor
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (E v)
    refine ⟨E.symm w,?_,?_⟩
    · intro he
      apply hw
      have hh:=congrArg E he
      simpa only [Equiv.apply_symm_apply] using hh
    · apply (rowSetoid_chart_iff τ l s b c hbc n k P _ _).mpr
      simpa only [E,Equiv.apply_symm_apply] using hr
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (E.symm v)
    refine ⟨E w,?_,?_⟩
    · intro he
      apply hw
      have hh:=congrArg E.symm he
      simpa only [Equiv.symm_apply_apply] using hh
    · have hh:=(rowSetoid_chart_iff τ l s b c hbc n k P _ _).mp hr
      simpa only [E,Equiv.apply_symm_apply] using hh

omit [Fintype I] in
theorem clean_noSingletonPhysicalRows_iff (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k)
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P) :
    NoSingletonPhysicalRows τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P))↔
      NoSingletonPhysicalRows τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) := by
  rw [noSingletonPhysicalRows_chart_iff,noSingletonPhysicalRows_chart_iff]
  exact StationaryTwoWalkSource.noSingletonPhysicalRows_iff
    (retainedDegree τ l s b c) (retainedAttachment τ l b c) e f side π P hP

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
