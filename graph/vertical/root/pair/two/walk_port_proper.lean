import graph.vertical.root.pair.two.walk
import graph.vertical.root.pair.generated.label_equiv
import graph.offdiag.schur.two.walk
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.core.path_finite_weight
import graph.vertical.root.pair.source.collision_expansion

/-!
# Walk port proper

This module collects the following parts, each in its own section:

- `walk_label_chart`: Exact numerical admissibility in the genuine three-sector chart. The protected root row, all four extra source circles and both outer trace ports are retained. Unrelated numerical classes may coincide
- `walk_dimension`: Exact generated deficit of a genuine three-sector clean insertion. The circle quotient includes the original cyclic trace relations. The original edge count, row classes and circle classes are compute
- `walk_label_product`: Exact original root-pair numerical label fibers for a clean unit. The actual protected row and outer trace-port inequalities persist; only one free row and one unequal pair of circle labels are added.
- `walk_clean_weight`: Exact complete numerical mass of a genuine root-pair clean cell. All actual anchored/source/outer-port admissibility remains in the old label family. Both literal port orientations are summed before u
- `walk_port_proper`: The actual outer/Gram inequalities through a clean two-walk chart, without any source-injection hypothesis. This is the predicate retained on contracted collision labels. No coordinate or source filte
-/

/-! ## `walk_label_chart` -/

section

/-! Exact numerical admissibility in the genuine three-sector chart.
The protected root row, all four extra source circles and both outer
trace ports are retained. Unrelated numerical classes may coincide. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other)
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable def protectedChartRow (τ : I→ FramedShape) (l : I→ℕ) (b c : I)
    (n h : ℕ) (j : I) (v : Fin ((τ j).squares+1)) :
    StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n h :=
  Fin.cases (StationaryTwoWalkSource.factorRow (retainedAttachment τ l b c) n h
    (.inl ⟨j,.inl (.inr 2)⟩)) (fun q=>.inl (.inl ⟨j,q⟩)) v

omit [Fintype I] in
@[simp] theorem rowEquiv_protectedChartRow (τ : I→ FramedShape) (l : I→ℕ) (b c : I)
    (hbc : b≠c) (n h : ℕ) (j : I) (v : Fin ((τ j).squares+1)) :
    rowEquiv τ l b c hbc n h (protectedChartRow τ l b c n h j v)=
      protectedSourcePhysicalRow τ (setLengths l b c n h) j v := by
  refine Fin.cases ?_ (fun q=>?_) v
  · exact factorRow_chart τ l b c hbc n h (.inl ⟨j,.inl (.inr 2)⟩)
  · rfl

omit [Fintype I] in
@[simp] theorem rowQuotientChartEquiv_mk (τ : I→ FramedShape) (k : I→ Fin 3)
    (l : I→ℕ) (b c : I) (hbc : b≠c) (n h : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ k l b c) n h)
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow τ l b c) n h) :
    rowQuotientChartEquiv τ k l b c hbc n h P (Quotient.mk _ v)=
      Quotient.mk _ (rowEquiv τ l b c hbc n h v) := rfl

abbrev ChartLabels (τ : I→ FramedShape) (k : I→ Fin 3) (l : I→ℕ) (b c : I)
    (n h : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ k l b c) n h) (d m : ℕ) :=
  StationaryTwoWalkSource.NumericalLabels (retainedDegree τ k l b c) (retainedAttachment τ l b c)
    (retainedFactorCircle τ l b c) (retainedTraceSetoid τ l b c next) n h P d m

structure ChartAdmissible (τ : I→ FramedShape) (k : I→ Fin 3) (l : I→ℕ) (b c : I)
    (n h : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ k l b c) n h)
    (X : ChartLabels τ k l b c n h next P d m) : Prop where
  sourceRow_injective : ∀j,Function.Injective (fun v : Fin ((τ j).squares+1)=>
    X.1 (Quotient.mk _ (protectedChartRow τ l b c n h j v)))
  sourceCircle_injective : ∀j,Function.Injective (fun v : Fin ((τ j).interior+4)=>
    X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))))
  outer_distinct : ∀j,X.2 (Quotient.mk _ (.inl (.inr (.inl (j,0)))))≠
    X.2 (Quotient.mk _ (.inl (.inr (.inl (j,1)))))
  otherGram_distinct : ∀j:{j:I // j≠b ∧ j≠c},∀e:Fin (setLengths l b c 0 0 j.val),
    X.2 (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(e,0)⟩))))≠
      X.2 (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(e,1)⟩))))
  selectedGram_distinct : ∀ed:StationaryTwoWalkSource.Edge n h,
    X.2 (Quotient.mk _ (.inr (ed,0)))≠X.2 (Quotient.mk _ (.inr (ed,1)))

noncomputable def numericalLabelsEquiv (τ : I→ FramedShape) (k : I→ Fin 3)
    (l : I→ℕ) (b c : I) (hbc : b≠c) (n h : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ k l b c) n h) :
    ((Quotient (generatedRowSetoid τ k (setLengths l b c n h) (rawPairingEquiv τ k l b c hbc n h P))→ Fin m)×
      (Quotient (generatedCircleSetoid τ k (setLengths l b c n h) next (rawPairingEquiv τ k l b c hbc n h P))→ Fin d))≃
      ChartLabels τ k l b c n h next P d m where
  toFun X:=(fun q=>X.1 (rowQuotientChartEquiv τ k l b c hbc n h P q),
    fun q=>X.2 (circleQuotientChartEquiv τ k l b c hbc n h next P q))
  invFun X:=(fun q=>X.1 ((rowQuotientChartEquiv τ k l b c hbc n h P).symm q),
    fun q=>X.2 ((circleQuotientChartEquiv τ k l b c hbc n h next P).symm q))
  left_inv X:=by apply Prod.ext <;> funext q <;> simp only [Equiv.apply_symm_apply]
  right_inv X:=by apply Prod.ext <;> funext q <;> simp only [Equiv.symm_apply_apply]

noncomputable def generatedLabelsToChart (τ : I→ FramedShape) (k : I→ Fin 3)
    (l : I→ℕ) (b c : I) (hbc : b≠c) (n h : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ k l b c) n h)
    (X : GeneratedClassLabels τ k (setLengths l b c n h) next (rawPairingEquiv τ k l b c hbc n h P) d m) :
    {Y : ChartLabels τ k l b c n h next P d m // ChartAdmissible τ k l b c n h next P Y} := by
  refine ⟨numericalLabelsEquiv τ k l b c hbc n h next P (X.row,X.circle),?_⟩
  constructor
  · intro j
    change Function.Injective (fun v : Fin ((τ j).squares+1)=>
      X.row (rowQuotientChartEquiv τ k l b c hbc n h P
        (Quotient.mk _ (protectedChartRow τ l b c n h j v))))
    simpa only [rowQuotientChartEquiv_mk,rowEquiv_protectedChartRow,
      generatedSourceRowClass] using X.sourceRow_injective j
  · exact X.sourceCircle_injective
  · exact X.outer_distinct
  · intro j e
    let e' : Fin (setLengths l b c n h j.val):=⟨e.val,by
      simpa only [setLengths_other l b c j.val 0 0 j.property.1 j.property.2,
        setLengths_other l b c j.val n h j.property.1 j.property.2] using e.isLt⟩
    have hh:=X.gram_distinct j.val e'
    simpa [numericalLabelsEquiv,circleQuotientChartEquiv_mk,circleEquiv,circleForward,
      j.property.1,j.property.2,e'] using hh
  · intro ed
    cases ed with
    | inl e=>exact X.gram_distinct b ⟨e.val,by simpa only [setLengths_left l b c hbc n h] using e.isLt⟩
    | inr e=>exact X.gram_distinct c ⟨e.val,by simpa only [setLengths_right] using e.isLt⟩

noncomputable def chartToGenerated (τ : I→ FramedShape) (k : I→ Fin 3)
    (l : I→ℕ) (b c : I) (hbc : b≠c) (n h : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ k l b c) n h)
    (X : {Y : ChartLabels τ k l b c n h next P d m // ChartAdmissible τ k l b c n h next P Y}) :
    GeneratedClassLabels τ k (setLengths l b c n h) next (rawPairingEquiv τ k l b c hbc n h P) d m where
  row:=((numericalLabelsEquiv τ k l b c hbc n h next P).symm X.val).1
  circle:=((numericalLabelsEquiv τ k l b c hbc n h next P).symm X.val).2
  sourceRow_injective:=by
    intro j v w hh
    apply X.property.sourceRow_injective j
    have hv:=rowQuotientChartEquiv_mk τ k l b c hbc n h P (protectedChartRow τ l b c n h j v)
    have hw:=rowQuotientChartEquiv_mk τ k l b c hbc n h P (protectedChartRow τ l b c n h j w)
    rw [rowEquiv_protectedChartRow] at hv hw
    change X.val.1 ((rowQuotientChartEquiv τ k l b c hbc n h P).symm
      (Quotient.mk _ (protectedSourcePhysicalRow τ _ j v)))=
      X.val.1 ((rowQuotientChartEquiv τ k l b c hbc n h P).symm
      (Quotient.mk _ (protectedSourcePhysicalRow τ _ j w))) at hh
    rw [←hv,←hw,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
    exact hh
  sourceCircle_injective:=X.property.sourceCircle_injective
  outer_distinct:=X.property.outer_distinct
  gram_distinct:=by
    intro j e
    by_cases hjb : j=b
    · subst j
      have hh:=X.property.selectedGram_distinct (.inl ⟨e.val,by
        simpa only [setLengths_left l b c hbc n h] using e.isLt⟩)
      simpa [numericalLabelsEquiv,circleQuotientChartEquiv_symm_mk,circleEquiv,circleBackward] using hh
    · by_cases hjc : j=c
      · subst j
        have hh:=X.property.selectedGram_distinct (.inr ⟨e.val,by
          simpa only [setLengths_right] using e.isLt⟩)
        simpa [numericalLabelsEquiv,circleQuotientChartEquiv_symm_mk,circleEquiv,circleBackward,Ne.symm hbc] using hh
      · have hh:=X.property.otherGram_distinct ⟨j,hjb,hjc⟩ ⟨e.val,by
          simpa only [setLengths_other l b c j 0 0 hjb hjc,
            setLengths_other l b c j n h hjb hjc] using e.isLt⟩
        simpa [numericalLabelsEquiv,circleQuotientChartEquiv_symm_mk,circleEquiv,circleBackward,hjb,hjc] using hh

noncomputable def generatedLabelsChartEquiv (τ : I→ FramedShape) (k : I→ Fin 3)
    (l : I→ℕ) (b c : I) (hbc : b≠c) (n h : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ k l b c) n h) :
    GeneratedClassLabels τ k (setLengths l b c n h) next (rawPairingEquiv τ k l b c hbc n h P) d m≃
      {Y : ChartLabels τ k l b c n h next P d m // ChartAdmissible τ k l b c n h next P Y} where
  toFun:=generatedLabelsToChart τ k l b c hbc n h next P
  invFun:=chartToGenerated τ k l b c hbc n h next P
  left_inv X:=by
    apply GeneratedClassLabels.ext
    · exact congrArg Prod.fst ((numericalLabelsEquiv τ k l b c hbc n h next P).symm_apply_apply (X.row,X.circle))
    · exact congrArg Prod.snd ((numericalLabelsEquiv τ k l b c hbc n h next P).symm_apply_apply (X.row,X.circle))
  right_inv X:=by
    apply Subtype.ext
    exact (numericalLabelsEquiv τ k l b c hbc n h next P).apply_symm_apply X.val

end EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk

end

/-! ## `walk_dimension` -/

section

/-! Exact generated deficit of a genuine three-sector clean insertion.
The circle quotient includes the original cyclic trace relations.
The original edge count, row classes and circle classes are computed;
no numerical class separation is imposed as a premise. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other)
variable {I : Type} [Fintype I] {n k : ℕ}
section Dimension
variable (τ : I→ FramedShape) (κ : I→ Fin 3) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (next : I→ I) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ κ l b c) n k)
local notation "Plo"=>rawPairingEquiv τ κ l b c hbc n k P
local notation "Pup"=>rawPairingEquiv τ κ l b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ κ l b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)

noncomputable def insertedRowQuotientEquiv
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ κ l b c) e f side P) :
    Quotient (generatedRowSetoid τ κ (setLengths l b c (n+1) (k+1)) Pup)≃
      Quotient (generatedRowSetoid τ κ (setLengths l b c n k) Plo)⊕Fin 1 :=
  (rowQuotientChartEquiv τ κ l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert _ _ _ side π P)).symm.trans
      ((StationaryTwoWalkSource.rowQuotientEquiv (retainedDegree τ κ l b c)
        (retainedAttachment τ l b c) e f side π P hP).trans
          (Equiv.sumCongr (rowQuotientChartEquiv τ κ l b c hbc n k P) (Equiv.refl _)))

theorem clean_circle_classes_card :
    generatedCircleCount τ κ (setLengths l b c (n+1) (k+1)) next Pup=
      generatedCircleCount τ κ (setLengths l b c n k) next Plo+2 := by
  unfold generatedCircleCount
  rw [Nat.card_congr (insertedCircleQuotientEquiv τ κ l b c hbc next
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P),Nat.card_sum,Nat.card_fin]

theorem clean_row_classes_card
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ κ l b c) e f side P) :
    generatedRowCount τ κ (setLengths l b c (n+1) (k+1)) Pup=
      generatedRowCount τ κ (setLengths l b c n k) Plo+1 := by
  unfold generatedRowCount
  rw [Nat.card_congr (insertedRowQuotientEquiv τ κ l b c hbc e f side π P hP),
    Nat.card_sum,Nat.card_fin]

include hbc in
theorem clean_edge_count :
    generatedClassEdgeCount τ (setLengths l b c (n+1) (k+1))=
      generatedClassEdgeCount τ (setLengths l b c n k)+2 := by
  have hl (j : I) : setLengths l b c (n+1) (k+1) j=
      setLengths l b c n k j+(if j=b then 1 else 0)+(if j=c then 1 else 0):=by
    by_cases hjb : j=b
    · subst j
      simp [hbc]
    · by_cases hjc : j=c
      · subst j
        simp [setLengths_right,Ne.symm hbc]
      · simp [hjb,hjc]
  calc
    _=∑j : I,(((τ j).squares+2+setLengths l b c n k j)+
        (if j=b then 1 else 0)+(if j=c then 1 else 0)):=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hl]
      omega
    _=_:=by simp [Finset.sum_add_distrib,generatedClassEdgeCount]

theorem clean_generated_dimension_deficit
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ κ l b c) e f side P) :
    generatedClassDeficit τ κ (setLengths l b c (n+1) (k+1)) next Pup=
      generatedClassDeficit τ κ (setLengths l b c n k) next Plo := by
  unfold generatedClassDeficit
  rw [clean_edge_count τ l b c hbc,clean_row_classes_card τ κ l b c hbc e f side π P hP,
    clean_circle_classes_card τ κ l b c hbc next e f side π P]
  push_cast
  ring
end Dimension
end EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk

end

/-! ## `walk_label_product` -/

section

/-! Exact original root-pair numerical label fibers for a clean unit.
The actual protected row and outer trace-port inequalities persist;
only one free row and one unequal pair of circle labels are added. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {I : Type} {n k : ℕ}

private theorem retainedFactorRow_insert (τ : I→ FramedShape) (l : I→ℕ) (b c : I)
    (e : Fin n) (f : Fin k) (z : RetainedFactor τ l b c) :
    StationaryTwoWalkSource.rowEquiv e f
      (.inl (StationaryTwoWalkSource.factorRow (retainedAttachment τ l b c) n k (.inl z)))=
        StationaryTwoWalkSource.factorRow (retainedAttachment τ l b c) (n+1) (k+1) (.inl z) := by
  cases hz : retainedAttachment τ l b c z with
  | inl v=>simp only [StationaryTwoWalkSource.factorRow,hz,Sum.map_inl,id_eq,
      StationaryTwoWalkSource.rowEquiv_old_source]
  | inr v=>
    rcases v with ⟨j,t⟩
    fin_cases j <;> fin_cases t
    all_goals simp [StationaryTwoWalkSource.factorRow,hz,StationaryTwoWalkSource.walkEndpoint,
      StationaryTwoWalkSource.oldPosition_zero,StationaryTwoWalkSource.oldPosition_last]

private theorem protectedChartRow_insert (τ : I→ FramedShape) (l : I→ℕ) (b c : I)
    (e : Fin n) (f : Fin k) (j : I) (v : Fin ((τ j).squares+1)) :
    StationaryTwoWalkSource.rowEquiv e f (.inl (protectedChartRow τ l b c n k j v))=
      protectedChartRow τ l b c (n+1) (k+1) j v := by
  refine Fin.cases ?_ (fun q=>?_) v
  · exact retainedFactorRow_insert τ l b c e f ⟨j,.inl (.inr 2)⟩
  · rfl
end EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {I : Type} [Fintype I] {n k d m : ℕ}
section Product
variable (τ : I→ FramedShape) (l : I→ℕ) (κ : I→ Fin 3) (next : I→ I) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ κ l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ κ l b c) e f side P)

include hP in
omit [Fintype I] in
theorem clean_chartAdmissible_iff
    (X : ChartLabels τ κ l b c (n+1) (k+1) next
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ κ l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m) :
    ChartAdmissible τ κ l b c (n+1) (k+1) next _ X ↔
      ChartAdmissible τ κ l b c n k next P
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree τ κ l b c)
          (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) (retainedTraceSetoid τ l b c next) e f side π P hP X).old ∧
      Function.Injective
        (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree τ κ l b c)
          (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) (retainedTraceSetoid τ l b c next) e f side π P hP X).freshCircle := by
  let Y:=StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree τ κ l b c)
    (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) (retainedTraceSetoid τ l b c next) e f side π P hP X
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  have hrow (j : I) (v : Fin ((τ j).squares+1)) :
      Y.old.1 (Quotient.mk _ (protectedChartRow τ l b c n k j v))=
        X.1 (Quotient.mk _ (protectedChartRow τ l b c (n+1) (k+1) j v)) := by
    have he:=StationaryTwoWalkSource.cleanLabels_old_row _ _ _ _ e f side π P hP X
      (protectedChartRow τ l b c n k j v)
    exact he.trans (congrArg (fun z=>X.1 (Quotient.mk _ z))
      (protectedChartRow_insert τ l b c e f j v))
  have hsource (j : I) (v : Fin ((τ j).interior+4)) :
      Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩)))=X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle _ _ _ _ e f side π P hP X (.inl (.inl ⟨j,v⟩))
  have houter (j : I) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inl (.inr (.inl (j,u)))))=
        X.2 (Quotient.mk _ (.inl (.inr (.inl (j,u))))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle _ _ _ _ e f side π P hP X
      (.inl (.inr (.inl (j,u))))
  have hother (j : {j:I // j≠b ∧ j≠c}) (v : Fin (setLengths l b c 0 0 j.val)) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(v,u)⟩))))=
        X.2 (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(v,u)⟩)))) :=
    StationaryTwoWalkSource.cleanLabels_old_circle _ _ _ _ e f side π P hP X
      (.inl (.inr (.inr ⟨j.val,(v,u)⟩)))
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
        change Y.old.1 (Quotient.mk _ (protectedChartRow τ l b c n k j v)) =
          Y.old.1 (Quotient.mk _ (protectedChartRow τ l b c n k j w)) at h
        change X.1 (Quotient.mk _ (protectedChartRow τ l b c (n+1) (k+1) j v)) =
          X.1 (Quotient.mk _ (protectedChartRow τ l b c (n+1) (k+1) j w))
        exact (hrow j v).symm.trans (h.trans (hrow j w))
      · intro j v w h
        apply hX.sourceCircle_injective j
        change Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
          Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩))) at h
        change X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
          X.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩)))
        exact (hsource j v).symm.trans (h.trans (hsource j w))
      · intro j h
        apply hX.outer_distinct j
        rw [houter,houter] at h
        exact h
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
      change Y.old.1 (Quotient.mk _ (protectedChartRow τ l b c n k j v)) =
        Y.old.1 (Quotient.mk _ (protectedChartRow τ l b c n k j w))
      change X.1 (Quotient.mk _ (protectedChartRow τ l b c (n+1) (k+1) j v)) =
        X.1 (Quotient.mk _ (protectedChartRow τ l b c (n+1) (k+1) j w)) at h
      exact (hrow j v).trans (h.trans (hrow j w).symm)
    · intro j v w h
      apply hY.sourceCircle_injective j
      change Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
        Y.old.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩)))
      change X.2 (Quotient.mk _ (.inl (.inl ⟨j,v⟩))) =
        X.2 (Quotient.mk _ (.inl (.inl ⟨j,w⟩))) at h
      exact (hsource j v).trans (h.trans (hsource j w).symm)
    · intro j h
      apply hY.outer_distinct j
      rw [houter,houter]
      exact h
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
    {Y : StationaryTwoWalkSource.CleanNumericalLabels (retainedDegree τ κ l b c)
      (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) (retainedTraceSetoid τ l b c next) n k P d m //
        ChartAdmissible τ κ l b c n k next P Y.old ∧ Function.Injective Y.freshCircle}≃
      {O : ChartLabels τ κ l b c n k next P d m // ChartAdmissible τ κ l b c n k next P O}×
        (Fin m×(Fin 2↪Fin d)) where
  toFun Y:=(⟨Y.val.old,Y.property.1⟩,(Y.val.freshRow,⟨Y.val.freshCircle,Y.property.2⟩))
  invFun X:=⟨⟨X.1.val,X.2.1,X.2.2⟩,X.1.property,X.2.2.injective⟩
  left_inv Y:=by
    apply Subtype.ext
    apply StationaryTwoWalkSource.CleanNumericalLabels.ext <;> rfl
  right_inv X:=rfl

noncomputable def cleanChartLabelProductEquiv :
    {X : ChartLabels τ κ l b c (n+1) (k+1) next
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ κ l b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) d m //
      ChartAdmissible τ κ l b c (n+1) (k+1) next _ X}≃
      {O : ChartLabels τ κ l b c n k next P d m // ChartAdmissible τ κ l b c n k next P O}×
        (Fin m×(Fin 2↪Fin d)) :=
  (Equiv.subtypeEquiv
    (StationaryTwoWalkSource.cleanNumericalLabelsEquiv (retainedDegree τ κ l b c)
      (retainedAttachment τ l b c) (retainedFactorCircle τ l b c) (retainedTraceSetoid τ l b c next) e f side π P hP)
    (clean_chartAdmissible_iff τ l κ next b c e f side π P hP)).trans (cleanAdmissibleDataEquiv τ l κ next b c P)

noncomputable def cleanGeneratedLabelProductEquiv :
    GeneratedClassLabels τ κ (setLengths l b c (n+1) (k+1)) next
      (rawPairingEquiv τ κ l b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ κ l b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m≃
      GeneratedClassLabels τ κ (setLengths l b c n k) next (rawPairingEquiv τ κ l b c hbc n k P) d m×
        (Fin m×(Fin 2↪Fin d)) :=
  (generatedLabelsChartEquiv τ κ l b c hbc (n+1) (k+1) next
    (StationaryTwoWalkSource.rawInsert (retainedDegree τ κ l b c)
      (StationaryTwoWalkSource.endpointIndex e (side 0)) (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)).trans
      ((cleanChartLabelProductEquiv τ l κ next b c e f side π P hP).trans
        (Equiv.prodCongr (generatedLabelsChartEquiv τ κ l b c hbc n k next P).symm (Equiv.refl _)))
end Product
end EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk

end

/-! ## `walk_clean_weight` -/

section

/-! Exact complete numerical mass of a genuine root-pair clean cell.
All actual anchored/source/outer-port admissibility remains in the old
label family. Both literal port orientations are summed before using
the normalized finite-feature weight. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {I : Type} [Fintype I] {n k d m : ℕ}
section Weight
variable (τ : I→ FramedShape) (κ : I→ Fin 3) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (next : I→ I) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ κ l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ κ l b c) e f side P)
local notation "lo"=>setLengths l b c n k
local notation "up"=>setLengths l b c (n+1) (k+1)
local notation "Plo"=>rawPairingEquiv τ κ l b c hbc n k P
local notation "Pup"=>rawPairingEquiv τ κ l b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert (retainedDegree τ κ l b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)

include hP in
omit [Fintype I] in
theorem cleanGeneratedLabels_card :
    Nat.card (GeneratedClassLabels τ κ up next Pup d m)=
      Nat.card (GeneratedClassLabels τ κ lo next Plo d m)*m*d.descFactorial 2 := by
  have hemb : Nat.card (Fin 2↪Fin d)=d.descFactorial 2:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [Nat.card_congr (cleanGeneratedLabelProductEquiv τ l κ next b c hbc e f side π P hP),
    Nat.card_prod,Nat.card_prod,Nat.card_fin,hemb]
  ring

include hP in
omit [Fintype I] in
theorem clean_normalized_label_mass (N : ℕ) :
    (Nat.card (GeneratedClassLabels τ κ up next Pup d m) : ℝ)*(d : ℝ)⁻¹^(2*(N+2))=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        ((Nat.card (GeneratedClassLabels τ κ lo next Plo d m) : ℝ)*(d : ℝ)⁻¹^(2*N)) := by
  rw [cleanGeneratedLabels_card τ κ l b c hbc next e f side π P hP,
    Nat.cast_mul,Nat.cast_mul,Nat.mul_add,pow_add]
  ring

include hP in
omit [Fintype I] in
theorem clean_normalized_label_mass_sum_orientations (N : ℕ) :
    (∑π : Equiv.Perm (Fin 2),
      (Nat.card (GeneratedClassLabels τ κ up next
        (rawPairingEquiv τ κ l b c hbc (n+1) (k+1)
          (StationaryTwoWalkSource.rawInsert (retainedDegree τ κ l b c)
            (StationaryTwoWalkSource.endpointIndex e (side 0))
            (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) d m) : ℝ)*
              (d : ℝ)⁻¹^(2*(N+2)))=
      ((2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        ((Nat.card (GeneratedClassLabels τ κ lo next Plo d m) : ℝ)*(d : ℝ)⁻¹^(2*N)) := by
  simp only [clean_normalized_label_mass τ κ l b c hbc next e f side _ P hP N,
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Weight
end EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk

end

/-! ## `walk_port_proper` -/

section

/-! The actual outer/Gram inequalities through a clean two-walk chart,
without any source-injection hypothesis. This is the predicate retained
on contracted collision labels. No coordinate or source filter is dropped. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right setLengths_other)
variable {I : Type} [Fintype I] {n k d : ℕ}

abbrev ChartCircleLabels (τ : I→ FramedShape) (κ : I→ Fin 3) (l : I→ℕ)
    (b c : I) (n k : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ κ l b c) n k) (d : ℕ):=
  Quotient (StationaryTwoWalkSource.circleSetoid (retainedDegree τ κ l b c)
    (retainedFactorCircle τ l b c) n k (retainedTraceSetoid τ l b c next) P)→ Fin d

def ChartPortProper (τ : I→ FramedShape) (κ : I→ Fin 3) (l : I→ℕ)
    (b c : I) (n k : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ κ l b c) n k)
    (g : ChartCircleLabels τ κ l b c n k next P d) : Prop:=
  (∀j,g (Quotient.mk _ (.inl (.inr (.inl (j,0)))))≠
    g (Quotient.mk _ (.inl (.inr (.inl (j,1))))))∧
  (∀j : {j : I //j≠b∧j≠c},∀e : Fin (setLengths l b c 0 0 j.val),
    g (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(e,0)⟩))))≠
      g (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(e,1)⟩)))))∧
  ∀e : StationaryTwoWalkSource.Edge n k,
    g (Quotient.mk _ (.inr (e,0)))≠g (Quotient.mk _ (.inr (e,1)))

omit [Fintype I] in
theorem portProper_chart_iff (τ : I→ FramedShape) (κ : I→ Fin 3) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (n k : ℕ) (next : I→ I)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ κ l b c) n k)
    (g : SourceCollision.CircleLabels τ κ (setLengths l b c n k) next
      (rawPairingEquiv τ κ l b c hbc n k P) d) :
    SourceCollision.PortProper τ κ (setLengths l b c n k) next
      (rawPairingEquiv τ κ l b c hbc n k P) g↔
      ChartPortProper τ κ l b c n k next P
        (fun q=>g (circleQuotientChartEquiv τ κ l b c hbc n k next P q)):=by
  constructor
  · intro h
    refine ⟨h.1,?_,?_⟩
    · intro j e
      let e' : Fin (setLengths l b c n k j.val):=⟨e.val,by
        simpa only [setLengths_other l b c j.val 0 0 j.property.1 j.property.2,
          setLengths_other l b c j.val n k j.property.1 j.property.2] using e.isLt⟩
      have hh:=h.2 j.val e'
      simpa [circleQuotientChartEquiv_mk,circleEquiv,circleForward,
        j.property.1,j.property.2,e'] using hh
    · intro e
      cases e with
      | inl e=>exact h.2 b ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩
      | inr e=>exact h.2 c ⟨e.val,by simpa only [setLengths_right l b c n k] using e.isLt⟩
  · rintro ⟨ho,hother,hs⟩
    refine ⟨ho,?_⟩
    intro j e
    by_cases hjb : j=b
    · subst j
      have hh:=hs (.inl ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩)
      exact hh
    · by_cases hjc : j=c
      · subst j
        have hh:=hs (.inr ⟨e.val,by simpa only [setLengths_right l b c n k] using e.isLt⟩)
        exact hh
      · have hh:=hother ⟨j,hjb,hjc⟩ ⟨e.val,by
          simpa only [setLengths_other l b c j 0 0 hjb hjc,
            setLengths_other l b c j n k hjb hjc] using e.isLt⟩
        simpa [circleQuotientChartEquiv_mk,circleEquiv,circleForward,hjb,hjc] using hh

section Inserted
variable (τ : I→ FramedShape) (κ : I→ Fin 3) (l : I→ℕ) (b c : I)
  (next : I→ I) (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2)
  (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ κ l b c) n k)
local notation "r" => retainedDegree τ κ l b c
local notation "fc" => retainedFactorCircle τ l b c
local notation "U" => retainedTraceSetoid τ l b c next
local notation "Pup" => StationaryTwoWalkSource.rawInsert r p q side π P
local notation "E" => StationaryTwoWalkSource.circleQuotientEquiv r fc U p q side π P

omit [Fintype I] in
/-- The true PortProper predicate on arbitrary numerical class maps
splits into its retained predicate and exactly one fresh unequal pair. -/
theorem clean_chartPortProper_iff
    (g : ChartCircleLabels τ κ l b c (n+1) (k+1) next Pup d) :
    ChartPortProper τ κ l b c (n+1) (k+1) next Pup g↔
      ChartPortProper τ κ l b c n k next P (fun z=>g ((E).symm (.inl z)))∧
      Function.Injective (fun u : Fin 2=>g ((E).symm (.inr u))):=by
  let old : ChartCircleLabels τ κ l b c n k next P d:=fun z=>g ((E).symm (.inl z))
  let fresh : Fin 2→ Fin d:=fun u=>g ((E).symm (.inr u))
  have hold (a : StationaryTwoWalkSource.PhysicalCircle (RetainedCircle τ l b c) n k) :
      old (Quotient.mk _ a)=g (Quotient.mk _ (StationaryTwoWalkSource.circleEquiv p q (.inl a))):=by
    change g ((E).symm (.inl (Quotient.mk _ a)))=_
    rw [←StationaryTwoWalkSource.circleQuotientEquiv_old r fc U p q side π P a,
      Equiv.symm_apply_apply]
  have hnew (j u : Fin 2) :
      fresh (gramCorePathNewCoordinateLabel π (j,u))=
        g (Quotient.mk _ (StationaryTwoWalkSource.circleEquiv p q (.inr (j,u)))):=by
    change g ((E).symm (.inr (gramCorePathNewCoordinateLabel π (j,u))))=_
    rw [←StationaryTwoWalkSource.circleQuotientEquiv_new r fc U p q side π P (j,u),
      Equiv.symm_apply_apply]
  have houter (j : I) (u : Fin 2) :
      old (Quotient.mk _ (.inl (.inr (.inl (j,u)))))=
        g (Quotient.mk _ (.inl (.inr (.inl (j,u))))):=hold _
  have hother (j : {j : I //j≠b∧j≠c}) (a : Fin (setLengths l b c 0 0 j.val)) (u : Fin 2) :
      old (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(a,u)⟩))))=
        g (Quotient.mk _ (.inl (.inr (.inr ⟨j.val,(a,u)⟩)))):=hold _
  have hed (a : StationaryTwoWalkSource.Edge n k) (u : Fin 2) :
      old (Quotient.mk _ (.inr (a,u)))=
        g (Quotient.mk _ (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inl a),u))):=hold _
  constructor
  · rintro ⟨ho,hc,hs⟩
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro j h
      exact ho j ((houter j 0).symm.trans (h.trans (houter j 1)))
    · intro j a h
      exact hc j a ((hother j a 0).symm.trans (h.trans (hother j a 1)))
    · intro a h
      exact hs (StationaryTwoWalkSource.edgeEquiv p q (.inl a))
        ((hed a 0).symm.trans (h.trans (hed a 1)))
    · intro u v h
      have hh : fresh (gramCorePathNewCoordinateLabel π (0,u))=
          fresh (gramCorePathNewCoordinateLabel π (0,v)):=h
      rw [hnew,hnew] at hh
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hs (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) hh)
      · exact False.elim (hs (StationaryTwoWalkSource.edgeEquiv p q (.inr 0)) hh.symm)
      · rfl
  · rintro ⟨⟨ho,hc,hs⟩,hfresh⟩
    refine ⟨?_,?_,?_⟩
    · intro j h
      exact ho j ((houter j 0).trans (h.trans (houter j 1).symm))
    · intro j a h
      exact hc j a ((hother j a 0).trans (h.trans (hother j a 1).symm))
    · intro a h
      obtain ⟨z,rfl⟩:=(StationaryTwoWalkSource.edgeEquiv p q).surjective a
      cases z with
      | inl a=>exact hs a ((hed a 0).trans (h.trans (hed a 1).symm))
      | inr j=>
        have hh:=hfresh (show fresh (gramCorePathNewCoordinateLabel π (j,0))=
          fresh (gramCorePathNewCoordinateLabel π (j,1)) by rw [hnew,hnew];exact h)
        fin_cases j
        · change (0 : Fin 2)=1 at hh
          norm_num at hh
        · change π.symm 0=π.symm 1 at hh
          have h01:=π.symm.injective hh
          norm_num at h01
end Inserted
end EllipsoidFitting.Graph.VerticalRootPairGramWick.TwoWalk

end
