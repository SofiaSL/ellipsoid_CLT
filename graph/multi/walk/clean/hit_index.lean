import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.two.walk_clean_end_guards
import graph.finite.forbidden
import graph.finite.quotient.singleton_sector_counts

/-!
# Hit index

This module collects the following parts, each in its own section:

- `distinct_writer_chart`: The distinct-copy writer chart is computed solely from the actual ALL-labeled last cell and its mate. Every lower presentation is the literal full retained-source equivalence, with all labels transpor
- `intrinsic_units`: Intrinsic original clean units, without an insertion history. Each unit is the actual noninitial primary strand cell. Its incoming physical row is injective across ALL units and has genuine generated 
- `hit_index`: Increasing hit indices on each original ALL-labeled clean strand. The normalized carrier retains the same external Fin N and forgets only the absolute locations of the units outside the actual hit set
-/

/-! ## `distinct_writer_chart` -/

section

/-! The distinct-copy writer chart is computed solely from the actual
ALL-labeled last cell and its mate. Every lower presentation is the
literal full retained-source equivalence, with all labels transported. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left
  setLengths_right setLengths_restore cleanSelectedOriginalEdge
  cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N)

noncomputable def distinctSource : I:=(X.last i).val.1
noncomputable def distinctTarget : I:=(X.mate i).val.1
noncomputable def distinctSourceEdge : Fin (X.length (distinctSource X i)):=(X.last i).val.2
noncomputable def distinctTargetEdge : Fin (X.length (distinctTarget X i)):=(X.mate i).val.2
noncomputable def distinctBaseLength : I→ℕ:=setLengths X.length
  (distinctSource X i) (distinctTarget X i)
  (X.length (distinctSource X i)) (X.length (distinctTarget X i))

theorem distinctBaseLength_eq : distinctBaseLength X i=X.length:=setLengths_restore _ _ _

theorem distinctCopies_ne (hne : X.DistinctAt i) : distinctSource X i≠distinctTarget X i:=
  (X.distinctAt_iff i).mp hne

noncomputable def distinctLengthRaw : RawPairing r (distinctBaseLength X i):=
  rawLengthCast r (distinctBaseLength_eq X i).symm X.raw
noncomputable def distinctLengthLabels : CleanRunLabels r α (distinctBaseLength X i)
    (distinctLengthRaw X i) N:=
  cleanRunLabelsLengthCastEquiv r α (distinctBaseLength_eq X i).symm X.raw N X.labels

variable (hne : X.DistinctAt i)
noncomputable def distinctStationaryRaw :
    StationaryTwoWalkSource.RawPairing
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (X.length (distinctSource X i)) (X.length (distinctTarget X i)):=
  (TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) _ _).symm (distinctLengthRaw X i)

noncomputable def distinctBaseRaw : RawPairing r (distinctBaseLength X i):=
  TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) _ _ (distinctStationaryRaw X i hne)

theorem distinctBaseRaw_eq : distinctBaseRaw X i hne=distinctLengthRaw X i:=
  Equiv.apply_symm_apply _ _

noncomputable def distinctBaseLabels : CleanRunLabels r α (distinctBaseLength X i)
    (distinctBaseRaw X i hne) N:=
  cleanRunLabelsRawEqEquiv r α (distinctBaseLength X i)
    (distinctBaseRaw_eq X i hne).symm N (distinctLengthLabels X i)
noncomputable def distinctBaseLast : CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne):=
  cleanActiveLast r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i
noncomputable def distinctBaseAnchor (j : Fin 2) :
    CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne):=
  cleanActiveAnchor r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i j
noncomputable def distinctBaseSide (j : Fin 2) : Fin 2:=
  cleanActiveSide r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
    (distinctBaseLabels X i hne) i j

theorem distinctBaseLast_eq : distinctBaseLast X i hne=
    cleanEdgeRawEqEquiv r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
      (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i)):=by
  unfold distinctBaseLast distinctBaseLabels
  rw [cleanActiveLast_rawEq]
  congr 1
  exact cleanActiveLast_lengthCast r α (distinctBaseLength_eq X i).symm X.raw X.labels i

theorem distinctBaseLast_val : (distinctBaseLast X i hne).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) 0:=by
  have hv:=congrArg Subtype.val (distinctBaseLast_eq X i hne)
  have hr:=cleanEdgeRawEqEquiv_val r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have hl:=cleanEdgeLengthCast_val r (distinctBaseLength_eq X i).symm X.raw (X.last i)
  apply (hv.trans (hr.trans hl)).trans
  rw [cleanSelectedOriginalEdge_zero]
  exact congrArg (Sigma.mk (distinctSource X i)) (Fin.ext rfl)

theorem distinctBaseMate_val :
    (cleanMate r (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLast X i hne)).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) 1:=by
  have h0:=congrArg (cleanMate r (distinctBaseLength X i) (distinctBaseRaw X i hne))
    (distinctBaseLast_eq X i hne)
  have h1:=cleanEdgeRawEqEquiv_mate r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have h2:=congrArg (cleanEdgeRawEqEquiv r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm)
    (cleanEdgeLengthCast_mate r (distinctBaseLength_eq X i).symm X.raw (X.last i))
  have hv:=congrArg Subtype.val (h0.trans (h1.trans h2))
  have hr:=cleanEdgeRawEqEquiv_val r (distinctBaseLength X i) (distinctBaseRaw_eq X i hne).symm
    (cleanEdgeLengthCast r (distinctBaseLength_eq X i).symm X.raw (X.mate i))
  have hl:=cleanEdgeLengthCast_val r (distinctBaseLength_eq X i).symm X.raw (X.mate i)
  apply (hv.trans (hr.trans hl)).trans
  rw [cleanSelectedOriginalEdge_one]
  exact congrArg (Sigma.mk (distinctTarget X i)) (Fin.ext rfl)

theorem distinctBaseAnchor_val (j : Fin 2) : (distinctBaseAnchor X i hne j).val=
    cleanSelectedOriginalEdge X.length (distinctSource X i) (distinctTarget X i)
      (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i) j:=by
  fin_cases j
  · exact distinctBaseLast_val X i hne
  · exact distinctBaseMate_val X i hne

theorem distinctBaseSide_primary : distinctBaseSide X i hne=
    TwoWalk.primarySide (cleanCellData r (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLast X i hne)).2:=rfl

theorem distinctBase_crossMates :
    StationaryTwoWalkSource.CrossMates
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (distinctSourceEdge X i) (distinctTargetEdge X i) (distinctBaseSide X i hne)
      (distinctStationaryRaw X i hne):=by
  have h:=TwoWalk.crossMates_of_cleanCell r X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne) (distinctSourceEdge X i) (distinctTargetEdge X i)
    (distinctBaseRaw X i hne) (distinctBaseLast X i hne)
    (distinctBaseLast_val X i hne) (distinctBaseMate_val X i hne)
  have hh : StationaryTwoWalkSource.CrossMates
      (TwoWalk.retainedDegree r X.length (distinctSource X i) (distinctTarget X i))
      (distinctSourceEdge X i) (distinctTargetEdge X i) (distinctBaseSide X i hne)
      ((TwoWalk.rawPairingEquiv r X.length (distinctSource X i) (distinctTarget X i)
        (distinctCopies_ne X i hne) _ _).symm (distinctBaseRaw X i hne)):=h
  simpa only [distinctBaseRaw,Equiv.symm_apply_apply] using hh

theorem distinctBaseAnchor_label (j : Fin 2) :
    (distinctBaseLabels X i hne).val (Quotient.mk _ (distinctBaseAnchor X i hne j))=(i,j):=by
  rw [show Quotient.mk _ (distinctBaseAnchor X i hne j)=
    cleanLabeledStrand r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLabels X i hne) i j from
    cleanActiveAnchor_class r α _ _ _ i j]
  exact (distinctBaseLabels X i hne).val.apply_symm_apply _

theorem distinctBaseAnchor_stopped (j : Fin 2)
    (d : CleanEdge r (distinctBaseLength X i) (distinctBaseRaw X i hne)) :
    ¬(CleanGoodEnd r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
        (distinctBaseAnchor X i hne j,distinctBaseSide X i hne j) ∧
      gramChronologicalNeighbor (distinctBaseLength X i) (distinctBaseAnchor X i hne j).val
        (distinctBaseSide X i hne j)=some d.val):=by
  rintro ⟨hG,hn⟩
  exact cleanActiveAnchor_no_enabled r α _ _ _ i j d hG hn

theorem distinctBase_rows : NoSingletonRows r α (distinctBaseLength X i) (distinctBaseRaw X i hne):=by
  apply (noSingletonRows_rawEq_iff r α _ (distinctBaseRaw_eq X i hne).symm).mpr
  exact (noSingletonRows_lengthCast_iff r α (distinctBaseLength_eq X i).symm X.raw).mpr X.rows

theorem distinctBase_units (j : Fin N) :
    cleanRunUnits r α (distinctBaseLength X i) (distinctBaseRaw X i hne)
      (distinctBaseLabels X i hne) j=X.units j:=by
  rw [distinctBaseLabels,cleanRunUnits_rawEq]
  exact cleanRunUnits_lengthCast r α (distinctBaseLength_eq X i).symm X.raw X.labels j

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `intrinsic_units` -/

section

/-! Intrinsic original clean units, without an insertion history. Each
unit is the actual noninitial primary strand cell. Its incoming physical
row is injective across ALL units and has genuine generated support two.
Thus collisions can touch only rank-many such units, on any walk tags. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteCollision
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N)

abbrev IntrinsicUnit := Σi : Fin N,Fin (X.units i)

noncomputable def unitRepresentative (i : Fin N) : CleanEdge r X.length X.raw:=
  cleanLabeledRepresentative r α X.length X.raw X.labels i 0

theorem unitRepresentative_length (i : Fin N) :
    cleanStrandLength r α X.length X.raw (unitRepresentative X i)=X.units i+1 := by
  have h:=cleanRunUnits_base r α X.length X.raw X.labels i
  rw [←cleanLabeledRepresentative_class r α X.length X.raw X.labels i 0,
    cleanStrandClassLength_mk] at h
  exact h

private noncomputable def unitBeforeIndex (z : IntrinsicUnit X) :
    Fin (cleanStrandLength r α X.length X.raw (unitRepresentative X z.1)):=
  ⟨z.2.val,by have h:=unitRepresentative_length X z.1;have hz:=z.2.isLt;omega⟩

private noncomputable def unitAfterIndex (z : IntrinsicUnit X) :
    Fin (cleanStrandLength r α X.length X.raw (unitRepresentative X z.1)):=
  ⟨z.2.val+1,by have h:=unitRepresentative_length X z.1;have hz:=z.2.isLt;omega⟩

noncomputable def unitPredecessor (z : IntrinsicUnit X) : CleanEdge r X.length X.raw:=
  ((cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X z.1)).symm
    (unitBeforeIndex X z)).val

noncomputable def unitCell (z : IntrinsicUnit X) : CleanEdge r X.length X.raw:=
  ((cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X z.1)).symm
    (unitAfterIndex X z)).val

theorem unitCell_class (z : IntrinsicUnit X) :
    Quotient.mk (cleanStrandSetoid r α X.length X.raw) (unitCell X z)=
      cleanLabeledStrand r α X.length X.raw X.labels z.1 0 := by
  have h:=((cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X z.1)).symm
    (unitAfterIndex X z)).property
  exact (Quotient.sound ((cleanStrandSetoid r α X.length X.raw).symm h)).trans
    (cleanLabeledRepresentative_class r α X.length X.raw X.labels z.1 0)

theorem unitCell_label (z : IntrinsicUnit X) :
    X.labels.val (Quotient.mk (cleanStrandSetoid r α X.length X.raw) (unitCell X z))=(z.1,0) := by
  rw [unitCell_class]
  exact X.labels.val.apply_symm_apply _

theorem unitPredecessor_position (z : IntrinsicUnit X) :
    (unitPredecessor X z).val.2.val=
      cleanStrandFirstPosition r α X.length X.raw (unitRepresentative X z.1)+z.2.val:=
  cleanStrandIntervalEquiv_symm_position r α X.length X.raw (unitRepresentative X z.1)
    (unitBeforeIndex X z)

theorem unitCell_position (z : IntrinsicUnit X) :
    (unitCell X z).val.2.val=
      cleanStrandFirstPosition r α X.length X.raw (unitRepresentative X z.1)+z.2.val+1 := by
  have h:=cleanStrandIntervalEquiv_symm_position r α X.length X.raw (unitRepresentative X z.1)
    (unitAfterIndex X z)
  change (unitCell X z).val.2.val=
    cleanStrandFirstPosition r α X.length X.raw (unitRepresentative X z.1)+(z.2.val+1) at h
  exact h.trans (Nat.add_assoc _ _ _).symm

theorem unitCell_injective : Function.Injective (unitCell X) := by
  rintro ⟨i,k⟩ ⟨j,h⟩ he
  have hl : (i,(0 : Fin 2))=(j,0):=
    (unitCell_label X ⟨i,k⟩).symm.trans
      ((congrArg (fun a : CleanEdge r X.length X.raw=>
        X.labels.val (Quotient.mk (cleanStrandSetoid r α X.length X.raw) a)) he).trans
        (unitCell_label X ⟨j,h⟩))
  have hi : i=j:=congrArg Prod.fst hl
  subst j
  apply congrArg (Sigma.mk i)
  apply Fin.ext
  have hp:=(unitCell_position X ⟨i,k⟩).symm.trans
    ((congrArg (fun a : CleanEdge r X.length X.raw=>a.val.2.val) he).trans
      (unitCell_position X ⟨i,h⟩))
  change cleanStrandFirstPosition r α X.length X.raw (unitRepresentative X i)+k.val+1=
    cleanStrandFirstPosition r α X.length X.raw (unitRepresentative X i)+h.val+1 at hp
  omega

theorem unitCell_incoming_good (z : IntrinsicUnit X) :
    CleanGoodEnd r α X.length X.raw (unitCell X z,0) := by
  have hs:=cleanStrandIntervalEquiv_symm_step r α X.length X.raw (unitRepresentative X z.1)
    (unitBeforeIndex X z) (unitAfterIndex X z) (by rfl)
  change CleanStrandStep r α X.length X.raw (unitPredecessor X z) (unitCell X z) at hs
  have hp : (unitPredecessor X z).val.2.val+1=(unitCell X z).val.2.val := by
    rw [unitPredecessor_position,unitCell_position]
  have hf:=cleanStrandStep_forward r α X.length X.raw hs hp
  have hg:=cleanGoodEnd_neighbor r α X.length X.raw 1 hf.2 hf.1
  exact hg

noncomputable def unitRow (z : IntrinsicUnit X) : Row R I X.length:=
  endpointRow X.length (unitCell X z).val 0

theorem unitRow_injective : Function.Injective (unitRow X) := by
  intro z w he
  apply unitCell_injective X
  apply Subtype.ext
  by_contra hne
  have h:=(endpointRow_eq_other_edge X.length (unitCell X z).val (unitCell X w).val
    0 0 he hne).2
  exact (by decide : (0 : Fin 2)≠(0 : Fin 2).rev) h

theorem unitRow_support_card (z : IntrinsicUnit X) :
    (quotientPhysicalSupport (rowSetoid r α X.length X.raw)
      (Quotient.mk _ (unitRow X z))).card=2:=
  (unitCell_incoming_good X z).1.1

noncomputable def rowHitUnits {es : List (Row R I X.length×Row R I X.length)}
    (c : Code (Row R I X.length) (rowSetoid r α X.length X.raw) es) : Finset (IntrinsicUnit X):=
  Finset.univ.filter (fun z=>Quotient.mk (rowSetoid r α X.length X.raw) (unitRow X z)∈support c)

theorem rowHitUnits_card_le_four_rank {es : List (Row R I X.length×Row R I X.length)}
    (c : Code (Row R I X.length) (rowSetoid r α X.length X.raw) es) :
    (rowHitUnits X c).card≤4*rank c := by
  let T:=Finset.univ.filter (fun a : Row R I X.length=>
    Quotient.mk (rowSetoid r α X.length X.raw) a∈support c ∧
      (quotientPhysicalSupport (rowSetoid r α X.length X.raw) (Quotient.mk _ a)).card=2)
  have hi : (rowHitUnits X c).card≤ T.card:=
    Finset.card_le_card_of_injOn (unitRow X)
      (fun z hz=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hz).2,unitRow_support_card X z⟩)
      (fun z _ w _ he=>unitRow_injective X he)
  have hn:=QuotientNormalCut.normal_rows_in_classes_card_le (rowSetoid r α X.length X.raw) (support c)
  have hc:=support_card_le c
  change T.card≤2*(support c).card at hn
  omega

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `hit_index` -/

section

/-! Increasing hit indices on each original ALL-labeled clean strand.
The normalized carrier retains the same external Fin N and forgets only
the absolute locations of the units outside the actual hit set. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def hitUnitPositions
    (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    Finset (Fin (X.units i)) :=
  Finset.univ.filter (fun k=> (⟨i,k⟩ : IntrinsicUnit X)∈H)

noncomputable def hitUnitCount
    (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X)) (i : Fin N) : ℕ :=
  (hitUnitPositions X H i).card

abbrev HitUnitIndex (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X)) :=
  Σi : Fin N,Fin (hitUnitCount X H i)

/-- Each strand is enumerated in its genuine chronological order. The
bijection is computed from H, rather than a retained-cardinality premise. -/
noncomputable def hitUnitIndexEquiv
    (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X)) :
    HitUnitIndex X H ≃ {z : IntrinsicUnit X // z∈H} where
  toFun z := ⟨⟨z.1,((hitUnitPositions X H z.1).orderIsoOfFin rfl z.2).val⟩,
    (Finset.mem_filter.mp ((hitUnitPositions X H z.1).orderIsoOfFin rfl z.2).property).2⟩
  invFun z := ⟨z.val.1,((hitUnitPositions X H z.val.1).orderIsoOfFin rfl).symm
    ⟨z.val.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩⟩⟩
  left_inv := by
    rintro ⟨i,k⟩
    apply congrArg (Sigma.mk i)
    exact ((hitUnitPositions X H i).orderIsoOfFin rfl).symm_apply_apply k
  right_inv := by
    rintro ⟨⟨i,k⟩,hk⟩
    apply Subtype.ext
    apply congrArg (Sigma.mk i)
    exact congrArg Subtype.val (((hitUnitPositions X H i).orderIsoOfFin rfl).apply_symm_apply
      ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩)

@[simp] theorem hitUnitIndexEquiv_strand
    (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X)) (z : HitUnitIndex X H) :
    (hitUnitIndexEquiv X H z).val.1=z.1 := rfl

@[simp] theorem hitUnitIndexEquiv_position
    (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X)) (z : HitUnitIndex X H) :
    (hitUnitIndexEquiv X H z).val.2=
      ((hitUnitPositions X H z.1).orderIsoOfFin rfl z.2).val := rfl

@[simp] theorem hitUnitIndexEquiv_symm_strand
    (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X))
    (z : {z : IntrinsicUnit X // z∈H}) :
    ((hitUnitIndexEquiv X H).symm z).1=z.val.1 := rfl

theorem hitUnitIndexEquiv_increasing
    (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X)) (i : Fin N)
    (a b : Fin (hitUnitCount X H i)) (hab : a< b) :
    (hitUnitIndexEquiv X H ⟨i,a⟩).val.2.val<
      (hitUnitIndexEquiv X H ⟨i,b⟩).val.2.val :=
  ((hitUnitPositions X H i).orderIsoOfFin rfl).strictMono hab

theorem hitUnitCount_sum
    (X : RawCleanUnitState r α N) (H : Finset (IntrinsicUnit X)) :
    ∑i : Fin N,hitUnitCount X H i=H.card := by
  simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_congr (hitUnitIndexEquiv X H)

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
