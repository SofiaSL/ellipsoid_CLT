import graph.multi.walk.clean.length_profile
import graph.multi.walk.two.walk_clean
import graph.multi.walk.clean.active_pair

/-!
# Edge cast algebra

This module collects the following parts, each in its own section:

- `distinct_retained`: Every actual retained clean cell survives the canonical distinct-copy restriction with its original two permutations. Positive units supply such a cell through the genuine computed penultimate.
- `labeled_raw_eq`: Literal raw-equality transport in the intrinsic labeled unit. Every map is derived by equality elimination; no row, kernel or label transport is supplied as a reconstruction premise.
- `unit_state`: The intrinsic unit state retains the actual original raw word, all actual oriented strand labels on one external Fin N, and the real physical-row domain. No insertion chart or reconstruction is stored
- `unit_state_ext`: Equality of the intrinsic state requires equality of its original length, complete raw pairing, and every oriented strand label. The physical-row domain is a proposition and adds no reconstruction dat
- `transport_algebra`: Composition of literal dependent casts, retaining complete raw and oriented-label data. All proofs eliminate only genuine equalities.
- `transport_label_eval`: Evaluation of ALL-label transports directly on original clean edges.
- `edge_cast_algebra`: Composition and inverse values of the literal original-edge casts.
-/

/-! ## `distinct_retained` -/

section

/-! Every actual retained clean cell survives the canonical distinct-copy
restriction with its original two permutations. Positive units supply
such a cell through the genuine computed penultimate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (cleanOldEdge cleanFreshEdge cleanFreshEdge_zero cleanFreshEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]
section Retained
variable (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) (a : CleanEdge r l P)
  (hne : cleanCutSource r l P a≠cleanCutTarget r l P a)

theorem cleanDistinct_retained_cell (z : CleanEdge r l P)
    (hz : z≠a) (hm : z≠cleanMate r l P a) :
    ∃d : CleanEdge r (cleanCutLowerLength r l P a) (cleanDistinctErasedRaw r l P a hne),
      cleanOldEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
        (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) d.val=
          edgeLengthCast (cleanCutUpperLength_eq r l P a).symm z.val ∧
      cleanCellData r (cleanCutLowerLength r l P a) (cleanDistinctErasedRaw r l P a hne) d=
        cleanCellData r l P z:=by
  let zN:=cleanEdgeLengthCast r (cleanCutUpperLength_eq r l P a).symm P z
  have hnot (j : Fin 2) : zN.val≠cleanFreshEdge l
      (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
      (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) j:=by
    intro he
    fin_cases j
    · change zN.val=cleanFreshEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
        (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) (0 : Fin 2) at he
      have hf : cleanFreshEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
          (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) 0=
            (cleanCutNormalizedCell r l P a).val:=by
        have hv : cleanFreshEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
            (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) 0=
              (Sigma.mk (cleanCutSource r l P a) (Fin.cast
                (CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_left l
                  (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
                  (cleanCutSourceLength r l P a+1) (cleanCutTargetLength r l P a+1)).symm
                (cleanCutSourcePivot r l P a)) : Edge (cleanCutUpperLength r l P a)):=
          congrArg (Sigma.mk (cleanCutSource r l P a)) (Fin.ext rfl)
        exact hv.trans (cleanCutNormalizedCell_left r l P a hne).symm
      apply hz
      exact (cleanEdgeLengthCast r (cleanCutUpperLength_eq r l P a).symm P).injective
        (Subtype.ext (he.trans hf))
    · change zN.val=cleanFreshEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
        (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) (1 : Fin 2) at he
      have hf : cleanFreshEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
          (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) 1=
            (cleanMate r (cleanCutUpperLength r l P a) (cleanCutNormalizedRaw r l P a)
              (cleanCutNormalizedCell r l P a)).val:=by
        have hv : cleanFreshEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
            (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) 1=
              (Sigma.mk (cleanCutTarget r l P a) (Fin.cast
                (CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_right l
                  (cleanCutSource r l P a) (cleanCutTarget r l P a)
                  (cleanCutSourceLength r l P a+1) (cleanCutTargetLength r l P a+1)).symm
                (cleanCutTargetPivot r l P a)) : Edge (cleanCutUpperLength r l P a)):=
          congrArg (Sigma.mk (cleanCutTarget r l P a)) (Fin.ext rfl)
        exact hv.trans (cleanCutNormalizedCell_right r l P a hne).symm
      apply hm
      exact (cleanEdgeLengthCast r (cleanCutUpperLength_eq r l P a).symm P).injective
        ((Subtype.ext (he.trans hf)).trans
          (cleanEdgeLengthCast_mate r (cleanCutUpperLength_eq r l P a).symm P a))
  have h:=TwoWalk.cleanErasedCarrier_retained r l
    (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
    (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a)
    (TwoWalk.primarySide (cleanCellData r (cleanCutUpperLength r l P a)
      (cleanCutNormalizedRaw r l P a) (cleanCutNormalizedCell r l P a)).2)
    (cleanCellData r (cleanCutUpperLength r l P a)
      (cleanCutNormalizedRaw r l P a) (cleanCutNormalizedCell r l P a)).1
    (cleanCutNormalizedRaw r l P a)
    (TwoWalk.cleanFreshMates_of_cleanCell r l
      (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
      (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a)
      (cleanCutNormalizedRaw r l P a) (cleanCutNormalizedCell r l P a)
      (cleanCutNormalizedCell_left r l P a hne) (cleanCutNormalizedCell_right r l P a hne))
    zN hnot
  rcases h with ⟨d,hd,hdata⟩
  exact ⟨d,hd,hdata.trans (cleanEdgeLengthCast_data r (cleanCutUpperLength_eq r l P a).symm P z)⟩
end Retained

section Active
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
variable {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)

theorem cleanActiveDistinct_retained_penultimate (hu : 0< cleanRunUnits r α l P E i)
    (hne : cleanCutSource r l P (cleanActiveLast r α l P E i)≠
      cleanCutTarget r l P (cleanActiveLast r α l P E i)) :
    ∃d : CleanEdge r (cleanCutLowerLength r l P (cleanActiveLast r α l P E i))
        (cleanActiveDistinctErasedRaw r α l P E i hu hne),
      cleanOldEdge l (cleanCutSource r l P (cleanActiveLast r α l P E i))
        (cleanCutTarget r l P (cleanActiveLast r α l P E i)) hne
        (cleanCutSourcePivot r l P (cleanActiveLast r α l P E i))
        (cleanCutTargetPivot r l P (cleanActiveLast r α l P E i)) d.val=
          edgeLengthCast (cleanCutUpperLength_eq r l P (cleanActiveLast r α l P E i)).symm
            (cleanActivePenultimate r α l P E i hu).val ∧
      cleanCellData r (cleanCutLowerLength r l P (cleanActiveLast r α l P E i))
        (cleanActiveDistinctErasedRaw r α l P E i hu hne) d=
          cleanCellData r l P (cleanActivePenultimate r α l P E i hu):=by
  exact cleanDistinct_retained_cell r l P (cleanActiveLast r α l P E i) hne
    (cleanActivePenultimate r α l P E i hu)
    (cleanActivePenultimate_not_last_pair r α l P E i hu).1
    (cleanActivePenultimate_not_last_pair r α l P E i hu).2.1

noncomputable def cleanActiveDistinctLowerAnchor (hu : 0< cleanRunUnits r α l P E i)
    (hne : cleanCutSource r l P (cleanActiveLast r α l P E i)≠
      cleanCutTarget r l P (cleanActiveLast r α l P E i)) :
    CleanEdge r (cleanCutLowerLength r l P (cleanActiveLast r α l P E i))
      (cleanActiveDistinctErasedRaw r α l P E i hu hne):=
  Classical.choose (cleanActiveDistinct_retained_penultimate r α l P E i hu hne)

theorem cleanActiveDistinctLowerAnchor_data (hu : 0< cleanRunUnits r α l P E i)
    (hne : cleanCutSource r l P (cleanActiveLast r α l P E i)≠
      cleanCutTarget r l P (cleanActiveLast r α l P E i)) :
    cleanCellData r (cleanCutLowerLength r l P (cleanActiveLast r α l P E i))
      (cleanActiveDistinctErasedRaw r α l P E i hu hne)
      (cleanActiveDistinctLowerAnchor r α l P E i hu hne)=
        cleanCellData r l P (cleanActivePenultimate r α l P E i hu):=
  (Classical.choose_spec (cleanActiveDistinct_retained_penultimate r α l P E i hu hne)).2

theorem cleanActiveDistinctLowerAnchor_direction (hu : 0< cleanRunUnits r α l P E i)
    (hne : cleanCutSource r l P (cleanActiveLast r α l P E i)≠
      cleanCutTarget r l P (cleanActiveLast r α l P E i)) :
    (cleanCellData r (cleanCutLowerLength r l P (cleanActiveLast r α l P E i))
      (cleanActiveDistinctErasedRaw r α l P E i hu hne)
      (cleanActiveDistinctLowerAnchor r α l P E i hu hne)).2=
        (cleanCellData r l P (cleanActiveLast r α l P E i)).2:=by
  have hrel : (cleanStrandSetoid r α l P).r
      (cleanActivePenultimate r α l P E i hu) (cleanActiveLast r α l P E i):=
    Quotient.exact ((cleanActivePenultimate_class r α l P E i hu).trans
      (cleanActiveLast_class r α l P E i).symm)
  exact (congrArg Prod.snd (cleanActiveDistinctLowerAnchor_data r α l P E i hu hne)).trans
    (cleanStrand_related_direction r α l P hrel)
end Active
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `labeled_raw_eq` -/

section

/-! Literal raw-equality transport in the intrinsic labeled unit.
Every map is derived by equality elimination; no row, kernel or label
transport is supplied as a reconstruction premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
section RawEq
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
  {P Q : RawPairing r l} (h : P=Q)

include h in
omit [Fintype R] [Fintype I] in
@[simp] theorem rowSetoid_rawEq (v w : Row R I l) :
    (rowSetoid r α l Q).r v w↔(rowSetoid r α l P).r v w:=by
  cases h
  rfl

noncomputable def rowClassRawEqEquiv :
    Quotient (rowSetoid r α l P)≃Quotient (rowSetoid r α l Q):=by
  cases h
  exact Equiv.refl _

omit [Fintype R] [Fintype I] in
@[simp] theorem rowClassRawEqEquiv_mk (v : Row R I l) :
    rowClassRawEqEquiv r α l h (Quotient.mk _ v)=Quotient.mk _ v:=by
  cases h
  rfl

noncomputable def cleanStrandClassRawEqEquiv :
    CleanStrandClass r α l P≃CleanStrandClass r α l Q:=by
  cases h
  exact Equiv.refl _

@[simp] theorem cleanStrandClassRawEqEquiv_mk (a : CleanEdge r l P) :
    cleanStrandClassRawEqEquiv r α l h (Quotient.mk _ a)=
      Quotient.mk _ (cleanEdgeRawEqEquiv r l h a):=by
  cases h
  rfl

@[simp] theorem cleanStrandClassRawEqEquiv_mate (q : CleanStrandClass r α l P) :
    cleanStrandClassRawEqEquiv r α l h (cleanStrandMate r α l P q)=
      cleanStrandMate r α l Q (cleanStrandClassRawEqEquiv r α l h q):=by
  cases h
  rfl

@[simp] theorem cleanStrandClassLength_rawEq (q : CleanStrandClass r α l P) :
    cleanStrandClassLength r α l Q (cleanStrandClassRawEqEquiv r α l h q)=
      cleanStrandClassLength r α l P q:=by
  cases h
  rfl

noncomputable def cleanRunLabelsRawEqEquiv (N : ℕ) :
    CleanRunLabels r α l P N≃CleanRunLabels r α l Q N:=by
  cases h
  exact Equiv.refl _

@[simp] theorem cleanRunLabelsRawEqEquiv_apply {N : ℕ}
    (E : CleanRunLabels r α l P N) (q : CleanStrandClass r α l P) :
    (cleanRunLabelsRawEqEquiv r α l h N E).val (cleanStrandClassRawEqEquiv r α l h q)=E.val q:=by
  cases h
  rfl

include h in
omit [Fintype R] [Fintype I] in
@[simp] theorem noSingletonRows_rawEq_iff :
    NoSingletonRows r α l Q↔NoSingletonRows r α l P:=by
  cases h
  rfl

@[simp] theorem cleanGoodEnd_rawEq_iff (a : CleanEdge r l P) (t : Fin 2) :
    CleanGoodEnd r α l Q (cleanEdgeRawEqEquiv r l h a,t)↔CleanGoodEnd r α l P (a,t):=by
  cases h
  rfl

@[simp] theorem cleanRunUnits_rawEq {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N) :
    cleanRunUnits r α l Q (cleanRunLabelsRawEqEquiv r α l h N E) i=
      cleanRunUnits r α l P E i:=by
  cases h
  rfl

@[simp] theorem cleanActiveLast_rawEq {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N) :
    cleanActiveLast r α l Q (cleanRunLabelsRawEqEquiv r α l h N E) i=
      cleanEdgeRawEqEquiv r l h (cleanActiveLast r α l P E i):=by
  cases h
  rfl
end RawEq
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `unit_state` -/

section

/-! The intrinsic unit state retains the actual original raw word,
all actual oriented strand labels on one external Fin N, and the real
physical-row domain. No insertion chart or reconstruction is stored. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

structure RawCleanUnitState (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) where
  length : I→ℕ
  raw : RawPairing r length
  labels : CleanRunLabels r α length raw N
  rows : NoSingletonRows r α length raw

namespace RawCleanUnitState
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ} (X : RawCleanUnitState r α N)

noncomputable def units (i : Fin N) : ℕ:=cleanRunUnits r α X.length X.raw X.labels i
noncomputable def source (i : Fin N) : I:=cleanRunSource r α X.length X.raw X.labels i
noncomputable def target (i : Fin N) : I:=cleanRunTarget r α X.length X.raw X.labels i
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
end RawCleanUnitState
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `unit_state_ext` -/

section

/-! Equality of the intrinsic state requires equality of its original
length, complete raw pairing, and every oriented strand label. The
physical-row domain is a proposition and adds no reconstruction data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

theorem cleanRunSource_lengthCast (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) {N : ℕ}
    (E : CleanRunLabels r α l P N) (j : Fin N) :
    cleanRunSource r α k (rawLengthCast r h P) (cleanRunLabelsLengthCastEquiv r α h P N E) j=
      cleanRunSource r α l P E j:=by cases h;rfl

theorem cleanRunTarget_lengthCast (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) {N : ℕ}
    (E : CleanRunLabels r α l P N) (j : Fin N) :
    cleanRunTarget r α k (rawLengthCast r h P) (cleanRunLabelsLengthCastEquiv r α h P N E) j=
      cleanRunTarget r α l P E j:=by cases h;rfl

theorem cleanRunSource_rawEq (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) {P Q : RawPairing r l} (h : P=Q) {N : ℕ}
    (E : CleanRunLabels r α l P N) (j : Fin N) :
    cleanRunSource r α l Q (cleanRunLabelsRawEqEquiv r α l h N E) j=
      cleanRunSource r α l P E j:=by cases h;rfl

theorem cleanRunTarget_rawEq (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) {P Q : RawPairing r l} (h : P=Q) {N : ℕ}
    (E : CleanRunLabels r α l P N) (j : Fin N) :
    cleanRunTarget r α l Q (cleanRunLabelsRawEqEquiv r α l h N E) j=
      cleanRunTarget r α l P E j:=by cases h;rfl
end EllipsoidFitting.Graph.MultiWalkSource

namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem eq_of_length_raw_labels (X Y : RawCleanUnitState r α N)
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
end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `transport_algebra` -/

section

/-! Composition of literal dependent casts, retaining complete raw and
oriented-label data. All proofs eliminate only genuine equalities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype I] in
theorem rawLengthCast_trans (r : F→ℕ) {l k m : I→ℕ}
    (h : l=k) (g : k=m) (P : RawPairing r l) :
    rawLengthCast r g (rawLengthCast r h P)=rawLengthCast r (h.trans g) P:=by
  cases h
  cases g
  rfl

theorem cleanRunLabelsLengthCast_trans (r : F→ℕ) (α : F→ Attachment R I)
    {l k m : I→ℕ} (h : l=k) (g : k=m) (P : RawPairing r l)
    {N : ℕ} (E : CleanRunLabels r α l P N) :
    cleanRunLabelsRawEqEquiv r α m (rawLengthCast_trans r h g P) N
      (cleanRunLabelsLengthCastEquiv r α g (rawLengthCast r h P) N
        (cleanRunLabelsLengthCastEquiv r α h P N E))=
      cleanRunLabelsLengthCastEquiv r α (h.trans g) P N E:=by
  cases h
  cases g
  rfl

omit [Fintype I] in
theorem cleanEdgeLengthCast_trans (r : F→ℕ) {l k m : I→ℕ}
    (h : l=k) (g : k=m) (P : RawPairing r l) (a : CleanEdge r l P) :
    cleanEdgeRawEqEquiv r m (rawLengthCast_trans r h g P)
      (cleanEdgeLengthCast r g (rawLengthCast r h P) (cleanEdgeLengthCast r h P a))=
      cleanEdgeLengthCast r (h.trans g) P a:=by
  cases h
  cases g
  rfl

theorem cleanRunLabelsRawEq_symm (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) {P Q : RawPairing r l} (h : P=Q) {N : ℕ}
    (E : CleanRunLabels r α l Q N) :
    cleanRunLabelsRawEqEquiv r α l h.symm N E=
      (cleanRunLabelsRawEqEquiv r α l h N).symm E:=by
  cases h
  rfl

theorem cleanRunLabelsRawEq_trans (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) {P Q T : RawPairing r l} (h : P=Q) (g : Q=T) {N : ℕ}
    (E : CleanRunLabels r α l P N) :
    cleanRunLabelsRawEqEquiv r α l g N (cleanRunLabelsRawEqEquiv r α l h N E)=
      cleanRunLabelsRawEqEquiv r α l (h.trans g) N E:=by
  cases h
  cases g
  rfl

theorem cleanRunLabelsLengthCast_inverse (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r k) {N : ℕ}
    (E : CleanRunLabels r α k P N) :
    cleanRunLabelsRawEqEquiv r α k (rawLengthCast_inverse r h P) N
      (cleanRunLabelsLengthCastEquiv r α h (rawLengthCast r h.symm P) N
        (cleanRunLabelsLengthCastEquiv r α h.symm P N E))=E:=by
  cases h
  rfl

theorem cleanRunLabelsRawEq_lengthCast (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) {P Q : RawPairing r l} (g : P=Q) {N : ℕ}
    (E : CleanRunLabels r α l P N) :
    cleanRunLabelsRawEqEquiv r α k (congrArg (rawLengthCast r h) g) N
      (cleanRunLabelsLengthCastEquiv r α h P N E)=
      cleanRunLabelsLengthCastEquiv r α h Q N (cleanRunLabelsRawEqEquiv r α l g N E):=by
  cases h
  cases g
  rfl

omit [Fintype I] in
theorem cleanEdgeRawEq_symm (r : F→ℕ) (l : I→ℕ)
    {P Q : RawPairing r l} (h : P=Q) (a : CleanEdge r l Q) :
    cleanEdgeRawEqEquiv r l h.symm a=(cleanEdgeRawEqEquiv r l h).symm a:=by
  cases h
  rfl

omit [Fintype I] in
theorem cleanEdgeRawEq_trans (r : F→ℕ) (l : I→ℕ)
    {P Q T : RawPairing r l} (h : P=Q) (g : Q=T) (a : CleanEdge r l P) :
    cleanEdgeRawEqEquiv r l g (cleanEdgeRawEqEquiv r l h a)=
      cleanEdgeRawEqEquiv r l (h.trans g) a:=by
  cases h
  cases g
  rfl

end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `transport_label_eval` -/

section

/-! Evaluation of ALL-label transports directly on original clean edges. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

theorem cleanRunLabelsRawEq_symm_clean_apply (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) {P Q : RawPairing r l} (h : P=Q) {N : ℕ}
    (E : CleanRunLabels r α l Q N) (a : CleanEdge r l P) :
    ((cleanRunLabelsRawEqEquiv r α l h N).symm E).val (Quotient.mk _ a)=
      E.val (Quotient.mk _ (cleanEdgeRawEqEquiv r l h a)):=by
  cases h
  rfl

theorem cleanRunLabelsRawEq_clean_apply (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) {P Q : RawPairing r l} (h : P=Q) {N : ℕ}
    (E : CleanRunLabels r α l P N) (a : CleanEdge r l P) :
    (cleanRunLabelsRawEqEquiv r α l h N E).val
      (Quotient.mk _ (cleanEdgeRawEqEquiv r l h a))=E.val (Quotient.mk _ a):=by
  cases h
  rfl

theorem cleanRunLabelsLengthCast_clean_apply (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) {N : ℕ}
    (E : CleanRunLabels r α l P N) (a : CleanEdge r l P) :
    (cleanRunLabelsLengthCastEquiv r α h P N E).val
      (Quotient.mk _ (cleanEdgeLengthCast r h P a))=E.val (Quotient.mk _ a):=by
  cases h
  rfl

end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `edge_cast_algebra` -/

section

/-! Composition and inverse values of the literal original-edge casts. -/
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F I : Type}

theorem edgeLengthCast_trans {l k m : I→ℕ} (h : l=k) (g : k=m) (a : Edge l) :
    edgeLengthCast g (edgeLengthCast h a)=edgeLengthCast (h.trans g) a:=by
  cases h
  cases g
  rfl

theorem edgeLengthCast_inverse {l k : I→ℕ} (h : l=k) (a : Edge k) :
    edgeLengthCast h (edgeLengthCast h.symm a)=a:=by
  cases h
  rfl

theorem cleanEdgeLengthCast_symm_val (r : F→ℕ) {l k : I→ℕ}
    (h : l=k) (P : RawPairing r l) (a : CleanEdge r k (rawLengthCast r h P)) :
    ((cleanEdgeLengthCast r h P).symm a).val=(edgeLengthCast h).symm a.val:=by
  cases h
  rfl

end EllipsoidFitting.Graph.MultiWalkSource

end
