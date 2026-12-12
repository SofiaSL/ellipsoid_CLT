import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.clean.distinct
import graph.offdiag.schur.clean.reverse_stops
import graph.multi.walk.clean.open_writer_boundary
import graph.multi.walk.open.clean_retained_erasure
import graph.multi.walk.clean.active_pair
import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.open.clean_extrema
import graph.multi.walk.open.clean
import graph.stationary.open_clean_restriction_unique

/-!
# Open outward rebuild

This module collects the following parts, each in its own section:

- `literal_transport`: Literal transports of actual endpoints and stopping conditions. These follow by equality elimination and do not assume a reconstruction.
- `open_retained`: The canonical same-copy cut retains every genuine other clean cell, including the actual penultimate of a positive labeled run. Both original permutations are recovered, with no stored lower-word or e
- `open_boundary`: The actual retained penultimate and its mate compute the true sorted OPEN boundary. Its gaps and sides follow from original chronological adjacency, with no independent endpoint or orientation data.
- `open_crossing`: The sorted retained penultimate/mate pair gives the actual old crossing in the computed OPEN boundary. Both selected sides are derived from the true cell data, including the reversed sorted order.
- `open_outward_rebuild`: The actual outward sorted boundary rebuilds the complete original word from its canonical raw restriction. The endpoint chart is read from the retained run, and uniqueness of the original restriction 
-/

/-! ## `literal_transport` -/

section

/-! Literal transports of actual endpoints and stopping conditions.
These follow by equality elimination and do not assume a reconstruction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype I] in
theorem edgeLengthCast_copy {l k : I→ℕ} (h : l=k) (a : Edge l) :
    (edgeLengthCast h a).1=a.1:=by cases h;rfl

omit [Fintype I] in
theorem edgeLengthCast_position {l k : I→ℕ} (h : l=k) (a : Edge l) :
    (edgeLengthCast h a).2.val=a.2.val:=by cases h;rfl

theorem cleanGoodEnd_lengthCast_iff (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) (a : CleanEdge r l P) (t : Fin 2) :
    CleanGoodEnd r α k (rawLengthCast r h P) (cleanEdgeLengthCast r h P a,t)↔
      CleanGoodEnd r α l P (a,t):=by cases h;rfl

theorem cleanEnd_stopped_lengthCast (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) (a : CleanEdge r l P) (t : Fin 2)
    (hs : ∀d : CleanEdge r l P,¬(CleanGoodEnd r α l P (a,t) ∧
      gramChronologicalNeighbor l a.val t=some d.val)) :
    ∀d : CleanEdge r k (rawLengthCast r h P),
      ¬(CleanGoodEnd r α k (rawLengthCast r h P) (cleanEdgeLengthCast r h P a,t) ∧
        gramChronologicalNeighbor k (cleanEdgeLengthCast r h P a).val t=some d.val):=by
  cases h
  exact hs

theorem cleanEnd_stopped_rawEq (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) {P Q : RawPairing r l} (h : P=Q) (a : CleanEdge r l P) (t : Fin 2)
    (hs : ∀d : CleanEdge r l P,¬(CleanGoodEnd r α l P (a,t) ∧
      gramChronologicalNeighbor l a.val t=some d.val)) :
    ∀d : CleanEdge r l Q,
      ¬(CleanGoodEnd r α l Q (cleanEdgeRawEqEquiv r l h a,t) ∧
        gramChronologicalNeighbor l (cleanEdgeRawEqEquiv r l h a).val t=some d.val):=by
  cases h
  exact hs

end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_retained` -/

section

/-! The canonical same-copy cut retains every genuine other clean cell,
including the actual penultimate of a positive labeled run. Both original
permutations are recovered, with no stored lower-word or endpoint oracle. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec
  gramChronologicalNeighbor_of_address)
open CompressedLiftGram.SchurSourcePhysical.Stationary (openCleanOldEdge openCleanFreshEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
section Retained
variable (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) (a : CleanEdge r l P)
  (hcopy : (cleanMate r l P a).val.1=a.val.1)

omit [Fintype I] in
theorem cleanOpen_retained_cell (z : CleanEdge r l P)
    (hz : z≠a) (hm : z≠cleanMate r l P a) :
    ∃d : CleanEdge r (cleanOpenLowerLength r l P a) (cleanOpenErasedRaw r l P a hcopy),
      openCleanOldEdge l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy) d.val=
        edgeLengthCast (cleanOpenUpperLength_eq r l P a hcopy).symm z.val ∧
      cleanCellData r (cleanOpenLowerLength r l P a) (cleanOpenErasedRaw r l P a hcopy) d=
        cleanCellData r l P z:=by
  let zN:=cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P z
  let sN:=cleanOpenNormalizedCell r l P a hcopy
  let u : CleanEdge r l P:=if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
    then a else cleanMate r l P a
  have hfa : sN.val=openCleanFreshEdge l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy) 0:=
    cleanOpenNormalizedCell_left r l P a hcopy
  have hfb : (cleanMate r (cleanOpenUpperLength r l P a) (cleanOpenNormalizedRaw r l P a hcopy) sN).val=
      openCleanFreshEdge l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy) 1:=
    cleanOpenNormalizedCell_right r l P a hcopy
  have hnot (j : Fin 2) : zN.val≠openCleanFreshEdge l (cleanOpenCopy r l P a)
      (cleanOpenLayout r l P a hcopy) j:=by
    intro he
    by_cases hj : j=0
    · rw [hj] at he
      have he' : zN=sN:=Subtype.ext (he.trans hfa.symm)
      have hc : z=u:=(cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P).injective he'
      by_cases h : cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
      · have hu : u=a:=ite_eq_left h
        exact hz (hc.trans hu)
      · have hu : u=cleanMate r l P a:=ite_eq_right h
        exact hm (hc.trans hu)
    · have hj1 : j=1:=by
        apply Fin.ext
        have hn : j.val≠0:=fun hv=>hj (Fin.ext hv)
        have hb:=j.isLt
        change j.val=1
        omega
      rw [hj1] at he
      have he' : zN=cleanMate r (cleanOpenUpperLength r l P a)
          (cleanOpenNormalizedRaw r l P a hcopy) sN:=Subtype.ext (he.trans hfb.symm)
      have ht : cleanMate r (cleanOpenUpperLength r l P a)
          (cleanOpenNormalizedRaw r l P a hcopy) sN=
          cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P (cleanMate r l P u):=
        cleanEdgeLengthCast_mate r (cleanOpenUpperLength_eq r l P a hcopy).symm P u
      have hc : z=cleanMate r l P u:=
        (cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P).injective (he'.trans ht)
      by_cases h : cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
      · have hu : u=a:=ite_eq_left h
        exact hm (hc.trans (congrArg (cleanMate r l P) hu))
      · have hu : u=cleanMate r l P a:=ite_eq_right h
        exact hz (hc.trans ((congrArg (cleanMate r l P) hu).trans (cleanMate_involutive r l P a)))
  have h:=OpenClean.cleanErasedCarrier_retained r l (cleanOpenCopy r l P a)
    (cleanOpenLayout r l P a hcopy)
    (OpenClean.primarySide (cleanCellData r (cleanOpenUpperLength r l P a)
      (cleanOpenNormalizedRaw r l P a hcopy) sN).2)
    (cleanCellData r (cleanOpenUpperLength r l P a) (cleanOpenNormalizedRaw r l P a hcopy) sN).1
    (cleanOpenNormalizedRaw r l P a hcopy)
    (OpenClean.cleanFreshMates_of_cleanCell r l (cleanOpenCopy r l P a)
      (cleanOpenLayout r l P a hcopy) (cleanOpenNormalizedRaw r l P a hcopy) sN hfa hfb) zN hnot
  rcases h with ⟨d,hd,hdata⟩
  exact ⟨d,hd,hdata.trans (cleanEdgeLengthCast_data r (cleanOpenUpperLength_eq r l P a hcopy).symm P z)⟩

omit [Fintype I] in
/-- The retained mate is recovered by the actual erased-carrier involution. -/
theorem cleanOpen_retained_cell_mate (z : CleanEdge r l P)
    (d : CleanEdge r (cleanOpenLowerLength r l P a) (cleanOpenErasedRaw r l P a hcopy))
    (hd : openCleanOldEdge l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy) d.val=
      edgeLengthCast (cleanOpenUpperLength_eq r l P a hcopy).symm z.val) :
    openCleanOldEdge l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy)
      (cleanMate r (cleanOpenLowerLength r l P a) (cleanOpenErasedRaw r l P a hcopy) d).val=
        edgeLengthCast (cleanOpenUpperLength_eq r l P a hcopy).symm (cleanMate r l P z).val:=by
  let sN:=cleanOpenNormalizedCell r l P a hcopy
  let side:=OpenClean.primarySide (cleanCellData r (cleanOpenUpperLength r l P a)
    (cleanOpenNormalizedRaw r l P a hcopy) sN).2
  let π:=(cleanCellData r (cleanOpenUpperLength r l P a)
    (cleanOpenNormalizedRaw r l P a hcopy) sN).1
  let hnew:=OpenClean.cleanFreshMates_of_cleanCell r l (cleanOpenCopy r l P a)
    (cleanOpenLayout r l P a hcopy) (cleanOpenNormalizedRaw r l P a hcopy) sN
    (cleanOpenNormalizedCell_left r l P a hcopy) (cleanOpenNormalizedCell_right r l P a hcopy)
  let E:=OpenClean.cleanErasedCarrierEquiv r l (cleanOpenCopy r l P a)
    (cleanOpenLayout r l P a hcopy) side π (cleanOpenNormalizedRaw r l P a hcopy) hnew
  have he : E (.inl d)=cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P z:=by
    apply Subtype.ext
    exact (OpenClean.cleanErasedCarrier_old_val r l (cleanOpenCopy r l P a)
      (cleanOpenLayout r l P a hcopy) side π (cleanOpenNormalizedRaw r l P a hcopy) hnew d).trans hd
  have hm:=congrArg (cleanMate r (cleanOpenUpperLength r l P a)
    (cleanOpenNormalizedRaw r l P a hcopy)) he
  have hmo : cleanMate r (cleanOpenUpperLength r l P a)
      (cleanOpenNormalizedRaw r l P a hcopy) (E (.inl d))=
      E (.inl (cleanMate r (cleanOpenLowerLength r l P a) (cleanOpenErasedRaw r l P a hcopy) d)):=
    OpenClean.cleanErasedCarrier_mate_old r l (cleanOpenCopy r l P a)
      (cleanOpenLayout r l P a hcopy) side π (cleanOpenNormalizedRaw r l P a hcopy) hnew d
  have hm':=hmo.symm.trans
    (hm.trans (cleanEdgeLengthCast_mate r (cleanOpenUpperLength_eq r l P a hcopy).symm P z))
  exact (OpenClean.cleanErasedCarrier_old_val r l (cleanOpenCopy r l P a)
    (cleanOpenLayout r l P a hcopy) side π (cleanOpenNormalizedRaw r l P a hcopy) hnew
    (cleanMate r (cleanOpenLowerLength r l P a) (cleanOpenErasedRaw r l P a hcopy) d)).symm.trans
      (congrArg Subtype.val hm')

end Retained
section Active
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
variable {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)

noncomputable def cleanActiveOpenErasedRaw (_hu : 0< cleanRunUnits r α l P E i)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1) :
    RawPairing r (cleanOpenLowerLength r l P (cleanActiveLast r α l P E i)):=
  cleanOpenErasedRaw r l P (cleanActiveLast r α l P E i) hcopy

theorem cleanActiveOpen_retained_penultimate (hu : 0< cleanRunUnits r α l P E i)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1) :
    ∃d : CleanEdge r (cleanOpenLowerLength r l P (cleanActiveLast r α l P E i))
        (cleanActiveOpenErasedRaw r α l P E i hu hcopy),
      openCleanOldEdge l (cleanOpenCopy r l P (cleanActiveLast r α l P E i))
        (cleanOpenLayout r l P (cleanActiveLast r α l P E i) hcopy) d.val=
          edgeLengthCast (cleanOpenUpperLength_eq r l P (cleanActiveLast r α l P E i) hcopy).symm
            (cleanActivePenultimate r α l P E i hu).val ∧
      cleanCellData r (cleanOpenLowerLength r l P (cleanActiveLast r α l P E i))
        (cleanActiveOpenErasedRaw r α l P E i hu hcopy) d=
          cleanCellData r l P (cleanActivePenultimate r α l P E i hu):=by
  exact cleanOpen_retained_cell r l P (cleanActiveLast r α l P E i) hcopy
    (cleanActivePenultimate r α l P E i hu)
    (cleanActivePenultimate_not_last_pair r α l P E i hu).1
    (cleanActivePenultimate_not_last_pair r α l P E i hu).2.1

noncomputable def cleanActiveOpenLowerAnchor (hu : 0< cleanRunUnits r α l P E i)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1) :
    CleanEdge r (cleanOpenLowerLength r l P (cleanActiveLast r α l P E i))
      (cleanActiveOpenErasedRaw r α l P E i hu hcopy):=
  Classical.choose (cleanActiveOpen_retained_penultimate r α l P E i hu hcopy)

theorem cleanActiveOpenLowerAnchor_data (hu : 0< cleanRunUnits r α l P E i)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1) :
    cleanCellData r (cleanOpenLowerLength r l P (cleanActiveLast r α l P E i))
      (cleanActiveOpenErasedRaw r α l P E i hu hcopy) (cleanActiveOpenLowerAnchor r α l P E i hu hcopy)=
        cleanCellData r l P (cleanActivePenultimate r α l P E i hu):=
  (Classical.choose_spec (cleanActiveOpen_retained_penultimate r α l P E i hu hcopy)).2

theorem cleanActiveOpenLowerAnchor_direction (hu : 0< cleanRunUnits r α l P E i)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1) :
    (cleanCellData r (cleanOpenLowerLength r l P (cleanActiveLast r α l P E i))
      (cleanActiveOpenErasedRaw r α l P E i hu hcopy) (cleanActiveOpenLowerAnchor r α l P E i hu hcopy)).2=
        (cleanCellData r l P (cleanActiveLast r α l P E i)).2:=by
  have hrel : (cleanStrandSetoid r α l P).r
      (cleanActivePenultimate r α l P E i hu) (cleanActiveLast r α l P E i):=
    Quotient.exact ((cleanActivePenultimate_class r α l P E i hu).trans (cleanActiveLast_class r α l P E i).symm)
  exact (congrArg Prod.snd (cleanActiveOpenLowerAnchor_data r α l P E i hu hcopy)).trans
    (cleanStrand_related_direction r α l P hrel)

theorem cleanActiveOpenLowerAnchor_old (hu : 0< cleanRunUnits r α l P E i)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1) :
    openCleanOldEdge l (cleanOpenCopy r l P (cleanActiveLast r α l P E i))
      (cleanOpenLayout r l P (cleanActiveLast r α l P E i) hcopy)
      (cleanActiveOpenLowerAnchor r α l P E i hu hcopy).val=
        edgeLengthCast (cleanOpenUpperLength_eq r l P (cleanActiveLast r α l P E i) hcopy).symm
          (cleanActivePenultimate r α l P E i hu).val:=
  (Classical.choose_spec (cleanActiveOpen_retained_penultimate r α l P E i hu hcopy)).1

theorem cleanActiveOpenLowerAnchor_mate_old (hu : 0< cleanRunUnits r α l P E i)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1) :
    openCleanOldEdge l (cleanOpenCopy r l P (cleanActiveLast r α l P E i))
      (cleanOpenLayout r l P (cleanActiveLast r α l P E i) hcopy)
      (cleanMate r (cleanOpenLowerLength r l P (cleanActiveLast r α l P E i))
        (cleanActiveOpenErasedRaw r α l P E i hu hcopy)
        (cleanActiveOpenLowerAnchor r α l P E i hu hcopy)).val=
        edgeLengthCast (cleanOpenUpperLength_eq r l P (cleanActiveLast r α l P E i) hcopy).symm
          (cleanMate r l P (cleanActivePenultimate r α l P E i hu)).val:=
  cleanOpen_retained_cell_mate r l P (cleanActiveLast r α l P E i) hcopy
    (cleanActivePenultimate r α l P E i hu) (cleanActiveOpenLowerAnchor r α l P E i hu hcopy)
    (cleanActiveOpenLowerAnchor_old r α l P E i hu hcopy)

/-- Both genuine lower anchors still meet exactly the two removed cells.
These are the actual chronological incidences from the original labeled run. -/
theorem cleanActiveOpenLowerAnchor_neighbors (hu : 0< cleanRunUnits r α l P E i)
    (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1) :
    let A:=cleanActiveLast r α l P E i
    let low:=cleanOpenLowerLength r l P A
    let up:=cleanOpenUpperLength r l P A
    let Q:=cleanActiveOpenErasedRaw r α l P E i hu hcopy
    let d:=cleanActiveOpenLowerAnchor r α l P E i hu hcopy
    let old:=openCleanOldEdge l (cleanOpenCopy r l P A) (cleanOpenLayout r l P A hcopy)
    let cast:=edgeLengthCast (cleanOpenUpperLength_eq r l P A hcopy).symm
    gramChronologicalNeighbor up (old d.val) 1=some (cast A.val) ∧
      gramChronologicalNeighbor up (old (cleanMate r low Q d).val)
        ((cleanCellData r l P A).2 1)=some (cast (cleanActiveMate r α l P E i).val):=by
  dsimp only
  have hs:=cleanActivePenultimate_step r α l P E i hu
  have hm:=clean_cell_neighbor_partners r α l P
    (cleanActivePenultimate r α l P E i hu) (cleanActiveLast r α l P E i) 1
    hs.2 hs.1.1 hs.1.2.1
  have hd : (cleanCellData r l P (cleanActivePenultimate r α l P E i hu)).2=
      (cleanCellData r l P (cleanActiveLast r α l P E i)).2:=by
    exact cleanStrand_related_direction r α l P (Quotient.exact
      ((cleanActivePenultimate_class r α l P E i hu).trans (cleanActiveLast_class r α l P E i).symm))
  rw [hd] at hm
  constructor
  · rw [cleanActiveOpenLowerAnchor_old]
    have hc:=gramChronologicalNeighbor_spec l _ _ 1 hs.2
    exact gramChronologicalNeighbor_of_address _ _ _ 1 hc.1 hc.2
  · rw [cleanActiveOpenLowerAnchor_mate_old]
    have hc:=gramChronologicalNeighbor_spec l _ _ ((cleanCellData r l P (cleanActiveLast r α l P E i)).2 1) hm.1
    exact gramChronologicalNeighbor_of_address _ _ _ _ hc.1 hc.2

end Active
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_boundary` -/

section

/-! The actual retained penultimate and its mate compute the true sorted
OPEN boundary. Its gaps and sides follow from original chronological
adjacency, with no independent endpoint or orientation data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (openCleanOldEdge openCleanFreshEdge)
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype I] in
private theorem cleanOpen_fresh_cast_pair (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l)
    (a : CleanEdge r l P) (hcopy : (cleanMate r l P a).val.1=a.val.1) :
    let u : CleanEdge r l P:=if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
      then a else cleanMate r l P a
    openCleanFreshEdge l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy) 0=
      edgeLengthCast (cleanOpenUpperLength_eq r l P a hcopy).symm u.val ∧
    openCleanFreshEdge l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy) 1=
      edgeLengthCast (cleanOpenUpperLength_eq r l P a hcopy).symm (cleanMate r l P u).val:=by
  dsimp only
  refine ⟨(cleanOpenNormalizedCell_left r l P a hcopy).symm,?_⟩
  exact (cleanOpenNormalizedCell_right r l P a hcopy).symm.trans
    (congrArg Subtype.val (cleanEdgeLengthCast_mate r (cleanOpenUpperLength_eq r l P a hcopy).symm P _))

section Active
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
  {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)
  (hu : 0< cleanRunUnits r α l P E i)
  (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1)
local notation "A" => cleanActiveLast r α l P E i
local notation "D" => cleanActiveOpenLowerAnchor r α l P E i hu hcopy
local notation "Q" => cleanActiveOpenErasedRaw r α l P E i hu hcopy
local notation "lo" => cleanOpenLowerLength r l P A
local notation "hi" => cleanOpenUpperLength r l P A
local notation "L" => cleanOpenLayout r l P A hcopy
local notation "b" => cleanOpenCopy r l P A

noncomputable def cleanActiveOpenSortedPair (j : Fin 2) : CleanEdge r lo Q:=
  if cleanOpenPivotA r l P A hcopy< cleanOpenPivotB r l P A hcopy then
    if j=0 then D else cleanMate r lo Q D
  else if j=0 then cleanMate r lo Q D else D

noncomputable def cleanActiveOpenSortedSide (j : Fin 2) : Fin 2:=
  if cleanOpenPivotA r l P A hcopy< cleanOpenPivotB r l P A hcopy then
    if j=0 then 1 else (cleanCellData r lo Q D).2 1
  else if j=0 then (cleanCellData r lo Q D).2 1 else 1

theorem cleanActiveOpenSortedPair_injective :
    Function.Injective (fun j : Fin 2=>(cleanActiveOpenSortedPair r α l P E i hu hcopy j).val):=by
  intro j k he
  have hc : cleanActiveOpenSortedPair r α l P E i hu hcopy j=
      cleanActiveOpenSortedPair r α l P E i hu hcopy k:=Subtype.ext he
  by_cases h : cleanOpenPivotA r l P A hcopy< cleanOpenPivotB r l P A hcopy
  · by_cases hj : j=0 <;> by_cases hk : k=0
    · exact hj.trans hk.symm
    · have hh : D=cleanMate r lo Q D:=by
        simpa only [cleanActiveOpenSortedPair,ite_eq_left h,ite_eq_left hj,ite_eq_right hk] using hc
      exact ((cleanMate_ne r lo Q D) hh.symm).elim
    · have hh : cleanMate r lo Q D=D:=by
        simpa only [cleanActiveOpenSortedPair,ite_eq_left h,ite_eq_right hj,ite_eq_left hk] using hc
      exact ((cleanMate_ne r lo Q D) hh).elim
    · apply Fin.ext
      have hj0 : j.val≠0:=fun hv=>hj (Fin.ext hv)
      have hk0 : k.val≠0:=fun hv=>hk (Fin.ext hv)
      have hJ:=j.isLt
      have hK:=k.isLt
      omega
  · by_cases hj : j=0 <;> by_cases hk : k=0
    · exact hj.trans hk.symm
    · have hh : cleanMate r lo Q D=D:=by
        simpa only [cleanActiveOpenSortedPair,ite_eq_right h,ite_eq_left hj,ite_eq_right hk] using hc
      exact ((cleanMate_ne r lo Q D) hh).elim
    · have hh : D=cleanMate r lo Q D:=by
        simpa only [cleanActiveOpenSortedPair,ite_eq_right h,ite_eq_right hj,ite_eq_left hk] using hc
      exact ((cleanMate_ne r lo Q D) hh.symm).elim
    · apply Fin.ext
      have hj0 : j.val≠0:=fun hv=>hj (Fin.ext hv)
      have hk0 : k.val≠0:=fun hv=>hk (Fin.ext hv)
      have hJ:=j.isLt
      have hK:=k.isLt
      omega

theorem cleanActiveOpenSortedPair_neighbors (j : Fin 2) :
    gramChronologicalNeighbor hi
      (openCleanOldEdge l b L (cleanActiveOpenSortedPair r α l P E i hu hcopy j).val)
      (cleanActiveOpenSortedSide r α l P E i hu hcopy j)=some (openCleanFreshEdge l b L j):=by
  let u : CleanEdge r l P:=if cleanOpenPivotA r l P A hcopy< cleanOpenPivotB r l P A hcopy
    then A else cleanMate r l P A
  let cast:=edgeLengthCast (cleanOpenUpperLength_eq r l P A hcopy).symm
  have hf:=cleanOpen_fresh_cast_pair r l P A hcopy
  have hs:=cleanActiveOpenLowerAnchor_neighbors r α l P E i hu hcopy
  by_cases h : cleanOpenPivotA r l P A hcopy< cleanOpenPivotB r l P A hcopy
  · have hu' : u=A:=ite_eq_left h
    have h0 : openCleanFreshEdge l b L 0=cast (A).val:=
      hf.1.trans (congrArg (fun c : CleanEdge r l P=>cast c.val) hu')
    have h1 : openCleanFreshEdge l b L 1=cast (cleanMate r l P A).val:=
      hf.2.trans (congrArg (fun c : CleanEdge r l P=>cast (cleanMate r l P c).val) hu')
    by_cases hj : j=0
    · subst j
      have hp : cleanActiveOpenSortedPair r α l P E i hu hcopy 0=D:=by
        simp only [cleanActiveOpenSortedPair,ite_eq_left h,ite_true]
      have ht : cleanActiveOpenSortedSide r α l P E i hu hcopy 0=1:=by
        simp only [cleanActiveOpenSortedSide,ite_eq_left h,ite_true]
      rw [hp,ht]
      exact hs.1.trans (congrArg some h0).symm
    · have hj1 : j=1:=by
        apply Fin.ext
        have hn : j.val≠0:=fun hv=>hj (Fin.ext hv)
        have hb:=j.isLt
        change j.val=1
        omega
      subst j
      have hp : cleanActiveOpenSortedPair r α l P E i hu hcopy 1=cleanMate r lo Q D:=by
        simp only [cleanActiveOpenSortedPair,ite_eq_left h,show (1 : Fin 2)≠0 by decide,ite_false]
      have ht : cleanActiveOpenSortedSide r α l P E i hu hcopy 1=(cleanCellData r l P A).2 1:=by
        simpa only [cleanActiveOpenSortedSide,ite_eq_left h,show (1 : Fin 2)≠0 by decide,ite_false] using
          congrArg (fun η : Equiv.Perm (Fin 2)=>η 1)
            (cleanActiveOpenLowerAnchor_direction r α l P E i hu hcopy)
      rw [hp,ht]
      exact hs.2.trans (congrArg some h1).symm
  · have hu' : u=cleanMate r l P A:=ite_eq_right h
    have hum : cleanMate r l P u=A:=
      (congrArg (cleanMate r l P) hu').trans (cleanMate_involutive r l P A)
    have h0 : openCleanFreshEdge l b L 0=cast (cleanMate r l P A).val:=
      hf.1.trans (congrArg (fun c : CleanEdge r l P=>cast c.val) hu')
    have h1 : openCleanFreshEdge l b L 1=cast (A).val:=
      hf.2.trans (congrArg (fun c : CleanEdge r l P=>cast c.val) hum)
    by_cases hj : j=0
    · subst j
      have hp : cleanActiveOpenSortedPair r α l P E i hu hcopy 0=cleanMate r lo Q D:=by
        simp only [cleanActiveOpenSortedPair,ite_eq_right h,ite_true]
      have ht : cleanActiveOpenSortedSide r α l P E i hu hcopy 0=(cleanCellData r l P A).2 1:=by
        simpa only [cleanActiveOpenSortedSide,ite_eq_right h,ite_true] using
          congrArg (fun η : Equiv.Perm (Fin 2)=>η 1)
            (cleanActiveOpenLowerAnchor_direction r α l P E i hu hcopy)
      rw [hp,ht]
      exact hs.2.trans (congrArg some h0).symm
    · have hj1 : j=1:=by
        apply Fin.ext
        have hn : j.val≠0:=fun hv=>hj (Fin.ext hv)
        have hb:=j.isLt
        change j.val=1
        omega
      subst j
      have hp : cleanActiveOpenSortedPair r α l P E i hu hcopy 1=D:=by
        simp only [cleanActiveOpenSortedPair,ite_eq_right h,show (1 : Fin 2)≠0 by decide,ite_false]
      have ht : cleanActiveOpenSortedSide r α l P E i hu hcopy 1=1:=by
        simp only [cleanActiveOpenSortedSide,ite_eq_right h,show (1 : Fin 2)≠0 by decide,ite_false]
      rw [hp,ht]
      exact hs.1.trans (congrArg some h1).symm

noncomputable def cleanActiveOpenBoundary : FiniteOpenDoubleGap.Boundary (cleanOpenLength r l P A):=
  OpenClean.retainedNeighborBoundary l b L
    (fun j=>(cleanActiveOpenSortedPair r α l P E i hu hcopy j).val)
    (cleanActiveOpenSortedSide r α l P E i hu hcopy)
    (cleanActiveOpenSortedPair_neighbors r α l P E i hu hcopy)
    (cleanActiveOpenSortedPair_injective r α l P E i hu hcopy)

theorem cleanActiveOpenBoundary_layout : (cleanActiveOpenBoundary r α l P E i hu hcopy).layout=L:=
  OpenClean.retainedNeighborBoundary_layout l b L _ _ _ _

@[simp] theorem cleanActiveOpenBoundary_side (j : Fin 2) :
    (cleanActiveOpenBoundary r α l P E i hu hcopy).side j=
      cleanActiveOpenSortedSide r α l P E i hu hcopy j:=rfl

theorem cleanActiveOpenBoundary_selected (j : Fin 2) :
    (cleanActiveOpenSortedPair r α l P E i hu hcopy j).val=
      (Sigma.mk b (Fin.cast
        (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_same l b (cleanOpenLength r l P A)).symm
        ((cleanActiveOpenBoundary r α l P E i hu hcopy).endpoint j).1)):=
  OpenClean.retainedNeighborBoundary_edge l b L
    (fun j=>(cleanActiveOpenSortedPair r α l P E i hu hcopy j).val)
    (cleanActiveOpenSortedSide r α l P E i hu hcopy)
    (cleanActiveOpenSortedPair_neighbors r α l P E i hu hcopy)
    (cleanActiveOpenSortedPair_injective r α l P E i hu hcopy) j
end Active
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_crossing` -/

section

/-! The sorted retained penultimate/mate pair gives the actual old
crossing in the computed OPEN boundary. Both selected sides are derived
from the true cell data, including the reversed sorted order. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
section Active
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
  {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)
  (hu : 0< cleanRunUnits r α l P E i)
  (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1)
local notation "A" => cleanActiveLast r α l P E i
local notation "D" => cleanActiveOpenLowerAnchor r α l P E i hu hcopy
local notation "Q" => cleanActiveOpenErasedRaw r α l P E i hu hcopy
local notation "lo" => cleanOpenLowerLength r l P A
local notation "b" => cleanOpenCopy r l P A
local notation "B" => cleanActiveOpenBoundary r α l P E i hu hcopy

theorem cleanActiveOpenSortedPair_mate :
    cleanMate r lo Q (cleanActiveOpenSortedPair r α l P E i hu hcopy 0)=
      cleanActiveOpenSortedPair r α l P E i hu hcopy 1:=by
  by_cases h : cleanOpenPivotA r l P A hcopy< cleanOpenPivotB r l P A hcopy
  · simp only [cleanActiveOpenSortedPair,ite_eq_left h,ite_true,
      show (1 : Fin 2)≠0 by decide,ite_false]
  · simp only [cleanActiveOpenSortedPair,ite_eq_right h,ite_true,
      show (1 : Fin 2)≠0 by decide,ite_false]
    exact cleanMate_involutive r lo Q D

theorem cleanActiveOpenSortedPair_side :
    (cleanCellData r lo Q (cleanActiveOpenSortedPair r α l P E i hu hcopy 0)).2
      (cleanActiveOpenSortedSide r α l P E i hu hcopy 0)=
        cleanActiveOpenSortedSide r α l P E i hu hcopy 1:=by
  by_cases h : cleanOpenPivotA r l P A hcopy< cleanOpenPivotB r l P A hcopy
  · simp only [cleanActiveOpenSortedPair,cleanActiveOpenSortedSide,ite_eq_left h,ite_true,
      show (1 : Fin 2)≠0 by decide,ite_false]
  · simp only [cleanActiveOpenSortedPair,cleanActiveOpenSortedSide,ite_eq_right h,ite_true,
      show (1 : Fin 2)≠0 by decide,ite_false]
    rw [(cleanCellData_reverse r lo Q D).2,Equiv.symm_apply_apply]

theorem cleanActiveOpenSortedPair_selected (j : Fin 2) :
    (cleanActiveOpenSortedPair r α l P E i hu hcopy j).val=
      openCleanSelectedOriginalEdge l b B j:=by
  exact (cleanActiveOpenBoundary_selected r α l P E i hu hcopy j).trans
    (congrArg (Sigma.mk b) (Fin.ext rfl))

/-- The genuine lower word has the computed crossing, with no boundary
or lower clean-cell eligibility accepted as reader input. -/
theorem cleanActiveOpen_lower_crossing :
    StationaryGramSource.OpenClean.CrossMates (OpenClean.retainedDegree r l b) B
      ((OpenClean.rawPairingEquiv r l b (cleanOpenLength r l P A)).symm Q):=by
  apply OpenClean.crossMates_of_cleanCell_outward r l b B Q
    (cleanActiveOpenSortedPair r α l P E i hu hcopy 0)
    (cleanActiveOpenSortedPair_selected r α l P E i hu hcopy 0)
  · exact (congrArg Subtype.val (cleanActiveOpenSortedPair_mate r α l P E i hu hcopy)).trans
      (cleanActiveOpenSortedPair_selected r α l P E i hu hcopy 1)
  · change (cleanCellData r lo Q (cleanActiveOpenSortedPair r α l P E i hu hcopy 0)).2
      ((B).side 0)=(B).side 1
    rw [cleanActiveOpenBoundary_side,cleanActiveOpenBoundary_side]
    exact cleanActiveOpenSortedPair_side r α l P E i hu hcopy
end Active
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_outward_rebuild` -/

section

/-! The actual outward sorted boundary rebuilds the complete original
word from its canonical raw restriction. The endpoint chart is read from
the retained run, and uniqueness of the original restriction removes the
initial minimum-cell orientation used only to define the raw cut. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
section Active
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
  {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)
  (hu : 0< cleanRunUnits r α l P E i)
  (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1)
local notation "A" => cleanActiveLast r α l P E i
local notation "D" => cleanActiveOpenLowerAnchor r α l P E i hu hcopy
local notation "Q" => cleanActiveOpenErasedRaw r α l P E i hu hcopy
local notation "lo" => cleanOpenLowerLength r l P A
local notation "hi" => cleanOpenUpperLength r l P A
local notation "b" => cleanOpenCopy r l P A
local notation "L" => cleanOpenLayout r l P A hcopy
local notation "B" => cleanActiveOpenBoundary r α l P E i hu hcopy
local notation "U" => cleanOpenNormalizedRaw r l P A hcopy
local notation "a" => cleanOpenNormalizedCell r l P A hcopy

private theorem cleanActiveOpenNormalizedCell_direction :
    (cleanCellData r hi U a).2=
      (cleanCellData r lo Q (cleanActiveOpenSortedPair r α l P E i hu hcopy 0)).2:=by
  by_cases h : cleanOpenPivotA r l P A hcopy< cleanOpenPivotB r l P A hcopy
  · have hn : a=cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P A hcopy).symm P A:=by
      unfold cleanOpenNormalizedCell
      rw [ite_eq_left h]
    have hd : cleanActiveOpenSortedPair r α l P E i hu hcopy 0=D:=by
      simp only [cleanActiveOpenSortedPair,ite_eq_left h,ite_true]
    rw [hn,hd]
    exact (congrArg Prod.snd (cleanEdgeLengthCast_data r
      (cleanOpenUpperLength_eq r l P A hcopy).symm P A)).trans
        (cleanActiveOpenLowerAnchor_direction r α l P E i hu hcopy).symm
  · have hn : a=cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P A hcopy).symm P
        (cleanMate r l P A):=by
      unfold cleanOpenNormalizedCell
      rw [ite_eq_right h]
    have hd : cleanActiveOpenSortedPair r α l P E i hu hcopy 0=cleanMate r lo Q D:=by
      simp only [cleanActiveOpenSortedPair,ite_eq_right h,ite_true]
    rw [hn,hd]
    exact (congrArg Prod.snd (cleanEdgeLengthCast_data r
      (cleanOpenUpperLength_eq r l P A hcopy).symm P (cleanMate r l P A))).trans
      ((cleanCellData_reverse r l P A).2.trans
        ((congrArg (fun η : Equiv.Perm (Fin 2)=>η.symm)
          (cleanActiveOpenLowerAnchor_direction r α l P E i hu hcopy).symm).trans
          (cleanCellData_reverse r lo Q D).2.symm))

/-- Actual eight fresh mates in the outward chart computed from both
retained neighbors; no independent orientation symbol is used. -/
theorem cleanActiveOpen_outward_freshMates :
    StationaryGramSource.OpenClean.CleanFreshMates (OpenClean.retainedDegree r l b)
      L (B).side (cleanCellData r hi U a).1
      ((OpenClean.rawPairingEquiv r l b (cleanOpenLength r l P A+2)).symm U):=by
  apply OpenClean.cleanFreshMates_of_cleanCell_outward r l b L (B).side U a
    (cleanOpenNormalizedCell_left r l P A hcopy)
    (cleanOpenNormalizedCell_right r l P A hcopy)
  change (cleanCellData r hi U a).2 ((B).side 0)=(B).side 1
  rw [cleanActiveOpenNormalizedCell_direction r α l P E i hu hcopy,
    cleanActiveOpenBoundary_side,cleanActiveOpenBoundary_side]
  exact cleanActiveOpenSortedPair_side r α l P E i hu hcopy

/-- Rebuilding in the true outward sorted chart gives the entire input
raw pairing, retaining all original source factors. -/
theorem cleanActiveOpen_outward_rebuild :
    rawLengthCast r (cleanOpenUpperLength_eq r l P A hcopy)
      (OpenClean.rawInsert r l b (B).layout (B).side (cleanCellData r hi U a).1 Q)=P:=by
  have hnew:=cleanActiveOpen_outward_freshMates r α l P E i hu hcopy
  have hcanonical:=OpenClean.cleanFreshMates_of_cleanCell r l b L U a
    (cleanOpenNormalizedCell_left r l P A hcopy)
    (cleanOpenNormalizedCell_right r l P A hcopy)
  have he:=OpenClean.rawEraseClean_eq_of_freshMates r l b L
    (OpenClean.primarySide (cleanCellData r hi U a).2) (B).side
    (cleanCellData r hi U a).1 (cleanCellData r hi U a).1 U hcanonical hnew
  have hb:=OpenClean.rawEraseClean_rebuild r l b L (B).side (cleanCellData r hi U a).1 U hnew
  rw [←he] at hb
  change OpenClean.rawInsert r l b L (B).side (cleanCellData r hi U a).1 Q=U at hb
  rw [cleanActiveOpenBoundary_layout r α l P E i hu hcopy]
  exact (congrArg (rawLengthCast r (cleanOpenUpperLength_eq r l P A hcopy)) hb).trans
    (rawLengthCast_inverse r (cleanOpenUpperLength_eq r l P A hcopy) P)
end Active
end EllipsoidFitting.Graph.MultiWalkSource

end
