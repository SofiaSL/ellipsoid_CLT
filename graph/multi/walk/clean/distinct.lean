import graph.multi.walk.clean.length_profile
import graph.finite.clean_endpoint_recovery
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.two.walk_clean_end_guards

/-!
# Distinct

This module collects the following parts, each in its own section:

- `distinct_endpoints`: Genuine retained chronological neighbors recover both removed gap addresses. No endpoint chart or lower boundary is supplied.
- `distinct_crossing`: The canonical retained penultimate determines the genuine lower selected crossing and both insertion addresses. Its endpoint direction is inherited from its actual strand; no port permutation is assum
- `distinct_reader_chart`: The reverse distinct-copy chart restricts the actual last pair and computes both lower incidences from the actual retained penultimate. No lower chart, address, state, or inverse is supplied to this r
-/

/-! ## `distinct_endpoints` -/

section

/-! Genuine retained chronological neighbors recover both removed gap
addresses. No endpoint chart or lower boundary is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor
  gramChronologicalNeighbor_spec gramChronologicalNeighbor_of_address)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right
  cleanOldEdge cleanOldEdge_left cleanOldEdge_right cleanFreshEdge cleanFreshEdge_zero cleanFreshEdge_one)
variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem chronologicalNeighbor_lengthCast {l k : I→ℕ} (h : l=k) (a b : Edge l)
    (t : Fin 2) (hn : gramChronologicalNeighbor l a t=some b) :
    gramChronologicalNeighbor k (edgeLengthCast h a) t=some (edgeLengthCast h b):=by
  have hs:=gramChronologicalNeighbor_spec l a b t hn
  exact gramChronologicalNeighbor_of_address k (edgeLengthCast h a) (edgeLengthCast h b) t hs.1 hs.2

namespace TwoWalk
section Endpoints
variable {n m : ℕ} (l : I→ℕ) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (m+1))
local notation "low" => setLengths l b c n m
local notation "up" => setLengths l b c (n+1) (m+1)

omit [Fintype I] in
theorem retained_neighbor_fresh_left_endpoint (a : Edge low) (t : Fin 2)
    (hn : gramChronologicalNeighbor up (cleanOldEdge l b c hbc p q a) t=
      some (cleanFreshEdge l b c hbc p q 0)) :
    ∃e : Fin n,a=(Sigma.mk b (Fin.cast (setLengths_left l b c hbc n m).symm e)) ∧
      p=StationaryTwoWalkSource.endpointIndex e t:=by
  have hs:=gramChronologicalNeighbor_spec up (cleanOldEdge l b c hbc p q a)
    (cleanFreshEdge l b c hbc p q 0) t hn
  have hc : b=a.1:=by
    rw [cleanFreshEdge_zero] at hs
    exact hs.1
  rcases a with ⟨i,a⟩
  change b=i at hc
  subst i
  let e : Fin n:=⟨a.val,by simpa only [setLengths_left l b c hbc] using a.isLt⟩
  have ha : (Sigma.mk b a : Edge low)=Sigma.mk b (Fin.cast (setLengths_left l b c hbc n m).symm e):=rfl
  have hin : (Sigma.mk b a : Edge low)=
      Sigma.mk b (⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩ : Fin (low b)):=rfl
  have hidx : (cleanOldEdge l b c hbc p q (Sigma.mk b a)).2.val=(p.succAbove e).val:=
    congrArg (fun w : Edge up=>w.2.val)
      ((congrArg (cleanOldEdge l b c hbc p q) hin).trans (cleanOldEdge_left l b c hbc p q e))
  have hfresh : (cleanFreshEdge l b c hbc p q 0).2.val=p.val:=rfl
  have hi : if t=0 then p.val+1=(p.succAbove e).val else p.val=(p.succAbove e).val+1:=by
    simpa only [hfresh,hidx] using hs.2
  exact ⟨e,ha,StationaryTwoWalkSource.endpointIndex_eq_of_inserted_neighbor p e t hi⟩

omit [Fintype I] in
theorem retained_neighbor_fresh_right_endpoint (a : Edge low) (t : Fin 2)
    (hn : gramChronologicalNeighbor up (cleanOldEdge l b c hbc p q a) t=
      some (cleanFreshEdge l b c hbc p q 1)) :
    ∃f : Fin m,a=(Sigma.mk c (Fin.cast (setLengths_right l b c n m).symm f)) ∧
      q=StationaryTwoWalkSource.endpointIndex f t:=by
  have hs:=gramChronologicalNeighbor_spec up (cleanOldEdge l b c hbc p q a)
    (cleanFreshEdge l b c hbc p q 1) t hn
  have hc : c=a.1:=by
    rw [cleanFreshEdge_one] at hs
    exact hs.1
  rcases a with ⟨i,a⟩
  change c=i at hc
  subst i
  let f : Fin m:=⟨a.val,by simpa only [setLengths_right] using a.isLt⟩
  have ha : (Sigma.mk c a : Edge low)=Sigma.mk c (Fin.cast (setLengths_right l b c n m).symm f):=rfl
  have hin : (Sigma.mk c a : Edge low)=
      Sigma.mk c (⟨f.val,by simpa only [setLengths_right] using f.isLt⟩ : Fin (low c)):=rfl
  have hidx : (cleanOldEdge l b c hbc p q (Sigma.mk c a)).2.val=(q.succAbove f).val:=
    congrArg (fun w : Edge up=>w.2.val)
      ((congrArg (cleanOldEdge l b c hbc p q) hin).trans (cleanOldEdge_right l b c hbc p q f))
  have hfresh : (cleanFreshEdge l b c hbc p q 1).2.val=q.val:=rfl
  have hi : if t=0 then q.val+1=(q.succAbove f).val else q.val=(q.succAbove f).val+1:=by
    simpa only [hfresh,hidx] using hs.2
  exact ⟨f,ha,StationaryTwoWalkSource.endpointIndex_eq_of_inserted_neighbor q f t hi⟩
end Endpoints
end TwoWalk
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `distinct_crossing` -/

section

/-! The canonical retained penultimate determines the genuine lower
selected crossing and both insertion addresses. Its endpoint direction
is inherited from its actual strand; no port permutation is assumed
constant along that strand. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (cleanOldEdge cleanFreshEdge
  cleanFreshEdge_zero cleanFreshEdge_one cleanSelectedOriginalEdge
  cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I]

section Mate
variable (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) (a : CleanEdge r l P)
  (hne : cleanCutSource r l P a≠cleanCutTarget r l P a)

theorem cleanDistinct_retained_mate_val (z : CleanEdge r l P)
    (d : CleanEdge r (cleanCutLowerLength r l P a) (cleanDistinctErasedRaw r l P a hne))
    (hd : cleanOldEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
      (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) d.val=
        edgeLengthCast (cleanCutUpperLength_eq r l P a).symm z.val) :
    cleanOldEdge l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
      (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a)
      (cleanMate r (cleanCutLowerLength r l P a) (cleanDistinctErasedRaw r l P a hne) d).val=
        edgeLengthCast (cleanCutUpperLength_eq r l P a).symm (cleanMate r l P z).val:=by
  let U:=cleanCutNormalizedRaw r l P a
  let aN:=cleanCutNormalizedCell r l P a
  let zN:=cleanEdgeLengthCast r (cleanCutUpperLength_eq r l P a).symm P z
  let side:=TwoWalk.primarySide (cleanCellData r (cleanCutUpperLength r l P a) U aN).2
  let π:=(cleanCellData r (cleanCutUpperLength r l P a) U aN).1
  have hbuild:=TwoWalk.cleanCellErasedRaw_rebuild r l
    (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
    (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) U aN
    (cleanCutNormalizedCell_left r l P a hne) (cleanCutNormalizedCell_right r l P a hne)
  change TwoWalk.rawInsert r l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
    (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) side π
    (cleanDistinctErasedRaw r l P a hne)=U at hbuild
  have hp:=(TwoWalk.cleanPartner_old_iff r l
    (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
    (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a) side π
    (cleanDistinctErasedRaw r l P a hne) d.val
    (cleanMate r (cleanCutLowerLength r l P a) (cleanDistinctErasedRaw r l P a hne) d).val).mpr
      (cleanMate_relation r (cleanCutLowerLength r l P a) (cleanDistinctErasedRaw r l P a hne) d)
  rw [hbuild,hd] at hp
  change CleanPartner r (cleanCutUpperLength r l P a) U zN.val _ at hp
  exact (CleanPartner.unique r (cleanCutUpperLength r l P a) U
    (cleanMate_relation r (cleanCutUpperLength r l P a) U zN) hp).symm.trans
      (congrArg Subtype.val (cleanEdgeLengthCast_mate r (cleanCutUpperLength_eq r l P a).symm P z))
end Mate

section Active
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
variable {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)
variable (hu : 0< cleanRunUnits r α l P E i)
  (hne : cleanCutSource r l P (cleanActiveLast r α l P E i)≠
    cleanCutTarget r l P (cleanActiveLast r α l P E i))
local notation "A" => cleanActiveLast r α l P E i
local notation "Z" => cleanActivePenultimate r α l P E i hu
local notation "B" => cleanCutSource r l P A
local notation "C" => cleanCutTarget r l P A
local notation "n₀" => cleanCutSourceLength r l P A
local notation "m₀" => cleanCutTargetLength r l P A
local notation "p" => cleanCutSourcePivot r l P A
local notation "q" => cleanCutTargetPivot r l P A
local notation "up" => cleanCutUpperLength r l P A
local notation "low" => cleanCutLowerLength r l P A
local notation "P₋" => cleanActiveDistinctErasedRaw r α l P E i hu hne
local notation "D" => cleanActiveDistinctLowerAnchor r α l P E i hu hne

theorem cleanActiveDistinctLowerAnchor_val :
    cleanOldEdge l B C hne p q (D).val=
      edgeLengthCast (cleanCutUpperLength_eq r l P A).symm (Z).val:=
  (Classical.choose_spec (cleanActiveDistinct_retained_penultimate r α l P E i hu hne)).1

theorem cleanActiveDistinctLowerAnchor_mate_val :
    cleanOldEdge l B C hne p q (cleanMate r low P₋ D).val=
      edgeLengthCast (cleanCutUpperLength_eq r l P A).symm (cleanMate r l P Z).val:=
  cleanDistinct_retained_mate_val r l P A hne Z D
    (cleanActiveDistinctLowerAnchor_val r α l P E i hu hne)

/-- Both actual predecessor incidences determine the only genuine lower
boundary, and the retained lower cell supplies its crossing mates. -/
theorem cleanActiveDistinct_lower_boundary :
    ∃e : Fin n₀,∃f : Fin m₀,
      (D).val=cleanSelectedOriginalEdge l B C hne e f 0 ∧
      (cleanMate r low P₋ D).val=cleanSelectedOriginalEdge l B C hne e f 1 ∧
      p=StationaryTwoWalkSource.endpointIndex e 1 ∧
      q=StationaryTwoWalkSource.endpointIndex f ((cleanCellData r l P A).2 1) ∧
      StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r l B C) e f
        (TwoWalk.primarySide (cleanCellData r l P A).2)
        ((TwoWalk.rawPairingEquiv r l B C hne n₀ m₀).symm P₋):=by
  have hstep:=cleanActivePenultimate_step r α l P E i hu
  have hpartner:=clean_cell_neighbor_partners r α l P Z A 1 hstep.2 hstep.1.1 hstep.1.2.1
  have h0:=chronologicalNeighbor_lengthCast (cleanCutUpperLength_eq r l P A).symm
    (Z).val (A).val 1 hstep.2
  have h1:=chronologicalNeighbor_lengthCast (cleanCutUpperLength_eq r l P A).symm
    (cleanMate r l P Z).val (cleanMate r l P A).val ((cleanCellData r l P Z).2 1) hpartner.1
  have hf0 : (cleanCutNormalizedCell r l P A).val=cleanFreshEdge l B C hne p q 0:=by
    exact (cleanCutNormalizedCell_left r l P A hne).trans
      (congrArg (Sigma.mk B) (Fin.ext rfl))
  have hf1 : (cleanMate r up (cleanCutNormalizedRaw r l P A)
      (cleanCutNormalizedCell r l P A)).val=cleanFreshEdge l B C hne p q 1:=by
    exact (cleanCutNormalizedCell_right r l P A hne).trans
      (congrArg (Sigma.mk C) (Fin.ext rfl))
  have hcast0 : edgeLengthCast (cleanCutUpperLength_eq r l P A).symm (A).val=
      cleanFreshEdge l B C hne p q 0:=hf0
  have hcast1 : edgeLengthCast (cleanCutUpperLength_eq r l P A).symm
      (cleanMate r l P A).val=cleanFreshEdge l B C hne p q 1:=
    (congrArg Subtype.val (cleanEdgeLengthCast_mate r
      (cleanCutUpperLength_eq r l P A).symm P A)).symm.trans hf1
  have hn0 : gramChronologicalNeighbor up (cleanOldEdge l B C hne p q (D).val) 1=
      some (cleanFreshEdge l B C hne p q 0):=
    (congrArg (fun x : Edge up=>gramChronologicalNeighbor up x 1)
      (cleanActiveDistinctLowerAnchor_val r α l P E i hu hne)).trans
        (h0.trans (congrArg some hcast0))
  have ht : (cleanCellData r low P₋ D).2 1=(cleanCellData r l P Z).2 1:=
    congrArg (fun v : Equiv.Perm (Fin 2)×Equiv.Perm (Fin 2)=>v.2 1)
      (cleanActiveDistinctLowerAnchor_data r α l P E i hu hne)
  have hn1 : gramChronologicalNeighbor up
      (cleanOldEdge l B C hne p q (cleanMate r low P₋ D).val)
      ((cleanCellData r low P₋ D).2 1)=some (cleanFreshEdge l B C hne p q 1):=
    (congrArg (fun t : Fin 2=>gramChronologicalNeighbor up
      (cleanOldEdge l B C hne p q (cleanMate r low P₋ D).val) t) ht).trans
      ((congrArg (fun x : Edge up=>gramChronologicalNeighbor up x ((cleanCellData r l P Z).2 1))
        (cleanActiveDistinctLowerAnchor_mate_val r α l P E i hu hne)).trans
          (h1.trans (congrArg some hcast1)))
  obtain ⟨e,he,hp⟩:=TwoWalk.retained_neighbor_fresh_left_endpoint l B C hne p q (D).val 1 hn0
  obtain ⟨f,hf,hq⟩:=TwoWalk.retained_neighbor_fresh_right_endpoint l B C hne p q
    (cleanMate r low P₋ D).val ((cleanCellData r low P₋ D).2 1) hn1
  have he' : (D).val=cleanSelectedOriginalEdge l B C hne e f 0:=by
    rw [cleanSelectedOriginalEdge_zero]
    exact he
  have hf' : (cleanMate r low P₋ D).val=cleanSelectedOriginalEdge l B C hne e f 1:=by
    rw [cleanSelectedOriginalEdge_one]
    exact hf
  have hdir:=cleanActiveDistinctLowerAnchor_direction r α l P E i hu hne
  have hcross:=TwoWalk.crossMates_of_cleanCell r l B C hne e f P₋ D he' hf'
  change StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r l B C) e f
    (TwoWalk.primarySide (cleanCellData r low P₋ D).2)
    ((TwoWalk.rawPairingEquiv r l B C hne n₀ m₀).symm P₋) at hcross
  rw [hdir] at hcross hq
  exact ⟨e,f,he',hf',hp,hq,hcross⟩
end Active
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `distinct_reader_chart` -/

section

/-! The reverse distinct-copy chart restricts the actual last pair and
computes both lower incidences from the actual retained penultimate.
No lower chart, address, state, or inverse is supplied to this reader. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
variable (X : RawCleanUnitState r α N) (i : Fin N) (hu : 0< X.units i) (hne : X.DistinctAt i)
local notation "A" => X.last i
local notation "b" => cleanCutSource r X.length X.raw A
local notation "c" => cleanCutTarget r X.length X.raw A
local notation "n" => cleanCutSourceLength r X.length X.raw A
local notation "k" => cleanCutTargetLength r X.length X.raw A
local notation "low" => cleanCutLowerLength r X.length X.raw A
local notation "up" => cleanCutUpperLength r X.length X.raw A
theorem distinctReadCopies_ne (h : X.DistinctAt i) :
    cleanCutSource r X.length X.raw (X.last i)≠cleanCutTarget r X.length X.raw (X.last i):=
  (X.distinctAt_iff i).mp h
local notation "hbc" => distinctReadCopies_ne X i hne
local notation "P₋" => cleanActiveDistinctErasedRaw r α X.length X.raw X.labels i hu hbc
local notation "D" => cleanActiveDistinctLowerAnchor r α X.length X.raw X.labels i hu hbc

noncomputable def distinctReadSourceEdge : Fin n:=
  Classical.choose (cleanActiveDistinct_lower_boundary r α X.length X.raw X.labels i hu hbc)
noncomputable def distinctReadTargetEdge : Fin k:=
  Classical.choose (Classical.choose_spec
    (cleanActiveDistinct_lower_boundary r α X.length X.raw X.labels i hu hbc))

local notation "e" => distinctReadSourceEdge X i hu hne
local notation "f" => distinctReadTargetEdge X i hu hne
noncomputable def distinctReadSide : Fin 2→ Fin 2:=TwoWalk.primarySide (cleanCellData r X.length X.raw A).2
noncomputable def distinctReadLetter : Equiv.Perm (Fin 2):=(cleanCellData r X.length X.raw A).1
local notation "side" => distinctReadSide X i
local notation "π" => distinctReadLetter X i

private theorem distinctRead_boundary_spec :
    (D).val=cleanSelectedOriginalEdge X.length b c hbc e f 0 ∧
    (cleanMate r low P₋ D).val=cleanSelectedOriginalEdge X.length b c hbc e f 1 ∧
    cleanCutSourcePivot r X.length X.raw A=StationaryTwoWalkSource.endpointIndex e (side 0) ∧
    cleanCutTargetPivot r X.length X.raw A=StationaryTwoWalkSource.endpointIndex f (side 1) ∧
    StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r X.length b c) e f side
      ((TwoWalk.rawPairingEquiv r X.length b c hbc n k).symm P₋):=
  Classical.choose_spec (Classical.choose_spec
    (cleanActiveDistinct_lower_boundary r α X.length X.raw X.labels i hu hbc))

noncomputable def distinctReadStationaryRaw :
    StationaryTwoWalkSource.RawPairing (TwoWalk.retainedDegree r X.length b c) n k:=
  (TwoWalk.rawPairingEquiv r X.length b c hbc n k).symm P₋
noncomputable def distinctReadBaseRaw : RawPairing r low:=
  TwoWalk.rawPairingEquiv r X.length b c hbc n k (distinctReadStationaryRaw X i hu hne)

theorem distinctReadBaseRaw_eq : distinctReadBaseRaw X i hu hne=P₋:=Equiv.apply_symm_apply _ _

noncomputable def distinctReadAnchor (j : Fin 2) : CleanEdge r low (distinctReadBaseRaw X i hu hne):=
  if j=0 then cleanEdgeRawEqEquiv r low (distinctReadBaseRaw_eq X i hu hne).symm D
  else cleanMate r low (distinctReadBaseRaw X i hu hne)
    (cleanEdgeRawEqEquiv r low (distinctReadBaseRaw_eq X i hu hne).symm D)

theorem distinctReadAnchor_val (j : Fin 2) :
    (distinctReadAnchor X i hu hne j).val=cleanSelectedOriginalEdge X.length b c hbc e f j:=by
  fin_cases j
  · change (cleanEdgeRawEqEquiv r low (distinctReadBaseRaw_eq X i hu hne).symm D).val=_
    exact (cleanEdgeRawEqEquiv_val r low (distinctReadBaseRaw_eq X i hu hne).symm D).trans
      (distinctRead_boundary_spec X i hu hne).1
  · change (cleanMate r low (distinctReadBaseRaw X i hu hne)
      (cleanEdgeRawEqEquiv r low (distinctReadBaseRaw_eq X i hu hne).symm D)).val=_
    have hm:=congrArg Subtype.val
      (cleanEdgeRawEqEquiv_mate r low (distinctReadBaseRaw_eq X i hu hne).symm D)
    exact hm.trans ((cleanEdgeRawEqEquiv_val r low (distinctReadBaseRaw_eq X i hu hne).symm
      (cleanMate r low P₋ D)).trans (distinctRead_boundary_spec X i hu hne).2.1)

theorem distinctRead_crossMates :
    StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r X.length b c) e f side
      (distinctReadStationaryRaw X i hu hne):=
  (distinctRead_boundary_spec X i hu hne).2.2.2.2

theorem distinctRead_sourcePivot : cleanCutSourcePivot r X.length X.raw A=
    StationaryTwoWalkSource.endpointIndex e (side 0):=
  (distinctRead_boundary_spec X i hu hne).2.2.1

theorem distinctRead_targetPivot : cleanCutTargetPivot r X.length X.raw A=
    StationaryTwoWalkSource.endpointIndex f (side 1):=
  (distinctRead_boundary_spec X i hu hne).2.2.2.1

noncomputable def distinctReadRebuiltRaw : RawPairing r up:=
  TwoWalk.rawInsert r X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne)

theorem distinctReadRebuiltRaw_eq : distinctReadRebuiltRaw X i hu hne=
    cleanCutNormalizedRaw r X.length X.raw A:=by
  have hbuild:=cleanActiveDistinctErasedRaw_rebuild r α X.length X.raw X.labels i hu hbc
  have hnorm : rawLengthCast r (cleanCutUpperLength_eq r X.length X.raw A)
      (cleanCutNormalizedRaw r X.length X.raw A)=X.raw:=
    rawLengthCast_inverse r (cleanCutUpperLength_eq r X.length X.raw A) X.raw
  apply (rawLengthCast r (cleanCutUpperLength_eq r X.length X.raw A)).injective
  rw [hnorm]
  change rawLengthCast r (cleanCutUpperLength_eq r X.length X.raw A)
    (TwoWalk.rawInsert r X.length b c hbc
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne))=X.raw
  rw [distinctReadBaseRaw_eq,←distinctRead_sourcePivot,←distinctRead_targetPivot]
  exact hbuild

noncomputable def distinctReadCarrier : CleanEdge r low (distinctReadBaseRaw X i hu hne)⊕Fin 2≃
    CleanEdge r up (cleanCutNormalizedRaw r X.length X.raw A):=
  (TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne)).trans
      (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne))

theorem distinctReadCarrier_fresh_zero : distinctReadCarrier X i hu hne (.inr 0)=
    cleanEdgeLengthCast r (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw A:=by
  apply Subtype.ext
  have hv:=cleanEdgeRawEqEquiv_val r up (distinctReadRebuiltRaw_eq X i hu hne)
    (TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π
      (distinctReadBaseRaw X i hu hne) (.inr 0))
  apply hv.trans
  change (CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanFreshEdge X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) 0)=_
  rw [←distinctRead_sourcePivot,←distinctRead_targetPivot]
  exact congrArg (Sigma.mk b) (Fin.ext rfl)

theorem distinctReadCarrier_mate (z : CleanEdge r low (distinctReadBaseRaw X i hu hne)⊕Fin 2) :
    cleanMate r up (cleanCutNormalizedRaw r X.length X.raw A) (distinctReadCarrier X i hu hne z)=
      distinctReadCarrier X i hu hne (Sum.elim
        (fun d=>Sum.inl (cleanMate r low (distinctReadBaseRaw X i hu hne) d))
        (fun j=>Sum.inr j.rev) z):=by
  let E:=TwoWalk.cleanEdgeCarrierEquiv r X.length b c hbc
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne)
  have ht:=cleanEdgeRawEqEquiv_mate r up (distinctReadRebuiltRaw_eq X i hu hne) (E z)
  cases z with
  | inl d=>
    exact ht.trans (congrArg (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne))
      (TwoWalk.cleanEdgeCarrier_mate_old r X.length b c hbc
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne) d))
  | inr j=>
    exact ht.trans (congrArg (cleanEdgeRawEqEquiv r up (distinctReadRebuiltRaw_eq X i hu hne))
      (TwoWalk.cleanEdgeCarrier_mate_fresh r X.length b c hbc
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (distinctReadBaseRaw X i hu hne) j))

theorem distinctReadCarrier_fresh_anchor (j : Fin 2) : distinctReadCarrier X i hu hne (.inr j)=
    cleanEdgeLengthCast r (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw (X.anchor i j):=by
  fin_cases j
  · exact distinctReadCarrier_fresh_zero X i hu hne
  · have hm:=distinctReadCarrier_mate X i hu hne (.inr 0)
    have hf:=congrArg (cleanMate r up (cleanCutNormalizedRaw r X.length X.raw A))
      (distinctReadCarrier_fresh_zero X i hu hne)
    exact hm.symm.trans (hf.trans
      (cleanEdgeLengthCast_mate r (cleanCutUpperLength_eq r X.length X.raw A).symm X.raw A))

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
