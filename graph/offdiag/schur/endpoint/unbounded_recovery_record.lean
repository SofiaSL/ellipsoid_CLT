import graph.offdiag.schur.endpoint.h2_row_prefix
import graph.alternating.matching_sharp_profile_count
import graph.offdiag.schur.endpoint.interior_singleton_crossing
import graph.finite.quotient.boundary_merge

/-!
# Unbounded recovery record

This module collects the following parts, each in its own section:

- `whole_pairing_recovery`
- `unbounded_recovery_record`
-/

/-! ## `whole_pairing_recovery` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MatchingEdges MatchingFiber FiniteIncidence
open MatchingEdges.AlternatingSlots
open Canonical Canonical.QuarticComponent Canonical.WholeComponent
variable {j d m : ℕ} {l : Fin j → ℕ}

/-- This is the ACTUAL original fault closure word, computed before any H2
frontier or circle queue. It is not a reconstruction witness field. -/
noncomputable def faultClosureWord (P : SchurEndpointRawPairing l) : List (Slot l) :=
  (anchoredState (faultData l P) (rawSlotMatching l P)).2

/-- Any selected bad-row mask has the same genuine nonsingleton support
property when its original raw pairing has physicalNoSingletonRows. -/
theorem rowData_supported (P : SchurEndpointRawPairing l) (E : Finset (Row l))
    (hrows : physicalNoSingletonRows l P) :
    Supported (rowData l E) (rawSlotMatching l P) := by
  intro a
  change 2 ≤ (quotientPhysicalSupport
    (imageSetoid (rawSlotMatching l P) (slotRow l)) (Quotient.mk _ a)).card
  rw [← rowSetoid_eq_image]
  have hp := Finset.card_pos.mpr
    (quotientPhysicalSupport_nonempty (rowSetoid P) (Quotient.mk _ a))
  have hn : (quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ a)).card ≠ 1 := by
    intro h1
    obtain ⟨b,hba,hrel⟩ := hrows a
    exact hba ((quotientPhysicalSupport_card_one_iff (rowSetoid P) a).mp h1 b hrel)
  omega

/-- Equality of the two ACTUAL frozen66 source records yields precisely all
original H2-slot mates, including both ordinals. It does not recover Gram
mates until the separate row-prefix proof is applied. -/
theorem endpointAnchorEncode_mates_eq
    (P G : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (Y : NumericSectorLabels G S d m)
    (t : ℕ) (hPt : endpointPairSlack l P ≤ (t : ℤ))
    (hGt : endpointPairSlack l G ≤ (t : ℤ))
    (hseed : endpointAnchorEncode P S X t hPt = endpointAnchorEncode G S Y t hGt) :
    ∀a : SchurCyclicRoot j × Fin 2,
      P.val (endpointSlot l a.1.1 a.1.2 a.2) =
        G.val (endpointSlot l a.1.1 a.1.2 a.2) := by
  intro a
  exact (endpointAnchorEncode_recovers P S X t hPt a).symm.trans
    ((congrArg (fun c => endpointAnchorRecordDecode l t c a) hseed).trans
      (endpointAnchorEncode_recovers G S Y t hGt a))

/-- Complete original raw recovery on the genuine same-layer numerical
family. The records retain the actual fault mask/full fault-row mates,
fault closure, H2 source seed, relative H2 row packets, and final canonical
encoder record. All common domains are DERIVED from these records.

This theorem makes no cardinality, signed-sum, leading-forest, or coefficient
claim, and assumes no universal source-seed reconstruction oracle. -/
theorem endpointWholePairing_recovery
    (P G : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (Y : NumericSectorLabels G S d m)
    (hrowsP : physicalNoSingletonRows l P) (hrowsG : physicalNoSingletonRows l G)
    (t : ℕ) (hPt : endpointPairSlack l P ≤ (t : ℤ))
    (hGt : endpointPairSlack l G ≤ (t : ℤ))
    (hmask : faultRows l P = faultRows l G)
    (hfault : ∀z : Slot l, slotRow l z ∈ faultRows l P → P.val z = G.val z)
    (hword : faultClosureWord P = faultClosureWord G)
    (hseed : endpointAnchorEncode P S X t hPt = endpointAnchorEncode G S Y t hGt)
    (hprefix : (h2PrefixFromFault P).2 = (h2PrefixFromFault G).2)
    (hfinal : record (h2FinalRun P) = record (h2FinalRun G)) : P = G := by
  have hD0 : faultData l G = faultData l P := by
    exact congrArg (rowData l) hmask.symm
  have hD1 : endpointData l G = endpointData l P := by
    exact congrArg (fun E : Finset (Row l) => rowData l (E ∪ endpointRows l)) hmask.symm
  have hVP : Valid (faultData l P) (rawSlotMatching l P) := faultData_valid P S X
  have hVG : Valid (faultData l P) (rawSlotMatching l G) := by
    rw [← hD0]
    exact faultData_valid G S Y
  have hanchor : ∀z ∈ anchors (faultData l P),
      (rawSlotMatching l P).val z = (rawSlotMatching l G).val z := by
    intro z hz
    have he := hz
    simp only [anchors,Finset.mem_filter,Finset.mem_univ,true_and] at he
    exact hfault z he
  have hword0 :
      (anchoredState (faultData l P) (rawSlotMatching l P)).2 =
        (anchoredState (faultData l P) (rawSlotMatching l G)).2 := by
    simpa only [faultClosureWord,hD0] using hword
  have hstart0 := anchoredState_recovery (faultData l P)
    (rawSlotMatching l P) (rawSlotMatching l G) hVP hVG hanchor hword0
  have hstart : faultStart P = faultStart G := by
    change (anchoredState (faultData l P) (rawSlotMatching l P)).1 =
      (anchoredState (faultData l G) (rawSlotMatching l G)).1
    rw [hD0]
    exact hstart0.1
  have hknownStart : ∀z ∈ faultStart P, P.val z = G.val z := hstart0.2
  have hAG0 : anchoredRowDomain (faultData l P) (rawSlotMatching l G) ⊆ faultStart P := by
    rw [hstart,← hD0]
    exact Finset.subset_of_eq (faultStart_domain G).symm
  have hKG0 : MateClosed (rawSlotMatching l G) (faultStart P) := by
    rw [hstart]
    exact faultStart_mateClosed G
  have hPT : ∀z : Slot l,
      (rawSlotMatching l P).val z ≠ (angularMatching l).val z :=
    raw_ne_angular l X.samples X.gram X.root P X.preserving X.gram_distinct
  have hGT : ∀z : Slot l,
      (rawSlotMatching l G).val z ≠ (angularMatching l).val z :=
    raw_ne_angular l Y.samples Y.gram Y.root G Y.preserving Y.gram_distinct
  have hH := endpointAnchorEncode_mates_eq P G S X Y t hPt hGt hseed
  have hprefix0 :
      (h2RowPrefix l (faultRows l P) (Fintype.card (Slot l)) P (faultStart P)
        (Finset.subset_of_eq (faultStart_domain P).symm)).2 =
      (h2RowPrefix l (faultRows l P) (Fintype.card (Slot l)) G (faultStart P) hAG0).2 := by
    simpa only [h2PrefixFromFault,← hmask,← hstart] using hprefix
  have hmiddle := h2RowPrefix_recovery (faultRows l P) (Fintype.card (Slot l))
    P G hVP hVG hPT hGT
    (rowData_supported P (faultRows l P) hrowsP)
    (rowData_supported G (faultRows l P) hrowsG) hH (faultStart P)
    (Finset.subset_of_eq (faultStart_domain P).symm) hAG0
    (faultStart_mateClosed P) hKG0 hknownStart hprefix0
  have hready : (h2PrefixFromFault P).1 = (h2PrefixFromFault G).1 := by
    simpa only [h2PrefixFromFault,← hmask,← hstart] using hmiddle.1
  have hknownReady : ∀z ∈ (h2PrefixFromFault P).1, P.val z = G.val z := hmiddle.2
  have hAG1 : anchoredRowDomain (endpointData l P) (rawSlotMatching l G) ⊆
      (h2PrefixFromFault P).1 := by
    rw [hready,← hD1]
    exact h2PrefixFromFault_domain G
  have hKG1 : MateClosed (rawSlotMatching l G) (h2PrefixFromFault P).1 := by
    rw [hready]
    exact h2PrefixFromFault_mateClosed G
  have hVG1 : Valid (endpointData l P) (rawSlotMatching l G) := by
    rw [← hD1]
    exact endpointData_valid G S Y
  have hfinal0 :
      record (encode (endpointData l P) (endpointData_covered P) (Fintype.card (Slot l))
        (rawSlotMatching l P) (h2PrefixFromFault P).1 (h2PrefixFromFault_anchors P)
        (h2PrefixFromFault_domain P) (h2PrefixFromFault_mateClosed P)) =
      record (encode (endpointData l P) (endpointData_covered P) (Fintype.card (Slot l))
        (rawSlotMatching l G) (h2PrefixFromFault P).1 (h2PrefixFromFault_anchors P)
        hAG1 hKG1) := by
    simpa only [h2FinalRun,hD1,← hready] using hfinal
  have hraw := encode_recovery (endpointData l P) (endpointData_covered P)
    (Fintype.card (Slot l)) (rawSlotMatching l P) (rawSlotMatching l G)
    (endpointData_valid P S X) hVG1 hPT hGT
    (rowData_supported P (faultRows l P ∪ endpointRows l) hrowsP)
    (rowData_supported G (faultRows l P ∪ endpointRows l) hrowsG)
    (h2PrefixFromFault P).1 (h2PrefixFromFault_anchors P) (h2PrefixFromFault_domain P)
    hAG1 (h2PrefixFromFault_mateClosed P) hKG1 (by omega) hknownReady hfinal0
  apply Subtype.ext
  have hh := congrArg (fun R : Wick.Pairing (id : Slot l → Slot l) => R.val) hraw
  exact hh

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end

/-! ## `unbounded_recovery_record` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MatchingEdges MatchingFiber FiniteIncidence
open MatchingEdges.AlternatingSlots
open Canonical Canonical.QuarticComponent Canonical.WholeComponent
variable {j : ℕ}

/-- Literal return type of the CHECKED WholeComponent.record function.
This abbreviation adds no count/control assertion. -/
abbrev EndpointWholeQueueRecord (l : Fin j → ℕ) :=
  List (ℕ × Fin 2) × (List (Slot l) × (List ℕ × List (Slot l)))

abbrev EndpointFaultSlot (l : Fin j → ℕ) (E : Finset (Row l)) :=
  {z : Slot l // slotRow l z ∈ E}

/-- The dependent mate field contains every original slot of every fault
row, including Gram halves. The H2 seed is a SEPARATE stored field. -/
abbrev EndpointUnboundedRecoveryData (l : Fin j → ℕ) (t : ℕ)
    (E : Finset (Row l)) :=
  EndpointAnchorRecord l t ×
    ((EndpointFaultSlot l E → Slot l) ×
      (List (Slot l) × (List (H2RowPacket l) × EndpointWholeQueueRecord l)))

abbrev EndpointUnboundedRecoveryRecord (l : Fin j → ℕ) (t : ℕ) :=
  ΣE : Finset (Row l), EndpointUnboundedRecoveryData l t E

/-- This padded VIEW is computed from the dependent Sigma record. It is
not stored or charged as additional encoded data. -/
noncomputable def endpointUnboundedRecoveryMateView (l : Fin j → ℕ) (t : ℕ)
    (R : EndpointUnboundedRecoveryRecord l t) (z : Slot l) : Option (Slot l) :=
  if h : slotRow l z ∈ R.1 then some (R.2.2.1 ⟨z,h⟩) else none

/-- Genuine same-layer raw numerical support. The witness is chosen only
to compute the already proved H2 encoder, never counted or stored. -/
abbrev EndpointReducedNumericalFamily (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m t : ℕ) :=
  {P : SchurEndpointRawPairing l //
    Nonempty (NumericSectorLabels P S d m) ∧
      physicalNoSingletonRows l P ∧ endpointPairSlack l P ≤ (t : ℤ)}

/-- Actual original records, with no source-seed recovery premise. -/
noncomputable def endpointUnboundedRecoveryEncode (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m t : ℕ)
    (A : EndpointReducedNumericalFamily l S d m t) :
    EndpointUnboundedRecoveryRecord l t :=
  ⟨faultRows l A.val,
    (endpointAnchorEncode A.val S (Classical.choice A.property.1) t A.property.2.2,
      ((fun z => A.val.val z.val),
        (faultClosureWord A.val,
          ((h2PrefixFromFault A.val).2, record (h2FinalRun A.val)))))⟩

/-- The source record's mask is literally its actual large-PT row image. -/
@[simp] theorem endpointUnboundedRecoveryEncode_mask (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m t : ℕ)
    (A : EndpointReducedNumericalFamily l S d m t) :
    (endpointUnboundedRecoveryEncode l S d m t A).1 = faultRows l A.val := rfl

/-- A true encoded mask membership evaluates the padded view at the
original mate, with no dependent Sigma transport data. -/
theorem endpointUnboundedRecoveryEncode_mateView (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m t : ℕ)
    (A : EndpointReducedNumericalFamily l S d m t) (z : Slot l)
    (hz : slotRow l z ∈ faultRows l A.val) :
    endpointUnboundedRecoveryMateView l t (endpointUnboundedRecoveryEncode l S d m t A) z =
      some (A.val.val z) := by
  dsimp only [endpointUnboundedRecoveryMateView,endpointUnboundedRecoveryEncode]
  split_ifs
  rfl

/-- Exact raw-P injectivity on the real numerical/hrows/slack family.
This does not assert that the unbounded ambient record is a finite type. -/
theorem endpointUnboundedRecoveryEncode_injective (l : Fin j → ℕ)
    (S : Finset (Fin j)) (d m t : ℕ) :
    Function.Injective (endpointUnboundedRecoveryEncode l S d m t) := by
  intro A B h
  have hmask : faultRows l A.val = faultRows l B.val :=
    congrArg (fun R : EndpointUnboundedRecoveryRecord l t => R.1) h
  have hfault : ∀z : Slot l, slotRow l z ∈ faultRows l A.val →
      A.val.val z = B.val.val z := by
    intro z hz
    have hzB : slotRow l z ∈ faultRows l B.val := hmask ▸ hz
    have hv := congrArg (fun R : EndpointUnboundedRecoveryRecord l t =>
      endpointUnboundedRecoveryMateView l t R z) h
    have ha := endpointUnboundedRecoveryEncode_mateView l S d m t A z hz
    have hb := endpointUnboundedRecoveryEncode_mateView l S d m t B z hzB
    exact Option.some.inj (ha.symm.trans (hv.trans hb))
  have hseed :
      endpointAnchorEncode A.val S (Classical.choice A.property.1) t A.property.2.2 =
        endpointAnchorEncode B.val S (Classical.choice B.property.1) t B.property.2.2 :=
    congrArg (fun R : EndpointUnboundedRecoveryRecord l t => R.2.1) h
  have hword : faultClosureWord A.val = faultClosureWord B.val :=
    congrArg (fun R : EndpointUnboundedRecoveryRecord l t => R.2.2.2.1) h
  have hprefix : (h2PrefixFromFault A.val).2 = (h2PrefixFromFault B.val).2 :=
    congrArg (fun R : EndpointUnboundedRecoveryRecord l t => R.2.2.2.2.1) h
  have hfinal : record (h2FinalRun A.val) = record (h2FinalRun B.val) :=
    congrArg (fun R : EndpointUnboundedRecoveryRecord l t => R.2.2.2.2.2) h
  apply Subtype.ext
  exact endpointWholePairing_recovery A.val B.val S
    (Classical.choice A.property.1) (Classical.choice B.property.1)
    A.property.2.1 B.property.2.1 t A.property.2.2 B.property.2.2
    hmask hfault hword hseed hprefix hfinal

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end
