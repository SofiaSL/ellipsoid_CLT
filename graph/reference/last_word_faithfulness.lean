import graph.joint.reference
import graph.universal.metadata_polynomial_bound
import graph.dictionary_exceptional_slot_reader
import graph.reference.direction_context
import graph.reference.last_tree_run
import graph.reference.last
import graph.last.general_run_view
import graph.varying.word_tree_coverage
import graph.varying.prefix_regular_faithfulness

/-!
# Last word faithfulness

This module collects the following parts, each in its own section:

- `joint_bounded_readers`: Finite common row and slot readers for the actual joint packet
- `last_record_from_joint`: The actual finite joint metadata constructs the initialized parser record
- `last_step_sync`: Complete actual visible-step reconstruction for the reference LAST parser
- `last_record_state`: Actual shared reference records persist after reconstructed state updates
- `last_run_sync`: Actual separated-stream faithfulness of the general reference LAST run
- `last_word_faithfulness`: Sufficient actual reference streams recover the whole original tree word
-/

/-! ## `joint_bounded_readers` -/

section

/-! # Finite common row and slot readers for the actual joint packet

Only the universal bounded raw address pools are numbered. The resulting
literal readers are common to every supported tree word with the stated
vertex bound, and no tree data enters their finite cardinalities.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev referenceRowPoolSize (k Dv : ℕ) := Fintype.card (BoundedRawRow k Dv)
abbrev referenceSlotPoolSize (k Dv : ℕ) := Fintype.card (BoundedRawSlot k Dv)

noncomputable def referenceRowReader {k Dv : ℕ} (n : Fin (referenceRowPoolSize k Dv)) : RawRow k :=
  boundedRawRowValue ((Fintype.equivFin (BoundedRawRow k Dv)).symm n)

noncomputable def referenceSlotReader {k Dv : ℕ} (n : Fin (referenceSlotPoolSize k Dv)) : RawSlot k :=
  boundedRawSlotValue ((Fintype.equivFin (BoundedRawSlot k Dv)).symm n)

noncomputable def referenceRowAddress {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (b : SquareOccurrence (Shapes ts)) : Fin (referenceRowPoolSize k Dv) :=
  Fintype.equivFin (BoundedRawRow k Dv) (actualBoundedRawRow ts hsize b)

noncomputable def referenceSlotAddress {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (x : FourierSlotOccurrence (Shapes ts)) : Fin (referenceSlotPoolSize k Dv) :=
  Fintype.equivFin (BoundedRawSlot k Dv) (actualBoundedRawSlot ts hsize x)

@[simp] theorem referenceRowReader_actual {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (b : SquareOccurrence (Shapes ts)) :
    referenceRowReader (referenceRowAddress ts hsize b) = rawRow b := by
  simp only [referenceRowReader,referenceRowAddress,Equiv.symm_apply_apply]
  rfl

@[simp] theorem referenceSlotReader_actual {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (x : FourierSlotOccurrence (Shapes ts)) :
    referenceSlotReader (referenceSlotAddress ts hsize x) = rawSlot x := by
  simp only [referenceSlotReader,referenceSlotAddress,Equiv.symm_apply_apply,actualBoundedRawSlot_value]

theorem referenceRowPoolSize_eq (k Dv : ℕ) : referenceRowPoolSize k Dv = k*Dv := by
  simp only [referenceRowPoolSize,BoundedRawRow,Fintype.card_prod,Fintype.card_fin]

theorem referenceSlotPoolSize_eq (k Dv : ℕ) : referenceSlotPoolSize k Dv = 2*k*Dv^2 := by
  simpa only [referenceSlotPoolSize,Nat.card_eq_fintype_card] using boundedRawSlot_card k Dv

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_record_from_joint` -/

section

/-! # The actual finite joint metadata constructs the initialized parser record

All exceptional and reference mate lookups are recovered from literal finite
packet fields using the already read initial trees. Direction bytes use a
common finite embedding determined by that initial dictionary and raw cut.
The result contains no assumed next image, mode, replay, or faithfulness.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition
open CorePhysical

theorem referenceLastParserRecord_of_joint_sparse_record {k M Nrow R Nslot B : ℕ}
    (ts us ds : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    {X : Finset (SquareOccurrence (Shapes ts))} {Y : Finset (SquareOccurrence (Shapes us))}
    (e : Fin M ≃ X) (f : Fin M ≃ Y)
    (hX : middleOccurrences p.square Sigma.fst = X) (hY : middleOccurrences q.square Sigma.fst = Y)
    (rowAddressP : SquareOccurrence (Shapes ts) → Fin Nrow)
    (rowAddressQ : SquareOccurrence (Shapes us) → Fin Nrow)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (refsP : Fin R ≃ criticalReferenceSlots p) (refsQ : Fin R ≃ criticalReferenceSlots q)
    (slotAddressP : FourierSlotOccurrence (Shapes ts) → Fin Nslot)
    (slotAddressQ : FourierSlotOccurrence (Shapes us) → Fin Nslot)
    (middle : Fin M → RawRow k) (readRow : Fin Nrow → RawRow k)
    (source : Fin R → RawSlot k) (readTarget : Fin Nslot → RawSlot k)
    (he : ∀ i, middle i = rawRow (e i).val) (hf : ∀ i, middle i = rawRow (f i).val)
    (haP : ∀ b, readRow (rowAddressP b) = rawRow b) (haQ : ∀ b, readRow (rowAddressQ b) = rawRow b)
    (hrP : ∀ r, source r = rawSlot (refsP r).val) (hrQ : ∀ r, source r = rawSlot (refsQ r).val)
    (hsP : ∀ x, readTarget (slotAddressP x) = rawSlot x)
    (hsQ : ∀ y, readTarget (slotAddressQ y) = rawSlot y)
    (hdsP : ∀ i ∈ initialReferenceTreeBlocks ts W, ds i = ts i)
    (hdsQ : ∀ i ∈ initialReferenceTreeBlocks us V, ds i = us i)
    (S : Finset (Fin k)) (K : Fin k → Finset (ℕ ⊕ ℕ))
    (hS : ∀ i, MiddleBlockStep p i → i ∈ S)
    (hSIp : S ⊆ initialReferenceTreeBlocks ts W) (hSIq : S ⊆ initialReferenceTreeBlocks us V)
    (hKP : ∀ i, K i = prefixRawCuts ts (referenceVertexCuts ts W) i)
    (hKQ : ∀ i, K i = prefixRawCuts us (referenceVertexCuts us V) i)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hB : dictionaryDirectionCapacity ds S K ≤ B)
    (hrecord : actualJointReferenceSparseRecord ts p e hX rowAddressP W refsP slotAddressP
        (actualFiniteReferenceDirectionCode ts ds S K W (fun i hi => hdsP i (hSIp hi)) hKP B hB) =
      actualJointReferenceSparseRecord us q f hY rowAddressQ V refsQ slotAddressQ
        (actualFiniteReferenceDirectionCode us ds S K V (fun i hi => hdsQ i (hSIq hi)) hKQ B hB)) :
    ReferenceLastParserRecord ts us d p q hp hq W V
      (exceptionalSquareOccurrences p) (exceptionalSquareOccurrences q)
      (initialReferenceRevealState ts W) := by
  let dirP := actualFiniteReferenceDirectionCode ts ds S K W (fun i hi => hdsP i (hSIp hi)) hKP B hB
  let dirQ := actualFiniteReferenceDirectionCode us ds S K V (fun i hi => hdsQ i (hSIq hi)) hKQ B hB
  have hdata := joint_sparse_record_parser_data ts us p q e f hX hY rowAddressP rowAddressQ
    W V refsP refsQ slotAddressP slotAddressQ dirP dirQ middle readRow source readTarget
    he hf haP haQ hrP hrQ hsP hsQ hrecord
  have hinit := hdata.1
  have hpacket := congrArg (fun Z : JointReferenceSparseAlphabet M Nrow R Nslot B => Z.1) hrecord
  have htarget := congrArg (fun Z : JointReferenceSparseAlphabet M Nrow R Nslot B => Z.2.1) hrecord
  have hdir := congrArg (fun Z : JointReferenceSparseAlphabet M Nrow R Nslot B => Z.2.2) hrecord
  dsimp only [actualJointReferenceSparseRecord] at hpacket htarget hdir
  have hEr : (exceptionalSquareOccurrences p).image rawRow =
      (exceptionalSquareOccurrences q).image rawRow := by
    have hh := congrArg (packetRawExceptionalRows middle readRow) hpacket
    rw [packetRawExceptionalRows_actual ts p e hX rowAddressP W middle readRow he haP,
      packetRawExceptionalRows_actual us q f hY rowAddressQ V middle readRow hf haQ] at hh
    exact hh
  have hEin : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q := by
    have hh := congrArg (Finset.image (fun z : RawRow k => z.1)) hEr
    simpa only [Finset.image_image,Function.comp_def,rawRow,initialExceptionalTreeBlocks] using hh
  have hstate : initialReferenceRevealState us V = initialReferenceRevealState ts W := by
    unfold initialReferenceRevealState
    rw [hinit]
  have hslotP := dictionaryLiteralRowSlot_exceptional_spec ts ds W hdsP
  have hslotQ := dictionaryLiteralRowSlot_exceptional_spec us ds V hdsQ
  refine
    { exceptionalLeft := fun b => (regularSquare_iff_not_exceptionalOccurrence ts p b).symm
      exceptionalRight := fun b => (regularSquare_iff_not_exceptionalOccurrence us q b).symm
      middleKnownLeft := fun i hi => middle_block_mem_initialReferenceTreeBlocks ts d hp W i hi
      middleKnownRight := ?_
      lastTags := hR
      directions := tagged_directions_eq_of_finite_reference_code ts us ds S K W V
        (fun i hi => hdsP i (hSIp hi)) (fun i hi => hdsQ i (hSIq hi))
        hKP hKQ hS hF hR B hB hdir
      validLeft := initialReferenceRevealState_valid ts d hp W
      validRight := ?_
      knownTrees := ?_
      rawExceptional := hdata.2.2
      firstTags := hF
      initialExceptional := hEin
      rawCut := hdata.2.1
      initializedLeft := Finset.Subset.rfl
      initializedRight := ?_
      decoded := ?_
      saturatedLeft := ?_
      saturatedRight := ?_
      exceptionalLookupLeft := ?_
      exceptionalLookupRight := ?_
      referenceLookupLeft := ?_
      referenceLookupRight := ?_ }
  · intro i hi
    change i ∈ initialReferenceTreeBlocks ts W
    rw [hinit]
    exact middle_block_mem_initialReferenceTreeBlocks us d hq V i hi
  · rw [←hstate]
    exact initialReferenceRevealState_valid us d hq V
  · intro i hi
    exact (hdsP i hi).symm.trans (hdsQ i (hinit ▸ hi))
  · change initialReferenceTreeBlocks us V ⊆ initialReferenceTreeBlocks ts W
    rw [hinit]
  · intro x y hxy hx
    exact False.elim (Finset.notMem_empty _ hx)
  · simpa [initialReferenceRevealState,prefixDecodedRows] using
      initialReferenceTreeBlocks_knownCleanSaturated ts d hp W
  · simpa [initialReferenceRevealState,prefixDecodedRows,hinit] using
      initialReferenceTreeBlocks_knownCleanSaturated us d hq V
  · intro x y hxy hx
    apply exceptional_raw_mates_eq_of_packet ts us p q e f hX hY rowAddressP rowAddressQ W V
      middle readRow (dictionaryLiteralRowSlot ds) he hf haP haQ hslotP hslotQ hpacket x y hxy
    by_contra hn
    exact hx ((regularSquare_iff_not_exceptionalOccurrence ts p _).mpr hn)
  · intro y x hyx hy
    apply exceptional_raw_mates_eq_of_packet us ts q p f e hY hX rowAddressQ rowAddressP V W
      middle readRow (dictionaryLiteralRowSlot ds) hf he haQ haP hslotQ hslotP hpacket.symm y x hyx
    by_contra hn
    exact hy ((regularSquare_iff_not_exceptionalOccurrence us q _).mpr hn)
  · intro x y hxy hx
    exact reference_raw_mates_eq_of_target_code ts us W V refsP refsQ slotAddressP slotAddressQ
      source readTarget hrP hrQ hsP hsQ htarget x y hxy hx
  · intro y x hyx hy
    exact reference_raw_mates_eq_of_target_code us ts V W refsQ refsP slotAddressQ slotAddressP
      source readTarget hrQ hrP hsQ hsP htarget.symm y x hyx hy

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end

/-! ## `last_step_sync` -/

section

/-! # Complete actual visible-step reconstruction for the reference LAST parser

Shared sparse metadata and current decoded state derive the next source,
entering mate and clean mode before reads. Equal actual visible event bytes
then reconstruct the next state, both tree placements, and all decoded mates.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def referenceLastVisibleEvent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (a : SquareOccurrence (Shapes ts)) (hn : nextLastRow ts p E X.decodedRows = some a) :
    PrefixVisibleEvent :=
  generalLastVisibleEvent ts d p h W (actualReferenceLastRootedCode ts d h W) E X hX a hn

/-- All next addresses, entering images, modes and clean ports are derived
from actual shared records. The event contains no supplied decoder output. -/
theorem referenceLastVisibleEvent_step_synchronized {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k) (H : ReferenceLastParserRecord ts us d p q hp hq W V E F X)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextLastRow ts p E X.decodedRows = some a)
    (hm : nextLastRow us q F X.decodedRows = some b)
    (hbytes : referenceLastVisibleEvent ts d p hp W E X H.validLeft a hn =
      referenceLastVisibleEvent us d q hq V F X H.validRight b hm) :
    lastRevealAtomicNext ts d p hp W E X a = lastRevealAtomicNext us d q hq V F X b ∧
      knownTrees ts (lastRevealAtomicNext ts d p hp W E X a).knownBlocks =
        knownTrees us (lastRevealAtomicNext us d q hq V F X b).knownBlocks ∧
      RawMatesAgree ts us W V (lastRevealAtomicNext ts d p hp W E X a).decodedRows := by
  let S := prefixDecodedRows ts X.decodedRows
  let T := prefixDecodedRows us X.decodedRows
  let s := C0canonicalEnter ts E a
  let r := C0canonicalEnter us F b
  let e := W.mate (rowFiberSlot ts a s)
  let f := V.mate (rowFiberSlot us b r)
  have hsync := reference_nextLastRow_mode_synchronized ts us d p q hp hq W V E F X H a b hn hm
  obtain ⟨hsource,henter,hmode,hleft⟩ := hsync
  have hj : a.1 = b.1 := congrArg Prod.fst hsource
  have hi : e.1.1 = f.1.1 := congrArg Prod.fst henter
  have hK : prefixRevealedNext X.knownBlocks e.1.1 a.1 =
      prefixRevealedNext X.knownBlocks f.1.1 b.1 := by rw [hi,hj]
  have hrawS : S.image rawRow = X.decodedRows := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hc).2
    · intro z hz
      obtain ⟨c,hc⟩ := H.validLeft.rowsValid z hz
      exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.symm ▸ hz⟩,hc⟩
  have hrawT : T.image rawRow = X.decodedRows := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hc).2
    · intro z hz
      obtain ⟨c,hc⟩ := H.validRight.rowsValid z hz
      exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.symm ▸ hz⟩,hc⟩
  by_cases hc : ChronologicalCleanBlockMode ts p S e.1.1 a.1
  · have hd : ChronologicalCleanBlockMode us q T f.1.1 b.1 := hmode.mp hc
    have hc0 := hc
    have hd0 := hd
    dsimp only [S,s,e] at hc0
    dsimp only [T,r,f] at hd0
    have hs := last_online_clean_source_receiver ts d p hp W E S H.validLeft.atomic a s hn e rfl hc
    have ht := last_online_clean_source_receiver us d q hq V F T H.validRight.atomic b r hm f rfl hd
    have hpbytes : normalizeTreeCleanPacket (actualCleanTreePacket ts d p hp W e.1.1 a.1 hs.1 hs.2) =
        normalizeTreeCleanPacket (actualCleanTreePacket us d q hq V f.1.1 b.1 ht.1 ht.2) := by
      have hh := hbytes
      simp only [referenceLastVisibleEvent,generalLastVisibleEvent,dite_eq_left hc0,dite_eq_left hd0] at hh
      exact Sum.inl.inj hh
    let sr : CleanBlockSlots (Shapes ts a.1) := ⟨a.2,⟨s.1,s.2⟩⟩
    let rr : CleanBlockSlots (Shapes us b.1) := ⟨b.2,⟨r.1,r.2⟩⟩
    have hf := normalized_clean_faithful_at_addresses ts us d p q hp hq W V
      e.1.1 a.1 f.1.1 b.1 hi hj hs.1 ht.1 hs.2 ht.2 sr rr (hleft hc).1 (hleft hc).2
      henter hpbytes
    have hgraph := hf.2
    have hrows := rawCleanPairRows_eq_of_rawMateGraph_eq ts us W V e.1.1 a.1
      (by simpa only [←hi,←hj] using hgraph)
    have hstep : (lastRevealAtomicNext ts d p hp W E X a).decodedRows =
        X.decodedRows ∪ rawCleanPairRows ts e.1.1 a.1 := by
      change (chronologicalOnlineAtomicStep ts d p hp W S a s).image rawRow = _
      unfold chronologicalOnlineAtomicStep
      change (if ChronologicalCleanBlockMode ts p S e.1.1 a.1 then
        advanceCleanBlock ts d p hp S e.1.1 else advancePair ts W S a).image rawRow = _
      rw [ite_eq_left hc]
      simp only [advanceCleanBlock,hs.2,Finset.image_union,hrawS,rawCleanPairRows]
    have htstep : (lastRevealAtomicNext us d q hq V F X b).decodedRows =
        X.decodedRows ∪ rawCleanPairRows us f.1.1 b.1 := by
      change (chronologicalOnlineAtomicStep us d q hq V T b r).image rawRow = _
      unfold chronologicalOnlineAtomicStep
      change (if ChronologicalCleanBlockMode us q T f.1.1 b.1 then
        advanceCleanBlock us d q hq T f.1.1 else advancePair us V T b).image rawRow = _
      rw [ite_eq_left hd]
      simp only [advanceCleanBlock,ht.2,Finset.image_union,hrawT,rawCleanPairRows]
    have hnewrows : (lastRevealAtomicNext ts d p hp W E X a).decodedRows =
        (lastRevealAtomicNext us d q hq V F X b).decodedRows := by
      rw [hstep,htstep,←hi,←hj,hrows]
    have hnewTrees : knownTrees ts (prefixRevealedNext X.knownBlocks e.1.1 a.1) =
        knownTrees us (prefixRevealedNext X.knownBlocks f.1.1 b.1) := by
      have hti : ts e.1.1 = us e.1.1 := hf.1.1.trans (congrArg us hi.symm)
      have htj : ts a.1 = us a.1 := hf.1.2.trans (congrArg us hj.symm)
      rw [←hi,←hj]
      funext z
      by_cases hz : z ∈ X.knownBlocks
      · have hz' : z ∈ prefixRevealedNext X.knownBlocks e.1.1 a.1 := Finset.mem_union_left _ hz
        simpa only [knownTrees,ite_eq_left hz,ite_eq_left hz'] using congrFun H.dictionary_eq z
      · by_cases hzi : z = e.1.1
        · subst z
          simp [knownTrees,prefixRevealedNext,hti]
        · by_cases hzj : z = a.1
          · subst z
            simp [knownTrees,prefixRevealedNext,htj]
          · simp [knownTrees,prefixRevealedNext,hz,hzi,hzj]
    refine ⟨?_,hnewTrees,?_⟩
    · apply revealState_ext
      · exact hK
      · exact hnewrows
    · rw [hstep]
      exact H.decoded.extend_clean_pair e.1.1 a.1 (by simpa only [←hi,←hj] using hgraph)
  · have hd : ¬ChronologicalCleanBlockMode us q T f.1.1 b.1 := fun hh => hc (hmode.mpr hh)
    have hc0 := hc
    have hd0 := hd
    dsimp only [S,s,e] at hc0
    dsimp only [T,r,f] at hd0
    have hordinary : (treeRevealBytes ts X.knownBlocks e.1.1 a.1,actualReferenceLastRootedCode ts d hp W a s) =
        (treeRevealBytes us X.knownBlocks f.1.1 b.1,actualReferenceLastRootedCode us d hq V b r) := by
      have hh := hbytes
      simp only [referenceLastVisibleEvent,generalLastVisibleEvent,dite_eq_right hc0,dite_eq_right hd0] at hh
      exact Sum.inr.inj hh
    have hread := ordinary_reference_last_read_synchronized ts us d hp hq W V E F X
      H.dictionary_eq H.rawCut H.decoded a b hn hm hsource henter
      (by simpa only [←hi,←hj] using congrArg Prod.fst hordinary) (congrArg Prod.snd hordinary)
    have hstep : (lastRevealAtomicNext ts d p hp W E X a).decodedRows =
        insert (rawRow a) (insert (rawRow (squareMate ts W a)) X.decodedRows) := by
      change (chronologicalOnlineAtomicStep ts d p hp W S a s).image rawRow = _
      unfold chronologicalOnlineAtomicStep
      change (if ChronologicalCleanBlockMode ts p S e.1.1 a.1 then
        advanceCleanBlock ts d p hp S e.1.1 else advancePair ts W S a).image rawRow = _
      rw [ite_eq_right hc]
      simp only [advancePair,Finset.image_insert,hrawS]
    have htstep : (lastRevealAtomicNext us d q hq V F X b).decodedRows =
        insert (rawRow b) (insert (rawRow (squareMate us V b)) X.decodedRows) := by
      change (chronologicalOnlineAtomicStep us d q hq V T b r).image rawRow = _
      unfold chronologicalOnlineAtomicStep
      change (if ChronologicalCleanBlockMode us q T f.1.1 b.1 then
        advanceCleanBlock us d q hq T f.1.1 else advancePair us V T b).image rawRow = _
      rw [ite_eq_right hd]
      simp only [advancePair,Finset.image_insert,hrawT]
    refine ⟨?_,hread.2.2.2.1,?_⟩
    · apply revealState_ext
      · exact hK
      · rw [hstep,htstep,hread.1,hread.2.1]
    · rw [hstep]
      exact hread.2.2.2.2

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_record_state` -/

section

/-! # Actual shared reference records persist after reconstructed state updates -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem ReferenceLastParserRecord.extend_state {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    {hp : overlapMoment d p ≠ 0} {hq : overlapMoment d q ≠ 0}
    {W : OverlapWickWitness p} {V : OverlapWickWitness q}
    {E : Finset (SquareOccurrence (Shapes ts))} {F : Finset (SquareOccurrence (Shapes us))}
    {X : PrefixRevealState k} (H : ReferenceLastParserRecord ts us d p q hp hq W V E F X)
    (Y : PrefixRevealState k) (hK : X.knownBlocks ⊆ Y.knownBlocks)
    (hYp : PrefixRevealValid ts d p hp W Y) (hYq : PrefixRevealValid us d q hq V Y)
    (hSatp : KnownCleanSaturated ts d p hp Y.knownBlocks (prefixDecodedRows ts Y.decodedRows))
    (hSatq : KnownCleanSaturated us d q hq Y.knownBlocks (prefixDecodedRows us Y.decodedRows))
    (hTrees : knownTrees ts Y.knownBlocks = knownTrees us Y.knownBlocks)
    (hDecoded : RawMatesAgree ts us W V Y.decodedRows) :
    ReferenceLastParserRecord ts us d p q hp hq W V E F Y := by
  refine {
    exceptionalLeft := H.exceptionalLeft
    exceptionalRight := H.exceptionalRight
    middleKnownLeft := fun i hi => hK (H.middleKnownLeft i hi)
    middleKnownRight := fun i hi => hK (H.middleKnownRight i hi)
    lastTags := H.lastTags
    directions := H.directions
    validLeft := hYp
    validRight := hYq
    knownTrees := ?_
    rawExceptional := H.rawExceptional
    firstTags := H.firstTags
    initialExceptional := H.initialExceptional
    rawCut := H.rawCut
    initializedLeft := H.initializedLeft.trans hK
    initializedRight := H.initializedRight.trans hK
    decoded := hDecoded
    saturatedLeft := hSatp
    saturatedRight := hSatq
    exceptionalLookupLeft := H.exceptionalLookupLeft
    exceptionalLookupRight := H.exceptionalLookupRight
    referenceLookupLeft := H.referenceLookupLeft
    referenceLookupRight := H.referenceLookupRight }
  intro i hi
  have hh := congrFun hTrees i
  simpa only [knownTrees,ite_eq_left hi,Option.some.injEq] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_run_sync` -/

section

/-! # Actual separated-stream faithfulness of the general reference LAST run

The actual selector and shared sparse records derive next images and modes.
Ordinary trees are consumed at computed addresses, and the recovered owner
cut decides ternary consumption. Binary and ternary streams may carry
arbitrary trailing padding; no mode or read-position stream is supplied.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def rawReferenceLastTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X) : RawPrefixRunResult k :=
  rawGeneralLastTreeRun ts d p h W (actualReferenceLastRootedCode ts d h W) E n X hX

private theorem selected_reference_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (E : Finset (SquareOccurrence (Shapes ts))) (S : Finset (RawRow k))
    (a : SquareOccurrence (Shapes ts)) (hn : nextLastRow ts p E S = some a) :
    RegularSquare ts p a ∧ squareLast p a = a.1 := by
  exact (mem_regularLastRows ts p a).mp (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts S) a hn).1).1

private theorem reference_actual_secondary_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (a : SquareOccurrence (Shapes ts))
    (ha : RegularSquare ts p a) (hal : squareLast p a = a.1) (s : RowFiber ts a) :
    (actualReferenceLastRootedCode ts d h W a s).2 = none ↔ ReferenceOwnerUncut ts W a := by
  rw [actualReferenceLastRootedCode_eq_of_regular_last ts d h W a ha hal]
  exact ReferenceLastRootedCode_secondary_none_iff ts d h W a ha hal s

theorem rawReferenceLastTreeRun_congr_state {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (Y Z : PrefixRevealState k) (hY : PrefixRevealValid ts d p h W Y)
    (hZ : PrefixRevealValid ts d p h W Z) (heq : Y = Z) :
    rawReferenceLastTreeRun ts d p h W E n Y hY = rawReferenceLastTreeRun ts d p h W E n Z hZ := by
  cases heq
  rfl

@[simp] theorem rawReferenceLastTreeRun_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X) :
    rawReferenceLastTreeRun ts d p h W E 0 X hX = ⟨X,[],[],[],[]⟩ :=
  rawGeneralLastTreeRun_zero ts d p h W _ E X hX

theorem rawReferenceLastTreeRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (hn : nextLastRow ts p E X.decodedRows = none) :
    rawReferenceLastTreeRun ts d p h W E (n+1) X hX = ⟨X,[],[],[],[]⟩ :=
  rawGeneralLastTreeRun_succ_none ts d p h W _ E n X hX hn

theorem rawReferenceLastTreeRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (a : SquareOccurrence (Shapes ts)) (hn : nextLastRow ts p E X.decodedRows = some a)
    (hnext : PrefixRevealValid ts d p h W (lastRevealAtomicNext ts d p h W E X a)) :
    rawReferenceLastTreeRun ts d p h W E (n+1) X hX =
      prependVisiblePrefixEvent (referenceLastVisibleEvent ts d p h W E X hX a hn)
        (rawReferenceLastTreeRun ts d p h W E n (lastRevealAtomicNext ts d p h W E X a) hnext) :=
  rawGeneralLastTreeRun_succ_some ts d p h W _ E n X hX a hn hnext

/-- The actual four separated streams reconstruct the whole finite run,
with arbitrary independent trailing pads on both finite row alphabets. -/
theorem rawReferenceLastTreeRun_synchronized {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (n : ℕ) (X : PrefixRevealState k)
    (H : ReferenceLastParserRecord ts us d p q hp hq W V E F X)
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).clean =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).clean)
    (hreads : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).trees =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).trees)
    (hprimary : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).primary ++ padPW =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).primary ++ padPV)
    (hsecondary : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).secondary ++ padSW =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).secondary ++ padSV) :
    (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).state =
        (rawReferenceLastTreeRun us d q hq V F n X H.validRight).state ∧
      knownTrees ts (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).state.knownBlocks =
        knownTrees us (rawReferenceLastTreeRun us d q hq V F n X H.validRight).state.knownBlocks ∧
      RawMatesAgree ts us W V (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).state.decodedRows := by
  induction n generalizing X padPW padPV padSW padSV with
  | zero =>
    rw [rawReferenceLastTreeRun_zero,rawReferenceLastTreeRun_zero]
    exact ⟨rfl,H.dictionary_eq,H.decoded⟩
  | succ n ih =>
    have hstop := reference_nextLastRow_none_iff_varying_word ts us d p q hp hq W V E F X
      H.toReferenceLastParserPairData
    cases hn : nextLastRow ts p E X.decodedRows with
    | none =>
      have hm : nextLastRow us q F X.decodedRows = none :=
        hstop.mp hn
      rw [rawReferenceLastTreeRun_succ_none ts d p hp W E n X H.validLeft hn,
        rawReferenceLastTreeRun_succ_none us d q hq V F n X H.validRight hm]
      exact ⟨rfl,H.dictionary_eq,H.decoded⟩
    | some a =>
      cases hm : nextLastRow us q F X.decodedRows with
      | none =>
        have hh := hstop.mpr hm
        rw [hn] at hh
        contradiction
      | some b =>
        let s := C0canonicalEnter ts E a
        let r := C0canonicalEnter us F b
        let e := W.mate (rowFiberSlot ts a s)
        let f := V.mate (rowFiberSlot us b r)
        let Y := lastRevealAtomicNext ts d p hp W E X a
        let Z := lastRevealAtomicNext us d q hq V F X b
        have hnewW := lastRevealAtomicNext_valid ts d p hp W E X H.validLeft H.saturatedLeft a hn
        have hnewV := lastRevealAtomicNext_valid us d q hq V F X H.validRight H.saturatedRight b hm
        let rW := rawReferenceLastTreeRun ts d p hp W E n Y hnewW.1
        let rV := rawReferenceLastTreeRun us d q hq V F n Z hnewV.1
        let cW := referenceLastVisibleEvent ts d p hp W E X H.validLeft a hn
        let cV := referenceLastVisibleEvent us d q hq V F X H.validRight b hm
        have hs := reference_nextLastRow_mode_synchronized ts us d p q hp hq W V E F X H a b hn hm
        obtain ⟨hsource,henter,hmode,hleft⟩ := hs
        have hj : a.1 = b.1 := congrArg Prod.fst hsource
        have hi : e.1.1 = f.1.1 := congrArg Prod.fst henter
        rw [rawReferenceLastTreeRun_succ_some ts d p hp W E n X H.validLeft a hn hnewW.1,
          rawReferenceLastTreeRun_succ_some us d q hq V F n X H.validRight b hm hnewV.1]
          at hclean hreads hprimary hsecondary
        have finish (hc : cW = cV) (hctail : rW.clean = rV.clean) (hrtail : rW.trees = rV.trees)
            (hptail : rW.primary ++ padPW = rV.primary ++ padPV)
            (hstail : rW.secondary ++ padSW = rV.secondary ++ padSV) :
            (rawReferenceLastTreeRun ts d p hp W E (n+1) X H.validLeft).state =
                (rawReferenceLastTreeRun us d q hq V F (n+1) X H.validRight).state ∧
              knownTrees ts (rawReferenceLastTreeRun ts d p hp W E (n+1) X H.validLeft).state.knownBlocks =
                knownTrees us (rawReferenceLastTreeRun us d q hq V F (n+1) X H.validRight).state.knownBlocks ∧
              RawMatesAgree ts us W V
                (rawReferenceLastTreeRun ts d p hp W E (n+1) X H.validLeft).state.decodedRows := by
          obtain ⟨hYZ,hnewTrees,hnewMates⟩ := referenceLastVisibleEvent_step_synchronized ts us d p q hp hq
            W V E F X H a b hn hm hc
          have hYZ' : Y = Z := hYZ
          have hvalidV : PrefixRevealValid us d q hq V Y :=
            Eq.mpr (congrArg (PrefixRevealValid us d q hq V) hYZ') hnewV.1
          have hsatV : KnownCleanSaturated us d q hq Y.knownBlocks
              (prefixDecodedRows us Y.decodedRows) :=
            Eq.mpr (congrArg (fun U : PrefixRevealState k =>
              KnownCleanSaturated us d q hq U.knownBlocks (prefixDecodedRows us U.decodedRows))
                hYZ') hnewV.2
          have htreesY : knownTrees ts Y.knownBlocks = knownTrees us Y.knownBlocks := by
            have hh : knownTrees ts Y.knownBlocks = knownTrees us Z.knownBlocks := hnewTrees
            exact hh.trans (congrArg (knownTrees us) (congrArg PrefixRevealState.knownBlocks hYZ'.symm))
          have hrunV := rawReferenceLastTreeRun_congr_state us d q hq V F n Y Z
            hvalidV hnewV.1 hYZ'
          dsimp only [rW,rV] at hctail hrtail hptail hstail
          rw [←hrunV] at hctail hrtail hptail hstail
          have hrecordY := H.extend_state Y (by exact Finset.subset_union_left)
            hnewW.1 hvalidV hnewW.2 hsatV htreesY hnewMates
          have hres := ih Y hrecordY padPW padPV padSW padSV hctail hrtail hptail hstail
          rw [rawReferenceLastTreeRun_succ_some ts d p hp W E n X H.validLeft a hn hnewW.1,
            rawReferenceLastTreeRun_succ_some us d q hq V F n X H.validRight b hm hnewV.1]
          simp only [prependVisiblePrefixEvent_state]
          rw [←hrunV]
          exact hres
        by_cases hc : ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) e.1.1 a.1
        · have hd := hmode.mp hc
          have hc0 := hc
          have hd0 := hd
          dsimp only [e,s] at hc0
          simp only [referenceLastVisibleEvent,generalLastVisibleEvent,dite_eq_left hc0,dite_eq_left hd0,
            prependVisiblePrefixEvent] at hclean hreads hprimary hsecondary
          have hhead := (List.cons.inj hclean).1
          have hvisible : cW = cV := by
            dsimp only [cW,cV,referenceLastVisibleEvent,generalLastVisibleEvent]
            rw [dite_eq_left hc0,dite_eq_left hd0]
            exact congrArg Sum.inl hhead
          exact finish hvisible (List.cons.inj hclean).2 hreads hprimary hsecondary
        · have hd : ¬ChronologicalCleanBlockMode us q (prefixDecodedRows us X.decodedRows) f.1.1 b.1 :=
            fun hh => hc (hmode.mpr hh)
          have hc0 := hc
          have hd0 := hd
          dsimp only [e,s] at hc0
          dsimp only [f,r] at hd0
          simp only [referenceLastVisibleEvent,generalLastVisibleEvent,dite_eq_right hc0,dite_eq_right hd0,
            prependVisiblePrefixEvent,List.cons_append] at hclean hreads hprimary hsecondary
          have hlen : (treeRevealBytes ts X.knownBlocks e.1.1 a.1).length =
              (treeRevealBytes us X.knownBlocks f.1.1 b.1).length := by
            rw [treeRevealBytes_length,treeRevealBytes_length,←hi,←hj]
          obtain ⟨hreadHead,hreadTail⟩ := List.append_inj hreads hlen
          change treeRevealBytes ts X.knownBlocks e.1.1 a.1 =
            treeRevealBytes us X.knownBlocks f.1.1 b.1 at hreadHead
          change (actualReferenceLastRootedCode ts d hp W a s).1 :: (rW.primary ++ padPW) =
            (actualReferenceLastRootedCode us d hq V b r).1 :: (rV.primary ++ padPV) at hprimary
          change ((actualReferenceLastRootedCode ts d hp W a s).2.toList ++ rW.secondary) ++ padSW =
            ((actualReferenceLastRootedCode us d hq V b r).2.toList ++ rV.secondary) ++ padSV at hsecondary
          have hfirst := (List.cons.inj hprimary).1
          have hptail := (List.cons.inj hprimary).2
          have htreeNew : knownTrees ts (X.knownBlocks ∪ newTreeBlocks X.knownBlocks e.1.1 a.1) =
              knownTrees us (X.knownBlocks ∪ newTreeBlocks X.knownBlocks e.1.1 a.1) :=
            treeRevealBytes_faithful ts us X.knownBlocks e.1.1 a.1 H.dictionary_eq
              (by simpa only [←hi,←hj] using hreadHead)
          have haK : a.1 ∈ X.knownBlocks ∪ newTreeBlocks X.knownBlocks e.1.1 a.1 := by
            rw [←prefixRevealedNext_eq_newTreeBlocks]
            simp [prefixRevealedNext]
          have htree : ts a.1 = us b.1 :=
            (tree_eq_of_knownTrees htreeNew a.1 haK).trans (congrArg us hj)
          have hrow : a.2.val = b.2.val := congrArg (fun z : RawSlot k => z.2.1) hsource
          have howner := sourceRowOwnerUncut_varying_word ts us (referenceVertexCuts ts W)
            (referenceVertexCuts us V) a b htree
            ((H.rawCut a.1).trans (congrArg (prefixRawCuts us (referenceVertexCuts us V)) hj)) hrow
          change ReferenceOwnerUncut ts W a ↔ ReferenceOwnerUncut us V b at howner
          have ha := selected_reference_regular ts p E X.decodedRows a hn
          have hb := selected_reference_regular us q F X.decodedRows b hm
          have hnoneW := reference_actual_secondary_none_iff ts d hp W a ha.1 ha.2 s
          have hnoneV := reference_actual_secondary_none_iff us d hq V b hb.1 hb.2 r
          have finish_row (hcode : actualReferenceLastRootedCode ts d hp W a s =
                actualReferenceLastRootedCode us d hq V b r)
              (hstail : rW.secondary ++ padSW = rV.secondary ++ padSV) :
              (rawReferenceLastTreeRun ts d p hp W E (n+1) X H.validLeft).state =
                  (rawReferenceLastTreeRun us d q hq V F (n+1) X H.validRight).state ∧
                knownTrees ts (rawReferenceLastTreeRun ts d p hp W E (n+1) X H.validLeft).state.knownBlocks =
                  knownTrees us (rawReferenceLastTreeRun us d q hq V F (n+1) X H.validRight).state.knownBlocks ∧
                RawMatesAgree ts us W V
                  (rawReferenceLastTreeRun ts d p hp W E (n+1) X H.validLeft).state.decodedRows := by
            apply finish _ hclean hreadTail hptail hstail
            dsimp only [cW,cV,referenceLastVisibleEvent,generalLastVisibleEvent]
            rw [dite_eq_right hc0,dite_eq_right hd0]
            exact congrArg Sum.inr (Prod.ext hreadHead hcode)
          by_cases hg : ReferenceOwnerUncut ts W a
          · have hW := hnoneW.mpr hg
            have hV := hnoneV.mpr (howner.mp hg)
            rw [hW,hV] at hsecondary
            simp only [Option.toList_none,List.nil_append] at hsecondary
            exact finish_row (Prod.ext hfirst (hW.trans hV.symm)) hsecondary
          · cases hW : (actualReferenceLastRootedCode ts d hp W a s).2 with
            | none => exact False.elim (hg (hnoneW.mp hW))
            | some v =>
              cases hV : (actualReferenceLastRootedCode us d hq V b r).2 with
              | none => exact False.elim (hg (howner.mpr (hnoneV.mp hV)))
              | some w =>
                rw [hW,hV] at hsecondary
                simp only [Option.toList_some,List.cons_append] at hsecondary
                have hcode := Prod.ext hfirst
                  (hW.trans ((congrArg some (List.cons.inj hsecondary).1).trans hV.symm))
                exact finish_row hcode (List.cons.inj hsecondary).2

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_word_faithfulness` -/

section

/-! # Sufficient actual reference streams recover the whole original tree word

Every regular LAST source is exhausted, mate closure recovers its FIRST
partner, and exceptional roots were initialized. Thus every final tree is
revealed. Actual stream synchronization identifies the final dictionaries,
so the original varying words coincide without a supplied full-word decoder.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem rawReferenceLastTreeRun_all_trees {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (hfuel : (regularLastRows ts p \ prefixDecodedRows ts X.decodedRows).card ≤ n) :
    (rawReferenceLastTreeRun ts d p h W E n X hX).state.knownBlocks = Finset.univ := by
  let S := prefixDecodedRows ts X.decodedRows
  let code := actualReferenceLastRootedCode ts d h W
  let R := generalLastTreeRun ts d p h W code E n S hX.atomic X.knownBlocks
  have hknown := generalLastTreeRun_known_blocks ts d p h W code E n S hX.atomic
    X.knownBlocks hX.sourceKnown
  have hmono := generalLastTreeRun_knownBlocks_mono ts d p h W code E n S hX.atomic X.knownBlocks
  have hcover : regularLastRows ts p ⊆ R.compact.known := by
    change regularLastRows ts p ⊆
      (generalLastTreeRun ts d p h W code E n S hX.atomic X.knownBlocks).compact.known
    rw [generalLastTreeRun_compact]
    exact generalLastAtomicRun_exhausts ts d p h W code E n S hX.atomic hfuel
  have hregular (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) : b ∈ R.compact.known := by
    by_cases hl : squareLast p b = b.1
    · exact hcover ((mem_regularLastRows ts p b).mpr ⟨hb,hl⟩)
    · have hseed : RegularSquare ts p (slotSquare ts (squareSeed ts b)) := by
        rw [slotSquare_squareSeed]
        exact hb
      have hs : (squareSeed ts b).1.1 = b.1 := congrArg Sigma.fst (slotSquare_squareSeed ts b)
      have hseedNot : squareLast p (slotSquare ts (squareSeed ts b)) ≠ (squareSeed ts b).1.1 := by
        simpa only [slotSquare_squareSeed,hs] using hl
      have hml : squareLast p (squareMate ts W b) = (squareMate ts W b).1 :=
        regular_mate_last_of_not_last ts W (squareSeed ts b) hseed hseedNot
      have hm := hcover ((mem_regularLastRows ts p (squareMate ts W b)).mpr
        ⟨(squareMate_regular_iff ts W b).mpr hb,hml⟩)
      have hback := R.compact.atomic.1 (squareMate ts W b) hm
      simpa only [squareMate_involutive_of_regular ts W b hb] using hback
  change R.knownBlocks = Finset.univ
  apply Finset.eq_univ_of_forall
  intro i
  let b : SquareOccurrence (Shapes ts) := ⟨i,encodedRootRow ts i⟩
  by_cases hb : RegularSquare ts p b
  · exact hknown b (hregular b hb)
  · apply hmono
    apply hX.initialized
    have he : b ∈ exceptionalSquareOccurrences p := by
      exact Classical.not_not.mp (by
        simpa only [regularSquare_iff_not_exceptionalOccurrence ts p b] using hb)
    exact Finset.mem_image.mpr ⟨b,he,rfl⟩

/-- This is varying-word faithfulness of the actual four suffix streams
from an initialized common raw record. Both finite row streams allow pads. -/
theorem rawReferenceLastTreeRun_determines_tree_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (n : ℕ) (X : PrefixRevealState k)
    (H : ReferenceLastParserRecord ts us d p q hp hq W V E F X)
    (hfuelP : (regularLastRows ts p \ prefixDecodedRows ts X.decodedRows).card ≤ n)
    (hfuelQ : (regularLastRows us q \ prefixDecodedRows us X.decodedRows).card ≤ n)
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).clean =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).clean)
    (hreads : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).trees =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).trees)
    (hprimary : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).primary ++ padPW =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).primary ++ padPV)
    (hsecondary : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).secondary ++ padSW =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).secondary ++ padSV) : ts = us := by
  have hs := rawReferenceLastTreeRun_synchronized ts us d p q hp hq W V E F n X H
    padPW padPV padSW padSV hclean hreads hprimary hsecondary
  have hpAll := rawReferenceLastTreeRun_all_trees ts d p hp W E n X H.validLeft hfuelP
  have hqAll := rawReferenceLastTreeRun_all_trees us d q hq V F n X H.validRight hfuelQ
  have hd := hs.2.1
  rw [hpAll,hqAll] at hd
  funext i
  have hh := congrFun hd i
  simpa only [knownTrees,Finset.mem_univ,ite_true,Option.some.injEq] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
