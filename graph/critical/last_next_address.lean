import graph.critical.last_source_candidates

/-! # The actual C0 LAST next address synchronizes across varying words

The hypotheses are shared literal parser metadata and already reconstructed
state. Readiness, stopping, next block, numeric row tie-break and entering
slot are proved. Neither a next-address equality nor faithfulness is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

structure LastParserPairData {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k) : Prop where
  exceptionalLeft : ∀ b, b ∉ E ↔ RegularSquare ts p b
  exceptionalRight : ∀ b, b ∉ F ↔ RegularSquare us q b
  zeroCircleLeft : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0
  zeroCircleRight : ∀ i, MiddleBlockStep q i → (middleCircles q i).card = 0
  lastTags : ∀ i, LastBlockStep p i ↔ LastBlockStep q i
  directions : actualC0rawTaggedDirections ts p E = actualC0rawTaggedDirections us q F
  validLeft : PrefixRevealValid ts d p hp W X
  validRight : PrefixRevealValid us d q hq V X
  knownTrees : ∀ i ∈ X.knownBlocks, ts i = us i
  rawExceptional : ∀ i, C0rawExceptionalRows ts E i = C0rawExceptionalRows us F i

section


theorem nextLastRow_block_eq_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k)
    (H : LastParserPairData ts us d p q hp hq W V E F X)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextLastRow ts p E X.decodedRows = some a)
    (hm : nextLastRow us q F X.decodedRows = some b) : a.1 = b.1 := by
  have hA := nextLastRow_block_min ts p E X.decodedRows a hn
  have hB := nextLastRow_block_min us q F X.decodedRows b hm
  have hready := lastBlockReady_varying_word ts us d p q hp hq W V E F
    H.exceptionalLeft H.exceptionalRight H.zeroCircleLeft H.zeroCircleRight H.lastTags
    H.directions X H.validLeft H.validRight H.knownTrees H.rawExceptional
  have hab := hA.2 b.1 ((hready b.1).mpr hB.1)
  have hba := hB.2 a.1 ((hready a.1).mp hA.1)
  exact Fin.ext (by omega)

/-- Equality of actual raw next slots follows from shared metadata and
already revealed trees, including unknown block row0/left-port visits. -/
theorem nextLastRow_raw_address_eq_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k)
    (H : LastParserPairData ts us d p q hp hq W V E F X)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextLastRow ts p E X.decodedRows = some a)
    (hm : nextLastRow us q F X.decodedRows = some b) :
    rawSlot (rowFiberSlot ts a (C0canonicalEnter ts E a)) =
      rawSlot (rowFiberSlot us b (C0canonicalEnter us F b)) := by
  have hblock := nextLastRow_block_eq_varying_word ts us d p q hp hq W V E F X H a b hn hm
  by_cases hI : a.1 ∈ X.knownBlocks
  · have ht : ts a.1 = us b.1 := (H.knownTrees a.1 hI).trans (congrArg us hblock)
    have hbI : b.1 ∈ X.knownBlocks := hblock ▸ hI
    have htb : ts b.1 = us b.1 := H.knownTrees b.1 hbI
    have ha := (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) a hn).1
    have hb := (nextUndecodedRow_spec us (regularLastRows us q) (C0chronologicalRank us F)
      (prefixDecodedRows us X.decodedRows) b hm).1
    have hsa : a.2.val < (Shapes us a.1).squares := by
      change a.2.val < (Cactus.encode (us a.1)).squares
      rw [← H.knownTrees a.1 hI]
      exact a.2.isLt
    have hsb : b.2.val < (Shapes ts b.1).squares := by
      change b.2.val < (Cactus.encode (ts b.1)).squares
      have hbound := b.2.isLt
      change b.2.val < (Cactus.encode (us b.1)).squares at hbound
      simpa only [htb] using hbound
    let a' : SquareOccurrence (Shapes us) := ⟨a.1,⟨a.2.val,hsa⟩⟩
    let b' : SquareOccurrence (Shapes ts) := ⟨b.1,⟨b.2.val,hsb⟩⟩
    have ha' := (last_candidate_transport ts us d p q hp hq E F H.exceptionalLeft
      H.exceptionalRight H.zeroCircleLeft H.zeroCircleRight H.directions
      X.decodedRows a a' rfl rfl (H.rawExceptional a.1)).mp ha
    have hb' := (last_candidate_transport ts us d p q hp hq E F H.exceptionalLeft
      H.exceptionalRight H.zeroCircleLeft H.zeroCircleRight H.directions
      X.decodedRows b' b rfl rfl (H.rawExceptional b.1)).mpr hb
    have hminA := (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) a hn).2 b' hb'
    have hminB := (nextUndecodedRow_spec us (regularLastRows us q) (C0chronologicalRank us F)
      (prefixDecodedRows us X.decodedRows) b hm).2 a' ha'
    have hArank := C0canonicalLocalRank_varying_word ts us E F a a'
      (H.knownTrees a.1 hI) rfl (H.rawExceptional a.1)
    have hBrank := C0canonicalLocalRank_varying_word ts us E F b' b htb rfl (H.rawExceptional b.1)
    have hleA : C0canonicalLocalRank ts E a ≤ C0canonicalLocalRank ts E b' := by
      unfold C0chronologicalRank at hminA
      change a.1.val * C0rankScale ts E + C0canonicalLocalRank ts E a ≤
        b.1.val * C0rankScale ts E + C0canonicalLocalRank ts E b' at hminA
      rw [hblock] at hminA
      omega
    have hleB : C0canonicalLocalRank us F b ≤ C0canonicalLocalRank us F a' := by
      unfold C0chronologicalRank at hminB
      change b.1.val * C0rankScale us F + C0canonicalLocalRank us F b ≤
        a.1.val * C0rankScale us F + C0canonicalLocalRank us F a' at hminB
      rw [hblock] at hminB
      omega
    have hranks : C0canonicalLocalRank ts E a = C0canonicalLocalRank ts E b' := by omega
    have hraw : a.2.val = b.2.val := by
      rcases a with ⟨i,r⟩
      rcases b with ⟨j,s⟩
      change i = j at hblock
      subst j
      have har := (last_candidate_iff ts p X.decodedRows ⟨i,r⟩).mp ha
      have hbr := (last_candidate_iff ts p X.decodedRows b').mp hb'
      exact congrArg Fin.val (C0canonicalLocalRank_injective_on_retained_block ts E i r b'.2
        ((H.exceptionalLeft _).mpr har.1) ((H.exceptionalLeft _).mpr hbr.1) hranks)
    exact C0canonicalEnter_varying_word ts us E F a b hblock ht hraw
      ((H.rawExceptional a.1).trans (congrArg (C0rawExceptionalRows us F) hblock))
  · have hbI : b.1 ∉ X.knownBlocks := by simpa only [← hblock] using hI
    have haz := next_last_unknown_source_row_zero ts d p hp W X H.validLeft H.zeroCircleLeft
      E H.exceptionalLeft a hn hI
    have hbz := next_last_unknown_source_row_zero us d q hq V X H.validRight H.zeroCircleRight
      F H.exceptionalRight b hm hbI
    have haenter := next_last_unknown_source_enter_left ts d p hp W X H.validLeft H.zeroCircleLeft
      E H.exceptionalLeft a hn hI
    have hbenter := next_last_unknown_source_enter_left us d q hq V X H.validRight H.zeroCircleRight
      F H.exceptionalRight b hm hbI
    have hcircle : (C0canonicalEnter ts E a).1.val = (C0canonicalEnter us F b).1.val := by
      rw [haenter.1,hbenter.1]
      rfl
    exact Prod.ext hblock (Prod.ext (haz.trans hbz.symm)
      (Prod.ext hcircle (haenter.2.trans hbenter.2.symm)))

end

theorem nextLastRow_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (E : Finset (SquareOccurrence (Shapes ts))) (S : Finset (RawRow k)) :
    nextLastRow ts p E S = none ↔ ∀ i, ¬LastBlockReady ts p S i := by
  constructor
  · intro hn i hi
    obtain ⟨r,hr⟩ := hi
    have hh : (regularLastRows ts p \ prefixDecodedRows ts S).Nonempty := ⟨⟨i,r⟩,hr⟩
    unfold nextLastRow nextUndecodedRow at hn
    rw [dite_eq_left hh] at hn
    cases hn
  · intro hn
    have hh : ¬(regularLastRows ts p \ prefixDecodedRows ts S).Nonempty := by
      rintro ⟨⟨i,r⟩,hr⟩
      exact hn i ⟨r,hr⟩
    unfold nextLastRow nextUndecodedRow
    exact dite_eq_right (α := Option (SquareOccurrence (Shapes ts))) hh

/-- No word-dependent stopping index or terminating byte is stored. -/
theorem nextLastRow_none_iff_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k) (H : LastParserPairData ts us d p q hp hq W V E F X) :
    nextLastRow ts p E X.decodedRows = none ↔ nextLastRow us q F X.decodedRows = none := by
  rw [nextLastRow_none_iff,nextLastRow_none_iff]
  have hready := lastBlockReady_varying_word ts us d p q hp hq W V E F
    H.exceptionalLeft H.exceptionalRight H.zeroCircleLeft H.zeroCircleRight H.lastTags
    H.directions X H.validLeft H.validRight H.knownTrees H.rawExceptional
  constructor
  · intro hn i hi
    exact hn i ((hready i).mpr hi)
  · intro hn i hi
    exact hn i ((hready i).mp hi)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
