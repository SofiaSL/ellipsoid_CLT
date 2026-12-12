import graph.reference.last_word_faithfulness
import graph.minimal
import graph.last.general

/-!
# Last actual faithfulness

This module collects the following parts, each in its own section:

- `last_pattern_faithfulness`: Actual reference streams recover regular mates and minimal marked patterns
- `last_initialized_projection`: The finite actual reference stream is its common-fuel initialized raw view
- `last_initial_bytes`: Initial reference tree bytes are a computed prefix of ordinary reads
- `last_actual_faithfulness`: Faithfulness of the actual initialized reference streams
-/

/-! ## `last_pattern_faithfulness` -/

section

/-! # Actual reference streams recover regular mates and minimal marked patterns

LAST exhaustion plus atomic inverse closure covers every regular row. The
shared exceptional lookup supplies the remaining mates, and common literal
marks therefore reconstruct the generated minimal overlap and its witness.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open MinimalMarkedWick

theorem rawReferenceLastTreeRun_regular_row_decoded {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (hfuel : (regularLastRows ts p \ prefixDecodedRows ts X.decodedRows).card ≤ n)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) :
    rawRow b ∈ (rawReferenceLastTreeRun ts d p h W E n X hX).state.decodedRows := by
  let S := prefixDecodedRows ts X.decodedRows
  let code := actualReferenceLastRootedCode ts d h W
  let R := generalLastTreeRun ts d p h W code E n S hX.atomic X.knownBlocks
  have hcover : regularLastRows ts p ⊆ R.compact.known := by
    change regularLastRows ts p ⊆
      (generalLastTreeRun ts d p h W code E n S hX.atomic X.knownBlocks).compact.known
    rw [generalLastTreeRun_compact]
    exact generalLastAtomicRun_exhausts ts d p h W code E n S hX.atomic hfuel
  have hm : b ∈ R.compact.known := by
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
      have hp := hcover ((mem_regularLastRows ts p (squareMate ts W b)).mpr
        ⟨(squareMate_regular_iff ts W b).mpr hb,hml⟩)
      have hback := R.compact.atomic.1 (squareMate ts W b) hp
      simpa only [squareMate_involutive_of_regular ts W b hb] using hback
  change rawRow b ∈ R.compact.known.image rawRow
  exact Finset.mem_image.mpr ⟨b,hm,rfl⟩

theorem rawReferenceLastTreeRun_determines_regular_mates {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (n : ℕ) (X : PrefixRevealState k)
    (H : ReferenceLastParserRecord ts us d p q hp hq W V E F X)
    (hfuelP : (regularLastRows ts p \ prefixDecodedRows ts X.decodedRows).card ≤ n)
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).clean =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).clean)
    (hreads : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).trees =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).trees)
    (hprimary : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).primary ++ padPW =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).primary ++ padPV)
    (hsecondary : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).secondary ++ padSW =
      (rawReferenceLastTreeRun us d q hq V F n X H.validRight).secondary ++ padSV) :
    ∀ (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us)),
      rawSlot x = rawSlot y → RegularSquare ts p (slotSquare ts x) →
        rawSlot (W.mate x) = rawSlot (V.mate y) := by
  have hs := rawReferenceLastTreeRun_synchronized ts us d p q hp hq W V E F n X H
    padPW padPV padSW padSV hclean hreads hprimary hsecondary
  intro x y hxy hx
  exact hs.2.2 x y hxy (rawReferenceLastTreeRun_regular_row_decoded ts d p hp W E n X H.validLeft
    hfuelP (slotSquare ts x) hx)

/-- Once the varying word has been recovered, the same actual streams and
literal marks identify the full minimal pattern-Wick input. -/
theorem rawReferenceLastTreeRun_determines_minimal_witness {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E F : Finset (SquareOccurrence (Shapes ts))) (n : ℕ) (X : PrefixRevealState k)
    (H : ReferenceLastParserRecord ts ts d p q hp hq W V E F X)
    (hfuelP : (regularLastRows ts p \ prefixDecodedRows ts X.decodedRows).card ≤ n)
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).clean =
      (rawReferenceLastTreeRun ts d q hq V F n X H.validRight).clean)
    (hreads : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).trees =
      (rawReferenceLastTreeRun ts d q hq V F n X H.validRight).trees)
    (hprimary : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).primary ++ padPW =
      (rawReferenceLastTreeRun ts d q hq V F n X H.validRight).primary ++ padPV)
    (hsecondary : (rawReferenceLastTreeRun ts d p hp W E n X H.validLeft).secondary ++ padSW =
      (rawReferenceLastTreeRun ts d q hq V F n X H.validRight).secondary ++ padSV)
    {C : Type*} {copy : Fin k → C} (marks : WithinCopyCollisionMarks (Shapes ts) copy)
    (hMp : marks.Realized p) (hMq : marks.Realized q)
    (hminp : p = pattern W marks hMp) (hminq : q = pattern V marks hMq) :
    (⟨p,W⟩ : Σ r : TraceOverlapPattern (Shapes ts), OverlapWickWitness r) = ⟨q,V⟩ := by
  have hreg := rawReferenceLastTreeRun_determines_regular_mates ts ts d p q hp hq W V E F n X H
    hfuelP padPW padPV padSW padSV hclean hreads hprimary hsecondary
  have hmate : W.mate = V.mate := by
    apply Equiv.ext
    intro a
    apply rawSlot_injective ts
    by_cases hr : RegularSquare ts p (slotSquare ts a)
    · exact hreg a a rfl hr
    · exact H.exceptionalLookupLeft a a rfl hr
  have hpq : p = q := hminp.trans ((pattern_eq_of_mate_eq W V marks hMp hMq hmate).trans hminq.symm)
  subst q
  have hWV : W = V := OverlapWickWitness.mate_injective hmate
  cases hWV
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_initialized_projection` -/

section

/-! # The finite actual reference stream is its common-fuel initialized raw view

Initial tree bytes are a literal computed prefix. Any sufficient common
fuel produces exactly the actual initialized four streams and final full
dictionary; no fuel field or stopping certificate is stored.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def initialReferenceTreeBytes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : List Quantitative.DerivationTree :=
  ((initialReferenceTreeBlocks ts W).sort (· ≤ ·)).map ts

theorem generalLastTreeRun_congr_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (K : Finset (Fin k)) (S T : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S) (hT : CleanBlockAtomicState ts d p h W T)
    (heq : S = T) :
    generalLastTreeRun ts d p h W rowCode E n S hS K =
      generalLastTreeRun ts d p h W rowCode E n T hT K := by
  cases heq
  rfl

theorem rawReferenceLastTreeRun_initialized_projection {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (n : ℕ) (hfuel : (regularLastRows ts p).card ≤ n)
    (hX : PrefixRevealValid ts d p h W (initialReferenceRevealState ts W)) :
    let R := rawReferenceLastTreeRun ts d p h W (exceptionalSquareOccurrences p) n
      (initialReferenceRevealState ts W) hX
    R.state.knownBlocks = Finset.univ ∧
      R.clean = (actualReferenceLastTreeRun ts d p h W).compact.clean.map normalizeTreeCleanPacket ∧
      initialReferenceTreeBytes ts W ++ R.trees = (actualReferenceLastTreeRun ts d p h W).trees ∧
      R.primary = (actualReferenceLastTreeRun ts d p h W).compact.primary ∧
      R.secondary = (actualReferenceLastTreeRun ts d p h W).compact.secondary := by
  let code := actualReferenceLastRootedCode ts d h W
  let E := exceptionalSquareOccurrences p
  let K := initialReferenceTreeBlocks ts W
  have heq := generalLastTreeRun_eq_of_sufficient_fuel ts d p h W code E n
    (regularLastRows ts p).card ∅ (cleanBlockAtomicState_empty ts d p h W) K
    (by simpa only [Finset.sdiff_empty] using hfuel) (by simp)
  have hS : prefixDecodedRows ts (initialReferenceRevealState ts W).decodedRows = ∅ := by
    simp [initialReferenceRevealState,prefixDecodedRows]
  have hrun0 := generalLastTreeRun_congr_rows ts d p h W code E n K _ ∅ hX.atomic
    (cleanBlockAtomicState_empty ts d p h W) hS
  dsimp only
  unfold rawReferenceLastTreeRun rawGeneralLastTreeRun
  have hK : (initialReferenceRevealState ts W).knownBlocks = K := rfl
  rw [hK,hrun0]
  change (rawPrefixRunResult ts d p h W
    (generalLastTreeRun ts d p h W code E n ∅
      (cleanBlockAtomicState_empty ts d p h W) K)).state.knownBlocks = _ ∧ _
  rw [heq]
  exact ⟨actualReferenceLastTreeRun_all_trees ts d p h W,rfl,rfl,rfl,rfl⟩

/-- Equal literal initial prefixes recover their whole revealed dictionary. -/
theorem reference_initial_dictionary_of_bytes {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hinit : initialReferenceTreeBlocks ts W = initialReferenceTreeBlocks us V)
    (hbytes : initialReferenceTreeBytes ts W = initialReferenceTreeBytes us V) :
    knownTrees ts (initialReferenceTreeBlocks ts W) =
      knownTrees us (initialReferenceTreeBlocks ts W) := by
  let I := initialReferenceTreeBlocks ts W
  let L := I.sort (· ≤ ·)
  have hmap : L.map ts = L.map us := by
    simpa only [initialReferenceTreeBytes,←hinit] using hbytes
  have hnone : knownTrees ts (∅ : Finset (Fin k)) = knownTrees us ∅ := by
    funext i
    simp only [knownTrees,Finset.notMem_empty,ite_false]
  have hp := readTreeAddresses_actual ts L ∅ []
  have hq := readTreeAddresses_actual us L ∅ []
  rw [hmap,hnone,hq] at hp
  have hh := congrArg Prod.fst (Option.some.inj hp)
  simpa only [L,I,Finset.empty_union,Finset.sort_toFinset] using hh.symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_initial_bytes` -/

section

/-! # Initial reference tree bytes are a computed prefix of ordinary reads

The joint sparse record determines the initialized block addresses. The
ordinary stream itself supplies the initial dictionary: no separate tree
word or decoder output is stored as metadata.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem initialReferenceTreeBytes_length {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    (initialReferenceTreeBytes ts W).length = (initialReferenceTreeBlocks ts W).card := by
  simp only [initialReferenceTreeBytes,List.length_map,Finset.length_sort]

theorem actualReferenceLastTreeRun_take_initial {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    (actualReferenceLastTreeRun ts d p h W).trees.take (initialReferenceTreeBlocks ts W).card =
      initialReferenceTreeBytes ts W := by
  change (initialReferenceTreeBytes ts W ++ _).take _ = _
  exact List.take_left' (initialReferenceTreeBytes_length ts W)

theorem initialReferenceTreeBytes_eq_of_actual_ordinary_stream {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hinit : initialReferenceTreeBlocks ts W = initialReferenceTreeBlocks us V)
    (hreads : (actualReferenceLastTreeRun ts d p hp W).trees =
      (actualReferenceLastTreeRun us d q hq V).trees) :
    initialReferenceTreeBytes ts W = initialReferenceTreeBytes us V := by
  have hh := congrArg (fun L : List Quantitative.DerivationTree =>
    L.take (initialReferenceTreeBlocks ts W).card) hreads
  rw [actualReferenceLastTreeRun_take_initial, hinit,actualReferenceLastTreeRun_take_initial] at hh
  exact hh

noncomputable def initialReferenceDictionary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (fallback : Quantitative.DerivationTree) :
    Fin k → Quantitative.DerivationTree :=
  fun i => if i ∈ initialReferenceTreeBlocks ts W then ts i else fallback

theorem initialReferenceDictionary_at_known {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (fallback : Quantitative.DerivationTree)
    (i : Fin k) (hi : i ∈ initialReferenceTreeBlocks ts W) :
    initialReferenceDictionary ts W fallback i = ts i := by
  simp only [initialReferenceDictionary,ite_eq_left hi]

theorem initialReferenceDictionary_eq_of_bytes {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (fallback : Quantitative.DerivationTree)
    (hinit : initialReferenceTreeBlocks ts W = initialReferenceTreeBlocks us V)
    (hbytes : initialReferenceTreeBytes ts W = initialReferenceTreeBytes us V) :
    initialReferenceDictionary ts W fallback = initialReferenceDictionary us V fallback := by
  have hd := reference_initial_dictionary_of_bytes ts us W V hinit hbytes
  funext i
  by_cases hi : i ∈ initialReferenceTreeBlocks ts W
  · have hit : i ∈ initialReferenceTreeBlocks us V := hinit ▸ hi
    have htree := congrFun hd i
    simp only [knownTrees,ite_eq_left hi,Option.some.injEq] at htree
    simp only [initialReferenceDictionary,ite_eq_left hi,ite_eq_left hit,htree]
  · have hit : i ∉ initialReferenceTreeBlocks us V := hinit ▸ hi
    simp only [initialReferenceDictionary,ite_eq_right hi,ite_eq_right hit]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_actual_faithfulness` -/

section

/-! # Faithfulness of the actual initialized reference streams

The stored ordinary list includes its computed initial prefix. Equal actual
lists therefore recover both the starting dictionary and the suffix read
list. Sufficient fuel is chosen internally from the two actual row sets.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

section

theorem actualReferenceLastTreeRun_determines_tree_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hinit : initialReferenceTreeBlocks ts W = initialReferenceTreeBlocks us V)
    (H : ReferenceLastParserRecord ts us d p q hp hq W V
      (exceptionalSquareOccurrences p) (exceptionalSquareOccurrences q)
      (initialReferenceRevealState ts W))
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (actualReferenceLastTreeRun ts d p hp W).compact.clean.map normalizeTreeCleanPacket =
      (actualReferenceLastTreeRun us d q hq V).compact.clean.map normalizeTreeCleanPacket)
    (hreads : (actualReferenceLastTreeRun ts d p hp W).trees =
      (actualReferenceLastTreeRun us d q hq V).trees)
    (hprimary : (actualReferenceLastTreeRun ts d p hp W).compact.primary ++ padPW =
      (actualReferenceLastTreeRun us d q hq V).compact.primary ++ padPV)
    (hsecondary : (actualReferenceLastTreeRun ts d p hp W).compact.secondary ++ padSW =
      (actualReferenceLastTreeRun us d q hq V).compact.secondary ++ padSV) : ts = us := by
  let n := max (regularLastRows ts p).card (regularLastRows us q).card
  have hpn : (regularLastRows ts p).card ≤ n := Nat.le_max_left _ _
  have hqn : (regularLastRows us q).card ≤ n := Nat.le_max_right _ _
  have hs : initialReferenceRevealState us V = initialReferenceRevealState ts W := by
    unfold initialReferenceRevealState
    rw [hinit]
  have hpv := rawReferenceLastTreeRun_initialized_projection ts d p hp W n hpn H.validLeft
  have hqv := rawReferenceLastTreeRun_initialized_projection us d q hq V n hqn
    (initialReferenceRevealState_valid us d hq V)
  have hrunEq := rawReferenceLastTreeRun_congr_state us d q hq V (exceptionalSquareOccurrences q) n
    (initialReferenceRevealState us V) (initialReferenceRevealState ts W)
    (initialReferenceRevealState_valid us d hq V) H.validRight hs
  rw [hrunEq] at hqv
  have hbytes := initialReferenceTreeBytes_eq_of_actual_ordinary_stream ts us d p q hp hq W V hinit hreads
  have hreadSuffix :
      (rawReferenceLastTreeRun ts d p hp W (exceptionalSquareOccurrences p) n
        (initialReferenceRevealState ts W) H.validLeft).trees =
      (rawReferenceLastTreeRun us d q hq V (exceptionalSquareOccurrences q) n
        (initialReferenceRevealState ts W) H.validRight).trees := by
    have hh := hpv.2.2.1.trans (hreads.trans hqv.2.2.1.symm)
    rw [←hbytes] at hh
    exact List.append_cancel_left hh
  apply rawReferenceLastTreeRun_determines_tree_word ts us d p q hp hq W V
    (exceptionalSquareOccurrences p) (exceptionalSquareOccurrences q) n
    (initialReferenceRevealState ts W) H
    ((Finset.card_le_card Finset.sdiff_subset).trans hpn) ((Finset.card_le_card Finset.sdiff_subset).trans hqn)
    padPW padPV padSW padSV
  · exact hpv.2.1.trans (hclean.trans hqv.2.1.symm)
  · exact hreadSuffix
  · simpa only [hpv.2.2.2.1,hqv.2.2.2.1] using hprimary
  · simpa only [hpv.2.2.2.2,hqv.2.2.2.2] using hsecondary

theorem actualReferenceLastTreeRun_determines_regular_mates {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hinit : initialReferenceTreeBlocks ts W = initialReferenceTreeBlocks us V)
    (H : ReferenceLastParserRecord ts us d p q hp hq W V
      (exceptionalSquareOccurrences p) (exceptionalSquareOccurrences q)
      (initialReferenceRevealState ts W))
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (actualReferenceLastTreeRun ts d p hp W).compact.clean.map normalizeTreeCleanPacket =
      (actualReferenceLastTreeRun us d q hq V).compact.clean.map normalizeTreeCleanPacket)
    (hreads : (actualReferenceLastTreeRun ts d p hp W).trees =
      (actualReferenceLastTreeRun us d q hq V).trees)
    (hprimary : (actualReferenceLastTreeRun ts d p hp W).compact.primary ++ padPW =
      (actualReferenceLastTreeRun us d q hq V).compact.primary ++ padPV)
    (hsecondary : (actualReferenceLastTreeRun ts d p hp W).compact.secondary ++ padSW =
      (actualReferenceLastTreeRun us d q hq V).compact.secondary ++ padSV) :
    ∀ (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us)),
      rawSlot x = rawSlot y → RegularSquare ts p (slotSquare ts x) →
        rawSlot (W.mate x) = rawSlot (V.mate y) := by
  let n := max (regularLastRows ts p).card (regularLastRows us q).card
  have hpn : (regularLastRows ts p).card ≤ n := Nat.le_max_left _ _
  have hqn : (regularLastRows us q).card ≤ n := Nat.le_max_right _ _
  have hs : initialReferenceRevealState us V = initialReferenceRevealState ts W := by
    unfold initialReferenceRevealState
    rw [hinit]
  have hpv := rawReferenceLastTreeRun_initialized_projection ts d p hp W n hpn H.validLeft
  have hqv := rawReferenceLastTreeRun_initialized_projection us d q hq V n hqn
    (initialReferenceRevealState_valid us d hq V)
  have hrunEq := rawReferenceLastTreeRun_congr_state us d q hq V (exceptionalSquareOccurrences q) n
    (initialReferenceRevealState us V) (initialReferenceRevealState ts W)
    (initialReferenceRevealState_valid us d hq V) H.validRight hs
  rw [hrunEq] at hqv
  have hbytes := initialReferenceTreeBytes_eq_of_actual_ordinary_stream ts us d p q hp hq W V hinit hreads
  apply rawReferenceLastTreeRun_determines_regular_mates ts us d p q hp hq W V
    (exceptionalSquareOccurrences p) (exceptionalSquareOccurrences q) n
    (initialReferenceRevealState ts W) H ((Finset.card_le_card Finset.sdiff_subset).trans hpn)
    padPW padPV padSW padSV
  · exact hpv.2.1.trans (hclean.trans hqv.2.1.symm)
  · have hh := hpv.2.2.1.trans (hreads.trans hqv.2.2.1.symm)
    rw [←hbytes] at hh
    exact List.append_cancel_left hh
  · simpa only [hpv.2.2.2.1,hqv.2.2.2.1] using hprimary
  · simpa only [hpv.2.2.2.2,hqv.2.2.2.2] using hsecondary

end
end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
