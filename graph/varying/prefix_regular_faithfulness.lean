import graph.varying.prefix
import graph.varying.word
import graph.core.prefix_tree

/-!
# Prefix regular faithfulness

This module collects the following parts, each in its own section:

- `prefix_run_sync`: The actual separated prefix streams reconstruct a varying tree word
- `prefix_word_faithfulness`: Initialized actual prefix streams determine the entire varying tree word
- `prefix_regular_faithfulness`: Actual normalized streams recover the word and every regular mate
-/

/-! ## `prefix_run_sync` -/

section

/-!
# The actual separated prefix streams reconstruct a varying tree word

The induction uses the actual chronological next row and actual atomic
successor. Literal cuts and seed images derive entering targets; tags and
known-clean saturation derive modes. Clean packets use the single
normalized covariance alphabet. Ordinary tree reads occur at computed
addresses, and the source tree determines whether a ternary symbol is
consumed. Both finite row-code streams may carry arbitrary trailing pads.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem selected_prefix_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) (S : Finset (RawRow k))
    (a : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) S = some a) :
    RegularSquare ts p a := by
  have hh := (nextUndecodedRow_spec ts (prefixSourceRows ts D (fun j => ¬FirstBlockStep p j))
    (prefixRank ts D) (prefixDecodedRows ts S) a hn).1
  have ha := ((prefix_candidate_iff ts D (fun j => ¬FirstBlockStep p j) S a).mp hh).2.1
  exact (square_not_mem_mateVertexCuts_iff ts W a).mp (by simpa only [hD] using ha)

theorem rawPrefixTreeRun_congr_state {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (Y Z : PrefixRevealState k) (hY : PrefixRevealValid ts d p h W Y)
    (hZ : PrefixRevealValid ts d p h W Z) (heq : Y = Z) :
    rawPrefixTreeRun ts d p h hNo W D hD n Y hY =
      rawPrefixTreeRun ts d p h hNo W D hD n Z hZ := by
  cases heq
  rfl

/-- No common tree word, entering address, successor-state agreement,
mode bit, or hypothetical decoder is assumed. The compared lists are the
four actual separated streams of the actual prefixTreeRun projection. -/
theorem rawPrefixTreeRun_synchronized {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hD : mateVertexCuts ts W = D) (hE : mateVertexCuts us V = E)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hinit : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hseeds : prefixRawSeedImages ts W D = prefixRawSeedImages us V E)
    (n : ℕ) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p hp W X) (hY : PrefixRevealValid us d q hq V X)
    (hsat : KnownCleanSaturated ts d p hp X.knownBlocks (prefixDecodedRows ts X.decodedRows))
    (htat : KnownCleanSaturated us d q hq X.knownBlocks (prefixDecodedRows us X.decodedRows))
    (htrees : knownTrees ts X.knownBlocks = knownTrees us X.knownBlocks)
    (hmates : RawMatesAgree ts us W V X.decodedRows)
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (rawPrefixTreeRun ts d p hp hNo W D hD n X hX).clean =
      (rawPrefixTreeRun us d q hq hNo' V E hE n X hY).clean)
    (hreads : (rawPrefixTreeRun ts d p hp hNo W D hD n X hX).trees =
      (rawPrefixTreeRun us d q hq hNo' V E hE n X hY).trees)
    (hprimary : (rawPrefixTreeRun ts d p hp hNo W D hD n X hX).primary ++ padPW =
      (rawPrefixTreeRun us d q hq hNo' V E hE n X hY).primary ++ padPV)
    (hsecondary : (rawPrefixTreeRun ts d p hp hNo W D hD n X hX).secondary ++ padSW =
      (rawPrefixTreeRun us d q hq hNo' V E hE n X hY).secondary ++ padSV) :
    (rawPrefixTreeRun ts d p hp hNo W D hD n X hX).state =
        (rawPrefixTreeRun us d q hq hNo' V E hE n X hY).state ∧
      knownTrees ts (rawPrefixTreeRun ts d p hp hNo W D hD n X hX).state.knownBlocks =
        knownTrees us (rawPrefixTreeRun us d q hq hNo' V E hE n X hY).state.knownBlocks ∧
      RawMatesAgree ts us W V (rawPrefixTreeRun ts d p hp hNo W D hD n X hX).state.decodedRows := by
  induction n generalizing X padPW padPV padSW padSV with
  | zero =>
    rw [rawPrefixTreeRun_zero,rawPrefixTreeRun_zero]
    exact ⟨rfl,htrees,hmates⟩
  | succ n ih =>
    have hknown : ∀ j ∈ X.knownBlocks, ts j = us j := fun j hj => tree_eq_of_knownTrees htrees j hj
    have hunknown : ∀ j ∉ X.knownBlocks, ¬FirstBlockStep p j →
        (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ X.decodedRows := by
      intro j hj _
      exact hX.unknown_row0_available D hD j hj
    have hstop := nextPrefixRow_none_iff_varying_word ts us D E (fun j => ¬FirstBlockStep p j)
      X.decodedRows X.knownBlocks hknown hcut hunknown
    have htag := nextPrefixRow_eq_of_tag_predicates us E (FirstBlockStep p) (FirstBlockStep q)
      hF X.decodedRows
    cases hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows with
    | none =>
      have hm : nextPrefixRow us E (fun j => ¬FirstBlockStep q j) X.decodedRows = none :=
        htag.symm.trans (hstop.mp hn)
      rw [rawPrefixTreeRun_succ_none ts d p hp hNo W D hD n X hX hn,
        rawPrefixTreeRun_succ_none us d q hq hNo' V E hE n X hY hm]
      exact ⟨rfl,htrees,hmates⟩
    | some a =>
      cases hm : nextPrefixRow us E (fun j => ¬FirstBlockStep q j) X.decodedRows with
      | none =>
        have hh := hstop.mpr (htag.trans hm)
        rw [hn] at hh
        contradiction
      | some b =>
        let s := prefixCanonicalEnter ts D a
        let r := prefixCanonicalEnter us E b
        let e := W.mate (rowFiberSlot ts a s)
        let f := V.mate (rowFiberSlot us b r)
        let Y := prefixRevealAtomicNext ts d p hp W D X a
        let Z := prefixRevealAtomicNext us d q hq V E X b
        have hnewW := prefixRevealAtomicNext_valid ts d p hp W D hD X hX hsat a hn
        have hnewV := prefixRevealAtomicNext_valid us d q hq V E hE X hY htat b hm
        let rW := rawPrefixTreeRun ts d p hp hNo W D hD n Y hnewW.1
        let rV := rawPrefixTreeRun us d q hq hNo' V E hE n Z hnewV.1
        let cW := prefixVisibleEvent ts d p hp hNo W D hD X hX a hn
        let cV := prefixVisibleEvent us d q hq hNo' V E hE X hY b hm
        have hs := nextPrefixRow_mode_synchronized ts us d p q hp hq hNo hNo' W V D E hD hE
          hF hR hinit X hX hY hsat htat htrees hcut hseeds hmates a b hn hm
        obtain ⟨hsource,henter,hmode,hleft⟩ := hs
        have hj : a.1 = b.1 := congrArg Prod.fst hsource
        have hi : e.1.1 = f.1.1 := congrArg Prod.fst henter
        rw [rawPrefixTreeRun_succ_some ts d p hp hNo W D hD n X hX a hn hnewW.1,
          rawPrefixTreeRun_succ_some us d q hq hNo' V E hE n X hY b hm hnewV.1]
          at hclean hreads hprimary hsecondary
        have finish (hc : cW = cV) (hctail : rW.clean = rV.clean) (hrtail : rW.trees = rV.trees)
            (hptail : rW.primary ++ padPW = rV.primary ++ padPV)
            (hstail : rW.secondary ++ padSW = rV.secondary ++ padSV) :
            (rawPrefixTreeRun ts d p hp hNo W D hD (n+1) X hX).state =
                (rawPrefixTreeRun us d q hq hNo' V E hE (n+1) X hY).state ∧
              knownTrees ts (rawPrefixTreeRun ts d p hp hNo W D hD (n+1) X hX).state.knownBlocks =
                knownTrees us (rawPrefixTreeRun us d q hq hNo' V E hE (n+1) X hY).state.knownBlocks ∧
              RawMatesAgree ts us W V
                (rawPrefixTreeRun ts d p hp hNo W D hD (n+1) X hX).state.decodedRows := by
          obtain ⟨hYZ,hnewTrees,hnewMates⟩ := prefixVisibleEvent_step_synchronized ts us d p q hp hq
            hNo hNo' W V D E hD hE hF hR hinit X hX hY hsat htat htrees hcut hseeds hmates a b hn hm hc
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
          have hrunV := rawPrefixTreeRun_congr_state us d q hq hNo' V E hE n Y Z
            hvalidV hnewV.1 hYZ'
          dsimp only [rW,rV] at hctail hrtail hptail hstail
          rw [←hrunV] at hctail hrtail hptail hstail
          have hres := ih Y hnewW.1 hvalidV hnewW.2 hsatV htreesY hnewMates
            padPW padPV padSW padSV hctail hrtail hptail hstail
          rw [rawPrefixTreeRun_succ_some ts d p hp hNo W D hD n X hX a hn hnewW.1,
            rawPrefixTreeRun_succ_some us d q hq hNo' V E hE n X hY b hm hnewV.1]
          simp only [prependVisiblePrefixEvent_state]
          rw [←hrunV]
          exact hres
        by_cases hc : ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) e.1.1 a.1
        · have hd := hmode.mp hc
          have hc0 := hc
          have hd0 := hd
          dsimp only [e,s] at hc0
          simp only [prefixVisibleEvent,dite_eq_left hc0,dite_eq_left hd0,
            prependVisiblePrefixEvent] at hclean hreads hprimary hsecondary
          have hhead := (List.cons.inj hclean).1
          have hvisible : cW = cV := by
            dsimp only [cW,cV,prefixVisibleEvent]
            rw [dite_eq_left hc0,dite_eq_left hd0]
            exact congrArg Sum.inl hhead
          exact finish hvisible (List.cons.inj hclean).2 hreads hprimary hsecondary
        · have hd : ¬ChronologicalCleanBlockMode us q (prefixDecodedRows us X.decodedRows) f.1.1 b.1 :=
            fun hh => hc (hmode.mpr hh)
          have hc0 := hc
          have hd0 := hd
          dsimp only [e,s] at hc0
          dsimp only [f,r] at hd0
          simp only [prefixVisibleEvent,dite_eq_right hc0,dite_eq_right hd0,
            prependVisiblePrefixEvent,List.cons_append] at hclean hreads hprimary hsecondary
          have hlen : (treeRevealBytes ts X.knownBlocks e.1.1 a.1).length =
              (treeRevealBytes us X.knownBlocks f.1.1 b.1).length := by
            rw [treeRevealBytes_length,treeRevealBytes_length,←hi,←hj]
          obtain ⟨hreadHead,hreadTail⟩ := List.append_inj hreads hlen
          change treeRevealBytes ts X.knownBlocks e.1.1 a.1 =
            treeRevealBytes us X.knownBlocks f.1.1 b.1 at hreadHead
          change (mixedRawRowCode ts D hNo W hD a s).1 :: (rW.primary ++ padPW) =
            (mixedRawRowCode us E hNo' V hE b r).1 :: (rV.primary ++ padPV) at hprimary
          change ((mixedRawRowCode ts D hNo W hD a s).2.toList ++ rW.secondary) ++ padSW =
            ((mixedRawRowCode us E hNo' V hE b r).2.toList ++ rV.secondary) ++ padSV at hsecondary
          have hfirst := (List.cons.inj hprimary).1
          have hptail := (List.cons.inj hprimary).2
          have htreeNew : knownTrees ts (X.knownBlocks ∪ newTreeBlocks X.knownBlocks e.1.1 a.1) =
              knownTrees us (X.knownBlocks ∪ newTreeBlocks X.knownBlocks e.1.1 a.1) :=
            treeRevealBytes_faithful ts us X.knownBlocks e.1.1 a.1 htrees
              (by simpa only [←hi,←hj] using hreadHead)
          have haK : a.1 ∈ X.knownBlocks ∪ newTreeBlocks X.knownBlocks e.1.1 a.1 := by
            rw [←prefixRevealedNext_eq_newTreeBlocks]
            simp [prefixRevealedNext]
          have htree : ts a.1 = us b.1 :=
            (tree_eq_of_knownTrees htreeNew a.1 haK).trans (congrArg us hj)
          have hrow : a.2.val = b.2.val := congrArg (fun z : RawSlot k => z.2.1) hsource
          have howner := sourceRowOwnerUncut_varying_word ts us D E a b htree
            ((hcut a.1).trans (congrArg (prefixRawCuts us E) hj)) hrow
          have ha := selected_prefix_regular ts D W hD X.decodedRows a hn
          have hb := selected_prefix_regular us E V hE X.decodedRows b hm
          have hnoneW := mixedActualRowCode_secondary_none_iff ts D hNo W hD a ha s
          have hnoneV := mixedActualRowCode_secondary_none_iff us E hNo' V hE b hb r
          rw [←mixedRawRowCode_eq_of_regular ts D hNo W hD a ha] at hnoneW
          rw [←mixedRawRowCode_eq_of_regular us E hNo' V hE b hb] at hnoneV
          have finish_row (hcode : mixedRawRowCode ts D hNo W hD a s =
                mixedRawRowCode us E hNo' V hE b r)
              (hstail : rW.secondary ++ padSW = rV.secondary ++ padSV) :
              (rawPrefixTreeRun ts d p hp hNo W D hD (n+1) X hX).state =
                  (rawPrefixTreeRun us d q hq hNo' V E hE (n+1) X hY).state ∧
                knownTrees ts (rawPrefixTreeRun ts d p hp hNo W D hD (n+1) X hX).state.knownBlocks =
                  knownTrees us (rawPrefixTreeRun us d q hq hNo' V E hE (n+1) X hY).state.knownBlocks ∧
                RawMatesAgree ts us W V
                  (rawPrefixTreeRun ts d p hp hNo W D hD (n+1) X hX).state.decodedRows := by
            apply finish _ hclean hreadTail hptail hstail
            dsimp only [cW,cV,prefixVisibleEvent]
            rw [dite_eq_right hc0,dite_eq_right hd0]
            exact congrArg Sum.inr (Prod.ext hreadHead hcode)
          by_cases hg : sourceRowOwnerUncut ts D a
          · have hW := hnoneW.mpr hg
            have hV := hnoneV.mpr (howner.mp hg)
            rw [hW,hV] at hsecondary
            simp only [Option.toList_none,List.nil_append] at hsecondary
            exact finish_row (Prod.ext hfirst (hW.trans hV.symm)) hsecondary
          · cases hW : (mixedRawRowCode ts D hNo W hD a s).2 with
            | none => exact False.elim (hg (hnoneW.mp hW))
            | some v =>
              cases hV : (mixedRawRowCode us E hNo' V hE b r).2 with
              | none => exact False.elim (hg (howner.mpr (hnoneV.mp hV)))
              | some w =>
                rw [hW,hV] at hsecondary
                simp only [Option.toList_some,List.cons_append] at hsecondary
                have hcode := Prod.ext hfirst
                  (hW.trans ((congrArg some (List.cons.inj hsecondary).1).trans hV.symm))
                exact finish_row hcode (List.cons.inj hsecondary).2

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_word_faithfulness` -/

section

/-!
# Initialized actual prefix streams determine the entire varying tree word

Initial tree bytes are placed at exceptional block addresses already in
the literal metadata. A common sufficient fuel is derived as the maximum
of the two actual source-support sizes; excess fuel changes no streams.
The actual initialized traversal reveals every block. Thus equal normalized
clean and ordinary tree streams, with padded row-code streams, force the
two original tree words to be equal.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem initial_dictionary_of_bytes {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hinit : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q)
    (hbytes : initialPrefixTreeBytes ts p = initialPrefixTreeBytes us q) :
    knownTrees ts (initialExceptionalTreeBlocks ts p) =
      knownTrees us (initialExceptionalTreeBlocks ts p) := by
  let I := initialExceptionalTreeBlocks ts p
  let L := I.sort (· ≤ ·)
  have hmap : L.map ts = L.map us := by
    simpa only [initialPrefixTreeBytes,←hinit] using hbytes
  have hnone : knownTrees ts (∅ : Finset (Fin k)) = knownTrees us ∅ := by
    funext j
    simp only [knownTrees,Finset.notMem_empty,ite_false]
  have hp := readTreeAddresses_actual ts L ∅ []
  have hq := readTreeAddresses_actual us L ∅ []
  rw [hmap,hnone,hq] at hp
  have hh := congrArg Prod.fst (Option.some.inj hp)
  simpa only [L,I,Finset.empty_union,Finset.sort_toFinset] using hh.symm

/-- Extensionality at the output of the actual typed run avoids rewriting
an input row set inside its dependent atomic-state proof. -/
theorem prefixTreeRun_congr_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (K : Finset (Fin k)) (S T : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S) (hT : CleanBlockAtomicState ts d p h W T)
    (heq : S = T) :
    prefixTreeRun ts d p h hNo W D hD n S hS K =
      prefixTreeRun ts d p h hNo W D hD n T hT K := by
  cases heq
  rfl

/-- Sufficient fuel exposes exactly the actual initialized streams,
except that initialization is kept as a separately computed byte prefix. -/
theorem rawPrefixTreeRun_initialized_projection {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (n : ℕ)
    (hfuel : (regularNonfirstRows ts (mateVertexCuts ts W) p).card ≤ n)
    (hX : PrefixRevealValid ts d p h W (initialPrefixRevealState ts p)) :
    let R := rawPrefixTreeRun ts d p h hNo W (mateVertexCuts ts W) rfl n
      (initialPrefixRevealState ts p) hX
    R.state.knownBlocks = Finset.univ ∧
      R.clean = (actualPrefixTreeRun ts d p h hNo W).compact.clean.map normalizeTreeCleanPacket ∧
      initialPrefixTreeBytes ts p ++ R.trees = (actualPrefixTreeRun ts d p h hNo W).trees ∧
      R.primary = (actualPrefixTreeRun ts d p h hNo W).compact.primary ∧
      R.secondary = (actualPrefixTreeRun ts d p h hNo W).compact.secondary := by
  have heq := prefixTreeRun_eq_of_sufficient_fuel ts d p h hNo W (mateVertexCuts ts W) rfl n
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) (initialExceptionalTreeBlocks ts p)
    (by simpa only [Finset.sdiff_empty] using hfuel) (by simp)
  have hS : prefixDecodedRows ts (initialPrefixRevealState ts p).decodedRows = ∅ := by
    simp [initialPrefixRevealState,prefixDecodedRows]
  have hrun0 := prefixTreeRun_congr_rows ts d p h hNo W (mateVertexCuts ts W) rfl n
    (initialExceptionalTreeBlocks ts p) _ ∅ hX.atomic (cleanBlockAtomicState_empty ts d p h W) hS
  dsimp only
  unfold rawPrefixTreeRun
  have hK : (initialPrefixRevealState ts p).knownBlocks = initialExceptionalTreeBlocks ts p := rfl
  rw [hK,hrun0]
  change (rawPrefixRunResult ts d p h W
    (prefixTreeRun ts d p h hNo W (mateVertexCuts ts W) rfl n ∅
      (cleanBlockAtomicState_empty ts d p h W) (initialExceptionalTreeBlocks ts p))).state.knownBlocks = _ ∧ _
  rw [heq]
  exact ⟨actualPrefixTreeRun_all_trees ts d p h hNo W,rfl,rfl,rfl,rfl⟩

/-- This is faithfulness for the four actual emitted streams. Their
primary and secondary symbols may be extended by arbitrary trailing pads.
No tree placement, traversal geometry, or common input word is supplied. -/
theorem actualPrefixTreeRun_determines_tree_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hinit : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q)
    (hcut : ∀ j, prefixRawCuts ts (mateVertexCuts ts W) j =
      prefixRawCuts us (mateVertexCuts us V) j)
    (hseeds : prefixRawSeedImages ts W (mateVertexCuts ts W) =
      prefixRawSeedImages us V (mateVertexCuts us V))
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (actualPrefixTreeRun ts d p hp hNo W).compact.clean.map normalizeTreeCleanPacket =
      (actualPrefixTreeRun us d q hq hNo' V).compact.clean.map normalizeTreeCleanPacket)
    (hreads : (actualPrefixTreeRun ts d p hp hNo W).trees =
      (actualPrefixTreeRun us d q hq hNo' V).trees)
    (hprimary : (actualPrefixTreeRun ts d p hp hNo W).compact.primary ++ padPW =
      (actualPrefixTreeRun us d q hq hNo' V).compact.primary ++ padPV)
    (hsecondary : (actualPrefixTreeRun ts d p hp hNo W).compact.secondary ++ padSW =
      (actualPrefixTreeRun us d q hq hNo' V).compact.secondary ++ padSV) :
    ts = us := by
  let n := max (regularNonfirstRows ts (mateVertexCuts ts W) p).card
    (regularNonfirstRows us (mateVertexCuts us V) q).card
  let X := initialPrefixRevealState ts p
  have hXY : X = initialPrefixRevealState us q := by
    unfold X initialPrefixRevealState
    rw [hinit]
  have hX := initialPrefixRevealState_valid ts d p hp W
  have hY : PrefixRevealValid us d q hq V X :=
    hXY.symm ▸ initialPrefixRevealState_valid us d q hq V
  have hsat : KnownCleanSaturated ts d p hp X.knownBlocks (prefixDecodedRows ts X.decodedRows) := by
    simpa [X,initialPrefixRevealState,prefixDecodedRows] using
      initialExceptionalTreeBlocks_knownCleanSaturated ts d p hp W
  have htat : KnownCleanSaturated us d q hq X.knownBlocks (prefixDecodedRows us X.decodedRows) := by
    rw [hXY]
    simpa [initialPrefixRevealState,prefixDecodedRows] using
      initialExceptionalTreeBlocks_knownCleanSaturated us d q hq V
  have hmates : RawMatesAgree ts us W V X.decodedRows := by
    intro x y hxy hx
    exact False.elim (Finset.notMem_empty _ hx)
  have hWP := rawPrefixTreeRun_initialized_projection ts d p hp hNo W n (Nat.le_max_left _ _) hX
  have hVP := rawPrefixTreeRun_initialized_projection us d q hq hNo' V n (Nat.le_max_right _ _)
    (initialPrefixRevealState_valid us d q hq V)
  have hVP' : let R := rawPrefixTreeRun us d q hq hNo' V (mateVertexCuts us V) rfl n X hY
      R.state.knownBlocks = Finset.univ ∧
        R.clean = (actualPrefixTreeRun us d q hq hNo' V).compact.clean.map normalizeTreeCleanPacket ∧
        initialPrefixTreeBytes us q ++ R.trees = (actualPrefixTreeRun us d q hq hNo' V).trees ∧
        R.primary = (actualPrefixTreeRun us d q hq hNo' V).compact.primary ∧
        R.secondary = (actualPrefixTreeRun us d q hq hNo' V).compact.secondary := by
    have hrunEq := rawPrefixTreeRun_congr_state us d q hq hNo' V
      (mateVertexCuts us V) rfl n X (initialPrefixRevealState us q) hY
      (initialPrefixRevealState_valid us d q hq V) hXY
    dsimp only
    rw [hrunEq]
    exact hVP
  have hreadAll : initialPrefixTreeBytes ts p ++
        (rawPrefixTreeRun ts d p hp hNo W (mateVertexCuts ts W) rfl n X hX).trees =
      initialPrefixTreeBytes us q ++
        (rawPrefixTreeRun us d q hq hNo' V (mateVertexCuts us V) rfl n X hY).trees :=
    hWP.2.2.1.trans (hreads.trans hVP'.2.2.1.symm)
  have hlen : (initialPrefixTreeBytes ts p).length = (initialPrefixTreeBytes us q).length := by
    simp only [initialPrefixTreeBytes,List.length_map,Finset.length_sort,hinit]
  obtain ⟨hhead,htail⟩ := List.append_inj hreadAll hlen
  have htrees := initial_dictionary_of_bytes ts us p q hinit hhead
  have hres := rawPrefixTreeRun_synchronized ts us d p q hp hq hNo hNo' W V
    (mateVertexCuts ts W) (mateVertexCuts us V) rfl rfl hF hR hinit hcut hseeds n X hX hY
    hsat htat htrees hmates padPW padPV padSW padSV
    (hWP.2.1.trans (hclean.trans hVP'.2.1.symm)) htail
    (by rw [hWP.2.2.2.1,hVP'.2.2.2.1]; exact hprimary)
    (by rw [hWP.2.2.2.2,hVP'.2.2.2.2]; exact hsecondary)
  have hdictionary := hres.2.1
  rw [hWP.1,hVP'.1] at hdictionary
  funext j
  have hh := congrFun hdictionary j
  simpa only [knownTrees,Finset.mem_univ,ite_true,Option.some.injEq] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_regular_faithfulness` -/

section

/-!
# Actual normalized streams recover the word and every regular mate

The actual sufficient-fuel run contains every regular row by pair closure
and source exhaustion. The varying-word stream induction therefore
recovers the actual full mate table on all regular rows. Exceptional mate
metadata is separate; this statement assumes no global decoder.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem initialized_regular_raw_rows_decoded {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (n : ℕ)
    (hfuel : (regularNonfirstRows ts (mateVertexCuts ts W) p).card ≤ n)
    (hX : PrefixRevealValid ts d p h W (initialPrefixRevealState ts p))
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) :
    rawRow b ∈ (rawPrefixTreeRun ts d p h hNo W (mateVertexCuts ts W) rfl n
      (initialPrefixRevealState ts p) hX).state.decodedRows := by
  let D := mateVertexCuts ts W
  let hS := cleanBlockAtomicState_empty ts d p h W
  let R := prefixTreeRun ts d p h hNo W D rfl n ∅ hS (initialExceptionalTreeBlocks ts p)
  have hsource := prefixAtomicRun_exhausts ts d p h hNo W D rfl n ∅ hS
    (by simpa only [Finset.sdiff_empty] using hfuel)
  have hcover : regularRowsOfCut ts D ⊆ R.compact.known := by
    rw [show R.compact = prefixAtomicRun ts d p h hNo W D rfl n ∅ hS from
      prefixTreeRun_compact ts d p h hNo W D rfl n ∅ hS _]
    exact regularRows_subset_pairClosed_of_nonfirst_subset ts D W rfl _
      (prefixAtomicRun ts d p h hNo W D rfl n ∅ hS).atomic.1 hsource
  have hbR : b ∈ R.compact.known := hcover (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(square_not_mem_mateVertexCuts_iff ts W b).mpr hb⟩)
  have hraw : rawRow b ∈ R.compact.known.image rawRow :=
    Finset.mem_image.mpr ⟨b,hbR,rfl⟩
  have hzero : prefixDecodedRows ts (initialPrefixRevealState ts p).decodedRows = ∅ := by
    simp [initialPrefixRevealState,prefixDecodedRows]
  have hrun0 := prefixTreeRun_congr_rows ts d p h hNo W (mateVertexCuts ts W) rfl n
    (initialExceptionalTreeBlocks ts p) _ ∅ hX.atomic hS hzero
  unfold rawPrefixTreeRun
  have hK : (initialPrefixRevealState ts p).knownBlocks = initialExceptionalTreeBlocks ts p := rfl
  rw [hK,hrun0]
  exact hraw

/-- On a now-recovered input word, the normalized actual streams determine
every regular mate. Normalization does not require recovering a second
orientation stream: the actual left entering image supplies its tag. -/
theorem actualPrefixTreeRun_normalized_determines_regular_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hinit : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks ts q)
    (hcut : ∀ j, prefixRawCuts ts (mateVertexCuts ts W) j =
      prefixRawCuts ts (mateVertexCuts ts V) j)
    (hseeds : prefixRawSeedImages ts W (mateVertexCuts ts W) =
      prefixRawSeedImages ts V (mateVertexCuts ts V))
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (actualPrefixTreeRun ts d p hp hNo W).compact.clean.map normalizeTreeCleanPacket =
      (actualPrefixTreeRun ts d q hq hNo' V).compact.clean.map normalizeTreeCleanPacket)
    (hreads : (actualPrefixTreeRun ts d p hp hNo W).trees =
      (actualPrefixTreeRun ts d q hq hNo' V).trees)
    (hprimary : (actualPrefixTreeRun ts d p hp hNo W).compact.primary ++ padPW =
      (actualPrefixTreeRun ts d q hq hNo' V).compact.primary ++ padPV)
    (hsecondary : (actualPrefixTreeRun ts d p hp hNo W).compact.secondary ++ padSW =
      (actualPrefixTreeRun ts d q hq hNo' V).compact.secondary ++ padSV) :
    ∀ (x : FourierSlotOccurrence (Shapes ts)), RegularSquare ts p (slotSquare ts x) →
      W.mate x = V.mate x := by
  let n := max (regularNonfirstRows ts (mateVertexCuts ts W) p).card
    (regularNonfirstRows ts (mateVertexCuts ts V) q).card
  let X := initialPrefixRevealState ts p
  have hXY : X = initialPrefixRevealState ts q := by
    unfold X initialPrefixRevealState
    rw [hinit]
  have hX := initialPrefixRevealState_valid ts d p hp W
  have hY : PrefixRevealValid ts d q hq V X :=
    hXY.symm ▸ initialPrefixRevealState_valid ts d q hq V
  have hsat : KnownCleanSaturated ts d p hp X.knownBlocks (prefixDecodedRows ts X.decodedRows) := by
    simpa [X,initialPrefixRevealState,prefixDecodedRows] using
      initialExceptionalTreeBlocks_knownCleanSaturated ts d p hp W
  have htat : KnownCleanSaturated ts d q hq X.knownBlocks (prefixDecodedRows ts X.decodedRows) := by
    rw [hXY]
    simpa [initialPrefixRevealState,prefixDecodedRows] using
      initialExceptionalTreeBlocks_knownCleanSaturated ts d q hq V
  have hmates : RawMatesAgree ts ts W V X.decodedRows := by
    intro x y hxy hx
    exact False.elim (Finset.notMem_empty _ hx)
  have hWP := rawPrefixTreeRun_initialized_projection ts d p hp hNo W n (Nat.le_max_left _ _) hX
  have hVP := rawPrefixTreeRun_initialized_projection ts d q hq hNo' V n (Nat.le_max_right _ _)
    (initialPrefixRevealState_valid ts d q hq V)
  have hVP' : let R := rawPrefixTreeRun ts d q hq hNo' V (mateVertexCuts ts V) rfl n X hY
      R.state.knownBlocks = Finset.univ ∧
        R.clean = (actualPrefixTreeRun ts d q hq hNo' V).compact.clean.map normalizeTreeCleanPacket ∧
        initialPrefixTreeBytes ts q ++ R.trees = (actualPrefixTreeRun ts d q hq hNo' V).trees ∧
        R.primary = (actualPrefixTreeRun ts d q hq hNo' V).compact.primary ∧
        R.secondary = (actualPrefixTreeRun ts d q hq hNo' V).compact.secondary := by
    have hrunEq := rawPrefixTreeRun_congr_state ts d q hq hNo' V
      (mateVertexCuts ts V) rfl n X (initialPrefixRevealState ts q) hY
      (initialPrefixRevealState_valid ts d q hq V) hXY
    dsimp only
    rw [hrunEq]
    exact hVP
  have hreadAll : initialPrefixTreeBytes ts p ++
        (rawPrefixTreeRun ts d p hp hNo W (mateVertexCuts ts W) rfl n X hX).trees =
      initialPrefixTreeBytes ts q ++
        (rawPrefixTreeRun ts d q hq hNo' V (mateVertexCuts ts V) rfl n X hY).trees :=
    hWP.2.2.1.trans (hreads.trans hVP'.2.2.1.symm)
  have hinitBytes : initialPrefixTreeBytes ts p = initialPrefixTreeBytes ts q := by
    simp only [initialPrefixTreeBytes,hinit]
  rw [hinitBytes] at hreadAll
  have htail := List.append_cancel_left hreadAll
  have hres := rawPrefixTreeRun_synchronized ts ts d p q hp hq hNo hNo' W V
    (mateVertexCuts ts W) (mateVertexCuts ts V) rfl rfl hF hR hinit hcut hseeds n X hX hY
    hsat htat rfl hmates padPW padPV padSW padSV
    (hWP.2.1.trans (hclean.trans hVP'.2.1.symm)) htail
    (by rw [hWP.2.2.2.1,hVP'.2.2.2.1]; exact hprimary)
    (by rw [hWP.2.2.2.2,hVP'.2.2.2.2]; exact hsecondary)
  intro x hx
  apply rawSlot_injective ts
  apply hres.2.2 x x rfl
  exact initialized_regular_raw_rows_decoded ts d p hp hNo W n (Nat.le_max_left _ _) hX
    (slotSquare ts x) hx

/-- The direct decoder output needed for finite core-input injection:
the complete original word and every actual regular-row Wick mate. -/
theorem actualPrefixTreeRun_determines_word_and_regular_mates {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hinit : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q)
    (hcut : ∀ j, prefixRawCuts ts (mateVertexCuts ts W) j =
      prefixRawCuts us (mateVertexCuts us V) j)
    (hseeds : prefixRawSeedImages ts W (mateVertexCuts ts W) =
      prefixRawSeedImages us V (mateVertexCuts us V))
    (padPW padPV : List (Fin 2)) (padSW padSV : List (Fin 3))
    (hclean : (actualPrefixTreeRun ts d p hp hNo W).compact.clean.map normalizeTreeCleanPacket =
      (actualPrefixTreeRun us d q hq hNo' V).compact.clean.map normalizeTreeCleanPacket)
    (hreads : (actualPrefixTreeRun ts d p hp hNo W).trees =
      (actualPrefixTreeRun us d q hq hNo' V).trees)
    (hprimary : (actualPrefixTreeRun ts d p hp hNo W).compact.primary ++ padPW =
      (actualPrefixTreeRun us d q hq hNo' V).compact.primary ++ padPV)
    (hsecondary : (actualPrefixTreeRun ts d p hp hNo W).compact.secondary ++ padSW =
      (actualPrefixTreeRun us d q hq hNo' V).compact.secondary ++ padSV) :
    ts = us ∧ ∀ (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us)),
      rawSlot x = rawSlot y → RegularSquare ts p (slotSquare ts x) →
        rawSlot (W.mate x) = rawSlot (V.mate y) := by
  have hword := actualPrefixTreeRun_determines_tree_word ts us d p q hp hq hNo hNo' W V
    hF hR hinit hcut hseeds padPW padPV padSW padSV hclean hreads hprimary hsecondary
  subst us
  have hm := actualPrefixTreeRun_normalized_determines_regular_mates ts d p q hp hq hNo hNo' W V
    hF hR hinit hcut hseeds padPW padPV padSW padSV hclean hreads hprimary hsecondary
  refine ⟨rfl,?_⟩
  intro x y hxy hx
  have hy : x = y := rawSlot_injective ts hxy
  subst y
  exact congrArg rawSlot (hm x hx)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
