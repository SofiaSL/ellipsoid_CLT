import graph.core.adaptive_pair_stream
import graph.first.source_mate_direction
import graph.core.chronological_component

/-!
# Chronological global forest

This module collects the following parts, each in its own section:

- `source_support_stream`: Adaptive source streams with partners outside the source support
- `nonfirst_source_stream`: Non-F sources recover all actual regular row pairs
- `chronological_global_forest`: A source-only global chronological retained-row forest
-/

/-! ## `source_support_stream` -/

section

/-!
# Adaptive source streams with partners outside the source support

The source support need not be stable under the actual row mate. A step
marks both complete rows known even when only one is a source row. Fuel
is paid by the decreasing number of undecoded source rows. Pair closure
and the exact two-new-known-rows identity remain valid on the full state.
The existing synchronized transition then recovers all source mates.

These lemmas do not construct chronological source ranks or replace row
codes by whole-clean-block covariance payloads.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The known-row state may contain partners outside `A`. No mate-stability
or containment in `A` is needed for the exact two-new-known-rows identity. -/
theorem adaptivePairRun_unrestricted_state {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts)))
    (hclosed : PairClosed ts W S) :
    S ⊆ (adaptivePairRun ts coord A enter rank W hreg n S).1 ∧
      PairClosed ts W (adaptivePairRun ts coord A enter rank W hreg n S).1 ∧
      (adaptivePairRun ts coord A enter rank W hreg n S).1.card =
        S.card + 2 * (adaptivePairRun ts coord A enter rank W hreg n S).2.length := by
  classical
  induction n generalizing S with
  | zero =>
      simpa only [adaptivePairRun, List.length_nil, Nat.mul_zero, Nat.add_zero] using
        (show S ⊆ S ∧ PairClosed ts W S ∧ S.card = S.card from
          ⟨Finset.Subset.rfl, hclosed, rfl⟩)
  | succ n ih =>
      cases hn : nextUndecodedRow ts A rank S with
      | none =>
          simpa only [adaptivePairRun_succ_none ts coord A enter rank W hreg n S hn,
            List.length_nil, Nat.mul_zero, Nat.add_zero] using
            (show S ⊆ S ∧ PairClosed ts W S ∧ S.card = S.card from
              ⟨Finset.Subset.rfl, hclosed, rfl⟩)
      | some b =>
          obtain ⟨hbA, hbS⟩ := Finset.mem_sdiff.mp
            (nextUndecodedRow_spec ts A rank S b hn).1
          let T := advancePair ts W S b
          have hST : S ⊆ T := by
            intro a ha
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
          have hclT : PairClosed ts W T :=
            advancePair_pairClosed ts W S hclosed b (hreg b hbA)
          have hcardT : T.card = S.card + 2 :=
            advancePair_card ts W S hclosed b (hreg b hbA) hbS
          obtain ⟨hTU, hclU, hcardU⟩ := ih T hclT
          simp only [adaptivePairRun_succ_some ts coord A enter rank W hreg n S b hn,
            List.length_cons]
          refine ⟨hST.trans hTU, hclU, ?_⟩
          change (adaptivePairRun ts coord A enter rank W hreg n T).1.card =
            S.card + 2 * ((adaptivePairRun ts coord A enter rank W hreg n T).2.length + 1)
          omega

/-- Ambient mate-stability bounds the known state without imposing it on
which rows are chosen as sources. -/
theorem adaptivePairRun_subset_ambient {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A B : Finset (SquareOccurrence (Shapes ts))) (hAB : A ⊆ B)
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (hstable : ∀ b ∈ B, squareMate ts W b ∈ B)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts))) (hSB : S ⊆ B) :
    (adaptivePairRun ts coord A enter rank W hreg n S).1 ⊆ B := by
  classical
  induction n generalizing S with
  | zero => exact hSB
  | succ n ih =>
      cases hn : nextUndecodedRow ts A rank S with
      | none =>
          simpa only [adaptivePairRun_succ_none ts coord A enter rank W hreg n S hn] using hSB
      | some b =>
          have hbB := hAB (Finset.mem_sdiff.mp
            (nextUndecodedRow_spec ts A rank S b hn).1).1
          have hTB : advancePair ts W S b ⊆ B := by
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact hbB
            · rcases Finset.mem_insert.mp ha with rfl | ha
              · exact hstable b hbB
              · exact hSB ha
          simpa only [adaptivePairRun_succ_some ts coord A enter rank W hreg n S b hn] using
            ih (advancePair ts W S b) hTB

/-- The full known state, rather than the source support, pays the factor
of two. In particular this applies when non-F sources recover F partners. -/
theorem actualAdaptivePairStream_length_le_ambient_half {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A B : Finset (SquareOccurrence (Shapes ts))) (hAB : A ⊆ B)
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (hstable : ∀ b ∈ B, squareMate ts W b ∈ B) :
    (actualAdaptivePairStream ts coord A enter rank W hreg).length ≤ B.card / 2 := by
  classical
  have hs := adaptivePairRun_unrestricted_state ts coord A enter rank W hreg A.card ∅
    (by intro b hb; cases hb)
  have hB := adaptivePairRun_subset_ambient ts coord A B hAB enter rank W hreg
    hstable A.card ∅ (Finset.empty_subset B)
  have hc := Finset.card_le_card hB
  have hcount := hs.2.2
  simp only [Finset.card_empty, Nat.zero_add] at hcount
  change (adaptivePairRun ts coord A enter rank W hreg A.card ∅).2.length ≤ B.card / 2
  omega

/-- The already proved synchronized transition works on arbitrary source
supports. No target partner is required to be another source row. -/
theorem actualAdaptivePairStream_determines_source_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts)) (A roots : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (hsource : ∀ a ∈ A, a ∉ roots → ∃ b ∈ A, rank b < rank a ∧
      ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
        Adjacent ts (.inl b) (.inr c) ∧ slotNode ts (rowFiberSlot ts a (enter a)) = c)
    {p q : TraceOverlapPattern (Shapes ts)} (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hreg : ∀ b ∈ A, RegularSquare ts p b) (hreg' : ∀ b ∈ A, RegularSquare ts q b)
    (hseeds : ∀ a ∈ A, a ∈ roots →
      W.mate (rowFiberSlot ts a (enter a)) = V.mate (rowFiberSlot ts a (enter a)))
    (hstream : actualAdaptivePairStream ts coord A enter rank W hreg =
      actualAdaptivePairStream ts coord A enter rank V hreg') :
    ∀ b ∈ A, ∀ s : RowFiber ts b,
      W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) := by
  have hexhaust := adaptivePairRun_exhausts_source_support ts coord A enter rank W hreg
    A.card ∅ (by simp)
  have hsyn := adaptivePairRun_synchronized ts coord D A roots enter rank hsource hp hq
    W V hD hD' hreg hreg' hseeds A.card ∅ (by intro b hb; cases hb) hstream
  intro b hb s
  exact hsyn.2 b (hexhaust hb) s

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `nonfirst_source_stream` -/

section

/-!
# Non-F sources recover all actual regular row pairs

The source support consists of the regular rows in non-F blocks. It need
not be mate-stable: an actual source step may mark its opposite F row.
Nevertheless any mate-closed state containing this source support contains
every regular row. An F row has a regular non-F mate, and involutivity
recovers the original row from that mate.

The actual source run therefore finishes at exactly the full regular-row
support and records one code per global regular pair. Synchronized runs
recover every regular-row mate. Source forest geometry remains explicit;
no chronological scheduling or weighted decoder is asserted here.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def regularNonfirstRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) : Finset (SquareOccurrence (Shapes ts)) :=
  (regularRowsOfCut ts D).filter (fun b => ¬FirstBlockStep p b.1)

theorem regularNonfirstRows_subset {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) :
    regularNonfirstRows ts D p ⊆ regularRowsOfCut ts D := by
  intro b hb
  exact (Finset.mem_filter.mp hb).1

/-- The source pattern chooses non-F positions; actual regularity for a
second witness follows from the common literal cut alone. -/
theorem regularNonfirstRows_regular_of_cut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) {q : TraceOverlapPattern (Shapes ts)}
    (V : OverlapWickWitness q) (hD : mateVertexCuts ts V = D) :
    ∀ b ∈ regularNonfirstRows ts D p, RegularSquare ts q b := by
  intro b hb
  exact regularRowsOfCut_regular ts D V hD b (regularNonfirstRows_subset ts D p hb)

/-- Actual F rows need not be selected as sources. Their unique regular
non-F mate already belongs to the known state, whose closure recovers them. -/
theorem regularRows_subset_pairClosed_of_nonfirst_subset {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) (S : Finset (SquareOccurrence (Shapes ts)))
    (hclosed : PairClosed ts W S) (hsource : regularNonfirstRows ts D p ⊆ S) :
    regularRowsOfCut ts D ⊆ S := by
  classical
  intro b hb
  by_cases hF : FirstBlockStep p b.1
  · have hm : squareMate ts W b ∈ regularRowsOfCut ts D :=
      regularRowsOfCut_mate_stable ts D W hD b hb
    have hn := first_source_squareMate_not_first ts W b hF
    have hmA : squareMate ts W b ∈ regularNonfirstRows ts D p :=
      Finset.mem_filter.mpr ⟨hm, hn⟩
    have hback := hclosed (squareMate ts W b) (hsource hmA)
    rw [squareMate_involutive_of_regular ts W b (regularRowsOfCut_regular ts D W hD b hb)]
      at hback
    exact hback
  · exact hsource (Finset.mem_filter.mpr ⟨hb, hF⟩)

/-- The actual non-F source run knows exactly all regular rows at completion,
including partner rows that were never members of its source support. -/
theorem adaptivePairRun_nonfirst_final_eq_regularRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) :
    (adaptivePairRun ts coord (regularNonfirstRows ts D p) enter rank W
      (regularNonfirstRows_regular_of_cut ts D p W hD)
      (regularNonfirstRows ts D p).card ∅).1 = regularRowsOfCut ts D := by
  classical
  let A := regularNonfirstRows ts D p
  have hs := adaptivePairRun_unrestricted_state ts coord A enter rank W
    (regularNonfirstRows_regular_of_cut ts D p W hD) A.card ∅
    (by intro b hb; cases hb)
  have hfull := adaptivePairRun_exhausts_source_support ts coord A enter rank W
    (regularNonfirstRows_regular_of_cut ts D p W hD) A.card ∅ (by simp)
  have hBA := regularRows_subset_pairClosed_of_nonfirst_subset ts D W hD _ hs.2.1 hfull
  have hAB := adaptivePairRun_subset_ambient ts coord A (regularRowsOfCut ts D)
    (regularNonfirstRows_subset ts D p) enter rank W
    (regularNonfirstRows_regular_of_cut ts D p W hD)
    (regularRowsOfCut_mate_stable ts D W hD) A.card ∅ (Finset.empty_subset _)
  exact Finset.Subset.antisymm hAB hBA

/-- Exactly one actual full-star code is read per global regular square
pair. The chosen source support itself is not assumed mate-stable. -/
theorem actualAdaptivePairStream_nonfirst_length_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) :
    (actualAdaptivePairStream ts coord (regularNonfirstRows ts D p) enter rank W
      (regularNonfirstRows_regular_of_cut ts D p W hD)).length =
        (regularRowsOfCut ts D).card / 2 := by
  classical
  have hs := adaptivePairRun_unrestricted_state ts coord (regularNonfirstRows ts D p)
    enter rank W (regularNonfirstRows_regular_of_cut ts D p W hD)
    (regularNonfirstRows ts D p).card ∅ (by intro b hb; cases hb)
  have he := adaptivePairRun_nonfirst_final_eq_regularRows ts coord D enter rank W hD
  have hc := hs.2.2
  rw [he] at hc
  simp only [Finset.card_empty, Nat.zero_add] at hc
  change (adaptivePairRun ts coord (regularNonfirstRows ts D p) enter rank W
    (regularNonfirstRows_regular_of_cut ts D p W hD)
    (regularNonfirstRows ts D p).card ∅).2.length = (regularRowsOfCut ts D).card / 2
  omega

/-- Equal actual streams and source-root images synchronize the full known
state. Its actual final state is all regular rows, so every regular mate is
recovered even though only non-F rows were eligible as source steps. -/
theorem actualAdaptivePairStream_nonfirst_determines_regular_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts)) (roots : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p q : TraceOverlapPattern (Shapes ts)} (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hsource : ∀ a ∈ regularNonfirstRows ts D p, a ∉ roots →
      ∃ b ∈ regularNonfirstRows ts D p, rank b < rank a ∧
        ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
          Adjacent ts (.inl b) (.inr c) ∧ slotNode ts (rowFiberSlot ts a (enter a)) = c)
    (hseeds : ∀ a ∈ regularNonfirstRows ts D p, a ∈ roots →
      W.mate (rowFiberSlot ts a (enter a)) = V.mate (rowFiberSlot ts a (enter a)))
    (hstream :
      actualAdaptivePairStream ts coord (regularNonfirstRows ts D p) enter rank W
          (regularNonfirstRows_regular_of_cut ts D p W hD) =
        actualAdaptivePairStream ts coord (regularNonfirstRows ts D p) enter rank V
          (regularNonfirstRows_regular_of_cut ts D p V hD')) :
    ∀ b : SquareOccurrence (Shapes ts), RegularSquare ts p b → ∀ s : RowFiber ts b,
      W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) := by
  have hsyn := adaptivePairRun_synchronized ts coord D (regularNonfirstRows ts D p)
    roots enter rank hsource hp hq W V hD hD'
    (regularNonfirstRows_regular_of_cut ts D p W hD)
    (regularNonfirstRows_regular_of_cut ts D p V hD') hseeds
    (regularNonfirstRows ts D p).card ∅ (by intro b hb; cases hb) hstream
  have he := adaptivePairRun_nonfirst_final_eq_regularRows ts coord D enter rank W hD
  intro b hb s
  have hbB : b ∈ regularRowsOfCut ts D := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hD]
    exact (square_not_mem_mateVertexCuts_iff ts W b).mpr hb
  have hbfinal : b ∈ (adaptivePairRun ts coord (regularNonfirstRows ts D p) enter rank W
      (regularNonfirstRows_regular_of_cut ts D p W hD)
      (regularNonfirstRows ts D p).card ∅).1 := by
    rw [he]
    exact hbB
  exact hsyn.2 b hbfinal s

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `chronological_global_forest` -/

section

/-!
# A source-only global chronological retained-row forest

Use one common finite scale for every physical component. The resulting
rank prioritizes earlier original blocks even across distinct components.
Least-block roots use one existing physical-component seed each; all other
rows have an actual retained-circle predecessor. Restricting source support
to non-F components introduces no additional roots or cut vertices.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem chronological_component_of_local_row {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D)
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C)
    (ha : a.val = b) : squarePhysicalComponentOf ts D ⟨b,hb⟩ = C := by
  obtain ⟨_,hpath⟩ := a.property
  have hclass : retainedRowClass ts D (physicalComponentRowRoot ts D C) =
      retainedRowClass ts D ⟨a.val,a.property.choose⟩ := Quotient.sound hpath
  have hright : retainedRowClass ts D ⟨a.val,a.property.choose⟩ =
      retainedRowClass ts D ⟨b,hb⟩ := by
    congr 1
    exact Subtype.ext ha
  apply Subtype.ext
  change retainedRowClass ts D ⟨b,hb⟩ = C.val
  exact hright.symm.trans (hclass.symm.trans (physicalComponentRowRoot_class ts D C))

noncomputable def chronologicalLocalRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : ℕ :=
  if hb : (.inl b : Vertex ts) ∉ D then
    chronologicalComponentLocalRank ts D (squarePhysicalComponentOf ts D ⟨b,hb⟩)
      (rowInOwnSourceComponent ts D ⟨b,hb⟩)
  else 0

/-- One common scale, including every component, makes chronology global. -/
noncomputable def chronologicalRankBound {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) : ℕ :=
  ∑ b : SquareOccurrence (Shapes ts), chronologicalLocalRank ts D b

noncomputable def chronologicalRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : ℕ :=
  b.1.val * (chronologicalRankBound ts D + 1) + chronologicalLocalRank ts D b

noncomputable def chronologicalEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : RowFiber ts b :=
  if hb : (.inl b : Vertex ts) ∉ D then
    chronologicalComponentEnter ts D (squarePhysicalComponentOf ts D ⟨b,hb⟩)
      (rowInOwnSourceComponent ts D ⟨b,hb⟩)
  else (rowFiberNumbering ts b).symm 0

theorem chronologicalLocalRank_of_component {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D)
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C)
    (ha : a.val = b) :
    chronologicalLocalRank ts D b = chronologicalComponentLocalRank ts D C a := by
  have hC := chronological_component_of_local_row ts D b hb C a ha
  subst C
  rw [chronologicalLocalRank, dite_eq_left hb]
  congr 1
  exact Subtype.ext ha.symm

/-- Slot equality is stated in the fixed ambient slot type, avoiding any
transport of dependent row fibers when the component representative changes. -/
theorem chronologicalEnter_slot_of_component {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D)
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C)
    (ha : a.val = b) :
    rowFiberSlot ts b (chronologicalEnter ts D b) =
      rowFiberSlot ts a.val (chronologicalComponentEnter ts D C a) := by
  have hC := chronological_component_of_local_row ts D b hb C a ha
  subst C
  let ar := rowInOwnSourceComponent ts D ⟨b,hb⟩
  have har : ar = a := Subtype.ext ha.symm
  have he : chronologicalEnter ts D b =
      chronologicalComponentEnter ts D (squarePhysicalComponentOf ts D ⟨b,hb⟩) ar := by
    unfold chronologicalEnter
    exact dite_eq_left (α := RowFiber ts b) hb
  calc
    _ = rowFiberSlot ts b
        (chronologicalComponentEnter ts D (squarePhysicalComponentOf ts D ⟨b,hb⟩) ar) :=
      congrArg (fun s : RowFiber ts b => rowFiberSlot ts b s) he
    _ = rowFiberSlot ts ar.val
        (chronologicalComponentEnter ts D (squarePhysicalComponentOf ts D ⟨b,hb⟩) ar) := rfl
    _ = _ := congrArg (fun r : SourceComponentRows ts D (squarePhysicalComponentOf ts D ⟨b,hb⟩) =>
      rowFiberSlot ts r.val
        (chronologicalComponentEnter ts D (squarePhysicalComponentOf ts D ⟨b,hb⟩) r)) har

theorem chronologicalLocalRank_le_bound {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (a : SquareOccurrence (Shapes ts)) :
    chronologicalLocalRank ts D a ≤ chronologicalRankBound ts D := by
  exact Finset.single_le_sum (f := chronologicalLocalRank ts D)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

/-- Earlier-block priority holds for rows in DIFFERENT physical components
as well, since the scale is common to the whole original graph list. -/
theorem chronologicalRank_lt_of_block_lt {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (a b : SquareOccurrence (Shapes ts)) (hab : a.1.val < b.1.val) :
    chronologicalRank ts D a < chronologicalRank ts D b := by
  let B := chronologicalRankBound ts D
  have ha : chronologicalLocalRank ts D a ≤ B := chronologicalLocalRank_le_bound ts D a
  have hblocks : a.1.val + 1 ≤ b.1.val := hab
  unfold chronologicalRank
  change a.1.val * (B+1) + chronologicalLocalRank ts D a <
    b.1.val * (B+1) + chronologicalLocalRank ts D b
  calc
    _ ≤ a.1.val * (B+1) + B := Nat.add_le_add_left ha _
    _ < (a.1.val + 1) * (B+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
    _ ≤ b.1.val * (B+1) := Nat.mul_le_mul_right (B+1) hblocks
    _ ≤ _ := Nat.le_add_right _ _

private theorem componentRank_lt_key {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a b : SourceComponentRows ts D C)
    (hab : chronologicalComponentRank ts D C a < chronologicalComponentRank ts D C b) :
    a.val.1.val < b.val.1.val ∨
      (a.val.1 = b.val.1 ∧ chronologicalComponentLocalRank ts D C a <
        chronologicalComponentLocalRank ts D C b) := by
  by_cases hlt : a.val.1.val < b.val.1.val
  · exact Or.inl hlt
  · by_cases he : a.val.1 = b.val.1
    · refine Or.inr ⟨he,?_⟩
      unfold chronologicalComponentRank at hab
      rw [he] at hab
      exact Nat.lt_of_add_lt_add_left hab
    · have hn : a.val.1.val ≠ b.val.1.val := fun hv => he (Fin.ext hv)
      have hback : b.val.1.val < a.val.1.val := by omega
      exact False.elim (lt_asymm hab (chronologicalComponentRank_lt_of_block_lt ts D C b a hback))

/-- Transfer component-local predecessor ordering to the common global
scale. The local ranks are preserved exactly, including at rank zero. -/
theorem chronologicalRank_lt_of_component_rank_lt {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a b : SourceComponentRows ts D C)
    (hab : chronologicalComponentRank ts D C a < chronologicalComponentRank ts D C b) :
    chronologicalRank ts D a.val < chronologicalRank ts D b.val := by
  rcases componentRank_lt_key ts D C a b hab with hblock | ⟨he,hloc⟩
  · exact chronologicalRank_lt_of_block_lt ts D a.val b.val hblock
  · unfold chronologicalRank
    rw [chronologicalLocalRank_of_component ts D a.val a.property.choose C a rfl,
      chronologicalLocalRank_of_component ts D b.val b.property.choose C b rfl, he]
    exact Nat.add_lt_add_left hloc _

/-- A complete source-only chronological forest on all actual regular rows.
The only rows without a lower-rank retained-circle predecessor are the one
least-block root per physical component already recorded in chronologicalRoots. -/
theorem chronological_global_source_geometry {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) :
    ∀ a ∈ regularRowsOfCut ts (mateVertexCuts ts W),
      a ∉ chronologicalRoots ts (mateVertexCuts ts W) →
      ∃ b ∈ regularRowsOfCut ts (mateVertexCuts ts W),
        chronologicalRank ts (mateVertexCuts ts W) b < chronologicalRank ts (mateVertexCuts ts W) a ∧
        ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ mateVertexCuts ts W ∧
          Adjacent ts (.inl b) (.inr c) ∧
          slotNode ts (rowFiberSlot ts a (chronologicalEnter ts (mateVertexCuts ts W) a)) = c := by
  intro a ha hroot
  let D := mateVertexCuts ts W
  have haD : (.inl a : Vertex ts) ∉ D := (Finset.mem_filter.mp ha).2
  let C := squarePhysicalComponentOf ts D ⟨a,haD⟩
  let ar := rowInOwnSourceComponent ts D ⟨a,haD⟩
  have har : ar ≠ chronologicalComponentRoot ts D C := by
    intro he
    apply hroot
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,C,?_⟩
    exact (congrArg Subtype.val he).symm
  obtain ⟨b,hrank,s,hnode,hret⟩ := chronological_component_source_geometry ts hNo W C ar har
  have hbD : (.inl b.val : Vertex ts) ∉ D := b.property.choose
  have hglobal : chronologicalRank ts D b.val < chronologicalRank ts D a :=
    chronologicalRank_lt_of_component_rank_lt ts D C b ar hrank
  have hslot := chronologicalEnter_slot_of_component ts D a haD C ar rfl
  have haNode := congrArg (slotNode ts) hslot
  have hadj := slot_endpoints_adjacent ts (rowFiberSlot ts b.val s)
  rw [slotSquare_rowFiberSlot,hnode] at hadj
  refine ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbD⟩,hglobal,
    slotNode ts (rowFiberSlot ts ar.val (chronologicalComponentEnter ts D C ar)),hret,hadj,haNode⟩

/-- Non-F components use this same chronological source forest. Their
predecessors stay in non-F source support, while actual partners may be F
rows outside the support handled by the source-support stream theorem. -/
theorem chronological_nonfirst_source_geometry {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    ∀ a ∈ regularNonfirstRows ts (mateVertexCuts ts W) p,
      a ∉ chronologicalRoots ts (mateVertexCuts ts W) →
      ∃ b ∈ regularNonfirstRows ts (mateVertexCuts ts W) p,
        chronologicalRank ts (mateVertexCuts ts W) b < chronologicalRank ts (mateVertexCuts ts W) a ∧
        ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ mateVertexCuts ts W ∧
          Adjacent ts (.inl b) (.inr c) ∧
          slotNode ts (rowFiberSlot ts a (chronologicalEnter ts (mateVertexCuts ts W) a)) = c := by
  intro a ha hroot
  obtain ⟨haReg,haNF⟩ := Finset.mem_filter.mp ha
  obtain ⟨b,hbReg,hrank,c,hret,hbc,hac⟩ :=
    chronological_global_source_geometry ts hNo W a haReg hroot
  have haD : (.inl a : Vertex ts) ∉ mateVertexCuts ts W := (Finset.mem_filter.mp haReg).2
  have haa : Adjacent ts (.inl a) (.inr c) := by
    have hh := slot_endpoints_adjacent ts (rowFiberSlot ts a (chronologicalEnter ts (mateVertexCuts ts W) a))
    rw [slotSquare_rowFiberSlot,hac] at hh
    exact hh
  have he := shared_retained_node_first_iff ts d h hNo W a b c hret haa hbc
  have hbNF : ¬FirstBlockStep p b.1 := fun hf => haNF (he.mpr hf)
  exact ⟨b,Finset.mem_filter.mpr ⟨hbReg,hbNF⟩,hrank,c,hret,hbc,hac⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
