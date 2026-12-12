import graph.core.block_clamp
import graph.core.chronological_global_forest
import Mathlib.Data.Fintype.Vector

/-!
# Mixed pair

This module collects the following parts, each in its own section:

- `mixed_pair_stream`: Adaptive mixed primary/secondary actual row-pair streams
- `mixed_pair_reconstruction`: Padded-secondary synchronization for the actual global mixed stream
- `mixed_pair_finite_code`: Finite global root-coded mixed stream alphabet
-/

/-! ## `mixed_pair_stream` -/

section

/-!
# Adaptive mixed primary/secondary actual row-pair streams

Every newly decoded row pair emits one primary bit. Only a source row whose
owner was cut emits an additional ternary symbol. The parser knows whether
to read that symbol from the literal cut and its next undecoded source row;
no bad-row times or partner labels are included in the stream.

Synchronization allows arbitrary trailing secondary symbols. Thus padding
the secondary stream to its proved O(deficit) bound loses no injectivity
and introduces no length or bad-position factor.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

structure MixedPairRunResult {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) where
  known : Finset (SquareOccurrence (Shapes ts))
  primary : List (Fin 2)
  secondary : List (Fin 3)

noncomputable def mixedPairRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) :
    ℕ → Finset (SquareOccurrence (Shapes ts)) → MixedPairRunResult ts
  | 0,S => ⟨S,[],[]⟩
  | n+1,S =>
    match nextUndecodedRow ts A rank S with
    | none => ⟨S,[],[]⟩
    | some b =>
      let c := mixedRawRowCode ts D hNo W hD b (enter b)
      let r := mixedPairRun ts D A enter rank hNo W hD n (advancePair ts W S b)
      ⟨r.known,c.1 :: r.primary,c.2.toList ++ r.secondary⟩

theorem mixedPairRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hn : nextUndecodedRow ts A rank S = none) :
    mixedPairRun ts D A enter rank hNo W hD (n+1) S = ⟨S,[],[]⟩ := by
  simp only [mixedPairRun,hn]

theorem mixedPairRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts A rank S = some b) :
    mixedPairRun ts D A enter rank hNo W hD (n+1) S =
      let c := mixedRawRowCode ts D hNo W hD b (enter b)
      let r := mixedPairRun ts D A enter rank hNo W hD n (advancePair ts W S b)
      ⟨r.known,c.1 :: r.primary,c.2.toList ++ r.secondary⟩ := by
  simp only [mixedPairRun,hn]

/-- One primary bit corresponds to exactly two newly known rows. -/
theorem mixedPairRun_state {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts))) (hS : PairClosed ts W S) :
    S ⊆ (mixedPairRun ts D A enter rank hNo W hD n S).known ∧
      PairClosed ts W (mixedPairRun ts D A enter rank hNo W hD n S).known ∧
      (mixedPairRun ts D A enter rank hNo W hD n S).known.card =
        S.card + 2 * (mixedPairRun ts D A enter rank hNo W hD n S).primary.length := by
  induction n generalizing S with
  | zero => exact ⟨Finset.Subset.rfl,hS,by simp [mixedPairRun]⟩
  | succ n ih =>
    cases hn : nextUndecodedRow ts A rank S with
    | none =>
      rw [mixedPairRun_succ_none ts D A enter rank hNo W hD n S hn]
      exact ⟨Finset.Subset.rfl,hS,by simp⟩
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S b hn).1
      let T := advancePair ts W S b
      have hST : S ⊆ T := by
        intro a ha
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
      have hclosed := advancePair_pairClosed ts W S hS b (hreg b hbA)
      have hcard := advancePair_card ts W S hS b (hreg b hbA) hbS
      obtain ⟨hTU,hU,hcount⟩ := ih T hclosed
      rw [mixedPairRun_succ_some ts D A enter rank hNo W hD n S b hn]
      refine ⟨hST.trans hTU,hU,?_⟩
      change (mixedPairRun ts D A enter rank hNo W hD n T).known.card =
        S.card + 2 * ((mixedPairRun ts D A enter rank hNo W hD n T).primary.length + 1)
      change T.card = S.card + 2 at hcard
      omega

private theorem mixedRaw_secondary_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (enter : RowFiber ts b) :
    (mixedRawRowCode ts D hNo W hD b enter).2 = none ↔ sourceRowOwnerUncut ts D b := by
  rw [mixedRawRowCode_eq_of_regular ts D hNo W hD b hb]
  exact mixedActualRowCode_secondary_none_iff ts D hNo W hD b hb enter

/-- Each selected bad row disappears from the undecoded bad-owner set.
There are no source-time labels and no repeated secondary reads. -/
theorem mixedPairRun_secondary_length_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts))) :
    (mixedPairRun ts D A enter rank hNo W hD n S).secondary.length ≤
      (sourceBadOwnerRows ts D \ S).card := by
  induction n generalizing S with
  | zero => simp [mixedPairRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts A rank S with
    | none => rw [mixedPairRun_succ_none ts D A enter rank hNo W hD n S hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S b hn).1
      let T := advancePair ts W S b
      have hST : S ⊆ T := by
        intro a ha
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
      have hbT : b ∈ T := Finset.mem_insert_self _ _
      have hremaining : sourceBadOwnerRows ts D \ T ⊆ sourceBadOwnerRows ts D \ S := by
        intro a ha
        obtain ⟨hab,haT⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hab,fun haS => haT (hST haS)⟩
      have htail := ih T
      rw [mixedPairRun_succ_some ts D A enter rank hNo W hD n S b hn]
      change ((mixedRawRowCode ts D hNo W hD b (enter b)).2.toList ++
        (mixedPairRun ts D A enter rank hNo W hD n T).secondary).length ≤ _
      by_cases hg : sourceRowOwnerUncut ts D b
      · have hnone := (mixedRaw_secondary_none_iff ts D hNo W hD b (hreg b hbA) (enter b)).mpr hg
        simp only [hnone,Option.toList_none,List.nil_append]
        exact htail.trans (Finset.card_le_card hremaining)
      · have hbad : b ∈ sourceBadOwnerRows ts D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
        have hsub : sourceBadOwnerRows ts D \ T ⊆ (sourceBadOwnerRows ts D \ S).erase b := by
          intro a ha
          apply Finset.mem_erase.mpr
          refine ⟨?_,hremaining ha⟩
          intro he
          subst a
          exact (Finset.mem_sdiff.mp ha).2 hbT
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbad,hbS⟩)] at hc
        have hne : (mixedRawRowCode ts D hNo W hD b (enter b)).2 ≠ none :=
          fun hh => hg ((mixedRaw_secondary_none_iff ts D hNo W hD b (hreg b hbA) (enter b)).mp hh)
        cases hs : (mixedRawRowCode ts D hNo W hD b (enter b)).2 with
        | none => exact False.elim (hne hs)
        | some c =>
          simp only [Option.toList_some,List.singleton_append,List.length_cons]
          have hpos := Finset.card_pos.mpr ⟨b,Finset.mem_sdiff.mpr ⟨hbad,hbS⟩⟩
          omega

/-- Enough source fuel exhausts the selected support, without requiring
that its opposite mate rows also belong to that support. -/
theorem mixedPairRun_exhausts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts))) (hfuel : (A \ S).card ≤ n) :
    A ⊆ (mixedPairRun ts D A enter rank hNo W hD n S).known := by
  induction n generalizing S with
  | zero =>
    have he : A \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Finset.sdiff_eq_empty_iff_subset.mp he
  | succ n ih =>
    cases hn : nextUndecodedRow ts A rank S with
    | none =>
      rw [mixedPairRun_succ_none ts D A enter rank hNo W hD n S hn]
      exact (nextUndecodedRow_none_iff ts A S rank).mp hn
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S b hn).1
      let T := advancePair ts W S b
      have hST : S ⊆ T := by
        intro a ha
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
      have hbT : b ∈ T := Finset.mem_insert_self _ _
      have hsub : A \ T ⊆ (A \ S).erase b := by
        intro a ha
        apply Finset.mem_erase.mpr
        refine ⟨?_,?_⟩
        · intro he; subst a; exact (Finset.mem_sdiff.mp ha).2 hbT
        · obtain ⟨haA,haT⟩ := Finset.mem_sdiff.mp ha
          exact Finset.mem_sdiff.mpr ⟨haA,fun haS => haT (hST haS)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbA,hbS⟩)] at hc
      have hbound : (A \ T).card ≤ n := by omega
      rw [mixedPairRun_succ_some ts D A enter rank hNo W hD n S b hn]
      exact ih T hbound

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `mixed_pair_reconstruction` -/

section

/-!
# Padded-secondary synchronization for the actual global mixed stream

The original source cut and its deterministic frontier tell the decoder
whether the next step consumes a ternary symbol. Arbitrary trailing ternary
padding is allowed: equality of padded secondary streams suffices. Thus no
bad-step positions or bad-stream length need to be stored.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The actual global forest supplies every entering mate from common
root images or previously reconstructed mate data. No forest certificate is
an argument of the reconstruction theorem. -/
theorem mixedGlobalPairRun_synchronized {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p q : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hseeds : ∀ a ∈ chronologicalRoots ts D,
      W.mate (rowFiberSlot ts a (chronologicalEnter ts D a)) =
        V.mate (rowFiberSlot ts a (chronologicalEnter ts D a)))
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : MatesAgreeOnRows ts W V S) (padW padV : List (Fin 3))
    (hprimary : (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
        (chronologicalRank ts D) hNo W hD n S).primary =
      (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
        (chronologicalRank ts D) hNo' V hD' n S).primary)
    (hsecondary : (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
        (chronologicalRank ts D) hNo W hD n S).secondary ++ padW =
      (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
        (chronologicalRank ts D) hNo' V hD' n S).secondary ++ padV) :
    (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
        (chronologicalRank ts D) hNo W hD n S).known =
      (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
        (chronologicalRank ts D) hNo' V hD' n S).known ∧
    MatesAgreeOnRows ts W V
      (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
        (chronologicalRank ts D) hNo W hD n S).known := by
  have hsource : ∀ a ∈ regularRowsOfCut ts D, a ∉ chronologicalRoots ts D →
      ∃ b ∈ regularRowsOfCut ts D, chronologicalRank ts D b < chronologicalRank ts D a ∧
        ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
          Adjacent ts (.inl b) (.inr c) ∧
          slotNode ts (rowFiberSlot ts a (chronologicalEnter ts D a)) = c := by
    simpa only [hD] using chronological_global_source_geometry ts hNo W
  induction n generalizing S padW padV with
  | zero => exact ⟨rfl,hS⟩
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularRowsOfCut ts D) (chronologicalRank ts D) S with
    | none =>
      rw [mixedPairRun_succ_none ts D _ _ _ hNo W hD n S hn,
        mixedPairRun_succ_none ts D _ _ _ hNo' V hD' n S hn]
      exact ⟨rfl,hS⟩
    | some b =>
      have hbA := (Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularRowsOfCut ts D) (chronologicalRank ts D) S b hn).1).1
      have hb := regularRowsOfCut_regular ts D W hD b hbA
      have hb' := regularRowsOfCut_regular ts D V hD' b hbA
      have he := next_entering_mates_eq ts D (regularRowsOfCut ts D) (chronologicalRoots ts D)
        (chronologicalEnter ts D) (chronologicalRank ts D) hsource hNo hNo' W V hD hD'
        (fun a _ ha => hseeds a ha) S hS b hn
      rw [mixedPairRun_succ_some ts D _ _ _ hNo W hD n S b hn,
        mixedPairRun_succ_some ts D _ _ _ hNo' V hD' n S b hn] at hprimary hsecondary
      dsimp only at hprimary hsecondary
      have hfirst := (List.cons.inj hprimary).1
      have hptail := (List.cons.inj hprimary).2
      have hnoneW := mixedActualRowCode_secondary_none_iff ts D hNo W hD b hb
        (chronologicalEnter ts D b)
      rw [← mixedRawRowCode_eq_of_regular ts D hNo W hD b hb] at hnoneW
      have hnoneV := mixedActualRowCode_secondary_none_iff ts D hNo' V hD' b hb'
        (chronologicalEnter ts D b)
      rw [← mixedRawRowCode_eq_of_regular ts D hNo' V hD' b hb'] at hnoneV
      have finish
          (hcode : mixedRawRowCode ts D hNo W hD b (chronologicalEnter ts D b) =
            mixedRawRowCode ts D hNo' V hD' b (chronologicalEnter ts D b))
          (hstail : (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
              (chronologicalRank ts D) hNo W hD n (advancePair ts W S b)).secondary ++ padW =
            (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
              (chronologicalRank ts D) hNo' V hD' n (advancePair ts V S b)).secondary ++ padV) :
          (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
              (chronologicalRank ts D) hNo W hD (n+1) S).known =
            (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
              (chronologicalRank ts D) hNo' V hD' (n+1) S).known ∧
          MatesAgreeOnRows ts W V
            (mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
              (chronologicalRank ts D) hNo W hD (n+1) S).known := by
        obtain ⟨hstep,hknown⟩ := mixed_pair_step_synchronized ts D hNo hNo' W V hD hD' S hS b
          hb hb' (chronologicalEnter ts D b) he hcode
        have hptail' := hptail
        rw [← hstep] at hptail' hstail
        have hres := ih (S := advancePair ts W S b) hknown padW padV hptail' hstail
        rw [mixedPairRun_succ_some ts D _ _ _ hNo W hD n S b hn,
          mixedPairRun_succ_some ts D _ _ _ hNo' V hD' n S b hn]
        dsimp only
        rw [← hstep]
        exact hres
      by_cases hg : sourceRowOwnerUncut ts D b
      · have hW := hnoneW.mpr hg
        have hV := hnoneV.mpr hg
        have hcode := Prod.ext hfirst (hW.trans hV.symm)
        rw [hW,hV] at hsecondary
        simp only [Option.toList_none,List.nil_append] at hsecondary
        exact finish hcode hsecondary
      · cases hW : (mixedRawRowCode ts D hNo W hD b (chronologicalEnter ts D b)).2 with
        | none => exact False.elim (hg (hnoneW.mp hW))
        | some cW =>
          cases hV : (mixedRawRowCode ts D hNo' V hD' b (chronologicalEnter ts D b)).2 with
          | none => exact False.elim (hg (hnoneV.mp hV))
          | some cV =>
            rw [hW,hV] at hsecondary
            simp only [Option.toList_some,List.cons_append] at hsecondary
            have hcode := Prod.ext hfirst
              (hW.trans ((congrArg some (List.cons.inj hsecondary).1).trans hV.symm))
            exact finish hcode (List.cons.inj hsecondary).2

noncomputable def actualMixedPairRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) : MixedPairRunResult ts :=
  mixedPairRun ts D (regularRowsOfCut ts D) (chronologicalEnter ts D) (chronologicalRank ts D)
    hNo W hD (regularRowsOfCut ts D).card ∅

/-- A fixed primary stream and any fixed padded secondary stream recover
all actual regular-row mates from the actual O(deficit) root seed images. -/
theorem actualMixedPairRun_determines_regular_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p q : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hseeds : ∀ a ∈ chronologicalRoots ts D,
      W.mate (rowFiberSlot ts a (chronologicalEnter ts D a)) =
        V.mate (rowFiberSlot ts a (chronologicalEnter ts D a)))
    (padW padV : List (Fin 3))
    (hprimary : (actualMixedPairRun ts D hNo W hD).primary =
      (actualMixedPairRun ts D hNo' V hD').primary)
    (hsecondary : (actualMixedPairRun ts D hNo W hD).secondary ++ padW =
      (actualMixedPairRun ts D hNo' V hD').secondary ++ padV) :
    ∀ b ∈ regularRowsOfCut ts D, ∀ s : RowFiber ts b,
      W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) := by
  have hS : MatesAgreeOnRows ts W V ∅ := by intro a ha; exact False.elim (Finset.notMem_empty a ha)
  have hres := mixedGlobalPairRun_synchronized ts D hNo hNo' W V hD hD' hseeds
    (regularRowsOfCut ts D).card ∅ hS padW padV hprimary hsecondary
  have hcover := mixedPairRun_exhausts ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
    (chronologicalRank ts D) hNo W hD (regularRowsOfCut ts D).card ∅ (by simp)
  intro b hb s
  exact hres.2 b (hcover hb) s

/-- The secondary allowance is the global bad-owner count, never the
trace length times a local component budget. -/
theorem actualMixedPairRun_secondary_length_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) :
    (actualMixedPairRun ts D hNo W hD).secondary.length ≤ (sourceBadOwnerRows ts D).card := by
  have h := mixedPairRun_secondary_length_le ts D (regularRowsOfCut ts D) (chronologicalEnter ts D)
    (chronologicalRank ts D) hNo W hD (regularRowsOfCut_regular ts D W hD)
    (regularRowsOfCut ts D).card ∅
  simpa only [actualMixedPairRun,Finset.sdiff_empty] using h

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `mixed_pair_finite_code` -/

section

/-!
# Finite global root-coded mixed stream alphabet

The primary vector has exactly half the number of regular rows. The
secondary vector has one place per globally bad owner, padded with zero.
Padding synchronization proves reconstruction without storing its consumed
length or any bad-read positions. The literal alphabet has cardinality
(root target slots)^(component roots) * 2^N * 3^B.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem mixedPairRun_subset_of_stable {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (hstable : ∀ b ∈ A, squareMate ts W b ∈ A)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts))) (hS : S ⊆ A) :
    (mixedPairRun ts D A enter rank hNo W hD n S).known ⊆ A := by
  induction n generalizing S with
  | zero => exact hS
  | succ n ih =>
    cases hn : nextUndecodedRow ts A rank S with
    | none =>
      rw [mixedPairRun_succ_none ts D A enter rank hNo W hD n S hn]
      exact hS
    | some b =>
      have hb := (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S b hn).1).1
      have hT : advancePair ts W S b ⊆ A := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hb
        · rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hstable b hb
          · exact hS ha
      rw [mixedPairRun_succ_some ts D A enter rank hNo W hD n S b hn]
      exact ih (advancePair ts W S b) hT

theorem actualMixedPairRun_known_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) :
    (actualMixedPairRun ts D hNo W hD).known = regularRowsOfCut ts D := by
  apply Finset.Subset.antisymm
  · exact mixedPairRun_subset_of_stable ts D (regularRowsOfCut ts D)
      (chronologicalEnter ts D) (chronologicalRank ts D) hNo W hD
      (regularRowsOfCut_mate_stable ts D W hD) (regularRowsOfCut ts D).card ∅ (by simp)
  · exact mixedPairRun_exhausts ts D (regularRowsOfCut ts D)
      (chronologicalEnter ts D) (chronologicalRank ts D) hNo W hD
      (regularRowsOfCut ts D).card ∅ (by simp)

/-- The half-row primary budget is exact, including zero regular rows. -/
theorem actualMixedPairRun_primary_length {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) :
    (actualMixedPairRun ts D hNo W hD).primary.length = (regularRowsOfCut ts D).card / 2 := by
  have hc : PairClosed ts W ∅ := by intro b hb; simp only [Finset.notMem_empty] at hb
  have h := (mixedPairRun_state ts D (regularRowsOfCut ts D)
    (chronologicalEnter ts D) (chronologicalRank ts D) hNo W hD
    (regularRowsOfCut_regular ts D W hD) (regularRowsOfCut ts D).card ∅ hc).2.2
  change (actualMixedPairRun ts D hNo W hD).known.card =
    (∅ : Finset (SquareOccurrence (Shapes ts))).card +
      2 * (actualMixedPairRun ts D hNo W hD).primary.length at h
  rw [actualMixedPairRun_known_eq ts D hNo W hD] at h
  simp only [Finset.card_empty,zero_add] at h
  omega

abbrev FiniteMixedPairStream (N B : ℕ) := List.Vector (Fin 2) N × List.Vector (Fin 3) B

noncomputable def actualFiniteMixedPairStream {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) :
    FiniteMixedPairStream ((regularRowsOfCut ts D).card / 2) (sourceBadOwnerRows ts D).card := by
  let R := actualMixedPairRun ts D hNo W hD
  refine ⟨⟨R.primary,actualMixedPairRun_primary_length ts D hNo W hD⟩,
    ⟨R.secondary ++ List.replicate ((sourceBadOwnerRows ts D).card - R.secondary.length) 0,?_⟩⟩
  have hB := actualMixedPairRun_secondary_length_le ts D hNo W hD
  simp only [List.length_append,List.length_replicate]
  change R.secondary.length ≤ (sourceBadOwnerRows ts D).card at hB
  omega

theorem finiteMixedPairStream_card (N B : ℕ) :
    Nat.card (FiniteMixedPairStream N B) = 2 ^ N * 3 ^ B := by
  rw [Nat.card_prod]
  have htwo : Nat.card (List.Vector (Fin 2) N) = 2 ^ N := by
    rw [Nat.card_congr (Equiv.vectorEquivFin _ _),Nat.card_fun,Nat.card_fin,Nat.card_fin]
  have hthree : Nat.card (List.Vector (Fin 3) B) = 3 ^ B := by
    rw [Nat.card_congr (Equiv.vectorEquivFin _ _),Nat.card_fun,Nat.card_fin,Nat.card_fin]
  exact congrArg₂ (· * ·) htwo hthree

abbrev GlobalMixedPairRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :=
  (chronologicalRoots ts D → FourierSlotOccurrence (Shapes ts)) ×
    FiniteMixedPairStream ((regularRowsOfCut ts D).card / 2) (sourceBadOwnerRows ts D).card

noncomputable def actualGlobalMixedPairRecord {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D) : GlobalMixedPairRecord ts D :=
  ⟨fun a => W.mate (rowFiberSlot ts a.val (chronologicalEnter ts D a.val)),
    actualFiniteMixedPairStream ts D hNo W hD⟩

/-- The finite alphabet spends one binary symbol per regular row pair,
one ternary symbol per bad owner, and only actual component-root images. -/
theorem globalMixedPairRecord_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Nat.card (GlobalMixedPairRecord ts D) =
      Nat.card (FourierSlotOccurrence (Shapes ts)) ^ (chronologicalRoots ts D).card *
        (2 ^ ((regularRowsOfCut ts D).card / 2) * 3 ^ (sourceBadOwnerRows ts D).card) := by
  rw [Nat.card_prod,Nat.card_fun,finiteMixedPairStream_card]
  rw [Nat.card_eq_fintype_card (α := chronologicalRoots ts D),Fintype.card_coe]

/-- Equality of the actual finite record reconstructs all regular-row
mates. The true cardinal `2^N * 3^B` has no bad-time-position factor. -/
theorem actualGlobalMixedPairRecord_regular_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p q : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hcode : actualGlobalMixedPairRecord ts D hNo W hD =
      actualGlobalMixedPairRecord ts D hNo' V hD') :
    ∀ b ∈ regularRowsOfCut ts D, ∀ s : RowFiber ts b,
      W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) := by
  have hseeds : ∀ a ∈ chronologicalRoots ts D,
      W.mate (rowFiberSlot ts a (chronologicalEnter ts D a)) =
        V.mate (rowFiberSlot ts a (chronologicalEnter ts D a)) := by
    intro a ha
    exact congrArg (fun R : GlobalMixedPairRecord ts D => R.1 ⟨a,ha⟩) hcode
  have hstream := congrArg Prod.snd hcode
  have hprimary := congrArg (fun C : FiniteMixedPairStream
    ((regularRowsOfCut ts D).card / 2) (sourceBadOwnerRows ts D).card => C.1.val) hstream
  have hsecondary := congrArg (fun C : FiniteMixedPairStream
    ((regularRowsOfCut ts D).card / 2) (sourceBadOwnerRows ts D).card => C.2.val) hstream
  exact actualMixedPairRun_determines_regular_mates ts D hNo hNo' W V hD hD' hseeds
    (List.replicate ((sourceBadOwnerRows ts D).card -
      (actualMixedPairRun ts D hNo W hD).secondary.length) 0)
    (List.replicate ((sourceBadOwnerRows ts D).card -
      (actualMixedPairRun ts D hNo' V hD').secondary.length) 0)
    hprimary hsecondary

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
