import graph.core.vertex_mate

/-!
# Adaptive pair stream

This module collects the following parts, each in its own section:

- `rooted_mate_decoder`: A rooted decoder for actual global Wick mate stars
- `adaptive_pair_decoder`: An actual synchronized adaptive row-pair decoding step
- `adaptive_pair_stream`: Actual adaptive streams with one code per row pair
-/

/-! ## `rooted_mate_decoder` -/

section

/-!
# A rooted decoder for actual global Wick mate stars

A fixed source-only exploration supplies entering slots and decreasing-rank
predecessors through retained physical circles. One actual root mate slot
and one rooted six-valued full-star code per retained row determine every
actual mate in those rows, even when the two overlap patterns differ.

The entering image is forced by actual circle-swap commutation. The theorem
does not assume a vertex transport, star compatibility, target block, or
decoder. It does not yet prove good-owner pair preservation or weighted
variance allocation.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem rowRegular_of_stored_cut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D) :
    RegularSquare ts p b := by
  apply (square_not_mem_mateVertexCuts_iff ts W b).mp
  rw [hD]
  exact hb

/-- This code records the original root target slot once. Every local
entry is the rooted code of the actual joint full Wick star. -/
noncomputable def actualRootedMateCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts)) (A : Finset (SquareOccurrence (Shapes ts)))
    (hA : ∀ a : A, (.inl a.val : Vertex ts) ∉ D)
    (root : A) (enter : ∀ a : A, RowFiber ts a.val)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) :
    FourierSlotOccurrence (Shapes ts) × (∀ _a : A, Fin 6) :=
  ⟨W.mate (rowFiberSlot ts root.val (enter root)), fun a =>
    FourSlot.rootedCode (coord a.val (enter a))
      (normalizedMateStar ts coord W a.val
        (rowRegular_of_stored_cut ts W D hD a.val (hA a)))⟩

/-- The source exploration is the only graph certificate: it fixes the
entering source circle and a lower-rank source row. All target compatibility
is proved from actual Wick mates, not supplied as a reconstruction premise. -/
theorem actualRootedMateCode_rows_determined {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts)) (A : Finset (SquareOccurrence (Shapes ts)))
    (hA : ∀ a : A, (.inl a.val : Vertex ts) ∉ D)
    (root : A) (enter : ∀ a : A, RowFiber ts a.val) (rank : A → ℕ)
    (hpredecessor : ∀ a : A, a ≠ root → ∃ b : A, rank b < rank a ∧
      ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
        Adjacent ts (.inl b.val) (.inr c) ∧
        slotNode ts (rowFiberSlot ts a.val (enter a)) = c)
    {p q : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hcode : actualRootedMateCode ts coord D A hA root enter W hD =
      actualRootedMateCode ts coord D A hA root enter V hD') :
    ∀ (a : A) (s : RowFiber ts a.val),
      W.mate (rowFiberSlot ts a.val s) = V.mate (rowFiberSlot ts a.val s) := by
  classical
  have hseed : W.mate (rowFiberSlot ts root.val (enter root)) =
      V.mate (rowFiberSlot ts root.val (enter root)) := congrArg Prod.fst hcode
  have hcodes (a : A) :
      FourSlot.rootedCode (coord a.val (enter a))
        (normalizedMateStar ts coord W a.val
          (rowRegular_of_stored_cut ts W D hD a.val (hA a))) =
      FourSlot.rootedCode (coord a.val (enter a))
        (normalizedMateStar ts coord V a.val
          (rowRegular_of_stored_cut ts V D hD' a.val (hA a))) :=
    congrArg (fun z : FourierSlotOccurrence (Shapes ts) × (∀ a : A, Fin 6) => z.2 a) hcode
  intro a
  induction hn : rank a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      have haW := rowRegular_of_stored_cut ts W D hD a.val (hA a)
      have haV := rowRegular_of_stored_cut ts V D hD' a.val (hA a)
      by_cases haroot : a = root
      · subst a
        exact row_mates_eq_of_enter_and_rootedCode ts coord W V root.val haW haV
          (enter root) hseed (hcodes root)
      · obtain ⟨b, hb, c, hc, hbc, henterNode⟩ := hpredecessor a haroot
        have hbn : rank b < n := by omega
        have hprev := ih (rank b) hbn b rfl
        obtain ⟨e, he, hnode⟩ := hbc
        let s : RowFiber ts b.val := ⟨e, ⟨0, Nat.pos_of_ne_zero he⟩⟩
        let sourceSlot := rowFiberSlot ts b.val s
        let enteringSlot := rowFiberSlot ts a.val (enter a)
        have hsNode : slotNode ts sourceSlot = c := hnode
        have heNode : slotNode ts enteringSlot = c := henterNode
        have hSlotsNe : sourceSlot ≠ enteringSlot := by
          intro hh
          have hrows := congrArg (slotSquare ts) hh
          change b.val = a.val at hrows
          have hba : b = a := Subtype.ext hrows
          have hr := congrArg rank hba
          omega
        have hswap : circleSlotSwap ts sourceSlot = enteringSlot :=
          circleSlotSwap_eq_of_node_eq_of_ne ts _ _ (hsNode.trans heNode.symm) hSlotsNe
        have hcW : c ∉ expandedCircleCuts ts W := by
          apply (circle_not_mem_mateVertexCuts_iff ts W c).mp
          rw [hD]
          exact hc
        have hcV : c ∉ expandedCircleCuts ts V := by
          apply (circle_not_mem_mateVertexCuts_iff ts V c).mp
          rw [hD']
          exact hc
        have hsW : slotNode ts sourceSlot ∉ expandedCircleCuts ts W := by
          simpa only [hsNode] using hcW
        have hsV : slotNode ts sourceSlot ∉ expandedCircleCuts ts V := by
          simpa only [hsNode] using hcV
        have henter : W.mate enteringSlot = V.mate enteringSlot := by
          calc
            _ = W.mate (circleSlotSwap ts sourceSlot) := congrArg W.mate hswap.symm
            _ = circleSlotSwap ts (W.mate sourceSlot) :=
              mate_circleSlotSwap_commute_of_expanded_retained ts hNo W sourceSlot hsW
            _ = circleSlotSwap ts (V.mate sourceSlot) :=
              congrArg (circleSlotSwap ts) (hprev s)
            _ = V.mate (circleSlotSwap ts sourceSlot) :=
              (mate_circleSlotSwap_commute_of_expanded_retained ts hNo' V sourceSlot hsV).symm
            _ = _ := congrArg V.mate hswap
        exact row_mates_eq_of_enter_and_rootedCode ts coord W V a.val haW haV
          (enter a) henter (hcodes a)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `adaptive_pair_decoder` -/

section

/-!
# An actual synchronized adaptive row-pair decoding step

The next row is a fixed least-rank undecoded source row. Its entering mate
is read from an already decoded lower-rank predecessor, by actual physical
circle-swap commutation, or from the stored source-component root seed.
One rooted full-star code then determines both that row and its actual
partner row. The latter uses Wick involutivity and consumes no second code.
The updated decoded-row set and the next source decision synchronize.

The exploration hypotheses describe only the original physical source
graph. They contain no target map, mate compatibility, or decoder. This
module proves a genuine transition and its two-new-rows budget. It does
not assert a whole-clean-block covariance-sized codebook or a weighted
count of complete decoding streams.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def MatesAgreeOnRows {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (S : Finset (SquareOccurrence (Shapes ts))) : Prop :=
  ∀ b ∈ S, ∀ s : RowFiber ts b,
    W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s)

def PairClosed {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (S : Finset (SquareOccurrence (Shapes ts))) : Prop :=
  ∀ b ∈ S, squareMate ts W b ∈ S

noncomputable def advancePair {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (S : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts)) :
    Finset (SquareOccurrence (Shapes ts)) :=
  insert b (insert (squareMate ts W b) S)

/-- Cover the entire opposite row by the actual first-row star, then use
involutivity. No opposite-row rooted code is needed. -/
theorem partner_row_mates_eq_of_row_mates_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (V : OverlapWickWitness q) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b)
    (hrow : ∀ s : RowFiber ts b,
      W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s)) :
    ∀ t : RowFiber ts (squareMate ts W b),
      W.mate (rowFiberSlot ts (squareMate ts W b) t) =
        V.mate (rowFiberSlot ts (squareMate ts W b) t) := by
  intro t
  let s := (mateRowEquiv ts W b hb).symm t
  have hw : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts (squareMate ts W b) t := by
    rw [mateRowEquiv_actual_slot ts W b hb]
    exact congrArg (rowFiberSlot ts (squareMate ts W b))
      ((mateRowEquiv ts W b hb).apply_symm_apply t)
  have hv : V.mate (rowFiberSlot ts b s) = rowFiberSlot ts (squareMate ts W b) t :=
    (hrow s).symm.trans hw
  calc
    _ = rowFiberSlot ts b s := by rw [← hw, W.mate_involutive]
    _ = _ := by rw [← hv, V.mate_involutive]

/-- One known entering image and one rooted joint code recover a whole
actual row pair. In particular, the common partner is recovered from the
entering image rather than stored as an extra row-time label. -/
theorem row_pair_mates_eq_of_enter_and_rootedCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (V : OverlapWickWitness q) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b) (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : FourSlot.rootedCode (coord b enter) (normalizedMateStar ts coord W b hb) =
      FourSlot.rootedCode (coord b enter) (normalizedMateStar ts coord V b hb')) :
    squareMate ts W b = squareMate ts V b ∧
      (∀ s : RowFiber ts b,
        W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s)) ∧
      (∀ t : RowFiber ts (squareMate ts W b),
        W.mate (rowFiberSlot ts (squareMate ts W b) t) =
          V.mate (rowFiberSlot ts (squareMate ts W b) t)) := by
  have hrow := row_mates_eq_of_enter_and_rootedCode ts coord W V b hb hb' enter he hc
  have hsq := congrArg (slotSquare ts) he
  rw [mateRowEquiv_actual_slot ts W b hb,
    mateRowEquiv_actual_slot ts V b hb', slotSquare_rowFiberSlot,
    slotSquare_rowFiberSlot] at hsq
  exact ⟨hsq, hrow, partner_row_mates_eq_of_row_mates_eq ts W V b hb hrow⟩

theorem advancePair_pairClosed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : PairClosed ts W S)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) :
    PairClosed ts W (advancePair ts W S b) := by
  classical
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [squareMate_involutive_of_regular ts W b hb]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS a ha))

/-- A pair-closed state never decodes only one half of a new regular pair.
Each actual code read adds exactly two previously undecoded rows. -/
theorem advancePair_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : PairClosed ts W S)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (hbS : b ∉ S) :
    (advancePair ts W S b).card = S.card + 2 := by
  classical
  have hmS : squareMate ts W b ∉ S := by
    intro hm
    have hh := hS (squareMate ts W b) hm
    rw [squareMate_involutive_of_regular ts W b hb] at hh
    exact hbS hh
  have hb' : b ∉ insert (squareMate ts W b) S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm (squareMate_ne ts W b), hbS⟩
  rw [advancePair, Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem hmS]

/-- The least-rank undecoded source row is chosen only from the stored
physical row support, source ranks, and previously decoded rows. -/
noncomputable def nextUndecodedRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) : Option (SquareOccurrence (Shapes ts)) :=
  if h : (A \ S).Nonempty then
    some (Finset.exists_min_image (A \ S) rank h).choose
  else none

theorem nextUndecodedRow_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (a : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts A rank S = some a) :
    a ∈ A \ S ∧ ∀ b ∈ A \ S, rank a ≤ rank b := by
  classical
  unfold nextUndecodedRow at hn
  split_ifs at hn with h
  · have he := Option.some.inj hn
    subst a
    exact (Finset.exists_min_image (A \ S) rank h).choose_spec

theorem lower_rank_mem_decoded_of_next {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (a b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts A rank S = some a) (hb : b ∈ A)
    (hr : rank b < rank a) : b ∈ S := by
  classical
  by_contra hbS
  have hmin := (nextUndecodedRow_spec ts A rank S a hn).2 b
    (Finset.mem_sdiff.mpr ⟨hb, hbS⟩)
  omega

/-- The next entering target slot comes from actual already decoded mate
data and circle-swap commutation. Only component roots need stored seeds. -/
theorem next_entering_mates_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (A roots : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (hsource : ∀ a ∈ A, a ∉ roots → ∃ b ∈ A, rank b < rank a ∧
      ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
        Adjacent ts (.inl b) (.inr c) ∧ slotNode ts (rowFiberSlot ts a (enter a)) = c)
    {p q : TraceOverlapPattern (Shapes ts)} (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hseeds : ∀ a ∈ A, a ∈ roots →
      W.mate (rowFiberSlot ts a (enter a)) = V.mate (rowFiberSlot ts a (enter a)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : MatesAgreeOnRows ts W V S)
    (a : SquareOccurrence (Shapes ts)) (hn : nextUndecodedRow ts A rank S = some a) :
    W.mate (rowFiberSlot ts a (enter a)) = V.mate (rowFiberSlot ts a (enter a)) := by
  classical
  have ha := (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S a hn).1).1
  by_cases haroot : a ∈ roots
  · exact hseeds a ha haroot
  · obtain ⟨b, hb, hr, c, hc, hbc, henterNode⟩ := hsource a ha haroot
    have hbS := lower_rank_mem_decoded_of_next ts A rank S a b hn hb hr
    obtain ⟨e, he, hnode⟩ := hbc
    let s : RowFiber ts b := ⟨e, ⟨0, Nat.pos_of_ne_zero he⟩⟩
    let sourceSlot := rowFiberSlot ts b s
    let enteringSlot := rowFiberSlot ts a (enter a)
    have hsNode : slotNode ts sourceSlot = c := hnode
    have hSlotsNe : sourceSlot ≠ enteringSlot := by
      intro hh
      have hrows := congrArg (slotSquare ts) hh
      change b = a at hrows
      have hrank := congrArg rank hrows
      omega
    have hswap : circleSlotSwap ts sourceSlot = enteringSlot :=
      circleSlotSwap_eq_of_node_eq_of_ne ts _ _ (hsNode.trans henterNode.symm) hSlotsNe
    have hcW : c ∉ expandedCircleCuts ts W := by
      apply (circle_not_mem_mateVertexCuts_iff ts W c).mp
      rw [hD]
      exact hc
    have hcV : c ∉ expandedCircleCuts ts V := by
      apply (circle_not_mem_mateVertexCuts_iff ts V c).mp
      rw [hD']
      exact hc
    have hsW : slotNode ts sourceSlot ∉ expandedCircleCuts ts W := by
      simpa only [hsNode] using hcW
    have hsV : slotNode ts sourceSlot ∉ expandedCircleCuts ts V := by
      simpa only [hsNode] using hcV
    calc
      _ = W.mate (circleSlotSwap ts sourceSlot) := congrArg W.mate hswap.symm
      _ = circleSlotSwap ts (W.mate sourceSlot) :=
        mate_circleSlotSwap_commute_of_expanded_retained ts hp W sourceSlot hsW
      _ = circleSlotSwap ts (V.mate sourceSlot) :=
        congrArg (circleSlotSwap ts) (hS b hbS s)
      _ = V.mate (circleSlotSwap ts sourceSlot) :=
        (mate_circleSlotSwap_commute_of_expanded_retained ts hq V sourceSlot hsV).symm
      _ = _ := congrArg V.mate hswap

/-- One adaptive code read gives equal next states and preserves the actual
decoded mate data on both new rows, with no partner-side local record. -/
theorem adaptive_pair_step_synchronized {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (V : OverlapWickWitness q)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : MatesAgreeOnRows ts W V S)
    (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b) (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : FourSlot.rootedCode (coord b enter) (normalizedMateStar ts coord W b hb) =
      FourSlot.rootedCode (coord b enter) (normalizedMateStar ts coord V b hb')) :
    advancePair ts W S b = advancePair ts V S b ∧
      MatesAgreeOnRows ts W V (advancePair ts W S b) := by
  classical
  obtain ⟨hsq, hrow, hpartner⟩ :=
    row_pair_mates_eq_of_enter_and_rootedCode ts coord W V b hb hb' enter he hc
  refine ⟨by simp only [advancePair, hsq], ?_⟩
  intro a ha s
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hrow s
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hpartner s
    · exact hS a ha s

/-- The next frontier decision is a function of the recovered state, so
two equal actual step payloads do not store independent skip/time labels. -/
theorem nextUndecodedRow_eq_after_pair_step {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (V : OverlapWickWitness q)
    (A S : Finset (SquareOccurrence (Shapes ts)))
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (hS : MatesAgreeOnRows ts W V S) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b) (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : FourSlot.rootedCode (coord b enter) (normalizedMateStar ts coord W b hb) =
      FourSlot.rootedCode (coord b enter) (normalizedMateStar ts coord V b hb')) :
    nextUndecodedRow ts A rank (advancePair ts W S b) =
      nextUndecodedRow ts A rank (advancePair ts V S b) :=
  congrArg (nextUndecodedRow ts A rank)
    (adaptive_pair_step_synchronized ts coord W V S hS b hb hb' enter he hc).1

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `adaptive_pair_stream` -/

section

/-!
# Actual adaptive streams with one code per row pair

At each stage the source-only least-rank rule chooses an undecoded row.
Its actual rooted Fin 6 code is read once and both actual partner rows
are marked decoded. Equal component-root seed images and equal streams
synchronize every stage, using actual circle-swap propagation and Wick
involutivity. On a mate-stable regular support, every read adds exactly
two rows, and support-cardinality fuel exhausts the support.

The final specialization uses all actual regular rows of a stored physical
cut. A single component need not contain its mate component, so no half-size
bound is claimed for a support consisting of just one physical component.
The source forest geometry is explicit and target-free. No whole-block
covariance payload or weighted enumeration is asserted.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def actualPairRowCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) : Fin 6 :=
  FourSlot.rootedCode (coord b (enter b)) (normalizedMateStar ts coord W b hb)

/-- The actual code stream and its final decoded-row state. No partner-side
code is appended. The source row is recovered by the evolving state. -/
noncomputable def adaptivePairRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b) :
    ℕ → Finset (SquareOccurrence (Shapes ts)) →
      Finset (SquareOccurrence (Shapes ts)) × List (Fin 6)
  | 0, S => (S, [])
  | n + 1, S =>
      match hn : nextUndecodedRow ts A rank S with
      | none => (S, [])
      | some b =>
          let hb : RegularSquare ts p b := hreg b
            (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S b hn).1).1
          let tail := adaptivePairRun ts coord A enter rank W hreg n (advancePair ts W S b)
          (tail.1, actualPairRowCode ts coord enter W b hb :: tail.2)

theorem adaptivePairRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts)))
    (hn : nextUndecodedRow ts A rank S = none) :
    adaptivePairRun ts coord A enter rank W hreg (n + 1) S = (S, []) := by
  rw [adaptivePairRun]
  split
  · rfl
  · rename_i b he
    have hbad : (none : Option (SquareOccurrence (Shapes ts))) = some b := hn.symm.trans he
    cases hbad

theorem adaptivePairRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts A rank S = some b) :
    adaptivePairRun ts coord A enter rank W hreg (n + 1) S =
      ((adaptivePairRun ts coord A enter rank W hreg n (advancePair ts W S b)).1,
        actualPairRowCode ts coord enter W b
          (hreg b (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S b hn).1).1) ::
        (adaptivePairRun ts coord A enter rank W hreg n (advancePair ts W S b)).2) := by
  rw [adaptivePairRun]
  split
  · rename_i he
    have hbad : (some b : Option (SquareOccurrence (Shapes ts))) = none := hn.symm.trans he
    cases hbad
  · rename_i c he
    have hcb : c = b := Option.some.inj (he.symm.trans hn)
    subst c
    rfl

theorem nextUndecodedRow_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (A S : Finset (SquareOccurrence (Shapes ts)))
    (rank : SquareOccurrence (Shapes ts) → ℕ) :
    nextUndecodedRow ts A rank S = none ↔ A ⊆ S := by
  classical
  by_cases h : (A \ S).Nonempty
  · simp only [nextUndecodedRow, dite_eq_left h, Option.some_ne_none, false_iff]
    exact Finset.sdiff_nonempty.mp h
  · have hsub : A ⊆ S := by
      by_contra hn
      exact h (Finset.sdiff_nonempty.mpr hn)
    simp only [nextUndecodedRow, dite_eq_right h, hsub ]

private theorem advancePair_subset {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (A S : Finset (SquareOccurrence (Shapes ts))) (hSA : S ⊆ A)
    (hstable : ∀ b ∈ A, squareMate ts W b ∈ A)
    (b : SquareOccurrence (Shapes ts)) (hb : b ∈ A) : advancePair ts W S b ⊆ A := by
  classical
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hb
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hstable b hb
    · exact hSA ha

/-- Every read contributes two new rows. These exact state identities also
show that a skipped partner consumes no independent code or time label. -/
theorem adaptivePairRun_state {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (hstable : ∀ b ∈ A, squareMate ts W b ∈ A)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts)))
    (hSA : S ⊆ A) (hclosed : PairClosed ts W S) :
    S ⊆ (adaptivePairRun ts coord A enter rank W hreg n S).1 ∧
      (adaptivePairRun ts coord A enter rank W hreg n S).1 ⊆ A ∧
      PairClosed ts W (adaptivePairRun ts coord A enter rank W hreg n S).1 ∧
      (adaptivePairRun ts coord A enter rank W hreg n S).1.card =
        S.card + 2 * (adaptivePairRun ts coord A enter rank W hreg n S).2.length := by
  classical
  induction n generalizing S with
  | zero =>
      simpa only [adaptivePairRun, List.length_nil, Nat.mul_zero, Nat.add_zero] using
        (show S ⊆ S ∧ S ⊆ A ∧ PairClosed ts W S ∧ S.card = S.card from
          ⟨Finset.Subset.rfl, hSA, hclosed, rfl⟩)
  | succ n ih =>
      cases hn : nextUndecodedRow ts A rank S with
      | none =>
          simpa only [adaptivePairRun_succ_none ts coord A enter rank W hreg n S hn,
            List.length_nil, Nat.mul_zero, Nat.add_zero] using
            (show S ⊆ S ∧ S ⊆ A ∧ PairClosed ts W S ∧ S.card = S.card from
              ⟨Finset.Subset.rfl, hSA, hclosed, rfl⟩)
      | some b =>
          obtain ⟨hbA, hbS⟩ := Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S b hn).1
          let T := advancePair ts W S b
          have hST : S ⊆ T := by
            intro a ha
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
          have hTA : T ⊆ A := advancePair_subset ts W A S hSA hstable b hbA
          have hclT : PairClosed ts W T := advancePair_pairClosed ts W S hclosed b (hreg b hbA)
          have hcardT : T.card = S.card + 2 := advancePair_card ts W S hclosed b (hreg b hbA) hbS
          obtain ⟨hTU, hUA, hclU, hcardU⟩ := ih T hTA hclT
          simp only [adaptivePairRun_succ_some ts coord A enter rank W hreg n S b hn,
            List.length_cons]
          refine ⟨hST.trans hTU, hUA, hclU, ?_⟩
          change (adaptivePairRun ts coord A enter rank W hreg n T).1.card =
            S.card + 2 * ((adaptivePairRun ts coord A enter rank W hreg n T).2.length + 1)
          omega

/-- Every step removes at least its selected row from the undecoded source
support. Its opposite row is allowed to lie outside that support. -/
theorem adaptivePairRun_exhausts_source_support {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts))) (hfuel : (A \ S).card ≤ n) :
    A ⊆ (adaptivePairRun ts coord A enter rank W hreg n S).1 := by
  classical
  induction n generalizing S with
  | zero =>
      have he : A \ S = ∅ := Finset.card_eq_zero.mp (by omega)
      exact Finset.sdiff_eq_empty_iff_subset.mp he
  | succ n ih =>
      cases hn : nextUndecodedRow ts A rank S with
      | none =>
          simpa only [adaptivePairRun_succ_none ts coord A enter rank W hreg n S hn] using
            (nextUndecodedRow_none_iff ts A S rank).mp hn
      | some b =>
          obtain ⟨hbA, hbS⟩ := Finset.mem_sdiff.mp
            (nextUndecodedRow_spec ts A rank S b hn).1
          let T := advancePair ts W S b
          have hST : S ⊆ T := by
            intro a ha
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
          have hbT : b ∈ T := Finset.mem_insert_self _ _
          have hrem : A \ T ⊆ (A \ S).erase b := by
            intro a ha
            obtain ⟨haA, haT⟩ := Finset.mem_sdiff.mp ha
            apply Finset.mem_erase.mpr
            refine ⟨?_, Finset.mem_sdiff.mpr ⟨haA, fun haS => haT (hST haS)⟩⟩
            intro hab
            subst a
            exact haT hbT
          have hc := Finset.card_le_card hrem
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbA, hbS⟩)] at hc
          have hfuelT : (A \ T).card ≤ n := by omega
          simpa only [adaptivePairRun_succ_some ts coord A enter rank W hreg n S b hn] using
            ih T hfuelT

/-- Equal actual streams synchronize the evolving state. Entering target
images are derived from already decoded source predecessors or root seeds. -/
theorem adaptivePairRun_synchronized {k : ℕ}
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
    (n : ℕ) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : MatesAgreeOnRows ts W V S)
    (hstream : (adaptivePairRun ts coord A enter rank W hreg n S).2 =
      (adaptivePairRun ts coord A enter rank V hreg' n S).2) :
    (adaptivePairRun ts coord A enter rank W hreg n S).1 =
        (adaptivePairRun ts coord A enter rank V hreg' n S).1 ∧
      MatesAgreeOnRows ts W V (adaptivePairRun ts coord A enter rank W hreg n S).1 := by
  classical
  induction n generalizing S with
  | zero => exact ⟨rfl, hS⟩
  | succ n ih =>
      cases hn : nextUndecodedRow ts A rank S with
      | none => simpa only [adaptivePairRun_succ_none ts coord A enter rank W hreg n S hn,
          adaptivePairRun_succ_none ts coord A enter rank V hreg' n S hn] using
          (show S = S ∧ MatesAgreeOnRows ts W V S from ⟨rfl, hS⟩)
      | some b =>
          have hbA := (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts A rank S b hn).1).1
          have he := next_entering_mates_eq ts D A roots enter rank hsource hp hq W V
            hD hD' hseeds S hS b hn
          have hcodes : actualPairRowCode ts coord enter W b (hreg b hbA) ::
              (adaptivePairRun ts coord A enter rank W hreg n (advancePair ts W S b)).2 =
            actualPairRowCode ts coord enter V b (hreg' b hbA) ::
              (adaptivePairRun ts coord A enter rank V hreg' n (advancePair ts V S b)).2 := by
            simpa only [adaptivePairRun_succ_some ts coord A enter rank W hreg n S b hn,
              adaptivePairRun_succ_some ts coord A enter rank V hreg' n S b hn] using hstream
          have hc := (List.cons.inj hcodes).1
          have htail := (List.cons.inj hcodes).2
          obtain ⟨hstate, hagree⟩ := adaptive_pair_step_synchronized ts coord W V S hS b
            (hreg b hbA) (hreg' b hbA) (enter b) he hc
          have htail' :
              (adaptivePairRun ts coord A enter rank W hreg n (advancePair ts W S b)).2 =
                (adaptivePairRun ts coord A enter rank V hreg' n (advancePair ts W S b)).2 :=
            htail.trans (congrArg (fun T => (adaptivePairRun ts coord A enter rank V hreg' n T).2)
              hstate).symm
          obtain ⟨hout, hfinal⟩ := ih (advancePair ts W S b) hagree htail'
          have hout' := hout.trans (congrArg
            (fun T => (adaptivePairRun ts coord A enter rank V hreg' n T).1) hstate)
          simpa only [adaptivePairRun_succ_some ts coord A enter rank W hreg n S b hn,
            adaptivePairRun_succ_some ts coord A enter rank V hreg' n S b hn] using ⟨hout', hfinal⟩

noncomputable def actualAdaptivePairStream {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b) : List (Fin 6) :=
  (adaptivePairRun ts coord A enter rank W hreg A.card ∅).2

theorem actualAdaptivePairStream_length_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (A : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hreg : ∀ b ∈ A, RegularSquare ts p b)
    (hstable : ∀ b ∈ A, squareMate ts W b ∈ A) :
    (actualAdaptivePairStream ts coord A enter rank W hreg).length ≤ A.card / 2 := by
  classical
  have hs := adaptivePairRun_state ts coord A enter rank W hreg hstable A.card ∅
    (Finset.empty_subset A) (by intro b hb; cases hb)
  have hc := Finset.card_le_card hs.2.1
  have hcount := hs.2.2.2
  change (adaptivePairRun ts coord A enter rank W hreg A.card ∅).2.length ≤ A.card / 2
  simp only [Finset.card_empty, Nat.zero_add] at hcount
  omega

/-- The complete stream determines every actual mate in a mate-stable
regular support, using only the component seeds and source forest geometry. -/
theorem actualAdaptivePairStream_determines_mates {k : ℕ}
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
    (hstable : ∀ b ∈ A, squareMate ts W b ∈ A)
    (hseeds : ∀ a ∈ A, a ∈ roots →
      W.mate (rowFiberSlot ts a (enter a)) = V.mate (rowFiberSlot ts a (enter a)))
    (hstream : actualAdaptivePairStream ts coord A enter rank W hreg =
      actualAdaptivePairStream ts coord A enter rank V hreg') :
    ∀ b ∈ A, ∀ s : RowFiber ts b,
      W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) := by
  have hexhaust := adaptivePairRun_exhausts_source_support ts coord A enter rank W hreg A.card ∅
    (by simp)
  have hsyn := adaptivePairRun_synchronized ts coord D A roots enter rank hsource hp hq
    W V hD hD' hreg hreg' hseeds A.card ∅ (by intro b hb; cases hb) hstream
  intro b hb s
  exact hsyn.2 b (hexhaust hb) s

/-- All original square rows retained by the literal stored physical cut. -/
noncomputable def regularRowsOfCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b => (.inl b : Vertex ts) ∉ D)

theorem regularRowsOfCut_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) (b : SquareOccurrence (Shapes ts))
    (hb : b ∈ regularRowsOfCut ts D) : RegularSquare ts p b := by
  apply (square_not_mem_mateVertexCuts_iff ts W b).mp
  rw [hD]
  exact (Finset.mem_filter.mp hb).2

theorem regularRowsOfCut_mate_stable {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) (b : SquareOccurrence (Shapes ts))
    (hb : b ∈ regularRowsOfCut ts D) : squareMate ts W b ∈ regularRowsOfCut ts D := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← hD]
  apply (square_not_mem_mateVertexCuts_iff ts W _).mpr
  exact (squareMate_regular_iff ts W b).mpr (regularRowsOfCut_regular ts D W hD b hb)

/-- In the actual global regular support, the mate-stability and regularity
needed for the half-size bound follow from the stored physical cut itself. -/
theorem regularRowsOfCut_stream_length_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) :
    (actualAdaptivePairStream ts coord (regularRowsOfCut ts D) enter rank W
      (regularRowsOfCut_regular ts D W hD)).length ≤ (regularRowsOfCut ts D).card / 2 :=
  actualAdaptivePairStream_length_le ts coord (regularRowsOfCut ts D) enter rank W
    (regularRowsOfCut_regular ts D W hD) (regularRowsOfCut_mate_stable ts D W hD)

/-- The actual global regular-row stream recovers all regular mates. The
stored cut alone supplies its mate-stable support; only the source forest
and its component seed images remain as source exploration data. -/
theorem regularRowsOfCut_stream_determines_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (coord : GlobalRowCoordinates ts)
    (D : Finset (Vertex ts)) (roots : Finset (SquareOccurrence (Shapes ts)))
    (enter : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b)
    (rank : SquareOccurrence (Shapes ts) → ℕ)
    (hsource : ∀ a ∈ regularRowsOfCut ts D, a ∉ roots →
      ∃ b ∈ regularRowsOfCut ts D, rank b < rank a ∧
        ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
          Adjacent ts (.inl b) (.inr c) ∧ slotNode ts (rowFiberSlot ts a (enter a)) = c)
    {p q : TraceOverlapPattern (Shapes ts)} (hp : NoAdjacentFR p) (hq : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hseeds : ∀ a ∈ regularRowsOfCut ts D, a ∈ roots →
      W.mate (rowFiberSlot ts a (enter a)) = V.mate (rowFiberSlot ts a (enter a)))
    (hstream :
      actualAdaptivePairStream ts coord (regularRowsOfCut ts D) enter rank W
        (regularRowsOfCut_regular ts D W hD) =
      actualAdaptivePairStream ts coord (regularRowsOfCut ts D) enter rank V
        (regularRowsOfCut_regular ts D V hD')) :
    ∀ b : SquareOccurrence (Shapes ts), (.inl b : Vertex ts) ∉ D →
      ∀ s : RowFiber ts b,
        W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s) := by
  have hall := actualAdaptivePairStream_determines_mates ts coord D (regularRowsOfCut ts D)
    roots enter rank hsource hp hq W V hD hD'
    (regularRowsOfCut_regular ts D W hD) (regularRowsOfCut_regular ts D V hD')
    (regularRowsOfCut_mate_stable ts D W hD) hseeds hstream
  intro b hb s
  exact hall b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) s

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
