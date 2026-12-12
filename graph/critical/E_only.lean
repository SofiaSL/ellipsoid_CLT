import graph.critical.original_owner_component
import graph.critical.component_positive_map
import graph.regular.component_partition
import graph.core.global_owner_budget
import graph.core.block_clamp
import graph.critical.exceptional_forest_actual
import graph.defect_port_cut

/-!
# E only

This module collects the following parts, each in its own section:

- `E_only_pair_partition`: E-only pair recognition at a C0 LAST row in a non-FIRST block
- `E_only_rooted_codes`: Actual E-only mixed rooted codes for C0 LAST rows
- `E_only_owner_budget`: The ternary rooted-code overhead spends only exceptional square rows
-/

/-! ## `E_only_pair_partition` -/

section

/-! # E-only pair recognition at a C0 LAST row in a non-FIRST block

The only owner cut used here consists of actual exceptional square rows.
Even-degree single-port confinement forces the root-owned component into
one actual mate block. Actual Wick class labels construct its positive map,
and the genuine own-port route recognizes the target unordered pair.
Neither expanded circle-cut images nor component mate references are used.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open BipartiteShape

noncomputable def exceptionalLocalRowCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) : Finset (Shapes ts i).Vertex :=
  Finset.univ.filter (fun v => match v with
    | .inl a => ¬RegularSquare ts p ⟨i,a⟩
    | .inr _ => False)

@[simp] theorem square_not_mem_exceptionalLocalRowCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (a : Fin (Shapes ts i).squares) :
    (Sum.inl a : (Shapes ts i).Vertex) ∉ exceptionalLocalRowCut ts p i ↔
      RegularSquare ts p ⟨i,a⟩ := by
  classical
  simp only [exceptionalLocalRowCut, Finset.mem_filter, Finset.mem_univ,
    true_and, not_not]

@[simp] theorem circle_not_mem_exceptionalLocalRowCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (c : Fin (Shapes ts i).circles) :
    (Sum.inr c : (Shapes ts i).Vertex) ∉ exceptionalLocalRowCut ts p i := by
  classical
  simp only [exceptionalLocalRowCut, Finset.mem_filter, Finset.mem_univ,
    true_and, not_false_eq_true]

/-- This mode depends only on the actual exceptional-row support and the
fixed original source tree. No circle class or mate-cut address enters it. -/
noncomputable def ExceptionalOwnerUncut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : SquareOccurrence (Shapes ts)) : Prop :=
  OriginalOwnerUncut (SquareTree.expand (ts b.1)) (Shapes ts b.1)
    (expandedShape_eq (ts b.1)) (exceptionalLocalRowCut ts p b.1) b.2

theorem C0_nonfirst_last_owned_component_mate_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ j, MiddleBlockStep p j → (middleCircles p j).card = 0)
    (i : Fin k) (hNF : ¬FirstBlockStep p i) (a b : Fin (Shapes ts i).squares)
    (hal : squareLast p ⟨i,a⟩ = i) (hclean : ExceptionalOwnerUncut ts p ⟨i,a⟩)
    (hb : OriginalOwnedReach (SquareTree.expand (ts i)) (Shapes ts i)
      (expandedShape_eq (ts i)) a (.inl b)) :
    (squareMate ts W ⟨i,b⟩).1 = (squareMate ts W ⟨i,a⟩).1 := by
  let t := SquareTree.expand (ts i)
  let heq := expandedShape_eq (ts i)
  let I := originalOwnedIndex t (Shapes ts i) heq a
  have hreg (b : Fin (Shapes ts i).squares) (hb : ∃ c, I b c ≠ 0) :
      RegularSquare ts p ⟨i,b⟩ := by
    obtain ⟨c,hbc⟩ := hb
    exact (square_not_mem_exceptionalLocalRowCut ts p i b).mp
      (originalOwned_edge_not_cut t (Shapes ts i) heq _ a hclean b c hbc).1
  exact (squareMate_block_eq_on_even_regular_restriction_of_not_first ts d h W hC0 i hNF I
    (originalOwnedIndex_le t (Shapes ts i) heq a)
    (originalOwned_rows_even t (Shapes ts i) heq a)
    (originalOwned_columns_even t (Shapes ts i) heq a) hreg a b
    (originalOwned_root_active t (Shapes ts i) heq a)
    (originalOwned_reached_row_active t (Shapes ts i) heq a b hb) hal hb).symm

/-- A genuine full actual Wick row transport at an E-only uncut LAST owner
in a non-FIRST block preserves the unordered exterior/own pair partition. -/
theorem C0_nonfirst_last_mateRowEquiv_partition_preserved {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ j, MiddleBlockStep p j → (middleCircles p j).card = 0)
    (i : Fin k) (hNF : ¬FirstBlockStep p i) (a : Fin (Shapes ts i).squares)
    (ha : RegularSquare ts p ⟨i,a⟩) (hal : squareLast p ⟨i,a⟩ = i)
    (hclean : ExceptionalOwnerUncut ts p ⟨i,a⟩) :
    ∀ s q : RowFiber ts ⟨i,a⟩,
      ((Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (mateRowEquiv ts W ⟨i,a⟩ ha s).1) ↔
        (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (mateRowEquiv ts W ⟨i,a⟩ ha q).1)) ↔
      ((Shapes ts i).ExteriorVertex a (.inr s.1) ↔
        (Shapes ts i).ExteriorVertex a (.inr q.1)) := by
  classical
  let t := SquareTree.expand (ts i)
  let heq := expandedShape_eq (ts i)
  let D := originalOwnedComponentCut t (Shapes ts i) heq a
  let f := mateRowEquiv ts W ⟨i,a⟩ ha
  have hregular (b : Fin (Shapes ts i).squares)
      (hb : (Sum.inl b : (Shapes ts i).Vertex) ∉ D) : RegularSquare ts p ⟨i,b⟩ := by
    exact (square_not_mem_exceptionalLocalRowCut ts p i b).mp
      (originalOwned_reach_not_cut t (Shapes ts i) heq _ a hclean
        ((not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mp hb))
  have htarget (b : Fin (Shapes ts i).squares)
      (hb : (Sum.inl b : (Shapes ts i).Vertex) ∉ D) :
      (squareMate ts W ⟨i,b⟩).1 = (squareMate ts W ⟨i,a⟩).1 :=
    C0_nonfirst_last_owned_component_mate_block ts d h W hC0 i hNF a b hal hclean
      ((not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mp hb)
  have hcircle (c : Fin (Shapes ts i).circles)
      (hc : (Sum.inr c : (Shapes ts i).Vertex) ∉ D) :
      ∃ b : Fin (Shapes ts i).squares,
        (Sum.inl b : (Shapes ts i).Vertex) ∉ D ∧ (Shapes ts i).index b c ≠ 0 := by
    obtain ⟨b,hb,hbc⟩ := originalOwned_circle_neighbor t (Shapes ts i) heq a c
      ((not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mp hc)
    refine ⟨b,(not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mpr hb,?_⟩
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hbc)
      (originalOwnedIndex_le t (Shapes ts i) heq a b c))
  obtain ⟨e,heA,heC⟩ := actual_cut_positive_map_of_mate_block ts W i
    (squareMate ts W ⟨i,a⟩).1 D hregular htarget hcircle
  have haD : (Sum.inl a : (Shapes ts i).Vertex) ∉ D :=
    (not_mem_originalOwnedComponentCut t (Shapes ts i) heq a _).mpr .refl
  let aD : {b : Fin (Shapes ts i).squares // (Sum.inl b : (Shapes ts i).Vertex) ∉ D} := ⟨a,haD⟩
  have heRoot : e.square aD = (squareMate ts W ⟨i,a⟩).2 := by
    apply p.square_injective (squareMate ts W ⟨i,a⟩).1
    exact Quotient.exact ((heA aD).trans (squareMate_class ts W ⟨i,a⟩).symm)
  have hconstant (s q : RowFiber ts ⟨i,a⟩)
      (hs : ¬(Shapes ts i).ExteriorVertex a (.inr s.1))
      (hq : ¬(Shapes ts i).ExteriorVertex a (.inr q.1)) :
      (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (f s).1) ↔
        (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (f q).1) := by
    let R := (originalOwnedShape t (Shapes ts i) heq a).AvoidStep (.inl a)
    have hdomain (v : (Shapes ts i).Vertex)
        (hv : Relation.ReflTransGen R (.inr s.1) v) : v ∉ D :=
      (not_mem_originalOwnedComponentCut t (Shapes ts i) heq a v).mpr
        (originalOwned_own_route_in_component t (Shapes ts i) heq a s hs hv)
    have hroute := originalOwned_own_route t (Shapes ts i) heq a s q hs hq
    have hmap := e.reachAvoid_map_of_domain aD R
      (fun _ _ hstep => ⟨hstep.1,hstep.2.1,
        originalOwned_adjacent_original t (Shapes ts i) heq a hstep.2.2⟩)
      (.inr s.1) hdomain hroute
    have hsD := hdomain (.inr s.1) .refl
    have hqD := hdomain (.inr q.1) hroute
    have hfs : (f s).1 = e.circle ⟨s.1,hsD⟩ := by
      apply p.circle_injective (squareMate ts W ⟨i,a⟩).1
      exact Quotient.exact ((mateRowEquiv_circle_class ts W ⟨i,a⟩ ha s).trans
        (heC ⟨s.1,hsD⟩).symm)
    have hfq : (f q).1 = e.circle ⟨q.1,hqD⟩ := by
      apply p.circle_injective (squareMate ts W ⟨i,a⟩).1
      exact Quotient.exact ((mateRowEquiv_circle_class ts W ⟨i,a⟩ ha q).trans
        (heC ⟨q.1,hqD⟩).symm)
    change (Shapes ts (squareMate ts W ⟨i,a⟩).1).ReachAvoid (.inl (e.square aD))
      (.inr (e.circle ⟨s.1,hsD⟩)) (.inr (e.circle ⟨q.1,hqD⟩)) at hmap
    rw [heRoot] at hmap
    rw [hfs,hfq]
    exact ⟨fun hx => hx.append hmap,fun hy => hy.append hmap.symm⟩
  have hp := preserves_pairs_of_one_side_constant f
    (fun s => ¬(Shapes ts i).ExteriorVertex a (.inr s.1))
    (fun s => (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex
      (squareMate ts W ⟨i,a⟩).2 (.inr s.1))
    (by
      convert card_descendantRowSlot (Cactus.encode_parentPairs (ts i) a)
        (Cactus.encode_row_sum (ts i) a) using 1; congr!)
    (by
      convert card_parentRowSlot
        (Cactus.encode_parentPairs (ts (squareMate ts W ⟨i,a⟩).1) (squareMate ts W ⟨i,a⟩).2)
        using 1)
    (by
      convert card_descendantRowSlot
        (Cactus.encode_parentPairs (ts (squareMate ts W ⟨i,a⟩).1) (squareMate ts W ⟨i,a⟩).2)
        (Cactus.encode_row_sum (ts (squareMate ts W ⟨i,a⟩).1) (squareMate ts W ⟨i,a⟩).2)
        using 1) hconstant
  intro s q
  simpa only [not_iff_not] using hp s q

theorem C0_nonfirst_last_normalizedMateStar_preservesPairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ j, MiddleBlockStep p j → (middleCircles p j).card = 0)
    (i : Fin k) (hNF : ¬FirstBlockStep p i) (a : Fin (Shapes ts i).squares)
    (ha : RegularSquare ts p ⟨i,a⟩) (hal : squareLast p ⟨i,a⟩ = i)
    (hclean : ExceptionalOwnerUncut ts p ⟨i,a⟩) :
    FourSlot.PreservesPairs
      (normalizedMateStar ts (globalPairRowCoordinates ts) W ⟨i,a⟩ ha) := by
  intro x y
  let coord := globalPairRowCoordinates ts
  let f := mateRowEquiv ts W ⟨i,a⟩ ha
  change (coord (squareMate ts W ⟨i,a⟩) (f ((coord ⟨i,a⟩).symm x))).1 =
      (coord (squareMate ts W ⟨i,a⟩) (f ((coord ⟨i,a⟩).symm y))).1 ↔ x.1 = y.1
  calc
    _ ↔ ((Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (f ((coord ⟨i,a⟩).symm x)).1) ↔
        (Shapes ts (squareMate ts W ⟨i,a⟩).1).ExteriorVertex (squareMate ts W ⟨i,a⟩).2
          (.inr (f ((coord ⟨i,a⟩).symm y)).1)) :=
      globalPairRowCoordinates_fst_eq_iff ts (squareMate ts W ⟨i,a⟩) _ _
    _ ↔ ((Shapes ts i).ExteriorVertex a (.inr ((coord ⟨i,a⟩).symm x).1) ↔
        (Shapes ts i).ExteriorVertex a (.inr ((coord ⟨i,a⟩).symm y).1)) :=
      C0_nonfirst_last_mateRowEquiv_partition_preserved ts d h W hC0 i hNF a ha hal hclean _ _
    _ ↔ (coord ⟨i,a⟩ ((coord ⟨i,a⟩).symm x)).1 =
        (coord ⟨i,a⟩ ((coord ⟨i,a⟩).symm y)).1 :=
      (globalPairRowCoordinates_fst_eq_iff ts ⟨i,a⟩ _ _).symm
    _ ↔ _ := by simp only [Equiv.apply_symm_apply]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `E_only_rooted_codes` -/

section

/-! # Actual E-only mixed rooted codes for C0 LAST rows

Each regular LAST row in a non-FIRST block uses one binary rooted symbol.
Only owners hit by the literal exceptional-square support use one additional
ternary symbol. The entering original slot is a parameter of this local
codebook, not a saved target reference. The canonical E-component forest
will provide that same source slot in the global chronological decoder.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem exceptionalLocalRowCut_eq_of_regular_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b) (i : Fin k) :
    exceptionalLocalRowCut ts p i = exceptionalLocalRowCut ts q i := by
  classical
  ext v
  cases v with
  | inl a =>
    simp only [exceptionalLocalRowCut,Finset.mem_filter,Finset.mem_univ,true_and]
    exact not_congr (hreg ⟨i,a⟩)
  | inr c =>
    simp only [exceptionalLocalRowCut,Finset.mem_filter,Finset.mem_univ,true_and]

theorem exceptionalOwnerUncut_iff_of_regular_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p q : TraceOverlapPattern (Shapes ts)}
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (b : SquareOccurrence (Shapes ts)) :
    ExceptionalOwnerUncut ts p b ↔ ExceptionalOwnerUncut ts q b := by
  unfold ExceptionalOwnerUncut
  rw [exceptionalLocalRowCut_eq_of_regular_iff ts hreg b.1]

theorem last_row_source_not_first {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (b : SquareOccurrence (Shapes ts)) (hl : squareLast p b = b.1) :
    ¬FirstBlockStep p b.1 := by
  have hstrict := square_first_lt_last d p (fun i => Cactus.encode_index_le_two (ts i))
    (fun i => Cactus.encode_square_not_isolated (ts i)) h b
  rw [hl] at hstrict
  intro hF
  exact ne_of_lt hstrict (hF.1 b.2)

noncomputable def C0LastRootedCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hNF : ¬FirstBlockStep p b.1) (hl : squareLast p b = b.1)
    (enter : RowFiber ts b) : Fin 2 × Option (Fin 3) :=
  if hg : ExceptionalOwnerUncut ts p b then
    ⟨FourSlot.rootedPairCode (globalPairRowCoordinates ts b enter)
      (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb)
      (C0_nonfirst_last_normalizedMateStar_preservesPairs ts d h W hC0 b.1 hNF b.2 hb hl hg),none⟩
  else
    let c := rootedSixSplit (FourSlot.rootedCode (globalPairRowCoordinates ts b enter)
      (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb))
    ⟨c.1,some c.2⟩

@[simp] theorem C0LastRootedCode_secondary_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hNF : ¬FirstBlockStep p b.1) (hl : squareLast p b = b.1) (enter : RowFiber ts b) :
    (C0LastRootedCode ts d h W hC0 b hb hNF hl enter).2 = none ↔
      ExceptionalOwnerUncut ts p b := by
  by_cases hg : ExceptionalOwnerUncut ts p b <;> simp [C0LastRootedCode,hg]

/-- The source cut determines which branch is used on both inputs. Once
the canonical entering mate has been derived, this actual mixed symbol
recovers every original Hermite slot on both partner rows. -/
theorem C0LastRootedCode_determines_pair {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card = 0)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b)
    (hNF : ¬FirstBlockStep p b.1) (hNF' : ¬FirstBlockStep q b.1)
    (hl : squareLast p b = b.1) (hl' : squareLast q b = b.1)
    (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : C0LastRootedCode ts d hp W hCp b hb hNF hl enter =
      C0LastRootedCode ts d hq V hCq b hb' hNF' hl' enter) :
    squareMate ts W b = squareMate ts V b ∧
      (∀ s : RowFiber ts b, W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s)) ∧
      (∀ s : RowFiber ts (squareMate ts W b),
        W.mate (rowFiberSlot ts (squareMate ts W b) s) =
          V.mate (rowFiberSlot ts (squareMate ts W b) s)) := by
  by_cases hg : ExceptionalOwnerUncut ts p b
  · have hg' := (exceptionalOwnerUncut_iff_of_regular_iff ts hreg b).mp hg
    have hpair := congrArg Prod.fst hc
    simp only [C0LastRootedCode,dite_eq_left hg,dite_eq_left hg'] at hpair
    have hsq := congrArg (slotSquare ts) he
    rw [mateRowEquiv_actual_slot ts W b hb,mateRowEquiv_actual_slot ts V b hb',
      slotSquare_rowFiberSlot,slotSquare_rowFiberSlot] at hsq
    have henter := congrArg (originalSlotCoordinate ts (globalPairRowCoordinates ts)) he
    rw [originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) W b hb,
      originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) V b hb'] at henter
    have hstar := FourSlot.rootedPairCode_determines (globalPairRowCoordinates ts b enter)
      (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb)
      (normalizedMateStar ts (globalPairRowCoordinates ts) V b hb')
      (C0_nonfirst_last_normalizedMateStar_preservesPairs ts d hp W hCp b.1 hNF b.2 hb hl hg)
      (C0_nonfirst_last_normalizedMateStar_preservesPairs ts d hq V hCq b.1 hNF' b.2 hb' hl' hg')
      henter hpair
    have hrow := row_mates_eq_of_square_star_eq ts (globalPairRowCoordinates ts)
      W V b hb hb' hsq hstar
    exact ⟨hsq,hrow,partner_row_mates_eq_of_row_mates_eq ts W V b hb hrow⟩
  · have hg' : ¬ExceptionalOwnerUncut ts q b :=
      fun h => hg ((exceptionalOwnerUncut_iff_of_regular_iff ts hreg b).mpr h)
    have hsplit := hc
    simp only [C0LastRootedCode,dite_eq_right hg,dite_eq_right hg'] at hsplit
    have hfirst := congrArg Prod.fst hsplit
    have hsecond := Option.some.inj (congrArg Prod.snd hsplit)
    have hsix := rootedSixSplit.injective (Prod.ext hfirst hsecond)
    exact row_pair_mates_eq_of_enter_and_rootedCode ts (globalPairRowCoordinates ts)
      W V b hb hb' enter he hsix

/-- A total source function avoids dependent proof fields in an actual
record. Its default is used only outside the regular-LAST source support.
The source entering slot still comes from the fixed E-component forest. -/
noncomputable def actualC0LastRootedCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (b : SquareOccurrence (Shapes ts)) (enter : RowFiber ts b) : Fin 2 × Option (Fin 3) :=
  if hb : RegularSquare ts p b then
    if hl : squareLast p b = b.1 then
      C0LastRootedCode ts d h W hC0 b hb (last_row_source_not_first ts d h b hl) hl enter
    else ⟨0,none⟩
  else ⟨0,none⟩

theorem actualC0LastRootedCode_eq_of_regular_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hl : squareLast p b = b.1) (enter : RowFiber ts b) :
    actualC0LastRootedCode ts d h W hC0 b enter =
      C0LastRootedCode ts d h W hC0 b hb (last_row_source_not_first ts d h b hl) hl enter := by
  simp only [actualC0LastRootedCode,dite_eq_left hb,dite_eq_left hl]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `E_only_owner_budget` -/

section

/-!
# The ternary rooted-code overhead spends only exceptional square rows

The new good/bad owner mode is the existing source-only owner test with the
physical cut consisting exactly of exceptional square occurrences. Therefore
at most four bad owners are charged per exceptional row. At critical C0
this is at most twelve per S step, without any old circle-cut references.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def exceptionalSquarePhysicalCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    Finset (Vertex ts) := (exceptionalSquareOccurrences p).image Sum.inl

theorem sourceLocalVertexCut_exceptionalSquares {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :
    sourceLocalVertexCut ts (exceptionalSquarePhysicalCut ts p) i=exceptionalLocalRowCut ts p i := by
  ext v
  simp only [sourceLocalVertexCut,exceptionalLocalRowCut,Finset.mem_filter,Finset.mem_univ,true_and]
  cases v with
  | inl a =>
    simp only [localVertex,exceptionalSquarePhysicalCut,Finset.mem_image,Sum.inl.injEq,
      exists_eq_right]
    simp only [exceptionalSquareOccurrences,exceptionalOccurrences,Finset.mem_filter,
      Finset.mem_univ,true_and,RegularSquare,exceptionalSquares,not_not]
  | inr c =>
    simp [localVertex,exceptionalSquarePhysicalCut,Finset.mem_image]

theorem sourceRowOwnerUncut_exceptionalSquares {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (b : SquareOccurrence (Shapes ts)) :
    sourceRowOwnerUncut ts (exceptionalSquarePhysicalCut ts p) b ↔ ExceptionalOwnerUncut ts p b := by
  unfold sourceRowOwnerUncut ExceptionalOwnerUncut OriginalOwnerUncut
  rw [sourceLocalVertexCut_exceptionalSquares]

noncomputable def exceptionalBadOwnerRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    Finset (SquareOccurrence (Shapes ts)) := Finset.univ.filter (fun b => ¬ExceptionalOwnerUncut ts p b)

theorem exceptionalBadOwnerRows_eq_sourceBadOwnerRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    exceptionalBadOwnerRows ts p=sourceBadOwnerRows ts (exceptionalSquarePhysicalCut ts p) := by
  ext b
  simp only [exceptionalBadOwnerRows,sourceBadOwnerRows,Finset.mem_filter,Finset.mem_univ,
    true_and,sourceRowOwnerUncut_exceptionalSquares]

theorem exceptionalBadOwnerRows_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    (exceptionalBadOwnerRows ts p).card ≤ 4*(exceptionalSquareOccurrences p).card := by
  rw [exceptionalBadOwnerRows_eq_sourceBadOwnerRows]
  have hh := sourceBadOwnerRows_card_le_mixed ts (exceptionalSquarePhysicalCut ts p)
  have hl : (exceptionalSquarePhysicalCut ts p).toLeft=exceptionalSquareOccurrences p := by
    ext b
    simp only [Finset.mem_toLeft,exceptionalSquarePhysicalCut,Finset.mem_image,
      Sum.inl.injEq,exists_eq_right]
  have hr : (exceptionalSquarePhysicalCut ts p).toRight=∅ := by
    ext c
    simp [Finset.mem_toRight,exceptionalSquarePhysicalCut,Finset.mem_image]
  simpa only [hl,hr,Finset.card_empty,mul_zero,add_zero] using hh

/-- The entire nonbinary mode overhead is constant per critical S step. -/
theorem exceptionalBadOwnerRows_card_le_critical_C0 {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p≠0)
    (hcritical : (middleStepCount p : ℤ)=2*dimensionDeficit ts p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0) :
    (exceptionalBadOwnerRows ts p).card ≤ 12*middleStepCount p := by
  have he := exceptionalOccurrences_card_le_three_middle p.square Sigma.fst (by
    rintro ⟨i,a⟩ ⟨j,b⟩ hij hab
    change i=j at hij
    subst j
    have he := p.square_injective i a b hab
    subst b
    rfl)
  change (exceptionalSquareOccurrences p).card ≤ 3*(middleOccurrences p.square Sigma.fst).card at he
  rw [middleOccurrences_card_eq_middleStepCount_of_critical_C0 ts d p hp hcritical hC0] at he
  have hb := exceptionalBadOwnerRows_card_le ts p
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
