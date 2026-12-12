import graph.core.square
import graph.clean.block_inverse_payload

/-!
# The actual first reuse is the minimum regular-row mate block

Each row of an all-regular F source has a unique other square occurrence.
Every positive-coordinate reuse of that row lies there, and an actual mate
seed supplies such a reuse. Thus the source's canonical first receiver is
the minimum of its actual row-mate blocks.

This minimum uses every source row. It does not assert that one arbitrary
entering image identifies the minimum, or supply an online mode decision.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- A coordinate reused outside a regular source row's original block must
lie in that row's unique actual mate block. -/
theorem regular_coordinate_reuse_block_eq_squareMate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i j : Fin k) (hji : j ≠ i)
    (b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hb : RegularSquare ts p ⟨i, b⟩) (hreuse : CoordinateReusedAt p i b c j) :
    j = (squareMate ts W ⟨i, b⟩).1 := by
  obtain ⟨b', c', _, hs, _⟩ := hreuse
  exact (regularSquare_class_exclusive ts W ⟨i, b⟩ hb j b' hs).resolve_left hji

theorem squareMate_block_gt_of_F {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) (hF : FirstBlockStep p i)
    (b : Fin (Shapes ts i).squares) : i < (squareMate ts W ⟨i, b⟩).1 := by
  have hle := firstAppearance_le p.square Sigma.fst (squareMate ts W ⟨i, b⟩)
  rw [squareMate_class] at hle
  change squareFirst p ⟨i, b⟩ ≤ (squareMate ts W ⟨i, b⟩).1 at hle
  rw [hF.1 b] at hle
  exact lt_of_le_of_ne hle (squareMate_block_ne ts W ⟨i, b⟩).symm

/-- The actual seed at each source row has a positive source coordinate
and a positive reuse in its actual mate block. -/
theorem squareMate_block_has_positive_reuse {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) (b : Fin (Shapes ts i).squares) :
    ∃ c, 0 < (Shapes ts i).index b c ∧
      CoordinateReusedAt p i b c (squareMate ts W ⟨i, b⟩).1 := by
  let s : RowFiber ts ⟨i, b⟩ := (rowFiberNumbering ts ⟨i, b⟩).symm 0
  let a := rowFiberSlot ts ⟨i, b⟩ s
  refine ⟨s.1, lt_of_le_of_lt (Nat.zero_le s.2.val) s.2.isLt, ?_⟩
  change CoordinateReusedAt p i b s.1 (W.mate a).1.1
  exact ⟨(W.mate a).1.2.1, (W.mate a).1.2.2,
    lt_of_le_of_lt (Nat.zero_le (W.mate a).2.val) (W.mate a).2.isLt,
    W.mate_square_class a, W.mate_circle_class a⟩

/-- Canonical first reuse precedes every actual row-seed reuse. This
inequality itself does not require the row to be regular. -/
theorem firstReuseReceiver_le_squareMate_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hF : FirstBlockStep p i)
    (b : Fin (Shapes ts i).squares) :
    firstReuseReceiver ts d p h i ≤ (squareMate ts W ⟨i, b⟩).1 := by
  obtain ⟨_, hmin, _⟩ := firstReuseReceiver_spec ts d p h i hF
  obtain ⟨c, hc, hreuse⟩ := squareMate_block_has_positive_reuse ts W i b
  by_contra hn
  exact hmin (squareMate ts W ⟨i, b⟩).1 (squareMate_block_gt_of_F ts W i hF b)
    (lt_of_not_ge hn) b c hc hreuse

/-- For an all-regular source, the first positive reuse is attained by one
of its actual square-mate blocks. No row-time label is freely selected. -/
theorem exists_squareMate_block_eq_firstReuseReceiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i, b⟩) :
    ∃ b : Fin (Shapes ts i).squares,
      (squareMate ts W ⟨i, b⟩).1 = firstReuseReceiver ts d p h i := by
  obtain ⟨hij, _, b, c, _, hreuse⟩ := firstReuseReceiver_spec ts d p h i hF
  exact ⟨b, (regular_coordinate_reuse_block_eq_squareMate ts W i
    (firstReuseReceiver ts d p h i) (ne_of_gt hij) b c (hregular b) hreuse).symm⟩

noncomputable def regularSourceMateBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.image (fun b : Fin (Shapes ts i).squares => (squareMate ts W ⟨i, b⟩).1)

theorem regularSourceMateBlocks_nonempty {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) : (regularSourceMateBlocks ts W i).Nonempty := by
  classical
  have hsize : 0 < (Shapes ts i).squares := by
    simpa only [Shapes, FramedShape.toShape_squares, Cactus.encode_squares] using (ts i).cost_pos
  let b : Fin (Shapes ts i).squares := ⟨0, hsize⟩
  exact ⟨(squareMate ts W ⟨i, b⟩).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩

theorem firstReuseReceiver_isLeast_regularSourceMateBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i, b⟩) :
    IsLeast (↑(regularSourceMateBlocks ts W i) : Set (Fin k))
      (firstReuseReceiver ts d p h i) := by
  constructor
  · obtain ⟨b, hb⟩ := exists_squareMate_block_eq_firstReuseReceiver ts d p h W i hF hregular
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩
  · intro j hj
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    exact firstReuseReceiver_le_squareMate_block ts d p h W i hF b

/-- The canonical first receiver is exactly the finite minimum over all
source rows, rather than the image of an arbitrary one entering row. -/
theorem firstReuseReceiver_eq_min_regularSourceMateBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i, b⟩) :
    firstReuseReceiver ts d p h i =
      (regularSourceMateBlocks ts W i).min' (regularSourceMateBlocks_nonempty ts W i) := by
  have hleast := firstReuseReceiver_isLeast_regularSourceMateBlocks ts d p h W i hF hregular
  apply le_antisymm
  · exact hleast.2 (Finset.min'_mem _ _)
  · exact Finset.min'_le _ _ hleast.1

/-- Once the ACTUAL canonical receiver is known, regularity removes the
marked-pair exclusion and its R/equal-cost test decides clean membership.
This theorem does not infer the canonical receiver from one entering slot. -/
theorem cleanGoodFirstPositions_iff_firstReceiver_R_equal_cost_of_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i, b⟩) :
    i ∈ cleanGoodFirstPositions ts p ↔
      LastBlockStep p (firstReuseReceiver ts d p h i) ∧
        (ts i).cost = (ts (firstReuseReceiver ts d p h i)).cost := by
  classical
  constructor
  · intro hi
    obtain ⟨_, hgood⟩ := (mem_goodFirstPositions ts p i).mp
      (cleanGoodFirstPositions_subset ts p hi)
    have hs := nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood
    exact ⟨hs.1, hs.2.1⟩
  · rintro ⟨hR, hcost⟩
    have hgood : i ∉ exceptionalFirstReuseSources ts p := by
      intro hi
      obtain ⟨_, j, hij, hmin, hshare, hbad⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨hiq, hminq, hshareq⟩ := firstReuseReceiver_spec ts d p h i hF
      have hjq := first_reuse_receiver_unique p i j (firstReuseReceiver ts d p h i)
        hij hiq hmin hminq hshare hshareq
      rw [hjq] at hbad
      rcases hbad with hnotR | hlt
      · exact hnotR hR
      · omega
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_goodFirstPositions ts p i).mpr ⟨hF, hgood⟩, ?_⟩
    intro hm
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hm).2
    exact hregular b hb

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
