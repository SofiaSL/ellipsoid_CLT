import graph.exceptional.square_excess
import graph.clean.block_inverse_payload
import graph.wick.matching_edge_chart

/-!
# Wick

This module collects the following parts, each in its own section:

- `wick_payload`: Deficit-dependent Wick payload after clean Hermite extraction
- `wick_sharp`: A fourth-power arity budget for exceptional Wick mass
-/

/-! ## `wick_payload` -/

section

/-!
# Deficit-dependent Wick payload after clean Hermite extraction

Only exceptional square classes require high-degree Wick choices. Their
complete coordinate contraction mass costs at most an arity power with
twenty-four exponents per deficit. Every other complementary square class
retains its sharp factor two, including all index-two slot permutations.
This concerns the actual Hermite contraction count, not isomorphism counts
or the number of overlap patterns.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance exceptionalWickPayloadSquareFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance exceptionalWickPayloadCircleFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- Actual independent Wick choices at one square quotient class. -/
noncomputable def squareClassContractionPayload {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (s : Quotient p.square) : ℕ :=
  ∏ C : Quotient p.circle, overlapCoordinateContractions p (s, C)

/-- All high-degree coordinate choices, without any physical vertex labels. -/
noncomputable def exceptionalSquareContractionPayload {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) : ℕ :=
  ∏ s ∈ exceptionalSquares p, squareClassContractionPayload p s

/-- The actual regular square classes left after clean-pair extraction. -/
noncomputable def cleanRegularRemainderSquareClasses {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    Finset (Quotient p.square) :=
  (Finset.univ \ cleanGoodSquareClasses ts p) \ exceptionalSquares p

theorem overlapCoordinateContractions_le_arity_pow_degree {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (q : OverlapCoordinate p) :
    overlapCoordinateContractions p q ≤
      (2 * k + 1) ^ overlapCoordinateTotal p q := by
  have hdegree := overlapCoordinateTotal_le_index_cap_mul_arity p
    (fun i => Cactus.encode_index_le_two (ts i)) q
  exact (overlapCoordinateContractions_le_pow p q).trans
    (Nat.pow_le_pow_left (by omega : overlapCoordinateTotal p q ≤ 2 * k + 1) _)

/-- High-degree Wick multiplicity has only deficit-many arity exponents.
There is no free block label for each bad coefficient or graph row. -/
theorem exceptionalSquareContractionPayload_le_deficit_pow {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    exceptionalSquareContractionPayload p ≤
      (2 * k + 1) ^ (24 * (dimensionDeficit ts p).toNat) := by
  classical
  calc
    _ ≤ ∏ s ∈ exceptionalSquares p,
        ∏ C : Quotient p.circle, (2 * k + 1) ^ overlapCoordinateTotal p (s, C) := by
      apply Finset.prod_le_prod
      intro s _
      apply Finset.prod_le_prod
      intro C _
      exact overlapCoordinateContractions_le_arity_pow_degree ts p (s, C)
    _ = (2 * k + 1) ^ (∑ s ∈ exceptionalSquares p,
        ∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) := by
      simp_rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by omega)
      (exceptional_square_coordinate_degree_sum_le_deficit ts d p h)

/-- Every actual nonexceptional square has two appearance blocks and hence
at most two complete Wick choices, regardless of circle appearances. -/
theorem squareClassContractionPayload_le_two_of_not_exceptional {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (s : Quotient p.square)
    (hs : s ∉ exceptionalSquares p) : squareClassContractionPayload p s ≤ 2 := by
  classical
  obtain ⟨⟨i, b⟩, rfl⟩ := Quotient.exists_rep s
  obtain ⟨j, hji, b', hr⟩ := (encoded_occurrences_repeat ts d p h).1 i b
  have hlabel : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩ :=
    (Quotient.sound hr).symm
  have hi : i ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨i, b⟩, rfl, rfl⟩
  have hj : j ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨j, b'⟩, rfl, hlabel⟩
  have hupper : (appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨i, b⟩)).card ≤ 2 := by
    have hnot : ¬3 ≤ (appearanceBlocks p.square Sigma.fst
        (Quotient.mk p.square ⟨i, b⟩)).card := by
      intro hh
      exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    omega
  have hsub : ({i, j} : Finset (Fin k)) ⊆
      appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with ht | ht
    · exact ht.symm ▸ hi
    · exact (Finset.mem_singleton.mp ht).symm ▸ hj
  have hpair : appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨i, b⟩) = {i, j} := by
    exact (Finset.eq_of_subset_of_card_le hsub
      (by simpa only [Finset.card_pair (Ne.symm hji)] using hupper)).symm
  exact encoded_regularSquare_contraction_product_le_two ts d p h i j (Ne.symm hji)
    b b' hlabel hpair

theorem exceptionalSquares_disjoint_cleanGoodSquareClasses {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    Disjoint (exceptionalSquares p) (cleanGoodSquareClasses ts p) := by
  classical
  apply Finset.disjoint_left.mpr
  intro s hs hc
  obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hsi
  exact cleanGoodFirstPositions_square_not_exceptional ts p i hi b (hb.symm ▸ hs)

/-- Exact complementary split: regular rows and exceptional square rows
are distinct factors of the actual clean Hermite remainder. -/
theorem cleanGoodContractionRemainder_eq_regular_mul_exceptional {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    cleanGoodContractionRemainder ts p =
      (∏ s ∈ cleanRegularRemainderSquareClasses ts p,
        squareClassContractionPayload p s) * exceptionalSquareContractionPayload p := by
  classical
  have hsub : exceptionalSquares p ⊆ Finset.univ \ cleanGoodSquareClasses ts p := by
    intro s hs
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc =>
      (Finset.disjoint_left.mp (exceptionalSquares_disjoint_cleanGoodSquareClasses ts p))
        hs hc⟩
  exact (Finset.prod_sdiff (f := squareClassContractionPayload p) hsub).symm

/-- Sharp regular factor two is retained after all clean pair norms have
been extracted. Exceptional choices are charged only to the deficit. -/
theorem cleanGoodContractionRemainder_le_regular_pow_mul_deficit_pow {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    cleanGoodContractionRemainder ts p ≤
      2 ^ (cleanRegularRemainderSquareClasses ts p).card *
        (2 * k + 1) ^ (24 * (dimensionDeficit ts p).toNat) := by
  classical
  rw [cleanGoodContractionRemainder_eq_regular_mul_exceptional]
  apply Nat.mul_le_mul
  · calc
      _ ≤ ∏ _s ∈ cleanRegularRemainderSquareClasses ts p, 2 := by
        apply Finset.prod_le_prod
        intro s hs
        exact squareClassContractionPayload_le_two_of_not_exceptional ts d p h s
          (Finset.mem_sdiff.mp hs).2
      _ = _ := by simp
  · exact exceptionalSquareContractionPayload_le_deficit_pow ts d p h

/-- Actual global Wick mass with the clean Hermite factors kept exact. No
isomorphism multiplicity or varying-word covariance kernel is substituted. -/
theorem overlapContractionCount_le_clean_regular_exceptional {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    overlapContractionCount p ≤
      2 ^ (∑ i ∈ cleanGoodFirstPositions ts p, (ts i).leafCount) *
        (2 ^ (cleanRegularRemainderSquareClasses ts p).card *
          (2 * k + 1) ^ (24 * (dimensionDeficit ts p).toNat)) := by
  rw [overlapContractionCount_eq_clean_pair_factors ts d p h]
  exact Nat.mul_le_mul_left _
    (cleanGoodContractionRemainder_le_regular_pow_mul_deficit_pow ts d p h)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `wick_sharp` -/

section

/-!
# A fourth-power arity budget for exceptional Wick mass

At a square class with r appearances there are exactly 4r slots. Partner
deletion bounds all its Wick choices by (4r)^(2r). The four excess powers
left after charging r-2 appearances cost a fixed exponential constant.
Summing r-2 spends at most two units per dimension deficit. Thus the actual
exceptional Wick mass costs only C^delta times arity^(4 delta).

This is a bound on Wick multiplicity. It does not count overlap partitions,
boundary isomorphisms, coefficient choices, or further temporal metadata.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance exceptionalWickSharpSquareFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance exceptionalWickSharpCircleFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

theorem overlapCoordinateContractions_le_cap_pow_half {k B : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (q : OverlapCoordinate p)
    (hB : overlapCoordinateTotal p q ≤ B) :
    overlapCoordinateContractions p q ≤ B ^ (overlapCoordinateTotal p q / 2) := by
  simpa only [overlapCoordinateContractions, overlapCoordinateTotal,
    Fintype.card_sigma, Fintype.card_fin] using
    Wick.pairing_card_le_cap_pow_half
      (fun s : Σ a : OverlapIncidence τ,
        Fin (overlapCoordinateDegree p q a) => s.1) B
      (by simpa only [overlapCoordinateTotal, Fintype.card_sigma, Fintype.card_fin] using hB)

/-- A square class with r actual appearances has at most the unrestricted
pairing mass of its 4r slots. All circle-coordinate restrictions are kept
until this upper bound is taken. -/
theorem squareClassContractionPayload_le_appearance_power {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (s : Quotient p.square) :
    squareClassContractionPayload p s ≤
      (4 * (appearanceBlocks p.square Sigma.fst s).card) ^
        (2 * (appearanceBlocks p.square Sigma.fst s).card) := by
  classical
  let r := (appearanceBlocks p.square Sigma.fst s).card
  have htotal : (∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C)) = 4 * r :=
    squareClass_coordinate_degree_sum ts p s
  have hcap (C : Quotient p.circle) : overlapCoordinateTotal p (s, C) ≤ 4 * r := by
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)).trans_eq htotal
  have hc := overlapContractionCount_ne_zero_of_moment_ne_zero d p h
  have hhalf : (∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C) / 2) = 2 * r := by
    rw [← Nat.sum_div (s := Finset.univ) (f := fun C => overlapCoordinateTotal p (s, C))
      (n := 2) (fun C _ =>
        (overlapCoordinateTotal_even_of_count_ne_zero p hc (s, C)).two_dvd), htotal]
    omega
  calc
    _ ≤ ∏ C : Quotient p.circle, (4 * r) ^ (overlapCoordinateTotal p (s, C) / 2) := by
      apply Finset.prod_le_prod
      intro C _
      exact overlapCoordinateContractions_le_cap_pow_half p (s, C) (hcap C)
    _ = (4 * r) ^ (∑ C : Quotient p.circle, overlapCoordinateTotal p (s, C) / 2) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ = _ := by rw [hhalf]

private theorem exceptionalWick_appearance_power_le {r K : ℕ}
    (hr : 3 ≤ r) (hrK : r ≤ K) :
    (4 * r) ^ (2 * r) ≤ (2 ^ 24 * K ^ 2) ^ (r - 2) := by
  have hfour : (4 : ℕ) ^ (2 * r) = 2 ^ (4 * r) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have hsplit : r ^ (2 * r) = r ^ (2 * (r - 2)) * r ^ 4 := by
    rw [← pow_add]
    congr 1
    omega
  have hrfour : r ^ 4 ≤ 2 ^ (4 * r) := by
    calc
      _ ≤ (2 ^ r) ^ 4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r)).le _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  calc
    _ = (2 ^ (4 * r) * r ^ 4) * r ^ (2 * (r - 2)) := by
      rw [mul_pow, hfour, hsplit]
      ring
    _ ≤ (2 ^ (4 * r) * 2 ^ (4 * r)) * K ^ (2 * (r - 2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hrfour) (Nat.pow_le_pow_left hrK _)
    _ = 2 ^ (8 * r) * K ^ (2 * (r - 2)) := by
      have he : 4 * r + 4 * r = 8 * r := by ring
      rw [← pow_add, he]
    _ ≤ 2 ^ (24 * (r - 2)) * K ^ (2 * (r - 2)) := by
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right (by omega) (by omega : 8 * r ≤ 24 * (r - 2))
    _ = (2 ^ 24 * K ^ 2) ^ (r - 2) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]

/-- A positive arity cap makes the zero-arity case harmless. The cap is
purely combinatorial; no moment estimate or reconstruction premise is used. -/
theorem exceptionalSquareContractionPayload_le_sharp_arity_cap {k K : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hK : 0 < K) (hk : k ≤ K) :
    exceptionalSquareContractionPayload p ≤
      2 ^ (48 * (dimensionDeficit ts p).toNat) *
        K ^ (4 * (dimensionDeficit ts p).toNat) := by
  classical
  let B : ℕ := 2 ^ 24 * K ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hlocal (s : Quotient p.square) (hs : s ∈ exceptionalSquares p) :
      squareClassContractionPayload p s ≤
        B ^ ((appearanceBlocks p.square Sigma.fst s).card - 2) := by
    have hr : 3 ≤ (appearanceBlocks p.square Sigma.fst s).card :=
      (Finset.mem_filter.mp hs).2
    have hrk : (appearanceBlocks p.square Sigma.fst s).card ≤ K := by
      exact (Finset.card_le_univ _).trans (by simpa only [Fintype.card_fin] using hk)
    exact (squareClassContractionPayload_le_appearance_power ts d p h s).trans
      (exceptionalWick_appearance_power_le hr hrk)
  calc
    _ ≤ ∏ s ∈ exceptionalSquares p,
        B ^ ((appearanceBlocks p.square Sigma.fst s).card - 2) :=
      Finset.prod_le_prod (fun s hs => hlocal s hs)
    _ = B ^ (∑ s ∈ exceptionalSquares p,
        ((appearanceBlocks p.square Sigma.fst s).card - 2)) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ (2 * (dimensionDeficit ts p).toNat) := Nat.pow_le_pow_right hB
      (exceptional_square_appearance_excess_le_twice_deficit ts d p h)
    _ = _ := by
      change (2 ^ 24 * K ^ 2) ^ (2 * (dimensionDeficit ts p).toNat) = _
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have he1 : 24 * (2 * (dimensionDeficit ts p).toNat) =
          48 * (dimensionDeficit ts p).toNat := by ring
      have he2 : 2 * (2 * (dimensionDeficit ts p).toNat) =
          4 * (dimensionDeficit ts p).toNat := by ring
      rw [he1, he2]

theorem exceptionalSquareContractionPayload_le_sharp {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    exceptionalSquareContractionPayload p ≤
      2 ^ (48 * (dimensionDeficit ts p).toNat) *
        (max 1 k) ^ (4 * (dimensionDeficit ts p).toNat) :=
  exceptionalSquareContractionPayload_le_sharp_arity_cap ts d p h (by omega) (le_max_right _ _)

theorem cleanGoodContractionRemainder_le_sharp {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    cleanGoodContractionRemainder ts p ≤
      2 ^ (cleanRegularRemainderSquareClasses ts p).card *
        (2 ^ (48 * (dimensionDeficit ts p).toNat) *
          (max 1 k) ^ (4 * (dimensionDeficit ts p).toNat)) := by
  classical
  rw [cleanGoodContractionRemainder_eq_regular_mul_exceptional]
  apply Nat.mul_le_mul
  · calc
      _ ≤ ∏ _s ∈ cleanRegularRemainderSquareClasses ts p, 2 := by
        apply Finset.prod_le_prod
        intro s hs
        exact squareClassContractionPayload_le_two_of_not_exceptional ts d p h s
          (Finset.mem_sdiff.mp hs).2
      _ = _ := by simp
  · exact exceptionalSquareContractionPayload_le_sharp ts d p h

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
