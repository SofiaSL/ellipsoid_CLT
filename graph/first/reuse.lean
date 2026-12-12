import graph.nonideal_source_budget
import graph.regular.component_partition
import graph.block.peak_existence

/-!
# Reuse

This module collects the following parts, each in its own section:

- `reuse_matching`: Exact coordinate matching at an F block's first R reuse
- `reuse_square_embedding`: Complete source embedding at a first R reuse
- `reuse_boundary_closure`: A first R reuse touching an outer receiver circle fills the receiver
- `reuse_dichotomy`: Actual coefficient partners outside the first-reuse ticket budget
-/

/-! ## `reuse_matching` -/

section

/-!
# Exact coordinate matching at an F block's first R reuse

A positive source coordinate cannot occur before its F source, between its
source and first reuse, or after its R receiver. Zero-index incidences at the
same two quotient vertices may still occur in intermediate blocks; they are
kept and contribute the constant Hermite factor one. Orthogonality therefore
forces equality of the two actual nonzero Fourier indices. An R first reuse
also contains every active source coordinate, by the partial-reuse separator.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Two-block orthogonality requires exclusivity only of positive incidences.
Other occurrences of the same endpoint classes with index zero contribute one
and do not invalidate the matching conclusion. -/
theorem twoBlock_positive_coordinate_index_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (c : Fin (τ i).circles)
    (b' : Fin (τ j).squares) (c' : Fin (τ j).circles)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hc : Quotient.mk p.circle ⟨j, c'⟩ = Quotient.mk p.circle ⟨i, c⟩)
    (honly : ∀ t a e, 0 < (τ t).index a e →
      Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩ → t = i ∨ t = j) :
    (τ i).index b c = (τ j).index b' c' := by
  classical
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (τ t).squares, ∏ e : Fin (τ t).circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
          Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩
        then (sampleHermite d ((τ t).index a e)).eval x else 1) =
      (sampleHermite d ((τ i).index b c)).eval x *
        (sampleHermite d ((τ j).index b' c')).eval x := by
    rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
    · rw [coordinateBlockProduct_eq d p i b c _ _ rfl rfl,
        coordinateBlockProduct_eq d p j b' c' _ _ hs hc]
    · intro t _ hti
      apply Finset.prod_eq_one
      intro a _
      apply Finset.prod_eq_one
      intro e _
      split_ifs with he
      · by_cases hz : (τ t).index a e = 0
        · simp only [hz, sampleHermite_zero, Polynomial.eval_one]
        · exact False.elim ((honly t a e (Nat.pos_of_ne_zero hz) he.1 he.2).elim hti.1 hti.2)
      · rfl
  by_contra hne
  have hz : overlapCoordinateMoment d p (Quotient.mk p.square ⟨i, b⟩)
      (Quotient.mk p.circle ⟨i, c⟩) = 0 := by
    unfold overlapCoordinateMoment
    simp_rw [hprod]
    have hfin : (⟨(τ i).index b c, by have := hindex i b c; omega⟩ : Fin 3) ≠
        ⟨(τ j).index b' c', by have := hindex j b' c'; omega⟩ := by
      intro heq
      exact hne (congrArg Fin.val heq)
    simpa only [hfin, ite_false] using sampleHermite_orthogonal d
      (⟨(τ i).index b c, by have := hindex i b c; omega⟩ : Fin 3)
      (⟨(τ j).index b' c', by have := hindex j b' c'; omega⟩ : Fin 3)
  exact overlapCoordinateMoment_ne_zero p h _ _ hz

/-- A positive source coordinate shared with its first R receiver has no
positive occurrence at any third block, even if its endpoint classes occur
there with index zero. -/
theorem first_reuse_R_positive_coordinate_exclusive {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (b : Fin (τ i).squares) (c : Fin (τ i).circles)
    (b' : Fin (τ j).squares) (hpos : 0 < (τ i).index b c)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (t : Fin k) (a : Fin (τ t).squares) (e : Fin (τ t).circles)
    (hp : 0 < (τ t).index a e)
    (ha : Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩)
    (he : Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩) :
    t = i ∨ t = j := by
  have hfirst := firstAppearance_le p.square Sigma.fst (⟨t, a⟩ : SquareOccurrence τ)
  have hlast := le_lastAppearance p.square Sigma.fst (⟨t, a⟩ : SquareOccurrence τ)
  have hfirst_eq : squareFirst p ⟨t, a⟩ = i := by
    change firstAppearance p.square Sigma.fst (Quotient.mk p.square ⟨t, a⟩) = i
    rw [ha]
    exact hF.1 b
  have hlast_eq : squareLast p ⟨t, a⟩ = j := by
    change lastAppearance p.square Sigma.fst (Quotient.mk p.square ⟨t, a⟩) = j
    rw [ha, ← hs]
    exact hR.1 b'
  change squareFirst p ⟨t, a⟩ ≤ t at hfirst
  change t ≤ squareLast p ⟨t, a⟩ at hlast
  rw [hfirst_eq] at hfirst
  rw [hlast_eq] at hlast
  by_cases hti : t = i
  · exact Or.inl hti
  by_cases htj : t = j
  · exact Or.inr htj
  have hit : i < t := lt_of_le_of_ne hfirst (Ne.symm hti)
  have htj' : t < j := lt_of_le_of_ne hlast htj
  exact False.elim (hmin t hit htj' b c hpos ⟨a, e, hp, ha, he⟩)

/-- Nonzero actual overlap determines the Fourier index at the first R reuse;
no graph-isomorphism or two-appearance vertex-class assumption is needed. -/
theorem first_reuse_R_index_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (b : Fin (τ i).squares) (c : Fin (τ i).circles)
    (b' : Fin (τ j).squares) (c' : Fin (τ j).circles)
    (hpos : 0 < (τ i).index b c)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hc : Quotient.mk p.circle ⟨j, c'⟩ = Quotient.mk p.circle ⟨i, c⟩) :
    (τ i).index b c = (τ j).index b' c' :=
  twoBlock_positive_coordinate_index_eq d p hindex h i j (ne_of_lt hij) b c b' c' hs hc
    (first_reuse_R_positive_coordinate_exclusive p i j hF hR hmin b c b' hpos hs)

/-- A first R reuse contains every active source coordinate: a missing one
would create a middle separator of weight at least two at the R block. -/
theorem first_reuse_R_contains_source {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j) :
    ∀ b e, 0 < (Cactus.encode (ts i)).toShape.index b e → CoordinateReusedAt p i b e j := by
  classical
  intro b e he
  by_contra hn
  have hgap := partial_first_reuse_has_gap ts d p h i j hF hij hmin hshare ⟨b, e, he, hn⟩
  have hweight := lastBlock_middle_weight_le_one p j hR
  omega

/-- Every active coordinate of the F source has a unique target coordinate
with the same actual endpoint classes and exactly the same Hermite index. -/
theorem first_reuse_R_exact_coordinate_partner {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j)
    (b : Fin (Cactus.encode (ts i)).toShape.squares)
    (e : Fin (Cactus.encode (ts i)).toShape.circles)
    (he : 0 < (Cactus.encode (ts i)).toShape.index b e) :
    ∃! q : Fin (Cactus.encode (ts j)).toShape.squares × Fin (Cactus.encode (ts j)).toShape.circles,
      Quotient.mk p.square ⟨j, q.1⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
      Quotient.mk p.circle ⟨j, q.2⟩ = Quotient.mk p.circle ⟨i, e⟩ ∧
      (Cactus.encode (ts i)).toShape.index b e = (Cactus.encode (ts j)).toShape.index q.1 q.2 := by
  obtain ⟨b', e', _, hs, hc⟩ := first_reuse_R_contains_source ts d p h i j hij hF hR hmin hshare b e he
  have hidx := first_reuse_R_index_eq d p (fun t => Cactus.encode_index_le_two (ts t))
    h i j hij hF hR hmin b e b' e' he hs hc
  refine ⟨(b', e'), ⟨hs, hc, hidx⟩, ?_⟩
  intro q hq
  apply Prod.ext
  · exact p.square_injective j q.1 b' (Quotient.exact (hq.1.trans hs.symm))
  · exact p.circle_injective j q.2 e' (Quotient.exact (hq.2.1.trans hc.symm))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `reuse_square_embedding` -/

section

/-!
# Complete source embedding at a first R reuse

First-reuse matching identifies every positive source index. Since each
encoded square has total Fourier degree four, no degree remains for extra
entries in an image row. Thus the actual quotient labels define a row-closed
induced embedding of the complete source array, including its zero entries.
This gives cost monotonicity. Equal cost makes both vertex maps bijective;
the two outer circles are preserved as an unordered pair. No directed
boundary orientation is assumed for a nonadjacent first reuse.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The actual vertex labels at a first R reuse determine a complete induced
embedding; every nonzero entry in an image row comes from the source. -/
theorem first_reuse_R_row_closed_embedding {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
      CoordinateReusedAt p i b c j) :
    ∃ e : BipartiteShape.Embedding (Cactus.encode (ts i)).toShape
        (Cactus.encode (ts j)).toShape,
      e.RowSurjective ∧
      (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩) := by
  classical
  have hsupport := first_reuse_R_contains_source ts d p h i j hij hF hR hmin hshare
  have hs (b : Fin (Cactus.encode (ts i)).toShape.squares) :
      ∃ b', Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩ := by
    obtain ⟨c, hc⟩ := Cactus.encode_square_not_isolated (ts i) b
    obtain ⟨b', c', _, hb', _⟩ := hsupport b c (Nat.pos_of_ne_zero hc)
    exact ⟨b', hb'⟩
  have hc (c : Fin (Cactus.encode (ts i)).toShape.circles) :
      ∃ c', Quotient.mk p.circle ⟨j, c'⟩ = Quotient.mk p.circle ⟨i, c⟩ := by
    obtain ⟨b, hb⟩ := Cactus.encode_circle_not_isolated (ts i) c
    obtain ⟨b', c', _, _, hc'⟩ := hsupport b c (Nat.pos_of_ne_zero hb)
    exact ⟨c', hc'⟩
  let s : Fin (Cactus.encode (ts i)).toShape.squares ↪
      Fin (Cactus.encode (ts j)).toShape.squares :=
    ⟨fun b => (hs b).choose, by
      intro a b hab
      apply p.square_injective i a b
      apply Quotient.exact
      exact ((hs a).choose_spec.symm.trans
        (congrArg (fun v => Quotient.mk p.square ⟨j, v⟩) hab)).trans (hs b).choose_spec⟩
  let c : Fin (Cactus.encode (ts i)).toShape.circles ↪
      Fin (Cactus.encode (ts j)).toShape.circles :=
    ⟨fun a => (hc a).choose, by
      intro a b hab
      apply p.circle_injective i a b
      apply Quotient.exact
      exact ((hc a).choose_spec.symm.trans
        (congrArg (fun v => Quotient.mk p.circle ⟨j, v⟩) hab)).trans (hc b).choose_spec⟩
  have hsq (b) : Quotient.mk p.square ⟨j, s b⟩ = Quotient.mk p.square ⟨i, b⟩ :=
    (hs b).choose_spec
  have hci (a) : Quotient.mk p.circle ⟨j, c a⟩ = Quotient.mk p.circle ⟨i, a⟩ :=
    (hc a).choose_spec
  have hpos (b a) (ha : 0 < (Cactus.encode (ts i)).toShape.index b a) :
      (Cactus.encode (ts i)).toShape.index b a =
        (Cactus.encode (ts j)).toShape.index (s b) (c a) :=
    first_reuse_R_index_eq d p (fun t => Cactus.encode_index_le_two (ts t))
      h i j hij hF hR hmin b a (s b) (c a) ha (hsq b) (hci a)
  have hle (b a) : (Cactus.encode (ts i)).toShape.index b a ≤
      (Cactus.encode (ts j)).toShape.index (s b) (c a) := by
    by_cases ha : (Cactus.encode (ts i)).toShape.index b a = 0
    · simp only [ha, Nat.zero_le]
    · exact le_of_eq (hpos b a (Nat.pos_of_ne_zero ha))
  have hsum (b) :
      (∑ a, (Cactus.encode (ts j)).toShape.index (s b) (c a)) =
        ∑ a, (Cactus.encode (ts j)).toShape.index (s b) a := by
    have hlow := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hle b a)
    have hupp := embedding_sum_le c
      (fun a => (Cactus.encode (ts j)).toShape.index (s b) a)
    have hirow := Cactus.encode_row_sum (ts i) b
    have hjrow := Cactus.encode_row_sum (ts j) (s b)
    change (∑ a, (Cactus.encode (ts i)).toShape.index b a) = 4 at hirow
    change (∑ a, (Cactus.encode (ts j)).toShape.index (s b) a) = 4 at hjrow
    omega
  have hedge (b a) : (Cactus.encode (ts j)).toShape.index (s b) (c a) =
      (Cactus.encode (ts i)).toShape.index b a := by
    have heq : (∑ a, (Cactus.encode (ts i)).toShape.index b a) =
        ∑ a, (Cactus.encode (ts j)).toShape.index (s b) (c a) := by
      rw [hsum]
      exact (Cactus.encode_row_sum (ts i) b).trans
        (Cactus.encode_row_sum (ts j) (s b)).symm
    exact ((Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ Finset.univ) => hle b a)).mp
      heq a (Finset.mem_univ _)).symm
  let e : BipartiteShape.Embedding (Cactus.encode (ts i)).toShape
      (Cactus.encode (ts j)).toShape := { square := s, circle := c, edge := hedge }
  refine ⟨e, ?_, hsq, hci⟩
  intro b a ha
  exact embedding_sum_saturated c
    (fun a => (Cactus.encode (ts j)).toShape.index (s b) a) (hsum b) a ha

/-- A first R receiver is at least as large as its F source. -/
theorem first_reuse_R_cost_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
      CoordinateReusedAt p i b c j) :
    (ts i).cost ≤ (ts j).cost := by
  obtain ⟨e, _, _, _⟩ := first_reuse_R_row_closed_embedding ts d p h i j hij hF hR hmin hshare
  have hcard := Fintype.card_le_of_injective e.square e.square.injective
  simpa only [Fintype.card_fin, FramedShape.toShape_squares, Cactus.encode_squares] using hcard

/-- Equal cost upgrades the actual quotient-consistent vertex injections to
bijections preserving the complete Fourier index array. These equivalences
do not yet specify an orientation of the two outer circles. -/
theorem first_reuse_R_equal_cost_equivs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
      CoordinateReusedAt p i b c j)
    (hcost : (ts i).cost = (ts j).cost) :
    ∃ es : Fin (Cactus.encode (ts i)).toShape.squares ≃
        Fin (Cactus.encode (ts j)).toShape.squares,
      ∃ ec : Fin (Cactus.encode (ts i)).toShape.circles ≃
          Fin (Cactus.encode (ts j)).toShape.circles,
        (∀ b, Quotient.mk p.square ⟨j, es b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
        (∀ c, Quotient.mk p.circle ⟨j, ec c⟩ = Quotient.mk p.circle ⟨i, c⟩) ∧
        (∀ b c, (Cactus.encode (ts j)).toShape.index (es b) (ec c) =
          (Cactus.encode (ts i)).toShape.index b c) := by
  obtain ⟨e, _, hs, hc⟩ := first_reuse_R_row_closed_embedding ts d p h i j hij hF hR hmin hshare
  have hscard : Fintype.card (Fin (Cactus.encode (ts i)).toShape.squares) =
      Fintype.card (Fin (Cactus.encode (ts j)).toShape.squares) := by
    simpa only [Fintype.card_fin, FramedShape.toShape_squares, Cactus.encode_squares] using hcost
  have hccard : Fintype.card (Fin (Cactus.encode (ts i)).toShape.circles) =
      Fintype.card (Fin (Cactus.encode (ts j)).toShape.circles) := by
    simp only [Fintype.card_fin, Cactus.encode_circles, hcost]
  let es := Equiv.ofBijective e.square
    ((Fintype.bijective_iff_injective_and_card e.square).mpr ⟨e.square.injective, hscard⟩)
  let ec := Equiv.ofBijective e.circle
    ((Fintype.bijective_iff_injective_and_card e.circle).mpr ⟨e.circle.injective, hccard⟩)
  exact ⟨es, ec, hs, hc, e.edge⟩

/-- A complete index-preserving pair of vertex equivalences recognizes the
outer circles by degree one, hence preserves their unordered pair. -/
private theorem firstReuse_equivs_boundary (t u : Quantitative.DerivationTree)
    (es : Fin (Cactus.encode t).toShape.squares ≃ Fin (Cactus.encode u).toShape.squares)
    (ec : Fin (Cactus.encode t).toShape.circles ≃ Fin (Cactus.encode u).toShape.circles)
    (hedge : ∀ b c, (Cactus.encode u).toShape.index (es b) (ec c) =
      (Cactus.encode t).toShape.index b c) :
    (ec (Cactus.encode t).toShape.left = (Cactus.encode u).toShape.left ∧
      ec (Cactus.encode t).toShape.right = (Cactus.encode u).toShape.right) ∨
    (ec (Cactus.encode t).toShape.left = (Cactus.encode u).toShape.right ∧
      ec (Cactus.encode t).toShape.right = (Cactus.encode u).toShape.left) := by
  have hcol (c) :
      (∑ b, (Cactus.encode t).toShape.index b c) =
        ∑ b, (Cactus.encode u).toShape.index b (ec c) := by
    calc
      _ = ∑ b, (Cactus.encode u).toShape.index (es b) (ec c) := by
        exact Finset.sum_congr rfl (fun b _ => (hedge b c).symm)
      _ = _ := es.sum_comp (fun b => (Cactus.encode u).toShape.index b (ec c))
  have hleft : (ec (Cactus.encode t).toShape.left).val < 2 := by
    have hh := hcol (Cactus.encode t).toShape.left
    rw [encoded_column_sum, encoded_column_sum] at hh
    change 1 = (if (ec (Cactus.encode t).toShape.left).val < 2 then 1 else 2) at hh
    by_contra hn
    rw [ite_eq_right hn] at hh
    omega
  have hright : (ec (Cactus.encode t).toShape.right).val < 2 := by
    have hh := hcol (Cactus.encode t).toShape.right
    rw [encoded_column_sum, encoded_column_sum] at hh
    change 1 = (if (ec (Cactus.encode t).toShape.right).val < 2 then 1 else 2) at hh
    by_contra hn
    rw [ite_eq_right hn] at hh
    omega
  have hl : ec (Cactus.encode t).toShape.left = (Cactus.encode u).toShape.left ∨
      ec (Cactus.encode t).toShape.left = (Cactus.encode u).toShape.right := by
    have hv : (ec (Cactus.encode t).toShape.left).val = 0 ∨
        (ec (Cactus.encode t).toShape.left).val = 1 := by omega
    exact hv.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  have hr : ec (Cactus.encode t).toShape.right = (Cactus.encode u).toShape.left ∨
      ec (Cactus.encode t).toShape.right = (Cactus.encode u).toShape.right := by
    have hv : (ec (Cactus.encode t).toShape.right).val = 0 ∨
        (ec (Cactus.encode t).toShape.right).val = 1 := by omega
    exact hv.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  have hne : ec (Cactus.encode t).toShape.left ≠ ec (Cactus.encode t).toShape.right :=
    ec.injective.ne (Cactus.encode t).boundary_distinct
  rcases hl with hl | hl
  · rcases hr with hr | hr
    · exact False.elim (hne (hl.trans hr.symm))
    · exact Or.inl ⟨hl, hr⟩
  · rcases hr with hr | hr
    · exact Or.inr ⟨hl, hr⟩
    · exact False.elim (hne (hl.trans hr.symm))

/-- At equal cost, a first R reuse has the same complete quotient-labeled
graph, with either direct or reversed ordered outer boundaries. -/
theorem first_reuse_R_equal_cost_direct_or_reversed_iso {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
      CoordinateReusedAt p i b c j)
    (hcost : (ts i).cost = (ts j).cost) :
    (∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape (Cactus.encode (ts j)).toShape,
      (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩)) ∨
    (∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape (Cactus.encode (ts j)).toShape.transpose,
      (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩)) := by
  obtain ⟨es, ec, hs, hc, he⟩ := first_reuse_R_equal_cost_equivs
    ts d p h i j hij hF hR hmin hshare hcost
  rcases firstReuse_equivs_boundary (ts i) (ts j) es ec he with hdir | hrev
  · exact Or.inl ⟨{ square := es, circle := ec, left := hdir.1, right := hdir.2, edge := he }, hs, hc⟩
  · exact Or.inr ⟨{ square := es, circle := ec, left := hrev.1, right := hrev.2, edge := he }, hs, hc⟩

/-- Boundary symmetry removes the remaining orientation choice at the level
of the actual variance graph class. -/
theorem first_reuse_R_equal_cost_graphClass_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
      CoordinateReusedAt p i b c j)
    (hcost : (ts i).cost = (ts j).cost) :
    Cactus.graphClass (ts i) = Cactus.graphClass (ts j) := by
  rcases first_reuse_R_equal_cost_direct_or_reversed_iso
      ts d p h i j hij hF hR hmin hshare hcost with hdir | hrev
  · obtain ⟨e, _, _⟩ := hdir
    exact (Cactus.graphClass_eq_iff _ _).mpr ⟨e⟩
  · obtain ⟨e, _, _⟩ := hrev
    exact (Cactus.graphClass_eq_iff _ _).mpr ⟨e.trans
      ((Cactus.encode (ts j)).transposeIso (Cactus.encode_boundarySymmetric (ts j))).symm⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `reuse_boundary_closure` -/

section

/-!
# A first R reuse touching an outer receiver circle fills the receiver

A row-closed encoded cactus embedding containing one target boundary is
surjective. The target root forces both target boundaries into the image;
column degrees then close the image under all incidences. Consequently an
actual first R receiver touched at its boundary has the source's cost.
This criterion requires no cost equality as an input.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
namespace BoundaryReuse

private theorem embedding_sum_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℕ) : (∑ a, f (e a)) ≤ ∑ b, f b := by
  classical
  exact Finset.sum_le_sum_of_injOn e (fun _ _ _ _ h => e.injective h)
    (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)

private theorem embedding_sum_saturated {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℕ) (h : (∑ a, f (e a)) = ∑ b, f b)
    (b : β) (hb : f b ≠ 0) : ∃ a, e a = b := by
  classical
  by_contra hn
  let S := Finset.univ.image e
  have hnot : b ∉ S := by
    intro hmem
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    exact hn ⟨a, ha⟩
  have hle : (∑ x ∈ insert b S, f x) ≤ ∑ x, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hnot] at hle
  have himage : (∑ x ∈ S, f x) = ∑ a, f (e a) := by
    exact Finset.sum_image (fun _ _ _ _ h => e.injective h)
  rw [himage, h] at hle
  omega

private theorem encoded_column_sum (t : Quantitative.DerivationTree)
    (c : Fin (Cactus.encode t).toShape.circles) :
    (∑ s : Fin (Cactus.encode t).toShape.squares,
      (Cactus.encode t).toShape.index s c) = if c.val < 2 then 1 else 2 := by
  have hc : c.val < (Cactus.encode t).interior + 2 := c.isLt
  have hcol := Cactus.encode_regularColumns t c.val
  simp [FramedShape.column, FramedShape.value, hc] at hcol
  simp [FramedShape.toShape]
  convert hcol using 1; congr!

private theorem encoded_boundaries_ne (t : Quantitative.DerivationTree) :
    (Cactus.encode t).toShape.left ≠ (Cactus.encode t).toShape.right := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 at hv
  omega

private theorem closed_embedding_surjective {t u : Quantitative.DerivationTree}
    (e : BipartiteShape.Embedding (Cactus.encode t).toShape (Cactus.encode u).toShape)
    (hrow : e.RowSurjective)
    (hcol : ∀ c b, (Cactus.encode u).toShape.index b (e.circle c) ≠ 0 →
      ∃ a, e.square a = b)
    (hleft : ∃ c, e.circle c = (Cactus.encode u).toShape.left) :
    Function.Surjective e.square ∧ Function.Surjective e.circle := by
  let Covered : (Cactus.encode u).toShape.Vertex → Prop
    | .inl a => ∃ b, e.square b = a
    | .inr c => ∃ b, e.circle b = c
  have hstep (x y) (hxy : (Cactus.encode u).toShape.Adjacent x y)
      (hx : Covered x) : Covered y := by
    cases x with
    | inl a =>
      obtain ⟨b, rfl⟩ := hx
      cases y with
      | inl a => exact False.elim hxy
      | inr c => exact hrow b c hxy
    | inr c =>
      obtain ⟨b, rfl⟩ := hx
      cases y with
      | inl a => exact hcol b a hxy
      | inr c => exact False.elim hxy
  have hall (x : (Cactus.encode u).toShape.Vertex) : Covered x := by
    have hp := CactusSeparatorProof.encode_connected u x
    induction hp with
    | refl => exact hleft
    | tail _ hxy ih => exact hstep _ _ hxy ih
  exact ⟨fun b => hall (.inl b), fun c => hall (.inr c)⟩


/-- One target boundary in the image of a row-closed cactus embedding
forces both vertex maps to be onto. -/
theorem rowClosed_surjective_of_boundary_image {t u : Quantitative.DerivationTree}
    (e : BipartiteShape.Embedding (Cactus.encode t).toShape (Cactus.encode u).toShape)
    (hrow : e.RowSurjective)
    (c0 : Fin (Cactus.encode t).toShape.circles) (hc0 : (e.circle c0).val < 2) :
    Function.Surjective e.square ∧ Function.Surjective e.circle := by
  have hboundary (c : Fin (Cactus.encode t).toShape.circles)
      (hc : (e.circle c).val < 2) : c.val < 2 := by
    have hh := embedding_sum_le e.square
      (fun a => (Cactus.encode u).toShape.index a (e.circle c))
    simp_rw [e.edge] at hh
    rw [encoded_column_sum, encoded_column_sum, ite_eq_left hc] at hh
    split_ifs at hh with hh' <;> omega
  have hc0' := hboundary c0 hc0
  have hrootpos : 0 < (Cactus.encode t).toShape.squares := by
    simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using t.cost_pos
  let root : Fin (Cactus.encode t).toShape.squares := ⟨0,hrootpos⟩
  have hsource : (Cactus.encode t).toShape.index root c0 = 1 := by
    have hc : c0 = (Cactus.encode t).toShape.left ∨
        c0 = (Cactus.encode t).toShape.right := by
      have hv : c0.val = 0 ∨ c0.val = 1 := by omega
      exact hv.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)
    rcases hc with rfl | rfl
    · simpa only [FramedShape.toShape, root, Fin.val_mk, ite_true] using
        (Cactus.encode_rootedBoundary t 0).1
    · simpa only [FramedShape.toShape, root, Fin.val_mk, ite_true] using
        (Cactus.encode_rootedBoundary t 0).2
  have hroot : (e.square root).val = 0 := by
    have hc : e.circle c0 = (Cactus.encode u).toShape.left ∨
        e.circle c0 = (Cactus.encode u).toShape.right := by
      have hv : (e.circle c0).val = 0 ∨ (e.circle c0).val = 1 := by omega
      exact hv.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)
    have hh := (e.edge root c0).trans hsource
    rcases hc with hc | hc
    · rw [hc] at hh
      have hb := (Cactus.encode_rootedBoundary u (e.square root).val).1
      change (Cactus.encode u).toShape.index (e.square root)
        (Cactus.encode u).toShape.left = if (e.square root).val = 0 then 1 else 0 at hb
      rw [hb] at hh
      split_ifs at hh with hz
      omega
    · rw [hc] at hh
      have hb := (Cactus.encode_rootedBoundary u (e.square root).val).2
      change (Cactus.encode u).toShape.index (e.square root)
        (Cactus.encode u).toShape.right = if (e.square root).val = 0 then 1 else 0 at hb
      rw [hb] at hh
      split_ifs at hh with hz
      omega
  have hleftPos : (Cactus.encode u).toShape.index (e.square root)
      (Cactus.encode u).toShape.left ≠ 0 := by
    have hb := (Cactus.encode_rootedBoundary u (e.square root).val).1
    change (Cactus.encode u).toShape.index (e.square root)
      (Cactus.encode u).toShape.left = if (e.square root).val = 0 then 1 else 0 at hb
    rw [hb, ite_eq_left hroot]
    decide
  have hrightPos : (Cactus.encode u).toShape.index (e.square root)
      (Cactus.encode u).toShape.right ≠ 0 := by
    have hb := (Cactus.encode_rootedBoundary u (e.square root).val).2
    change (Cactus.encode u).toShape.index (e.square root)
      (Cactus.encode u).toShape.right = if (e.square root).val = 0 then 1 else 0 at hb
    rw [hb, ite_eq_left hroot]
    decide
  obtain ⟨cL,hcL⟩ := hrow root _ hleftPos
  obtain ⟨cR,hcR⟩ := hrow root _ hrightPos
  have hcLb : cL.val < 2 := hboundary cL (by rw [hcL]; change (0 : ℕ) < 2; decide)
  have hcRb : cR.val < 2 := hboundary cR (by rw [hcR]; change (1 : ℕ) < 2; decide)
  have hne : cL ≠ cR := by
    intro hh
    rw [hh, hcR] at hcL
    exact encoded_boundaries_ne u hcL.symm
  have hvalne : cL.val ≠ cR.val := fun hh => hne (Fin.ext hh)
  have hiff (c : Fin (Cactus.encode t).toShape.circles) :
      c.val < 2 ↔ (e.circle c).val < 2 := by
    refine ⟨?_,hboundary c⟩
    intro hc
    have he : c = cL ∨ c = cR := by
      have hh : c.val = cL.val ∨ c.val = cR.val := by omega
      exact hh.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)
    rcases he with rfl | rfl
    · rw [hcL]; change (0 : ℕ) < 2; decide
    · rw [hcR]; change (1 : ℕ) < 2; decide
  have hcolsum (c) :
      (∑ a : Fin (Cactus.encode t).toShape.squares,
        (Cactus.encode u).toShape.index (e.square a) (e.circle c)) =
      ∑ a : Fin (Cactus.encode u).toShape.squares,
        (Cactus.encode u).toShape.index a (e.circle c) := by
    simp_rw [e.edge]
    rw [encoded_column_sum, encoded_column_sum]
    by_cases hc : c.val < 2
    · rw [ite_eq_left hc, ite_eq_left ((hiff c).mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun he => hc ((hiff c).mpr he))]
  have hcol (c b) (hb : (Cactus.encode u).toShape.index b (e.circle c) ≠ 0) :
      ∃ a, e.square a = b :=
    embedding_sum_saturated e.square
      (fun a => (Cactus.encode u).toShape.index a (e.circle c)) (hcolsum c) b hb
  exact closed_embedding_surjective e hrow hcol ⟨cL,hcL⟩

theorem cost_eq_of_rowClosed_boundary_image {t u : Quantitative.DerivationTree}
    (e : BipartiteShape.Embedding (Cactus.encode t).toShape (Cactus.encode u).toShape)
    (hrow : e.RowSurjective)
    (c : Fin (Cactus.encode t).toShape.circles) (hc : (e.circle c).val < 2) :
    t.cost = u.cost := by
  have hs := (rowClosed_surjective_of_boundary_image e hrow c hc).1
  have hh := Fintype.card_congr (Equiv.ofBijective e.square ⟨e.square.injective,hs⟩)
  simpa only [Fintype.card_fin,FramedShape.toShape_squares,Cactus.encode_squares] using hh

end BoundaryReuse

/-- The actual first-reuse quotient embedding reaches an outer receiver
circle, so its source and receiver have equal cost. -/
theorem first_reuse_R_cost_eq_of_boundary_touch {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i < j)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j)
    (hshare : ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
      CoordinateReusedAt p i b c j)
    (c : Fin (Cactus.encode (ts i)).toShape.circles)
    (r : Fin (Cactus.encode (ts j)).toShape.circles) (hr : r.val < 2)
    (hcr : Quotient.mk p.circle ⟨i,c⟩ = Quotient.mk p.circle ⟨j,r⟩) :
    (ts i).cost = (ts j).cost := by
  obtain ⟨e,hrow,_,hci⟩ :=
    first_reuse_R_row_closed_embedding ts d p h i j hij hF hR hmin hshare
  have he : e.circle c = r := by
    apply p.circle_injective j
    exact Quotient.exact ((hci c).trans hcr)
  exact BoundaryReuse.cost_eq_of_rowClosed_boundary_image e hrow c (by rw [he]; exact hr)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `reuse_dichotomy` -/

section

/-!
# Actual coefficient partners outside the first-reuse ticket budget

Every F source has a least later reuse of one of its positive coordinates.
Outside the counted exceptional source set, that receiver is R and has the
same cost and actual variance graph class. Distinct such F sources have
distinct receivers: the complete source-to-receiver square bijections would
otherwise give two different first times to one receiver square class.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- An F block has an actual least later positive-coordinate reuse. -/
theorem first_reuse_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hF : FirstBlockStep p i) :
    ∃ j, i < j ∧ NoIntermediateReuse p i j ∧
      ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
        CoordinateReusedAt p i b c j := by
  classical
  have hsize : 0 < (Cactus.encode (ts i)).toShape.squares := by
    simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using (ts i).cost_pos
  let b : Fin (Cactus.encode (ts i)).toShape.squares := ⟨0, hsize⟩
  obtain ⟨c, hc⟩ := Cactus.encode_square_not_isolated (ts i) b
  obtain ⟨t, hti, b', c', hp, hs, he⟩ := active_coordinate_repeats d p
    (fun t => Cactus.encode_index_le_two (ts t)) h i b c (Nat.pos_of_ne_zero hc)
  have hfirst := firstAppearance_le p.square Sigma.fst
    (⟨t, b'⟩ : SquareOccurrence (fun t => (Cactus.encode (ts t)).toShape))
  have hfirst_eq : squareFirst p ⟨t, b'⟩ = i := by
    change firstAppearance p.square Sigma.fst (Quotient.mk p.square ⟨t, b'⟩) = i
    rw [hs]
    exact hF.1 b
  change squareFirst p ⟨t, b'⟩ ≤ t at hfirst
  rw [hfirst_eq] at hfirst
  have hit : i < t := lt_of_le_of_ne hfirst (Ne.symm hti)
  let S : Finset (Fin k) := Finset.univ.filter (fun j => i < j ∧
    ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧ CoordinateReusedAt p i b c j)
  have htS : t ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hit, b, c, Nat.pos_of_ne_zero hc, b', c', hp, hs, he⟩
  have hS : S.Nonempty := ⟨t, htS⟩
  let j := S.min' hS
  obtain ⟨hij, hshare⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine ⟨j, hij, ?_, hshare⟩
  intro u hiu huj a e ha hre
  have hu : u ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hiu, a, e, ha, hre⟩
  exact (not_lt_of_ge (Finset.min'_le S u hu)) huj

/-- A receiver chosen from actual nonzero overlap data, with no receiver map
or first-reuse certificate supplied by the caller. -/
noncomputable def firstReuseReceiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) : Fin k :=
  if hF : FirstBlockStep p i then (first_reuse_exists ts d p h i hF).choose else i

theorem firstReuseReceiver_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hF : FirstBlockStep p i) :
    i < firstReuseReceiver ts d p h i ∧
      NoIntermediateReuse p i (firstReuseReceiver ts d p h i) ∧
      ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
        CoordinateReusedAt p i b c (firstReuseReceiver ts d p h i) := by
  unfold firstReuseReceiver
  simp only [dite_eq_left hF]
  exact (first_reuse_exists ts d p h i hF).choose_spec

/-- Every F source outside the actual exceptional ticket set has an R
receiver of the same cost and actual variance graph class. -/
theorem nonexceptional_firstReuseReceiver_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hF : FirstBlockStep p i)
    (hgood : i ∉ exceptionalFirstReuseSources ts p) :
    LastBlockStep p (firstReuseReceiver ts d p h i) ∧
      (ts i).cost = (ts (firstReuseReceiver ts d p h i)).cost ∧
      Cactus.graphClass (ts i) = Cactus.graphClass (ts (firstReuseReceiver ts d p h i)) := by
  classical
  obtain ⟨hij, hmin, hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  have hR : LastBlockStep p (firstReuseReceiver ts d p h i) := by
    by_contra hn
    apply hgood
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF,
      firstReuseReceiver ts d p h i, hij, hmin, hshare, Or.inl hn⟩
  have hle := first_reuse_R_cost_le ts d p h i (firstReuseReceiver ts d p h i)
    hij hF hR hmin hshare
  have hnotlt : ¬(ts i).cost < (ts (firstReuseReceiver ts d p h i)).cost := by
    intro hlt
    apply hgood
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF,
      firstReuseReceiver ts d p h i, hij, hmin, hshare, Or.inr hlt⟩
  have hcost : (ts i).cost = (ts (firstReuseReceiver ts d p h i)).cost := by omega
  exact ⟨hR, hcost, first_reuse_R_equal_cost_graphClass_eq ts d p h i
    (firstReuseReceiver ts d p h i) hij hF hR hmin hshare hcost⟩

/-- Two F sources cannot have the same equal-cost first R receiver. The
argument uses the actual square quotient labels, not only graph classes. -/
theorem first_reuse_R_equal_cost_receiver_unique {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i i' j : Fin k)
    (hij : i < j) (hi'j : i' < j)
    (hF : FirstBlockStep p i) (hF' : FirstBlockStep p i') (hR : LastBlockStep p j)
    (hmin : NoIntermediateReuse p i j) (hmin' : NoIntermediateReuse p i' j)
    (hshare : ∃ b c, 0 < (Cactus.encode (ts i)).toShape.index b c ∧
      CoordinateReusedAt p i b c j)
    (hshare' : ∃ b c, 0 < (Cactus.encode (ts i')).toShape.index b c ∧
      CoordinateReusedAt p i' b c j)
    (hcost : (ts i).cost = (ts j).cost) (hcost' : (ts i').cost = (ts j).cost) :
    i = i' := by
  obtain ⟨es, _, hs, _, _⟩ := first_reuse_R_equal_cost_equivs
    ts d p h i j hij hF hR hmin hshare hcost
  obtain ⟨es', _, hs', _, _⟩ := first_reuse_R_equal_cost_equivs
    ts d p h i' j hi'j hF' hR hmin' hshare' hcost'
  have hsize : 0 < (Cactus.encode (ts j)).toShape.squares := by
    simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using (ts j).cost_pos
  let b : Fin (Cactus.encode (ts j)).toShape.squares := ⟨0, hsize⟩
  have hi := hs (es.symm b)
  have hi' := hs' (es'.symm b)
  simp only [Equiv.apply_symm_apply] at hi hi'
  have hclasses : Quotient.mk p.square ⟨i, es.symm b⟩ =
      Quotient.mk p.square ⟨i', es'.symm b⟩ := hi.symm.trans hi'
  have hfirst := congrArg (firstAppearance p.square Sigma.fst) hclasses
  change squareFirst p ⟨i, es.symm b⟩ = squareFirst p ⟨i', es'.symm b⟩ at hfirst
  rw [hF.1 (es.symm b), hF'.1 (es'.symm b)] at hfirst
  exact hfirst

/-- The actual receiver map is injective on F sources outside the counted
exceptional set. Together with graph-class equality this is a genuine
coefficient matching, with no decoder or matching supplied as an assumption. -/
theorem nonexceptional_firstReuseReceiver_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i i' : Fin k)
    (hF : FirstBlockStep p i) (hF' : FirstBlockStep p i')
    (hgood : i ∉ exceptionalFirstReuseSources ts p)
    (hgood' : i' ∉ exceptionalFirstReuseSources ts p)
    (heq : firstReuseReceiver ts d p h i = firstReuseReceiver ts d p h i') :
    i = i' := by
  obtain ⟨hij, hmin, hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  obtain ⟨hi'j, hmin', hshare'⟩ := firstReuseReceiver_spec ts d p h i' hF'
  obtain ⟨hR, hcost, _⟩ := nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood
  obtain ⟨_, hcost', _⟩ := nonexceptional_firstReuseReceiver_spec ts d p h i' hF' hgood'
  rw [← heq] at hi'j hmin' hshare' hcost'
  exact first_reuse_R_equal_cost_receiver_unique ts d p h i i'
    (firstReuseReceiver ts d p h i) hij hi'j hF hF' hR hmin hmin' hshare hshare' hcost hcost'

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
