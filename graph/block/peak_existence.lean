import graph.block.closure
import graph.labeling_isomorphism
import graph.overlap.dimension_bound

/-!
# Peak existence

This module collects the following parts, each in its own section:

- `nonideal_charges`: Coefficient charges to non-R receiving blocks
- `peak`: Exact support and Hermite multiplicities at an adjacent F/R peak
- `peak_iso`: Actual graph identification at an adjacent F/R peak
- `peak_vertices`: Vertex classes exclusive to an actual adjacent F/R peak
- `peak_existence`: A genuine adjacent F/R peak in every zero-deficit overlap
-/

/-! ## `nonideal_charges` -/

section

/-!
# Coefficient charges to non-R receiving blocks

An F block sharing an active coordinate with a later block supplies a receiving
square whose global first appearance is the source time. The receiver is thus
not F. If it is also not R, its checked S-step gap pays for the coefficient.
The witness square need not itself be middle: retaining that distinction is
necessary when the receiver strictly contains the source graph.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- A receiving square identifies a source by its actual first-appearance time. -/
def FirstSquareCharge {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) : Prop :=
  ∃ b : Fin (τ j).squares, squareFirst p ⟨j, b⟩ = i

/-- Every active coordinate reused from an F block retains its source time in
the first appearance of its square endpoint. -/
theorem firstSquareCharge_of_shared_F {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (hF : FirstBlockStep p i)
    (hshare : ∃ b e, 0 < (τ i).index b e ∧ CoordinateReusedAt p i b e j) :
    FirstSquareCharge p i j := by
  obtain ⟨b, e, _, b', e', _, hbs, _⟩ := hshare
  refine ⟨b', ?_⟩
  change firstAppearance p.square Sigma.fst (Quotient.mk p.square ⟨j, b'⟩) = i
  rw [hbs]
  exact hF.1 b

/-- A later receiver of a first-appearance square cannot be an F step. -/
theorem firstSquareCharge_not_F {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (hij : i < j)
    (hcharge : FirstSquareCharge p i j) : ¬FirstBlockStep p j := by
  obtain ⟨b, hb⟩ := hcharge
  intro hF
  have heq : i = j := hb.symm.trans (hF.1 b)
  exact (ne_of_lt hij) heq

/-- Any later non-R block reusing an F block has a genuine local gap and a
receiving square charging that source coefficient. This covers containing
receivers as well as partial first reuses. -/
theorem shared_F_nonR_has_gap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hF : FirstBlockStep p i)
    (hij : i < j) (hnotR : ¬LastBlockStep p j)
    (hshare : ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j) :
    2 * (middleSquares p j).card + (middleCircles p j).card ≥ 2 ∧
      FirstSquareCharge p i j := by
  have hcharge := firstSquareCharge_of_shared_F p i j hF hshare
  exact ⟨encoded_S_step_weighted_middle_separator ts d p h j
    ⟨firstSquareCharge_not_F p i j hij hcharge, hnotR⟩, hcharge⟩

/-- Distinct F-source times charged to a receiving block use distinct first
appearance values of its square vertices. The resulting coefficient load is
bounded by the actual number of receiving squares. -/
theorem firstSquareCharge_count {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (j : Fin k) (sources : Finset (Fin k))
    (h : ∀ i ∈ sources, FirstSquareCharge p i j) : sources.card ≤ (τ j).squares := by
  classical
  have hsub : sources ⊆ Finset.univ.image (fun b : Fin (τ j).squares =>
      squareFirst p ⟨j, b⟩) := by
    intro i hi
    obtain ⟨b, hb⟩ := h i hi
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩
  calc
    sources.card ≤ (Finset.univ.image (fun b : Fin (τ j).squares =>
      squareFirst p ⟨j, b⟩)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (τ j).squares)).card := Finset.card_image_le
    _ = (τ j).squares := by simp

/-- The actual family of earlier F blocks whose active coordinates are present
in one receiver has the required coefficient-source load bound. -/
theorem shared_F_source_count {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (j : Fin k) :
    (Finset.univ.filter (fun i => FirstBlockStep p i ∧ i < j ∧
      ∃ b e, 0 < (τ i).index b e ∧ CoordinateReusedAt p i b e j)).card ≤
      (τ j).squares := by
  classical
  apply firstSquareCharge_count
  intro i hi
  obtain ⟨hF, _, hshare⟩ := (Finset.mem_filter.mp hi).2
  exact firstSquareCharge_of_shared_F p i j hF hshare

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak` -/

section

/-!
# Exact support and Hermite multiplicities at an adjacent F/R peak

No time lies between the two blocks. First/last square appearances therefore
isolate each shared coordinate to exactly two Hermite factors; nonzero overlap
then forces equal Fourier indices. A partial source reuse would create the
checked weighted gap at an R block, whose middle weight is at most one.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem lastBlock_middle_weight_le_one {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (hR : LastBlockStep p i) :
    2 * (middleSquares p i).card + (middleCircles p i).card ≤ 1 := by
  classical
  have hsq : middleSquares p i = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro b _ hb
    have hm := hb.2
    rw [hR.1 b] at hm
    exact (lt_irrefl i) hm
  have hci : middleCircles p i ⊆ {(τ i).right} := by
    intro e he
    have hm := (Finset.mem_filter.mp he).2
    by_cases her : e = (τ i).right
    · exact Finset.mem_singleton.mpr her
    · have hl := hm.2
      rw [hR.2 e her] at hl
      exact False.elim ((lt_irrefl i) hl)
  have hc := Finset.card_le_card hci
  simp only [Finset.card_singleton] at hc
  rw [hsq]
  simp only [Finset.card_empty, mul_zero, zero_add]
  exact hc

private theorem adjacent_nextIndex {k : ℕ} (i j : Fin k) (hij : j.val = i.val + 1) :
    nextIndex i = j := by
  apply Fin.ext
  change (i.val + 1) % k = j.val
  rw [← hij, Nat.mod_eq_of_lt j.isLt]

/-- The common trace boundary of an adjacent F/R pair has an active coordinate
shared by the two blocks. -/
theorem adjacent_F_R_shared_coordinate {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j) :
    ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      CoordinateReusedAt p i b e j := by
  classical
  let e := (Cactus.encode (ts i)).toShape.right
  obtain ⟨b, hb⟩ := Cactus.encode_circle_not_isolated (ts i) e
  obtain ⟨t, hti, b', e', hp, hbs, hcs⟩ :=
    active_coordinate_repeats d p (fun t => Cactus.encode_index_le_two (ts t)) h
      i b e (Nat.pos_of_ne_zero hb)
  have hfirst := firstAppearance_le p.square Sigma.fst (⟨t, b'⟩ : SquareOccurrence _)
  have hfs : squareFirst p ⟨t, b'⟩ = squareFirst p ⟨i, b⟩ :=
    congrArg (firstAppearance p.square Sigma.fst) hbs
  change squareFirst p ⟨t, b'⟩ ≤ t at hfirst
  rw [hfs, hF.1 b] at hfirst
  have hit : i < t := lt_of_le_of_ne hfirst (Ne.symm hti)
  have hboundary := p.trace_boundary i
  rw [adjacent_nextIndex i j hij] at hboundary
  have hrel : Quotient.mk p.circle ⟨i, e⟩ =
      Quotient.mk p.circle ⟨j, (Cactus.encode (ts j)).toShape.left⟩ :=
    Quotient.sound hboundary
  have hne : (Cactus.encode (ts j)).toShape.left ≠
      (Cactus.encode (ts j)).toShape.right := by
    intro heq
    have hv := congrArg Fin.val heq
    change 0 = 1 at hv
    omega
  have hlast := block_le_circleLast p t e'
  have hcl : circleLast p ⟨t, e'⟩ = j := by
    change lastAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨t, e'⟩) = j
    rw [hcs, hrel]
    exact hR.2 _ hne
  rw [hcl] at hlast
  have htj : t = j := by
    apply Fin.ext
    have hti' : i.val < t.val := hit
    have htj' : t.val ≤ j.val := hlast
    omega
  subst t
  exact ⟨b, e, Nat.pos_of_ne_zero hb, b', e', hp, hbs, hcs⟩

/-- An adjacent F/R peak reuses every source active coordinate. No Gaussian
support or gap assumption is added beyond the actual nonzero overlap. -/
theorem adjacent_F_R_support_contains {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j) :
    ∀ b e, 0 < (Cactus.encode (ts i)).toShape.index b e →
      CoordinateReusedAt p i b e j := by
  classical
  by_contra hn
  obtain ⟨b, hb⟩ := not_forall.mp hn
  obtain ⟨e, he⟩ := not_forall.mp hb
  have hmiss : ∃ b e, 0 < (Cactus.encode (ts i)).toShape.index b e ∧
      ¬CoordinateReusedAt p i b e j := ⟨b, e, not_imp.mp he⟩
  have hsome := adjacent_F_R_shared_coordinate ts d p h i j hij hF hR
  have hmin : NoIntermediateReuse p i j := by
    intro t hit htj _ _ _ _
    have hti : i.val < t.val := hit
    have hjt : t.val < j.val := htj
    omega
  have hi : i < j := by change i.val < j.val; omega
  have hgap := (partial_first_reuse_has_gap ts d p h i j hF hi hmin hsome hmiss).1
  have hsmall := lastBlock_middle_weight_le_one p j hR
  omega

theorem coordinateBlockProduct_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (i : Fin k)
    (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (s : Quotient p.square) (c : Quotient p.circle)
    (hs : Quotient.mk p.square ⟨i, b⟩ = s) (hc : Quotient.mk p.circle ⟨i, e⟩ = c)
    (x : ℝ) :
    (∏ b' : Fin (τ i).squares, ∏ e' : Fin (τ i).circles,
      if Quotient.mk p.square ⟨i, b'⟩ = s ∧ Quotient.mk p.circle ⟨i, e'⟩ = c
      then (sampleHermite d ((τ i).index b' e')).eval x else 1) =
      (sampleHermite d ((τ i).index b e)).eval x := by
  classical
  rw [Finset.prod_eq_single b]
  · rw [Finset.prod_eq_single e]
    · simp [hs, hc]
    · intro e' _ he'
      have hec : Quotient.mk p.circle ⟨i, e'⟩ ≠ c := by
        intro h
        exact he' (p.circle_injective i e' e (Quotient.exact (h.trans hc.symm)))
      simp [hec]
    · simp
  · intro b' _ hb'
    have hbs : Quotient.mk p.square ⟨i, b'⟩ ≠ s := by
      intro h
      exact hb' (p.square_injective i b' b (Quotient.exact (h.trans hs.symm)))
    exact Finset.prod_eq_one (fun _ _ => by simp [hbs])
  · simp

/-- A square present at an adjacent F/R peak cannot occur in any other block. -/
theorem adjacent_F_R_square_exclusive {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hbs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (t : Fin k) (a : Fin (τ t).squares)
    (ha : Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩) :
    t = i ∨ t = j := by
  have hmin := firstAppearance_le p.square Sigma.fst (⟨t, a⟩ : SquareOccurrence τ)
  have hmax := le_lastAppearance p.square Sigma.fst (⟨t, a⟩ : SquareOccurrence τ)
  have hfirst : squareFirst p ⟨t, a⟩ = i := by
    change firstAppearance p.square Sigma.fst (Quotient.mk p.square ⟨t, a⟩) = i
    rw [ha]
    exact hF.1 b
  have hlast : squareLast p ⟨t, a⟩ = j := by
    change lastAppearance p.square Sigma.fst (Quotient.mk p.square ⟨t, a⟩) = j
    rw [ha, ← hbs]
    exact hR.1 b'
  change squareFirst p ⟨t, a⟩ ≤ t at hmin
  change t ≤ squareLast p ⟨t, a⟩ at hmax
  rw [hfirst] at hmin
  rw [hlast] at hmax
  have hv : t.val = i.val ∨ t.val = j.val := by
    have hi : i.val ≤ t.val := hmin
    have hj : t.val ≤ j.val := hmax
    omega
  exact hv.imp Fin.ext Fin.ext

/-- On every pair of matched coordinate classes at an adjacent F/R peak,
nonzero Gaussian overlap forces equality of the actual Fourier multiplicities. -/
theorem adjacent_F_R_index_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b e, (τ t).index b e ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (b : Fin (τ i).squares) (e : Fin (τ i).circles)
    (b' : Fin (τ j).squares) (e' : Fin (τ j).circles)
    (hbs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hcs : Quotient.mk p.circle ⟨j, e'⟩ = Quotient.mk p.circle ⟨i, e⟩) :
    (τ i).index b e = (τ j).index b' e' := by
  classical
  have hne : i ≠ j := by intro heq; have hv := congrArg Fin.val heq; omega
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (τ t).squares, ∏ c : Fin (τ t).circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
          Quotient.mk p.circle ⟨t, c⟩ = Quotient.mk p.circle ⟨i, e⟩
        then (sampleHermite d ((τ t).index a c)).eval x else 1) =
      (sampleHermite d ((τ i).index b e)).eval x *
        (sampleHermite d ((τ j).index b' e')).eval x := by
    rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hne]
    · rw [coordinateBlockProduct_eq d p i b e _ _ rfl rfl,
        coordinateBlockProduct_eq d p j b' e' _ _ hbs hcs]
    · intro t _ hti
      apply Finset.prod_eq_one
      intro a _
      have hs : Quotient.mk p.square ⟨t, a⟩ ≠ Quotient.mk p.square ⟨i, b⟩ := by
        intro ha
        exact (adjacent_F_R_square_exclusive p i j hij hF hR b b' hbs t a ha).elim
          hti.1 hti.2
      exact Finset.prod_eq_one (fun _ _ => by simp [hs])
  by_contra hn
  have hz : overlapCoordinateMoment d p (Quotient.mk p.square ⟨i, b⟩)
      (Quotient.mk p.circle ⟨i, e⟩) = 0 := by
    unfold overlapCoordinateMoment
    simp_rw [hprod]
    have hfin : (⟨(τ i).index b e, by have := hindex i b e; omega⟩ : Fin 3) ≠
        ⟨(τ j).index b' e', by have := hindex j b' e'; omega⟩ := by
      intro heq
      exact hn (congrArg Fin.val heq)
    simpa only [hfin, ite_false] using sampleHermite_orthogonal d
      (⟨(τ i).index b e, by have := hindex i b e; omega⟩ : Fin 3)
      (⟨(τ j).index b' e', by have := hindex j b' e'; omega⟩ : Fin 3)
  exact overlapCoordinateMoment_ne_zero p h _ _ hz

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_iso` -/

section

/-!
# Actual graph identification at an adjacent F/R peak

Support containment and two-factor Hermite orthogonality give a row-closed
induced embedding. The shared backbone and regular circle degrees identify the
other boundary, close every column, and force surjectivity by connectivity.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem embedding_sum_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℕ) : (∑ a, f (e a)) ≤ ∑ b, f b := by
  classical
  exact Finset.sum_le_sum_of_injOn e (fun _ _ _ _ h => e.injective h)
    (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)

theorem embedding_sum_saturated {α β : Type*} [Fintype α] [Fintype β]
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

theorem encoded_column_sum (t : Quantitative.DerivationTree)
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

/-- Actual adjacent F/R peaks induce a quotient-consistent embedding of the
complete source Fourier array, with no extra incidence at any source square. -/
theorem adjacent_F_R_row_closed_embedding {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j) :
    ∃ e : BipartiteShape.Embedding (Cactus.encode (ts i)).toShape
        (Cactus.encode (ts j)).toShape,
      e.RowSurjective ∧
      (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩) := by
  classical
  have hsupport := adjacent_F_R_support_contains ts d p h i j hij hF hR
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
    ⟨fun e => (hc e).choose, by
      intro a b hab
      apply p.circle_injective i a b
      apply Quotient.exact
      exact ((hc a).choose_spec.symm.trans
        (congrArg (fun v => Quotient.mk p.circle ⟨j, v⟩) hab)).trans (hc b).choose_spec⟩
  have hsq (b) : Quotient.mk p.square ⟨j, s b⟩ = Quotient.mk p.square ⟨i, b⟩ :=
    (hs b).choose_spec
  have hci (e) : Quotient.mk p.circle ⟨j, c e⟩ = Quotient.mk p.circle ⟨i, e⟩ :=
    (hc e).choose_spec
  let e : BipartiteShape.Embedding (Cactus.encode (ts i)).toShape
      (Cactus.encode (ts j)).toShape := {
    square := s
    circle := c
    edge := fun b a => (adjacent_F_R_index_eq d p
      (fun t => Cactus.encode_index_le_two (ts t)) h i j hij hF hR
      b a (s b) (c a) (hsq b) (hci a)).symm }
  refine ⟨e, ?_, hsq, hci⟩
  intro b a ha
  obtain ⟨t, htj, b', a', hp, hbs, hcs⟩ := active_coordinate_repeats d p
    (fun t => Cactus.encode_index_le_two (ts t)) h j (s b) a (Nat.pos_of_ne_zero ha)
  have ht := adjacent_F_R_square_exclusive p i j hij hF hR b (s b) (hsq b) t b'
    (hbs.trans (hsq b))
  have hti : t = i := ht.resolve_right htj
  subst t
  refine ⟨a', ?_⟩
  apply p.circle_injective j
  exact Quotient.exact ((hci a').trans hcs)

/-- Row and column closure in a connected target force an induced embedding
to be onto both actual vertex types. -/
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

/-- An adjacent F/R peak has identical complete labeled Fourier graphs, with
the two trace boundaries reversed. The isomorphism records actual quotient
class equality for every vertex, rather than only an unlabeled graph type. -/
theorem adjacent_F_R_reversed_iso {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j) :
    ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape
        (Cactus.encode (ts j)).toShape.transpose,
      (∀ b, Quotient.mk p.square ⟨j, e.square b⟩ = Quotient.mk p.square ⟨i, b⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j, e.circle c⟩ = Quotient.mk p.circle ⟨i, c⟩) := by
  classical
  obtain ⟨e, hrow, hsq, hci⟩ := adjacent_F_R_row_closed_embedding ts d p h i j hij hF hR
  have hn : nextIndex i = j := by
    apply Fin.ext
    change (i.val + 1) % k = j.val
    rw [← hij, Nat.mod_eq_of_lt j.isLt]
  have htrace := p.trace_boundary i
  rw [hn] at htrace
  have hright : e.circle (Cactus.encode (ts i)).toShape.right =
      (Cactus.encode (ts j)).toShape.left := by
    apply p.circle_injective j
    exact Quotient.exact ((hci _).trans (Quotient.sound htrace))
  have hrootpos : 0 < (Cactus.encode (ts i)).toShape.squares := by
    simpa only [FramedShape.toShape_squares, Cactus.encode_squares] using (ts i).cost_pos
  let root : Fin (Cactus.encode (ts i)).toShape.squares := ⟨0, hrootpos⟩
  have hroot : (e.square root).val = 0 := by
    have he := e.edge root (Cactus.encode (ts i)).toShape.right
    rw [hright] at he
    have hs : (Cactus.encode (ts i)).toShape.index root
        (Cactus.encode (ts i)).toShape.right = if root.val = 0 then 1 else 0 := by
      simpa only [FramedShape.toShape] using (Cactus.encode_rootedBoundary (ts i) root.val).2
    have ht : (Cactus.encode (ts j)).toShape.index (e.square root)
        (Cactus.encode (ts j)).toShape.left = if (e.square root).val = 0 then 1 else 0 := by
      simpa only [FramedShape.toShape] using
        (Cactus.encode_rootedBoundary (ts j) (e.square root).val).1
    rw [hs] at he
    have hzero : root.val = 0 := rfl
    simp only [hzero, ite_true] at he
    rw [ht] at he
    split_ifs at he with hval; omega
  have houter : (Cactus.encode (ts j)).toShape.index (e.square root)
      (Cactus.encode (ts j)).toShape.right ≠ 0 := by
    have ho : (Cactus.encode (ts j)).toShape.index (e.square root)
        (Cactus.encode (ts j)).toShape.right = if (e.square root).val = 0 then 1 else 0 := by
      simpa only [FramedShape.toShape] using
        (Cactus.encode_rootedBoundary (ts j) (e.square root).val).2
    rw [ho, ite_eq_left hroot]
    decide
  obtain ⟨c, hc⟩ := hrow root _ houter
  have hcle : (∑ a : Fin (Cactus.encode (ts i)).toShape.squares,
      (Cactus.encode (ts i)).toShape.index a c) ≤ 1 := by
    have hle := embedding_sum_le e.square
      (fun a => (Cactus.encode (ts j)).toShape.index a (e.circle c))
    simp_rw [e.edge] at hle
    rw [hc, encoded_column_sum, encoded_column_sum] at hle
    rw [encoded_column_sum]
    simpa only [FramedShape.toShape, Fin.val_mk, show (1 : ℕ) < 2 by decide, ite_true] using hle
  rw [encoded_column_sum] at hcle
  have hval : c.val < 2 := by split_ifs at hcle <;> omega
  have hcCases : c = (Cactus.encode (ts i)).toShape.left ∨
      c = (Cactus.encode (ts i)).toShape.right := by
    have : c.val = 0 ∨ c.val = 1 := by omega
    exact this.imp (fun heq => Fin.ext heq) (fun heq => Fin.ext heq)
  have hleft : e.circle (Cactus.encode (ts i)).toShape.left =
      (Cactus.encode (ts j)).toShape.right := by
    rcases hcCases with hcl | hcr
    · simpa only [hcl] using hc
    · rw [hcr, hright] at hc
      exact False.elim (encoded_boundaries_ne (ts j) hc)
  have hcolsum (c) :
      (∑ a : Fin (Cactus.encode (ts i)).toShape.squares,
        (Cactus.encode (ts j)).toShape.index (e.square a) (e.circle c)) =
      ∑ a : Fin (Cactus.encode (ts j)).toShape.squares,
        (Cactus.encode (ts j)).toShape.index a (e.circle c) := by
    simp_rw [e.edge]
    rw [encoded_column_sum, encoded_column_sum]
    by_cases hcl : c = (Cactus.encode (ts i)).toShape.left
    · subst c
      rw [hleft]
      change (if (0 : ℕ) < 2 then 1 else 2) = (if (1 : ℕ) < 2 then 1 else 2)
      rfl
    · by_cases hcr : c = (Cactus.encode (ts i)).toShape.right
      · subst c
        rw [hright]
        change (if (1 : ℕ) < 2 then 1 else 2) = (if (0 : ℕ) < 2 then 1 else 2)
        rfl
      · have hvals : ¬c.val < 2 := by
          intro hp
          have : c.val = 0 ∨ c.val = 1 := by omega
          exact this.elim (fun hv => hcl (Fin.ext hv)) (fun hv => hcr (Fin.ext hv))
        have hvalt : ¬(e.circle c).val < 2 := by
          intro hp
          have : (e.circle c).val = 0 ∨ (e.circle c).val = 1 := by omega
          rcases this with hv | hv
          · have hce : e.circle c = e.circle (Cactus.encode (ts i)).toShape.right := by
              rw [hright]
              exact Fin.ext hv
            exact hcr (e.circle.injective hce)
          · have hce : e.circle c = e.circle (Cactus.encode (ts i)).toShape.left := by
              rw [hleft]
              exact Fin.ext hv
            exact hcl (e.circle.injective hce)
        simp only [hvals, hvalt, ite_false]
  have hcol (c b) (hb : (Cactus.encode (ts j)).toShape.index b (e.circle c) ≠ 0) :
      ∃ a, e.square a = b :=
    embedding_sum_saturated e.square
      (fun a => (Cactus.encode (ts j)).toShape.index a (e.circle c)) (hcolsum c) b hb
  have hsurj := closed_embedding_surjective e hrow hcol ⟨_, hright⟩
  let es := Equiv.ofBijective e.square ⟨e.square.injective, hsurj.1⟩
  let ec := Equiv.ofBijective e.circle ⟨e.circle.injective, hsurj.2⟩
  refine ⟨{ square := es, circle := ec, left := hleft, right := hright, edge := e.edge }, hsq, hci⟩

/-- Encoded cactus boundary symmetry converts the reversed peak isomorphism
to equality of the actual boundary-preserving graph classes. -/
theorem adjacent_F_R_graphClass_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j) :
    Cactus.graphClass (ts i) = Cactus.graphClass (ts j) := by
  obtain ⟨e, _, _⟩ := adjacent_F_R_reversed_iso ts d p h i j hij hF hR
  exact (Cactus.graphClass_eq_iff _ _).mpr ⟨e.trans
    ((Cactus.encode (ts j)).transposeIso (Cactus.encode_boundarySymmetric (ts j))).symm⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_vertices` -/

section

/-! # Vertex classes exclusive to an actual adjacent F/R peak -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Every source circle except the returned left boundary occurs only in the
matched pair. This includes the outgoing source/right and receiver/left circle. -/
theorem adjacent_F_R_circle_exclusive {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (c : Fin (Cactus.encode (ts i)).toShape.circles)
    (hc : c ≠ (Cactus.encode (ts i)).toShape.left)
    (t : Fin k) (a : Fin (Cactus.encode (ts t)).toShape.circles)
    (ha : Quotient.mk p.circle ⟨t, a⟩ = Quotient.mk p.circle ⟨i, c⟩) :
    t = i ∨ t = j := by
  obtain ⟨e, _, hci⟩ := adjacent_F_R_reversed_iso ts d p h i j hij hF hR
  have hne : e.circle c ≠ (Cactus.encode (ts j)).toShape.right := by
    intro heq
    exact hc (e.circle.injective (heq.trans e.left.symm))
  have hmin := firstAppearance_le p.circle Sigma.fst (⟨t, a⟩ : CircleOccurrence _)
  have hmax := le_lastAppearance p.circle Sigma.fst (⟨t, a⟩ : CircleOccurrence _)
  have hfirst : circleFirst p ⟨t, a⟩ = i := by
    change firstAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨t, a⟩) = i
    rw [ha]
    exact hF.2 c hc
  have hlast : circleLast p ⟨t, a⟩ = j := by
    change lastAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨t, a⟩) = j
    rw [ha, ← hci c]
    exact hR.2 _ hne
  change circleFirst p ⟨t, a⟩ ≤ t at hmin
  change t ≤ circleLast p ⟨t, a⟩ at hmax
  rw [hfirst] at hmin
  rw [hlast] at hmax
  have hv : t.val = i.val ∨ t.val = j.val := by
    have hi : i.val ≤ t.val := hmin
    have hj : t.val ≤ j.val := hmax
    omega
  exact hv.imp Fin.ext Fin.ext

/-- The surviving trace-boundary class is the source left / receiver right. -/
theorem adjacent_F_R_return_boundary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j) :
    Quotient.mk p.circle ⟨i, (Cactus.encode (ts i)).toShape.left⟩ =
      Quotient.mk p.circle ⟨j, (Cactus.encode (ts j)).toShape.right⟩ := by
  obtain ⟨e, _, hci⟩ := adjacent_F_R_reversed_iso ts d p h i j hij hF hR
  have heq := hci (Cactus.encode (ts i)).toShape.left
  rw [e.left] at heq
  exact heq.symm

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `peak_existence` -/

section

/-!
# A genuine adjacent F/R peak in every zero-deficit overlap

The actual deficit bound excludes S steps. The initial block is F and the
terminal block is R. Taking the first non-F block supplies an adjacent peak,
without making a matching assumption about its graph or edge multiplicities.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Every vertex in the initial block makes its first appearance there. -/
theorem initialBlock_first {k : ℕ} {τ : Fin k → BipartiteShape}
    (hk : 0 < k) (p : TraceOverlapPattern τ) : FirstBlockStep p ⟨0, hk⟩ := by
  constructor
  · intro b
    have hf := firstAppearance_le p.square Sigma.fst
      (⟨⟨0, hk⟩, b⟩ : SquareOccurrence τ)
    exact le_antisymm hf (by change (0 : ℕ) ≤ _; omega)
  · intro e _
    have hf := circleFirst_le_block p ⟨0, hk⟩ e
    exact le_antisymm hf (by change (0 : ℕ) ≤ _; omega)

/-- Every vertex in the terminal block makes its last appearance there. -/
theorem terminalBlock_last {k : ℕ} {τ : Fin k → BipartiteShape}
    (hk : 0 < k) (p : TraceOverlapPattern τ) :
    LastBlockStep p ⟨k - 1, Nat.sub_lt hk (by omega)⟩ := by
  constructor
  · intro b
    have hl := le_lastAppearance p.square Sigma.fst
      (⟨⟨k - 1, Nat.sub_lt hk (by omega)⟩, b⟩ : SquareOccurrence τ)
    apply le_antisymm _ hl
    have hb := (squareLast p ⟨⟨k - 1, Nat.sub_lt hk (by omega)⟩, b⟩).isLt
    change _ ≤ k - 1
    omega
  · intro e _
    have hl := block_le_circleLast p ⟨k - 1, Nat.sub_lt hk (by omega)⟩ e
    apply le_antisymm _ hl
    have he := (circleLast p ⟨⟨k - 1, Nat.sub_lt hk (by omega)⟩, e⟩).isLt
    change _ ≤ k - 1
    omega

/-- With no S blocks, the first R block has an F predecessor. -/
theorem exists_adjacent_F_R_of_no_S {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (hk : 0 < k)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hnoS : ∀ i, ¬MiddleBlockStep p i) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ FirstBlockStep p i ∧ LastBlockStep p j := by
  classical
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk (by omega)⟩
  let T := Finset.univ.filter (fun i => ¬FirstBlockStep p i)
  have hlast : last ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hf
    exact encoded_first_last_disjoint ts d p h last ⟨hf, terminalBlock_last hk p⟩
  have hT : T.Nonempty := ⟨last, hlast⟩
  let j := T.min' hT
  have hjT : j ∈ T := Finset.min'_mem T hT
  have hjnot : ¬FirstBlockStep p j := (Finset.mem_filter.mp hjT).2
  have hjpos : 0 < j.val := by
    by_contra hn
    have hjzero : j = (⟨0, hk⟩ : Fin k) := Fin.ext (Nat.eq_zero_of_not_pos hn)
    rw [hjzero] at hjnot
    exact hjnot (initialBlock_first hk p)
  let i : Fin k := ⟨j.val - 1, by omega⟩
  have hiF : FirstBlockStep p i := by
    by_contra hn
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hjmin := Finset.min'_le T i hiT
    change j.val ≤ j.val - 1 at hjmin
    omega
  have hjR : LastBlockStep p j := by
    rcases blockStep_trichotomy p j with hf | hr | hs
    · exact (hjnot hf).elim
    · exact hr
    · exact (hnoS j hs).elim
  exact ⟨i, j, by dsimp [i]; omega, hiF, hjR⟩

/-- Every nonempty, nonzero, zero-deficit encoded trace overlap has an actual
adjacent F/R peak. Its graph identification is a separate local theorem. -/
theorem exists_adjacent_F_R_of_deficit_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (hk : 0 < k)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hdef : dimensionDeficit ts p = 0) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ FirstBlockStep p i ∧ LastBlockStep p j := by
  apply exists_adjacent_F_R_of_no_S ts d hk p h
  have hcount := middleStepCount_le_twice_deficit ts d p h
  rw [hdef] at hcount
  have hzero : middleStepCount p = 0 := by omega
  intro i hi
  have hm : i ∈ Finset.univ.filter (MiddleBlockStep p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hp : 0 < (Finset.univ.filter (MiddleBlockStep p)).card :=
    Finset.card_pos.mpr ⟨i, hm⟩
  unfold middleStepCount at hzero
  omega

/-- The peak is a genuine pair of complete isomorphic graphs, rather than
one-way containment of active edges. -/
theorem exists_adjacent_ideal_peak_of_deficit_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) (hk : 0 < k)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hdef : dimensionDeficit ts p = 0) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ FirstBlockStep p i ∧ LastBlockStep p j ∧
      Cactus.graphClass (ts i) = Cactus.graphClass (ts j) := by
  obtain ⟨i, j, hij, hF, hR⟩ := exists_adjacent_F_R_of_deficit_zero ts d hk p h hdef
  exact ⟨i, j, hij, hF, hR, adjacent_F_R_graphClass_eq ts d p h i j hij hF hR⟩

/-- A dimension-free counting formulation: a legal Wick contraction and
zero deficit suffice for the actual ideal peak. -/
theorem exists_adjacent_ideal_peak_of_contractions {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0 < k)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapContractionCount p ≠ 0) (hdef : dimensionDeficit ts p = 0) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ FirstBlockStep p i ∧ LastBlockStep p j ∧
      Cactus.graphClass (ts i) = Cactus.graphClass (ts j) := by
  apply exists_adjacent_ideal_peak_of_deficit_zero ts 1 hk p _ hdef
  rw [overlapMoment_one_eq_contractionCount ts p]
  exact_mod_cast h

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
