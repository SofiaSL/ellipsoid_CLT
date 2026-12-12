import graph.unpaired
import graph.regular.wick_partition
import graph.square.endpoint_balance
import graph.regular.mate_transport

/-!
# Block inverse payload

This module collects the following parts, each in its own section:

- `pair_contractions`: Actual Hermite norm extraction from clean canonical good pairs
- `block_mate_payload`: Whole actual clean-block mate payloads at a fixed orientation
- `block_inverse_payload`: Receiver-first whole clean-block payloads use the original inverse
-/

/-! ## `pair_contractions` -/

section

/-!
# Actual Hermite norm extraction from clean canonical good pairs

A good pair is marked when a source square belongs to an exceptional class.
Distinct F source times give disjoint square classes, so at most two pairs
are marked per integer deficit. All square classes of an unmarked pair occur
only in that source and its actual R receiver. Their coordinate Wick counts
therefore factor as the source Hermite factorial product, even when circle
classes have additional backbone appearances. The factor below is the actual
Hermite norm multiplicity; graph-isomorphism multiplicities are not added.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance cleanPairSquareQuotientFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance cleanPairCircleQuotientFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- Good source positions touched by an exceptional square class. -/
noncomputable def markedGoodFirstPositions {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : Finset (Fin k) :=
  (goodFirstPositions ts p).filter (fun i =>
    ∃ b : Fin (Cactus.encode (ts i)).toShape.squares,
      Quotient.mk p.square ⟨i, b⟩ ∈ exceptionalSquares p)

noncomputable def cleanGoodFirstPositions {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : Finset (Fin k) :=
  goodFirstPositions ts p \ markedGoodFirstPositions ts p

/-- One marked good source cannot spend another source's selected square
class, since their global first times are different. -/
theorem markedGoodFirstPositions_card_le_exceptionalSquares {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    (markedGoodFirstPositions ts p).card ≤ (exceptionalSquares p).card := by
  classical
  have hex (i : markedGoodFirstPositions ts p) :
      ∃ b : Fin (Cactus.encode (ts i.val)).toShape.squares,
        Quotient.mk p.square ⟨i.val, b⟩ ∈ exceptionalSquares p :=
    (Finset.mem_filter.mp i.property).2
  let f : markedGoodFirstPositions ts p → exceptionalSquares p := fun i =>
    ⟨Quotient.mk p.square ⟨i.val, (hex i).choose⟩, (hex i).choose_spec⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hclasses : Quotient.mk p.square ⟨a.val, (hex a).choose⟩ =
        Quotient.mk p.square ⟨b.val, (hex b).choose⟩ := congrArg Subtype.val hab
    have ha := ((mem_goodFirstPositions ts p a.val).mp
      (Finset.mem_filter.mp a.property).1).1
    have hb := ((mem_goodFirstPositions ts p b.val).mp
      (Finset.mem_filter.mp b.property).1).1
    have hfirst := congrArg (firstAppearance p.square Sigma.fst) hclasses
    change squareFirst p ⟨a.val, (hex a).choose⟩ =
      squareFirst p ⟨b.val, (hex b).choose⟩ at hfirst
    rw [ha.1 ((hex a).choose), hb.1 ((hex b).choose)] at hfirst
    exact Subtype.ext hfirst
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem markedGoodFirstPositions_card_le_twice_deficit {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((markedGoodFirstPositions ts p).card : ℤ) ≤ 2 * dimensionDeficit ts p := by
  have hc : ((markedGoodFirstPositions ts p).card : ℤ) ≤
      ((exceptionalSquares p).card : ℤ) := by
    exact_mod_cast markedGoodFirstPositions_card_le_exceptionalSquares ts p
  exact hc.trans (exceptionalSquares_card_le_twice_deficit ts d p h)

theorem cleanGoodFirstPositions_subset {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    cleanGoodFirstPositions ts p ⊆ goodFirstPositions ts p := Finset.sdiff_subset

theorem cleanGoodFirstPositions_square_not_exceptional {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (b : Fin (Cactus.encode (ts i)).toShape.squares) :
    Quotient.mk p.square ⟨i, b⟩ ∉ exceptionalSquares p := by
  intro hb
  exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp hi).1, b, hb⟩)

/-- Every row of a clean good pair is exclusive to its two actual blocks.
No restriction is imposed on appearances of its circle classes. -/
theorem cleanGoodPair_square_exclusive {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (b : Fin (Cactus.encode (ts i)).toShape.squares)
    (t : Fin k) (a : Fin (Cactus.encode (ts t)).toShape.squares)
    (ha : Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩) :
    t = i ∨ t = firstReuseReceiver ts d p h i := by
  classical
  obtain ⟨hF, hgood⟩ := (mem_goodFirstPositions ts p i).mp
    (cleanGoodFirstPositions_subset ts p hi)
  obtain ⟨hij, hmin, hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  obtain ⟨hR, hcost, _⟩ := nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood
  obtain ⟨es, _, hs, _, _⟩ := first_reuse_R_equal_cost_equivs ts d p h i
    (firstReuseReceiver ts d p h i) hij hF hR hmin hshare hcost
  by_cases hti : t = i
  · exact Or.inl hti
  by_cases htj : t = firstReuseReceiver ts d p h i
  · exact Or.inr htj
  have hiMem : i ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨i, b⟩, rfl, rfl⟩
  have hjMem : firstReuseReceiver ts d p h i ∈
      appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr
      ⟨⟨firstReuseReceiver ts d p h i, es b⟩, rfl, hs b⟩
  have htMem : t ∈ appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨t, a⟩, rfl, ha⟩
  have hc : 2 < (appearanceBlocks p.square Sigma.fst
      (Quotient.mk p.square ⟨i, b⟩)).card :=
    Finset.two_lt_card.mpr ⟨i, hiMem, firstReuseReceiver ts d p h i, hjMem, t, htMem,
      ne_of_lt hij, Ne.symm hti, Ne.symm htj⟩
  exact False.elim (cleanGoodFirstPositions_square_not_exceptional ts p i hi b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))

noncomputable def sourceSquareClasses {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) : Finset (Quotient p.square) :=
  Finset.univ.image (fun b : Fin (τ i).squares => Quotient.mk p.square ⟨i, b⟩)

theorem sourceSquareClasses_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) :
    (sourceSquareClasses p i).card = (τ i).squares := by
  classical
  have hinj : Function.Injective
      (fun b : Fin (τ i).squares => Quotient.mk p.square ⟨i, b⟩) := by
    intro a b hab
    exact p.square_injective i a b (Quotient.exact hab)
  rw [sourceSquareClasses, Finset.card_image_of_injective _ hinj]
  simp

theorem sourceSquareClasses_disjoint_of_F {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k)
    (hF : FirstBlockStep p i) (hF' : FirstBlockStep p j) (hij : i ≠ j) :
    Disjoint (sourceSquareClasses p i) (sourceSquareClasses p j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro C hi hj
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
  have hfirst := congrArg (firstAppearance p.square Sigma.fst) (ha.trans hb.symm)
  change squareFirst p ⟨i, a⟩ = squareFirst p ⟨j, b⟩ at hfirst
  rw [hF.1 a, hF'.1 b] at hfirst
  exact hij hfirst

private theorem cleanPair_encoded_factorial_product (t : DerivationTree) :
    (∏ b : Fin (Cactus.encode t).toShape.squares,
      ∏ c : Fin (Cactus.encode t).toShape.circles,
        ((Cactus.encode t).toShape.index b c).factorial) = 2 ^ t.leafCount := by
  have hfactor (b : Fin (Cactus.encode t).toShape.squares)
      (c : Fin (Cactus.encode t).toShape.circles) :
      ((Cactus.encode t).toShape.index b c).factorial =
        (2 : ℕ) ^ (if (Cactus.encode t).toShape.index b c = 2 then 1 else 0) := by
    have hb := Cactus.encode_index_le_two t b c
    have hz : (Cactus.encode t).toShape.index b c = 0 ∨
        (Cactus.encode t).toShape.index b c = 1 ∨
        (Cactus.encode t).toShape.index b c = 2 := by omega
    rcases hz with hz | hz | hz <;> simp [hz]
  simp_rw [hfactor]
  simp only [Finset.prod_pow_eq_pow_sum]
  rw [Cactus.encode_indexTwoCount]

/-- Full actual Wick mass of all source square classes in one clean pair.
The extracted factor is Hermite norm multiplicity, not an isomorphism count. -/
theorem cleanGoodPair_contraction_product {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p) :
    (∏ s ∈ sourceSquareClasses p i,
      ∏ C : Quotient p.circle, overlapCoordinateContractions p (s, C)) =
        2 ^ (ts i).leafCount := by
  classical
  obtain ⟨hF, hgood⟩ := (mem_goodFirstPositions ts p i).mp
    (cleanGoodFirstPositions_subset ts p hi)
  obtain ⟨hij, hmin, hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  obtain ⟨hR, hcost, _⟩ := nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood
  obtain ⟨es, _, hs, _, _⟩ := first_reuse_R_equal_cost_equivs ts d p h i
    (firstReuseReceiver ts d p h i) hij hF hR hmin hshare hcost
  rw [sourceSquareClasses, Finset.prod_image]
  · calc
      _ = ∏ b : Fin (Cactus.encode (ts i)).toShape.squares,
          ∏ c : Fin (Cactus.encode (ts i)).toShape.circles,
            ((Cactus.encode (ts i)).toShape.index b c).factorial := by
        apply Finset.prod_congr rfl
        intro b _
        exact regularSquare_contraction_product_eq d p
          (fun t => Cactus.encode_index_le_two (ts t)) h i (firstReuseReceiver ts d p h i)
          (ne_of_lt hij) b (es b) (hs b) (cleanGoodPair_square_exclusive ts d p h i hi b)
      _ = _ := cleanPair_encoded_factorial_product (ts i)
  · intro a _ b _ hab
    exact p.square_injective i a b (Quotient.exact hab)

/-- The disjoint union of square classes whose whole Hermite factors are
extracted by the actual clean canonical pairs. -/
noncomputable def cleanGoodSquareClasses {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    Finset (Quotient p.square) :=
  (cleanGoodFirstPositions ts p).biUnion (sourceSquareClasses p)

private theorem cleanGoodSquareClasses_pairwise {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    Set.PairwiseDisjoint (↑(cleanGoodFirstPositions ts p)) (sourceSquareClasses p) := by
  intro i hi j hj hij
  exact sourceSquareClasses_disjoint_of_F p i j
    ((mem_goodFirstPositions ts p i).mp (cleanGoodFirstPositions_subset ts p hi)).1
    ((mem_goodFirstPositions ts p j).mp (cleanGoodFirstPositions_subset ts p hj)).1 hij

theorem cleanGoodSquareClasses_card {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :
    (cleanGoodSquareClasses ts p).card = ∑ i ∈ cleanGoodFirstPositions ts p, (ts i).cost := by
  classical
  rw [cleanGoodSquareClasses, Finset.card_biUnion (cleanGoodSquareClasses_pairwise ts p)]
  simp only [sourceSquareClasses_card, FramedShape.toShape_squares, Cactus.encode_squares]

noncomputable def cleanGoodContractionRemainder {k : ℕ}
    (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : ℕ :=
  ∏ s ∈ Finset.univ \ cleanGoodSquareClasses ts p,
    ∏ C : Quotient p.circle, overlapCoordinateContractions p (s, C)

/-- Actual global Wick count after all clean Hermite norm factors have been
extracted. The complement product is explicitly retained; no decoder count
or extra graph-isomorphism multiplicity is assumed. -/
theorem overlapContractionCount_eq_clean_pair_factors {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    overlapContractionCount p =
      2 ^ (∑ i ∈ cleanGoodFirstPositions ts p, (ts i).leafCount) *
        cleanGoodContractionRemainder ts p := by
  classical
  have hprod : (∏ s ∈ cleanGoodSquareClasses ts p,
      ∏ C : Quotient p.circle, overlapCoordinateContractions p (s, C)) =
        2 ^ (∑ i ∈ cleanGoodFirstPositions ts p, (ts i).leafCount) := by
    calc
      _ = ∏ i ∈ cleanGoodFirstPositions ts p,
          ∏ s ∈ sourceSquareClasses p i,
            ∏ C : Quotient p.circle, overlapCoordinateContractions p (s, C) := by
        exact Finset.prod_biUnion (cleanGoodSquareClasses_pairwise ts p)
      _ = ∏ i ∈ cleanGoodFirstPositions ts p, (2 : ℕ) ^ (ts i).leafCount := by
        apply Finset.prod_congr rfl
        intro i hi
        exact cleanGoodPair_contraction_product ts d p h i hi
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  have hsplit := Finset.prod_sdiff (f := fun s : Quotient p.square =>
    ∏ C : Quotient p.circle, overlapCoordinateContractions p (s, C))
    (Finset.subset_univ (cleanGoodSquareClasses ts p))
  have htotal : (∏ s : Quotient p.square,
      ∏ C : Quotient p.circle, overlapCoordinateContractions p (s, C)) =
        overlapContractionCount p := by
    simp only [overlapContractionCount, Fintype.prod_prod_type]
  rw [hprod, htotal] at hsplit
  exact hsplit.symm.trans (Nat.mul_comm _ _)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `block_mate_payload` -/

section

/-!
# Whole actual clean-block mate payloads at a fixed orientation

Clean square exclusivity forces every source slot into the actual canonical
receiver. A quotient-consistent vertex isomorphism then fixes its square and
circle images. Only a permutation of the repeated Hermite slots remains at
each incidence. Those permutations have total cardinality exactly two to
the source leaf count. One complete payload determines both block halves by
actual Wick involutivity. No independent orientation factor is introduced.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev CleanBlockSlots (τ : BipartiteShape) := Σ b : Fin τ.squares, τ.RowSlot b

abbrev CleanIncidencePerms (τ : BipartiteShape) :=
  ∀ b : Fin τ.squares, ∀ c : Fin τ.circles, Equiv.Perm (Fin (τ.index b c))

abbrev CleanBlockMatePayload (τ σ : BipartiteShape) :=
  BipartiteShape.Iso τ σ × CleanIncidencePerms τ

noncomputable def cleanPayloadSlotEquiv {τ σ : BipartiteShape}
    (P : CleanBlockMatePayload τ σ) : CleanBlockSlots τ ≃ CleanBlockSlots σ :=
  Equiv.sigmaCongr P.1.square (fun b =>
    Equiv.sigmaCongr P.1.circle (fun c =>
      (P.2 b c).trans (finCongr (P.1.edge b c).symm)))

def cleanBlockSlotOccurrence {k : ℕ} {τ : Fin k → BipartiteShape}
    (i : Fin k) (a : CleanBlockSlots (τ i)) : FourierSlotOccurrence τ :=
  ⟨⟨i, a.1, a.2.1⟩, a.2.2⟩

private theorem cleanPayload_slot_ext {k : ℕ} {τ : Fin k → BipartiteShape}
    (a b : FourierSlotOccurrence τ) (hi : a.1 = b.1) (hr : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,r⟩
  rcases b with ⟨b,s⟩
  change a = b at hi
  subst b
  have hrs : r = s := Fin.ext hr
  subst s
  rfl

private theorem cleanPayload_factorial_product (t : Quantitative.DerivationTree) :
    (∏ b : Fin (Cactus.encode t).toShape.squares,
      ∏ c : Fin (Cactus.encode t).toShape.circles,
        ((Cactus.encode t).toShape.index b c).factorial) = 2 ^ t.leafCount := by
  have hfactor (b : Fin (Cactus.encode t).toShape.squares)
      (c : Fin (Cactus.encode t).toShape.circles) :
      ((Cactus.encode t).toShape.index b c).factorial =
        (2 : ℕ) ^ (if (Cactus.encode t).toShape.index b c = 2 then 1 else 0) := by
    have hb := Cactus.encode_index_le_two t b c
    have hz : (Cactus.encode t).toShape.index b c = 0 ∨
        (Cactus.encode t).toShape.index b c = 1 ∨
        (Cactus.encode t).toShape.index b c = 2 := by omega
    rcases hz with hz | hz | hz <;> simp [hz]
  simp_rw [hfactor]
  simp only [Finset.prod_pow_eq_pow_sum]
  rw [Cactus.encode_indexTwoCount]

theorem cleanIncidencePerms_card (t : Quantitative.DerivationTree) :
    Nat.card (CleanIncidencePerms (Cactus.encode t).toShape) = 2 ^ t.leafCount := by
  classical
  simp only [CleanIncidencePerms, Nat.card_eq_fintype_card, Fintype.card_pi,
    Fintype.card_perm, Fintype.card_fin]
  exact cleanPayload_factorial_product t

/-- Cardinality for one fixed target orientation. The reversed target is
obtained by taking σ to be the actual transposed encoded shape. -/
theorem cleanBlockMatePayload_card (t : Quantitative.DerivationTree) (σ : BipartiteShape) :
    Nat.card (CleanBlockMatePayload (Cactus.encode t).toShape σ) =
      Nat.card (BipartiteShape.Iso (Cactus.encode t).toShape σ) * 2 ^ t.leafCount := by
  rw [Nat.card_prod, cleanIncidencePerms_card]

/-- The remaining actual Hermite ordinal data, after the vertex images
have been fixed. Index-zero incidences have the unique empty permutation. -/
def CleanCoordinatePayloadRealizes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)}
    (W : OverlapWickWitness p) (i j : Fin k)
    (es : Fin (Cactus.encode (ts i)).toShape.squares ≃
      Fin (Cactus.encode (ts j)).toShape.squares)
    (ec : Fin (Cactus.encode (ts i)).toShape.circles ≃
      Fin (Cactus.encode (ts j)).toShape.circles)
    (θ : CleanIncidencePerms (Cactus.encode (ts i)).toShape) : Prop :=
  ∀ b c (r : Fin ((Cactus.encode (ts i)).toShape.index b c)),
    (W.mate ⟨⟨i,b,c⟩,r⟩).1 = ⟨j,es b,ec c⟩ ∧
      (W.mate ⟨⟨i,b,c⟩,r⟩).2.val = (θ b c r).val

private theorem cleanBlock_mate_incidence {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (es : Fin (Cactus.encode (ts i)).toShape.squares ≃
      Fin (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.squares)
    (ec : Fin (Cactus.encode (ts i)).toShape.circles ≃
      Fin (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.circles)
    (hs : ∀ b, Quotient.mk p.square ⟨firstReuseReceiver ts d p h i, es b⟩ =
      Quotient.mk p.square ⟨i,b⟩)
    (hc : ∀ c, Quotient.mk p.circle ⟨firstReuseReceiver ts d p h i, ec c⟩ =
      Quotient.mk p.circle ⟨i,c⟩)
    (b : Fin (Cactus.encode (ts i)).toShape.squares)
    (c : Fin (Cactus.encode (ts i)).toShape.circles)
    (r : Fin ((Cactus.encode (ts i)).toShape.index b c)) :
    (W.mate ⟨⟨i,b,c⟩,r⟩).1 = ⟨firstReuseReceiver ts d p h i,es b,ec c⟩ := by
  let a : FourierSlotOccurrence (fun i => (Cactus.encode (ts i)).toShape) := ⟨⟨i,b,c⟩,r⟩
  have hsq := W.mate_square_class a
  have hci := W.mate_circle_class a
  have ht : (W.mate a).1.1 = firstReuseReceiver ts d p h i := by
    rcases cleanGoodPair_square_exclusive ts d p h i hi b
      (W.mate a).1.1 (W.mate a).1.2.1 hsq with he | he
    · exact False.elim (W.mate_block_ne a he)
    · exact he
  change (W.mate a).1 = _
  generalize hm : W.mate a = u at hsq hci ht ⊢
  rcases u with ⟨⟨t,⟨b',c'⟩⟩,r'⟩
  change t = firstReuseReceiver ts d p h i at ht
  subst t
  have hbe : b' = es b := p.square_injective _ _ _
    (Quotient.exact (hsq.trans (hs b).symm))
  have hce : c' = ec c := p.circle_injective _ _ _
    (Quotient.exact (hci.trans (hc c).symm))
  change (⟨firstReuseReceiver ts d p h i, (b',c')⟩ :
    OverlapIncidence (fun i => (Cactus.encode (ts i)).toShape)) = _
  rw [hbe,hce]

/-- Actual clean-block data construct every remaining incidence permutation.
The vertex equivalences are the conditioned actual isomorphism coordinates;
the receiver is always the canonical first reuse, not an assumed partner. -/
theorem cleanBlock_actual_incidencePerms_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (es : Fin (Cactus.encode (ts i)).toShape.squares ≃
      Fin (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.squares)
    (ec : Fin (Cactus.encode (ts i)).toShape.circles ≃
      Fin (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.circles)
    (hs : ∀ b, Quotient.mk p.square ⟨firstReuseReceiver ts d p h i,es b⟩ =
      Quotient.mk p.square ⟨i,b⟩)
    (hc : ∀ c, Quotient.mk p.circle ⟨firstReuseReceiver ts d p h i,ec c⟩ =
      Quotient.mk p.circle ⟨i,c⟩)
    (he : ∀ b c, (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.index
      (es b) (ec c) = (Cactus.encode (ts i)).toShape.index b c) :
    ∃ θ : CleanIncidencePerms (Cactus.encode (ts i)).toShape,
      CleanCoordinatePayloadRealizes ts W i (firstReuseReceiver ts d p h i) es ec θ := by
  classical
  let src (b) (c) (r : Fin ((Cactus.encode (ts i)).toShape.index b c)) :
      FourierSlotOccurrence (fun i => (Cactus.encode (ts i)).toShape) := ⟨⟨i,b,c⟩,r⟩
  have hinc (b) (c) (r : Fin ((Cactus.encode (ts i)).toShape.index b c)) :
      (W.mate (src b c r)).1 = ⟨firstReuseReceiver ts d p h i,es b,ec c⟩ :=
    cleanBlock_mate_incidence ts d p h W i hi es ec hs hc b c r
  let f (b) (c) : Fin ((Cactus.encode (ts i)).toShape.index b c) →
      Fin ((Cactus.encode (ts i)).toShape.index b c) := fun r =>
    ⟨(W.mate (src b c r)).2.val, by
      have hb := (W.mate (src b c r)).2.isLt
      have hind : (Cactus.encode (ts (W.mate (src b c r)).1.1)).toShape.index
          (W.mate (src b c r)).1.2.1 (W.mate (src b c r)).1.2.2 =
            (Cactus.encode (ts i)).toShape.index b c := by
        change (fun a : OverlapIncidence (fun i => (Cactus.encode (ts i)).toShape) =>
          (Cactus.encode (ts a.1)).toShape.index a.2.1 a.2.2) (W.mate (src b c r)).1 = _
        rw [hinc]
        exact he b c
      exact hind ▸ hb⟩
  have hfinj (b) (c) : Function.Injective (f b c) := by
    intro r s hrs
    have hordinal : (W.mate (src b c r)).2.val = (W.mate (src b c s)).2.val :=
      congrArg Fin.val hrs
    have hslots := cleanPayload_slot_ext _ _
      ((hinc b c r).trans (hinc b c s).symm) hordinal
    have hsource := W.mate.injective hslots
    have hval := congrArg (fun a : FourierSlotOccurrence
      (fun i => (Cactus.encode (ts i)).toShape) => a.2.val) hsource
    exact Fin.ext hval
  let θ : CleanIncidencePerms (Cactus.encode (ts i)).toShape := fun b c =>
    Equiv.ofBijective (f b c) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfinj b c,rfl⟩)
  refine ⟨θ, ?_⟩
  intro b c r
  exact ⟨hinc b c r, rfl⟩

/-- An actual complete direct vertex isomorphism and the remaining Hermite
permutations recover every source-block mate. -/
theorem cleanBlock_direct_payload_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape
      (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape)
    (hs : ∀ b, Quotient.mk p.square ⟨firstReuseReceiver ts d p h i,e.square b⟩ =
      Quotient.mk p.square ⟨i,b⟩)
    (hc : ∀ c, Quotient.mk p.circle ⟨firstReuseReceiver ts d p h i,e.circle c⟩ =
      Quotient.mk p.circle ⟨i,c⟩) :
    ∃ θ : CleanIncidencePerms (Cactus.encode (ts i)).toShape,
      ∀ s : CleanBlockSlots (Cactus.encode (ts i)).toShape,
        W.mate (cleanBlockSlotOccurrence i s) =
          cleanBlockSlotOccurrence (firstReuseReceiver ts d p h i)
            (cleanPayloadSlotEquiv (e,θ) s) := by
  obtain ⟨θ,hθ⟩ := cleanBlock_actual_incidencePerms_exists ts d p h W i hi
    e.square e.circle hs hc e.edge
  refine ⟨θ, ?_⟩
  rintro ⟨b,⟨c,r⟩⟩
  apply cleanPayload_slot_ext
  · exact (hθ b c r).1
  · exact (hθ b c r).2

theorem cleanBlock_reversed_payload_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p)
    (e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape
      (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.transpose)
    (hs : ∀ b, Quotient.mk p.square ⟨firstReuseReceiver ts d p h i,e.square b⟩ =
      Quotient.mk p.square ⟨i,b⟩)
    (hc : ∀ c, Quotient.mk p.circle ⟨firstReuseReceiver ts d p h i,e.circle c⟩ =
      Quotient.mk p.circle ⟨i,c⟩) :
    ∃ θ : CleanIncidencePerms (Cactus.encode (ts i)).toShape,
      ∀ s : CleanBlockSlots (Cactus.encode (ts i)).toShape,
        W.mate (cleanBlockSlotOccurrence i s) =
          cleanBlockSlotOccurrence (firstReuseReceiver ts d p h i)
            (cleanPayloadSlotEquiv (e,θ) s) := by
  obtain ⟨θ,hθ⟩ := cleanBlock_actual_incidencePerms_exists ts d p h W i hi
    e.square e.circle hs hc e.edge
  refine ⟨θ, ?_⟩
  rintro ⟨b,⟨c,r⟩⟩
  apply cleanPayload_slot_ext
  · exact (hθ b c r).1
  · exact (hθ b c r).2

/-- The actual canonical clean receiver supplies one of the two complete
orientation-conditioned payloads. This existence disjunction does not
charge an independent orientation choice at each pair. -/
theorem cleanBlock_actual_payload_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p) :
    (∃ P : CleanBlockMatePayload (Cactus.encode (ts i)).toShape
        (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape,
      ∀ s : CleanBlockSlots (Cactus.encode (ts i)).toShape,
        W.mate (cleanBlockSlotOccurrence i s) =
          cleanBlockSlotOccurrence (firstReuseReceiver ts d p h i) (cleanPayloadSlotEquiv P s)) ∨
    (∃ P : CleanBlockMatePayload (Cactus.encode (ts i)).toShape
        (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape.transpose,
      ∀ s : CleanBlockSlots (Cactus.encode (ts i)).toShape,
        W.mate (cleanBlockSlotOccurrence i s) =
          cleanBlockSlotOccurrence (firstReuseReceiver ts d p h i) (cleanPayloadSlotEquiv P s)) := by
  obtain ⟨hF,hgood⟩ := (mem_goodFirstPositions ts p i).mp
    (cleanGoodFirstPositions_subset ts p hi)
  obtain ⟨hij,hmin,hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  obtain ⟨hR,hcost,_⟩ := nonexceptional_firstReuseReceiver_spec ts d p h i hF hgood
  rcases first_reuse_R_equal_cost_direct_or_reversed_iso ts d p h i
    (firstReuseReceiver ts d p h i) hij hF hR hmin hshare hcost with
    ⟨e,hs,hc⟩ | ⟨e,hs,hc⟩
  · obtain ⟨θ,hθ⟩ := cleanBlock_direct_payload_exists ts d p h W i hi e hs hc
    exact Or.inl ⟨(e,θ),hθ⟩
  · obtain ⟨θ,hθ⟩ := cleanBlock_reversed_payload_exists ts d p h W i hi e hs hc
    exact Or.inr ⟨(e,θ),hθ⟩

/-- One fixed-orientation whole-block payload determines both halves. The
opposite block needs no second isomorphism or Hermite permutation payload. -/
theorem cleanBlock_slotEquiv_determines_both_blocks {k : ℕ}
    {τ : Fin k → BipartiteShape} {p q : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (F : CleanBlockSlots (τ i) ≃ CleanBlockSlots (τ j))
    (hW : ∀ s : CleanBlockSlots (τ i), W.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence j (F s))
    (hV : ∀ s : CleanBlockSlots (τ i), V.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence j (F s)) :
    (∀ s : CleanBlockSlots (τ i), W.mate (cleanBlockSlotOccurrence i s) =
      V.mate (cleanBlockSlotOccurrence i s)) ∧
    (∀ t : CleanBlockSlots (τ j), W.mate (cleanBlockSlotOccurrence j t) =
      V.mate (cleanBlockSlotOccurrence j t)) := by
  constructor
  · intro s
    exact (hW s).trans (hV s).symm
  · intro t
    obtain ⟨s,hs⟩ := F.surjective t
    have hWs : W.mate (cleanBlockSlotOccurrence i s) = cleanBlockSlotOccurrence j t := by
      rw [← hs]
      exact hW s
    have hVs : V.mate (cleanBlockSlotOccurrence i s) = cleanBlockSlotOccurrence j t := by
      rw [← hs]
      exact hV s
    have hWback := congrArg W.mate hWs
    have hVback := congrArg V.mate hVs
    rw [W.mate_involutive] at hWback
    rw [V.mate_involutive] at hVback
    exact hWback.symm.trans hVback

theorem cleanBlock_reversed_payload_determines_both_blocks {k : ℕ}
    {τ : Fin k → BipartiteShape} {p q : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (P : CleanBlockMatePayload (τ i) (τ j).transpose)
    (hW : ∀ s : CleanBlockSlots (τ i), W.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence j (cleanPayloadSlotEquiv (σ := (τ j).transpose) P s))
    (hV : ∀ s : CleanBlockSlots (τ i), V.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence j (cleanPayloadSlotEquiv (σ := (τ j).transpose) P s)) :
    (∀ s : CleanBlockSlots (τ i), W.mate (cleanBlockSlotOccurrence i s) =
      V.mate (cleanBlockSlotOccurrence i s)) ∧
    (∀ t : CleanBlockSlots (τ j), W.mate (cleanBlockSlotOccurrence j t) =
      V.mate (cleanBlockSlotOccurrence j t)) :=
  cleanBlock_slotEquiv_determines_both_blocks W V i j (cleanPayloadSlotEquiv (σ := (τ j).transpose) P) hW hV

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `block_inverse_payload` -/

section

/-!
# Receiver-first whole clean-block payloads use the original inverse

The inverse payload transports each inverse incidence permutation through
its actual Fourier-index equality. Its whole-slot equivalence is exactly
the inverse of the original one. For a reversed pair, inverse boundary
equations give an isomorphism from the receiver to the source transpose.
Actual Wick involutivity therefore recovers every receiver-first mate from
the original payload; a second payload or orientation choice is unnecessary.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The inverse incidence permutations are conjugated by the inverse
isomorphism's actual Fourier-index equality. -/
noncomputable def cleanPayloadInverse {τ σ : BipartiteShape}
    (P : CleanBlockMatePayload τ σ) : CleanBlockMatePayload σ τ :=
  ⟨P.1.symm, fun b c =>
    let T := finCongr (P.1.symm.edge b c)
    T.symm.trans ((P.2 (P.1.square.symm b) (P.1.circle.symm c)).symm.trans T)⟩

private theorem inversePayload_slot_ext {τ : BipartiteShape} (s t : CleanBlockSlots τ)
    (hb : s.1 = t.1) (hc : s.2.1 = t.2.1) (hr : s.2.2.val = t.2.2.val) : s = t := by
  rcases s with ⟨b,⟨c,r⟩⟩
  rcases t with ⟨b',⟨c',r'⟩⟩
  change b = b' at hb
  subst b'
  change c = c' at hc
  subst c'
  have he : r = r' := Fin.ext hr
  subst r'
  rfl

private theorem cleanPayloadSlotEquiv_apply_inverse {τ σ : BipartiteShape}
    (P : CleanBlockMatePayload τ σ) (t : CleanBlockSlots σ) :
    cleanPayloadSlotEquiv P (cleanPayloadSlotEquiv (cleanPayloadInverse P) t) = t := by
  rcases t with ⟨b,⟨c,r⟩⟩
  apply inversePayload_slot_ext
  · change P.1.square (P.1.square.symm b) = b
    exact P.1.square.apply_symm_apply b
  · change P.1.circle (P.1.circle.symm c) = c
    exact P.1.circle.apply_symm_apply c
  · let T := finCongr (P.1.symm.edge b c)
    change (P.2 (P.1.square.symm b) (P.1.circle.symm c)
      (T.symm (T ((P.2 (P.1.square.symm b) (P.1.circle.symm c)).symm
        (T.symm r))))).val = r.val
    let θ := P.2 (P.1.square.symm b) (P.1.circle.symm c)
    have hT := T.symm_apply_apply (θ.symm (T.symm r))
    have hθ := θ.apply_symm_apply (T.symm r)
    exact (congrArg (fun x => (θ x).val) hT).trans
      ((congrArg (fun x => x.val) hθ).trans (by rfl))

/-- No opposite-side payload freedom remains: the slot map is exactly the
original slot equivalence's inverse. -/
theorem cleanPayloadSlotEquiv_inverse {τ σ : BipartiteShape}
    (P : CleanBlockMatePayload τ σ) :
    cleanPayloadSlotEquiv (cleanPayloadInverse P) = (cleanPayloadSlotEquiv P).symm := by
  apply Equiv.ext
  intro t
  apply (cleanPayloadSlotEquiv P).injective
  exact (cleanPayloadSlotEquiv_apply_inverse P t).trans
    ((cleanPayloadSlotEquiv P).apply_symm_apply t).symm

/-- Reversing a reversed whole-block payload gives the receiver-to-source
transpose isomorphism, with the already constructed inverse ordinals. -/
noncomputable def cleanReversedPayloadInverse {τ σ : BipartiteShape}
    (P : CleanBlockMatePayload τ σ.transpose) : CleanBlockMatePayload σ τ.transpose :=
  ⟨{ square := P.1.square.symm
     circle := P.1.circle.symm
     left := by
       exact (congrArg P.1.circle.symm P.1.right).symm.trans
         (P.1.circle.symm_apply_apply τ.right)
     right := by
       exact (congrArg P.1.circle.symm P.1.left).symm.trans
         (P.1.circle.symm_apply_apply τ.left)
     edge := P.1.symm.edge },
    (cleanPayloadInverse P).2⟩

theorem cleanReversedPayloadSlotEquiv_inverse {τ σ : BipartiteShape}
    (P : CleanBlockMatePayload τ σ.transpose) :
    cleanPayloadSlotEquiv (σ := τ.transpose) (cleanReversedPayloadInverse P) =
      (cleanPayloadSlotEquiv (σ := σ.transpose) P).symm := by
  change cleanPayloadSlotEquiv (τ := σ.transpose) (σ := τ) (cleanPayloadInverse P) =
    (cleanPayloadSlotEquiv (τ := τ) (σ := σ.transpose) P).symm
  exact cleanPayloadSlotEquiv_inverse P

/-- The actual receiver-side slot map follows solely from source-side
realization and the existing Wick involution. -/
theorem cleanBlock_slotEquiv_receiver_realizes {k : ℕ}
    {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (i j : Fin k)
    (F : CleanBlockSlots (τ i) ≃ CleanBlockSlots (τ j))
    (hW : ∀ s, W.mate (cleanBlockSlotOccurrence i s) = cleanBlockSlotOccurrence j (F s)) :
    ∀ t, W.mate (cleanBlockSlotOccurrence j t) =
      cleanBlockSlotOccurrence i (F.symm t) := by
  intro t
  have hh := congrArg W.mate (hW (F.symm t))
  rw [W.mate_involutive, Equiv.apply_symm_apply] at hh
  exact hh.symm

theorem cleanBlock_inversePayload_receiver_realizes {k : ℕ}
    {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (i j : Fin k)
    (P : CleanBlockMatePayload (τ i) (τ j))
    (hW : ∀ s, W.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence j (cleanPayloadSlotEquiv P s)) :
    ∀ t, W.mate (cleanBlockSlotOccurrence j t) =
      cleanBlockSlotOccurrence i (cleanPayloadSlotEquiv (cleanPayloadInverse P) t) := by
  rw [cleanPayloadSlotEquiv_inverse]
  exact cleanBlock_slotEquiv_receiver_realizes W i j (cleanPayloadSlotEquiv P) hW

theorem cleanBlock_reversedInversePayload_receiver_realizes {k : ℕ}
    {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (i j : Fin k)
    (P : CleanBlockMatePayload (τ i) (τ j).transpose)
    (hW : ∀ s, W.mate (cleanBlockSlotOccurrence i s) =
      cleanBlockSlotOccurrence j (cleanPayloadSlotEquiv (σ := (τ j).transpose) P s)) :
    ∀ t, W.mate (cleanBlockSlotOccurrence j t) = cleanBlockSlotOccurrence i
      (cleanPayloadSlotEquiv (σ := (τ i).transpose) (cleanReversedPayloadInverse P) t) := by
  rw [cleanReversedPayloadSlotEquiv_inverse]
  exact cleanBlock_slotEquiv_receiver_realizes W i j
    (cleanPayloadSlotEquiv (σ := (τ j).transpose) P) hW

/-- A clean pair can be visited receiver first in either actual orientation.
Its receiver-side payload is constructed as the original inverse. -/
theorem cleanBlock_actual_receiverFirst_payload_exists {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (i : Fin k) (hi : i ∈ cleanGoodFirstPositions ts p) :
    (∃ Q : CleanBlockMatePayload
        (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape (Cactus.encode (ts i)).toShape,
      ∀ t, W.mate (cleanBlockSlotOccurrence (firstReuseReceiver ts d p h i) t) =
        cleanBlockSlotOccurrence i (cleanPayloadSlotEquiv Q t)) ∨
    (∃ Q : CleanBlockMatePayload
        (Cactus.encode (ts (firstReuseReceiver ts d p h i))).toShape
        (Cactus.encode (ts i)).toShape.transpose,
      ∀ t, W.mate (cleanBlockSlotOccurrence (firstReuseReceiver ts d p h i) t) =
        cleanBlockSlotOccurrence i
          (cleanPayloadSlotEquiv (σ := (Cactus.encode (ts i)).toShape.transpose) Q t)) := by
  rcases cleanBlock_actual_payload_exists ts d p h W i hi with ⟨P,hP⟩ | ⟨P,hP⟩
  · exact Or.inl ⟨cleanPayloadInverse P,
      cleanBlock_inversePayload_receiver_realizes W i _ P hP⟩
  · exact Or.inr ⟨cleanReversedPayloadInverse P,
      cleanBlock_reversedInversePayload_receiver_realizes W i _ P hP⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
