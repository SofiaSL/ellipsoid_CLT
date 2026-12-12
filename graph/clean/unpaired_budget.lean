import graph.clean.block_inverse_payload
import graph.partial_matching_contraction

/-!
# Unpaired budget

This module collects the following parts, each in its own section:

- `payload_covariance`: One whole-block payload sums to one covariance factor
- `reversed_payload_covariance`: The reversed clean-block payload has the same exact covariance mass
- `unpaired_budget`: The actual coefficient partition after clean-pair extraction
-/

/-! ## `payload_covariance` -/

section

/-!
# One whole-block payload sums to one covariance factor

The payload jointly contains the boundary-preserving vertex isomorphism
and the actual repeated-Hermite slot permutations. Summing its aspect
weight gives precisely the existing leading covariance kernel, with no
second Wick factor. For a fixed disjoint position partition, summing the
coefficient words therefore preserves the exact powers of variance and L1.
The global overlap-to-payload encoding and orientation regime are separate.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

noncomputable def cleanPayloadMass (γ : ℝ) (t u : DerivationTree) : ℝ :=
  ∑ _P : CleanBlockMatePayload (Cactus.encode t).toShape (Cactus.encode u).toShape,
    (γ / 2) ^ t.cost

/-- Isomorphism and Hermite choices are counted jointly, once per pair. -/
theorem cleanPayloadMass_eq_leadingCovariance (γ : ℝ) (t u : DerivationTree) :
    cleanPayloadMass γ t u = Cactus.leadingCovariance γ t u := by
  calc
    _ = (Nat.card (CleanBlockMatePayload (Cactus.encode t).toShape
        (Cactus.encode u).toShape) : ℝ) * (γ / 2) ^ t.cost := by
      simp only [cleanPayloadMass, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := by
      rw [cleanBlockMatePayload_card]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.card_eq_fintype_card,
        Cactus.leadingCovariance]

theorem cleanPayloadMass_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (t u : DerivationTree) :
    0 ≤ cleanPayloadMass γ t u := by
  rw [cleanPayloadMass_eq_leadingCovariance]
  exact Cactus.leadingCovariance_nonneg hγ t u

/-- Exact coefficient contraction after conditioning on a fixed disjoint
position partition. This does not assert factorization of overlap weights. -/
theorem sum_abs_coefficient_clean_payload_variance {I P U : Type*}
    [Fintype I] [Fintype P] [Fintype U]
    (e : (P × Fin 2) ⊕ U ≃ I) (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (hf : NonnegativeMoments.Separated f) :
    (∑ ts : I → f.support, (∏ i, |f (ts i).val|) *
      ∏ p, cleanPayloadMass γ (ts (e (.inl (p, 0)))).val (ts (e (.inl (p, 1)))).val) =
      leadingVariance γ f ^ Fintype.card P *
        finiteCoefficientL1 f ^ Fintype.card U := by
  simp only [cleanPayloadMass_eq_leadingCovariance]
  exact sum_abs_coefficient_partial_matching_variance e γ f hf

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `reversed_payload_covariance` -/

section

/-!
# The reversed clean-block payload has the same exact covariance mass

Boundary symmetry transports the target orientation bijectively. Thus a
fixed reversed orientation also contributes one leading covariance kernel;
there is no extra factor of two when the entering boundary has already
identified which orientation is used.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable def cleanPayloadTargetEquiv (τ : BipartiteShape)
    {σ ρ : BipartiteShape} (e : BipartiteShape.Iso σ ρ) :
    CleanBlockMatePayload τ σ ≃ CleanBlockMatePayload τ ρ :=
  Equiv.prodCongr
    { toFun := fun f => f.trans e
      invFun := fun f => f.trans e.symm
      left_inv := by
        intro f
        apply BipartiteShape.Iso.ext <;> ext x <;>
          simp [BipartiteShape.Iso.trans, BipartiteShape.Iso.symm]
      right_inv := by
        intro f
        apply BipartiteShape.Iso.ext <;> ext x <;>
          simp [BipartiteShape.Iso.trans, BipartiteShape.Iso.symm] }
    (Equiv.refl _)

noncomputable def cleanReversedPayloadMass (γ : ℝ) (t u : DerivationTree) : ℝ :=
  ∑ _P : CleanBlockMatePayload (Cactus.encode t).toShape (Cactus.encode u).toShape.transpose,
    (γ / 2) ^ t.cost

theorem cleanReversedPayloadMass_eq_leadingCovariance (γ : ℝ) (t u : DerivationTree) :
    cleanReversedPayloadMass γ t u = Cactus.leadingCovariance γ t u := by
  have hc : Nat.card (CleanBlockMatePayload (Cactus.encode t).toShape
        (Cactus.encode u).toShape.transpose) =
      Nat.card (CleanBlockMatePayload (Cactus.encode t).toShape (Cactus.encode u).toShape) :=
    (Nat.card_congr (cleanPayloadTargetEquiv (Cactus.encode t).toShape
      ((Cactus.encode u).transposeIso (Cactus.encode_boundarySymmetric u)))).symm
  calc
    _ = (Nat.card (CleanBlockMatePayload (Cactus.encode t).toShape
        (Cactus.encode u).toShape.transpose) : ℝ) * (γ / 2) ^ t.cost := by
      simp only [cleanReversedPayloadMass, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = (Nat.card (CleanBlockMatePayload (Cactus.encode t).toShape
        (Cactus.encode u).toShape) : ℝ) * (γ / 2) ^ t.cost := by rw [hc]
    _ = cleanPayloadMass γ t u := by
      simp only [cleanPayloadMass, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := cleanPayloadMass_eq_leadingCovariance γ t u

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `unpaired_budget` -/

section

/-!
# The actual coefficient partition after clean-pair extraction

Removing at most two marked good pairs per deficit adds at most four
unpaired positions. The exact canonical partition therefore retains the
original six-times-vertex-budget coefficient-position cap.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable def cleanLastPositions {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) : Finset (Fin k) :=
  (cleanGoodFirstPositions ts p).image (firstReuseReceiver ts d p h)

noncomputable def cleanUnpairedPositions {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) : Finset (Fin k) :=
  Finset.univ \ (cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h)

theorem cleanLastPositions_subset_pairedLastPositions {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    cleanLastPositions ts d p h ⊆ pairedLastPositions ts d p h := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image.mpr ⟨i, cleanGoodFirstPositions_subset ts p hi, rfl⟩

theorem cleanGoodFirstPositions_disjoint_cleanLastPositions {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    Disjoint (cleanGoodFirstPositions ts p) (cleanLastPositions ts d p h) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (Finset.disjoint_left.mp (goodFirstPositions_disjoint_pairedLastPositions ts d p h))
    (cleanGoodFirstPositions_subset ts p hi)
    (cleanLastPositions_subset_pairedLastPositions ts d p h hj)

theorem cleanLastPositions_card_eq {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (cleanLastPositions ts d p h).card = (cleanGoodFirstPositions ts p).card := by
  classical
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  obtain ⟨hF, hg⟩ := (mem_goodFirstPositions ts p i).mp (cleanGoodFirstPositions_subset ts p hi)
  obtain ⟨hF', hg'⟩ := (mem_goodFirstPositions ts p j).mp (cleanGoodFirstPositions_subset ts p hj)
  exact nonexceptional_firstReuseReceiver_injective ts d p h i j hF hF' hg hg' hij

theorem cleanUnpairedPositions_card_add_twice_pairs {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (cleanUnpairedPositions ts d p h).card + 2 * (cleanGoodFirstPositions ts p).card = k := by
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h))
  rw [Finset.card_union_of_disjoint
    (cleanGoodFirstPositions_disjoint_cleanLastPositions ts d p h),
    cleanLastPositions_card_eq ts d p h] at hc
  simpa only [cleanUnpairedPositions, Finset.card_univ, Fintype.card_fin,
    two_mul, Nat.add_assoc] using hc

/-- Marking a pair adds exactly its two positions to the unpaired part. -/
theorem cleanUnpairedPositions_card_eq_original_add_marks {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (cleanUnpairedPositions ts d p h).card =
      (unpairedCoefficientPositions ts d p h).card + 2 * (markedGoodFirstPositions ts p).card := by
  have hc := cleanUnpairedPositions_card_add_twice_pairs ts d p h
  have ho := unpairedCoefficientPositions_card_add_twice_pairs ts d p h
  have hmarked : markedGoodFirstPositions ts p ⊆ goodFirstPositions ts p := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  have hs : (cleanGoodFirstPositions ts p).card + (markedGoodFirstPositions ts p).card =
      (goodFirstPositions ts p).card :=
    Finset.card_sdiff_add_card_eq_card hmarked
  omega

theorem cleanUnpairedPositions_card_le_square_deficit {k T : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((cleanUnpairedPositions ts d p h).card : ℤ) ≤
      (18 * (T : ℤ) + 6) * dimensionDeficit ts p := by
  have he : ((cleanUnpairedPositions ts d p h).card : ℤ) =
      ((unpairedCoefficientPositions ts d p h).card : ℤ) +
        2 * ((markedGoodFirstPositions ts p).card : ℤ) := by
    exact_mod_cast cleanUnpairedPositions_card_eq_original_add_marks ts d p h
  have ho := unpairedCoefficientPositions_card_le_deficit ts d p h hsize
  have hm := markedGoodFirstPositions_card_le_twice_deficit ts d p h
  nlinarith

/-- The ACTUAL clean Hermite-pair partition retains the original coefficient
position cap, including the trace-length cap for arbitrary coefficient sizes. -/
theorem cleanUnpairedPositions_card_le_min {k T Dv : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (hsize : ∀ i, (ts i).cost ≤ T)
    (hbudget : 3 * T + 1 ≤ Dv) :
    ((cleanUnpairedPositions ts d p h).card : ℤ) ≤
      min (k : ℤ) (6 * (Dv : ℤ) * dimensionDeficit ts p) := by
  apply le_min
  · have hc := Finset.card_le_card (Finset.subset_univ (cleanUnpairedPositions ts d p h))
    have hk : (cleanUnpairedPositions ts d p h).card ≤ k := by simpa using hc
    exact_mod_cast hk
  · have hc := cleanUnpairedPositions_card_le_square_deficit ts d p h hsize
    have hb : 3 * (T : ℤ) + 1 ≤ (Dv : ℤ) := by exact_mod_cast hbudget
    have hd := dimensionDeficit_nonneg ts d p h
    have hm := mul_le_mul_of_nonneg_right hb hd
    nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
