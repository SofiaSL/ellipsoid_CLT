import graph.clean.unpaired_budget
import graph.chronological.compact_atomic_budget
import graph.cost

/-!
# Weighted fiber mass

This module collects the following parts, each in its own section:

- `payload_normalization`: One fixed-orientation alphabet for every actual clean read
- `weighted_fiber_mass`: Weighted finite alphabets with whole clean payloads and unmatched words
-/

/-! ## `payload_normalization` -/

section

/-!
# One fixed-orientation alphabet for every actual clean read

Target boundary symmetry normalizes either actual orientation into the
same complete payload alphabet. The original orientation is recovered from
the known entering boundary image, so it is not stored as a second choice.
The normalized alphabet has exactly one covariance mass.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative

noncomputable def cleanTargetTransposeEquiv (t u : DerivationTree) :
    CleanBlockMatePayload (Cactus.encode t).toShape (Cactus.encode u).toShape ≃
      CleanBlockMatePayload (Cactus.encode t).toShape (Cactus.encode u).toShape.transpose :=
  cleanPayloadTargetEquiv (Cactus.encode t).toShape
    ((Cactus.encode u).transposeIso (Cactus.encode_boundarySymmetric u))

def cleanOrientationTag {τ σ : BipartiteShape} : OrientedCleanEventPayload τ σ → Bool
  | .inl _ => false
  | .inr _ => true

noncomputable def normalizeCleanPayload {t u : DerivationTree}
    (P : OrientedCleanEventPayload (Cactus.encode t).toShape (Cactus.encode u).toShape) :
    CleanBlockMatePayload (Cactus.encode t).toShape (Cactus.encode u).toShape :=
  match P with
  | .inl Q => Q
  | .inr Q => (cleanTargetTransposeEquiv t u).symm Q

noncomputable def denormalizeCleanPayload {t u : DerivationTree} (rev : Bool)
    (P : CleanBlockMatePayload (Cactus.encode t).toShape (Cactus.encode u).toShape) :
    OrientedCleanEventPayload (Cactus.encode t).toShape (Cactus.encode u).toShape :=
  if rev then .inr (cleanTargetTransposeEquiv t u P) else .inl P

@[simp] theorem denormalize_normalizeCleanPayload {t u : DerivationTree}
    (P : OrientedCleanEventPayload (Cactus.encode t).toShape (Cactus.encode u).toShape) :
    denormalizeCleanPayload (cleanOrientationTag P) (normalizeCleanPayload P) = P := by
  cases P <;> simp [denormalizeCleanPayload,cleanOrientationTag,normalizeCleanPayload]

theorem normalizeCleanPayload_injective_of_tag {t u : DerivationTree}
    (P Q : OrientedCleanEventPayload (Cactus.encode t).toShape (Cactus.encode u).toShape)
    (htag : cleanOrientationTag P = cleanOrientationTag Q)
    (hcode : normalizeCleanPayload P = normalizeCleanPayload Q) : P = Q := by
  calc
    _ = denormalizeCleanPayload (cleanOrientationTag P) (normalizeCleanPayload P) :=
      (denormalize_normalizeCleanPayload P).symm
    _ = denormalizeCleanPayload (cleanOrientationTag Q) (normalizeCleanPayload Q) := by rw [htag,hcode]
    _ = _ := denormalize_normalizeCleanPayload Q

/-- The preimage of the receiver's LEFT boundary distinguishes the two
actual orientations by raw source circle index alone. -/
theorem cleanOrientationTag_eq_of_left_boundary_image {t u : DerivationTree}
    (P : OrientedCleanEventPayload (Cactus.encode t).toShape (Cactus.encode u).toShape)
    (s : CleanBlockSlots (Cactus.encode t).toShape)
    (hleft : (orientedCleanEventSlotEquiv P s).2.1.val = 0) :
    cleanOrientationTag P = decide (s.2.1.val = 1) := by
  cases P with
  | inl Q =>
    change (Q.1.circle s.2.1).val = 0 at hleft
    have he : Q.1.circle s.2.1 = (Cactus.encode u).toShape.left := Fin.ext hleft
    have hs := Q.1.circle.injective (he.trans Q.1.left.symm)
    have hv := congrArg Fin.val hs
    change s.2.1.val = 0 at hv
    simp only [cleanOrientationTag,hv]
    decide
  | inr Q =>
    change (Q.1.circle s.2.1).val = 0 at hleft
    have he : Q.1.circle s.2.1 = (Cactus.encode u).toShape.left := Fin.ext hleft
    have hs := Q.1.circle.injective (he.trans Q.1.right.symm)
    have hv := congrArg Fin.val hs
    change s.2.1.val = 1 at hv
    simp only [cleanOrientationTag,hv,decide_true]

abbrev NormalizedTreeCleanPacket :=
  Σ t : DerivationTree, Σ u : DerivationTree,
    CleanBlockMatePayload (Cactus.encode t).toShape (Cactus.encode u).toShape

noncomputable def normalizeTreeCleanPacket (P : CorePhysical.VaryingCleanTreePacket) :
    NormalizedTreeCleanPacket := ⟨P.1,P.2.1,normalizeCleanPayload P.2.2⟩

/-- Equal tree-value bytes and normalized payload, together with the
orientation derived from the entering image, recover the original packet. -/
theorem normalizeTreeCleanPacket_injective_of_tag
    (P Q : CorePhysical.VaryingCleanTreePacket)
    (htag : cleanOrientationTag P.2.2 = cleanOrientationTag Q.2.2)
    (hcode : normalizeTreeCleanPacket P = normalizeTreeCleanPacket Q) : P = Q := by
  rcases P with ⟨t,u,P⟩
  rcases Q with ⟨v,w,Q⟩
  have ht : t = v := congrArg Sigma.fst hcode
  subst v
  have hu : u = w := congrArg (fun z : NormalizedTreeCleanPacket => z.2.1) hcode
  subst w
  have he : normalizeCleanPayload P = normalizeCleanPayload Q := by
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hcode).2)).2
  have hpq := normalizeCleanPayload_injective_of_tag P Q htag he
  subst Q
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `weighted_fiber_mass` -/

section

/-!
# Weighted finite alphabets with whole clean payloads and unmatched words

One supported clean payload jointly records both supported trees, their
boundary-preserving isomorphism and every repeated-Hermite permutation.
Its full weighted mass is exactly the signed leading variance after class
separation. Independent clean payloads therefore retain its exact power.

A dependent finite remainder fiber may record exceptional metadata and
row choices. A uniform bound on its actual cardinal bounds the total mass
by that cardinal times the clean variance power and the actual constrained
unmatched coefficient sum. This is finite alphabet algebra; no overlap
encoder, factorization of a general overlap, orientation regime, or uniform
remainder-cardinality estimate is assumed to have been proved here.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion NonnegativeMoments CostConstrainedWords

/-- Both trees and all joint isomorphism/Hermite choices of one clean pair. -/
abbrev SupportedCleanPairPayload (f : DerivationTree →₀ ℝ) :=
  Σ t : f.support, Σ u : f.support,
    CleanBlockMatePayload (Cactus.encode t.val).toShape (Cactus.encode u.val).toShape

noncomputable def supportedCleanPairWeight (f : DerivationTree →₀ ℝ) (γ : ℝ)
    (P : SupportedCleanPairPayload f) : ℝ :=
  |f P.1.val| * |f P.2.1.val| * (γ / 2) ^ P.1.val.cost

theorem supportedCleanPairWeight_nonneg (f : DerivationTree →₀ ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (P : SupportedCleanPairPayload f) :
    0 ≤ supportedCleanPairWeight f γ P := by
  unfold supportedCleanPairWeight
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg (by linarith) _)

/-- The isomorphism multiplicity and Hermite multiplicity are summed once,
inside the same actual payload. No extra orientation or Wick factor occurs. -/
theorem sum_supportedCleanPairWeight_eq_variance (f : DerivationTree →₀ ℝ)
    (hf : Separated f) (γ : ℝ) :
    (∑ P : SupportedCleanPairPayload f, supportedCleanPairWeight f γ P) =
      leadingVariance γ f := by
  classical
  calc
    _ = ∑ t : f.support, ∑ u : f.support,
        |f t.val| * |f u.val| * cleanPayloadMass γ t.val u.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro u _
      change (∑ _P : CleanBlockMatePayload (Cactus.encode t.val).toShape
        (Cactus.encode u.val).toShape, |f t.val| * |f u.val| * (γ / 2) ^ t.val.cost) = _
      unfold cleanPayloadMass
      rw [Finset.mul_sum]
    _ = ∑ t : f.support, ∑ u : f.support,
        |f t.val| * |f u.val| * Cactus.leadingCovariance γ t.val u.val := by
      simp only [cleanPayloadMass_eq_leadingCovariance]
    _ = ∑ t : f.support, ∑ u ∈ f.support,
        |f t.val| * |f u| * Cactus.leadingCovariance γ t.val u := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_coe_sort f.support
        (fun u => |f t.val| * |f u| * Cactus.leadingCovariance γ t.val u)
    _ = ∑ t ∈ f.support, ∑ u ∈ f.support,
        |f t| * |f u| * Cactus.leadingCovariance γ t u :=
      Finset.sum_coe_sort f.support
        (fun t => ∑ u ∈ f.support, |f t| * |f u| * Cactus.leadingCovariance γ t u)
    _ = leadingVariance γ (NonnegativeMoments.absolute f) := by
      simp only [leadingVariance, absolute_support, absolute_apply]
    _ = leadingVariance γ f := absolute_variance hf γ

noncomputable def cleanPayloadWordWeight (f : DerivationTree →₀ ℝ) (γ : ℝ) (p : ℕ)
    (z : Fin p → SupportedCleanPairPayload f) : ℝ :=
  ∏ i, supportedCleanPairWeight f γ (z i)

theorem cleanPayloadWordWeight_nonneg (f : DerivationTree →₀ ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (p : ℕ) (z : Fin p → SupportedCleanPairPayload f) :
    0 ≤ cleanPayloadWordWeight f γ p z :=
  Finset.prod_nonneg (fun _ _ => supportedCleanPairWeight_nonneg f hγ _)

theorem sum_cleanPayloadWordWeight_eq_variance_power (f : DerivationTree →₀ ℝ)
    (hf : Separated f) (γ : ℝ) (p : ℕ) :
    (∑ z : Fin p → SupportedCleanPairPayload f, cleanPayloadWordWeight f γ p z) =
      leadingVariance γ f ^ p := by
  calc
    _ = ∏ _i : Fin p, ∑ P : SupportedCleanPairPayload f, supportedCleanPairWeight f γ P :=
      (Fintype.prod_sum (fun _i : Fin p => supportedCleanPairWeight f γ)).symm
    _ = _ := by simp only [sum_supportedCleanPairWeight_eq_variance f hf γ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A dependent exceptional/row alphabet after clean payload and unmatched
coefficient words have been fixed. The fiber itself may depend on both. -/
noncomputable def cleanPayloadFiberMass (f : DerivationTree →₀ ℝ) (γ : ℝ) (p u R : ℕ)
    (E : (Fin p → SupportedCleanPairPayload f) → (Fin u → f.support) → Type*)
    [∀ z w, Fintype (E z w)] : ℝ :=
  ∑ z : Fin p → SupportedCleanPairPayload f,
    ∑ w ∈ supportedWordsWithinCost f u R, ∑ _a : E z w,
      cleanPayloadWordWeight f γ p z * ∏ i, |f (w i).val|

private theorem cleanFiber_constant_product_sum (f : DerivationTree →₀ ℝ)
    (hf : Separated f) (γ : ℝ) (p u R : ℕ) (N : ℝ) :
    (∑ z : Fin p → SupportedCleanPairPayload f,
      ∑ w ∈ supportedWordsWithinCost f u R,
        N * (cleanPayloadWordWeight f γ p z * ∏ i, |f (w i).val|)) =
      N * leadingVariance γ f ^ p *
        (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) := by
  have hinner (z : Fin p → SupportedCleanPairPayload f) :
      (∑ w ∈ supportedWordsWithinCost f u R,
        N * (cleanPayloadWordWeight f γ p z * ∏ i, |f (w i).val|)) =
      (N * cleanPayloadWordWeight f γ p z) *
        (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  simp_rw [hinner]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_cleanPayloadWordWeight_eq_variance_power f hf γ p]

theorem cleanPayloadFiberMass_eq_sum_card (f : DerivationTree →₀ ℝ) (γ : ℝ)
    (p u R : ℕ)
    (E : (Fin p → SupportedCleanPairPayload f) → (Fin u → f.support) → Type*)
    [∀ z w, Fintype (E z w)] :
    cleanPayloadFiberMass f γ p u R E =
      ∑ z : Fin p → SupportedCleanPairPayload f,
        ∑ w ∈ supportedWordsWithinCost f u R,
          (Nat.card (E z w) : ℝ) *
            (cleanPayloadWordWeight f γ p z * ∏ i, |f (w i).val|) := by
  unfold cleanPayloadFiberMass
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- A fixed finite remainder alphabet multiplies the weighted mass exactly.
This also applies to a dependent alphabet with the same fiber cardinal. -/
theorem cleanPayloadFiberMass_eq_of_card (f : DerivationTree →₀ ℝ) (hf : Separated f)
    (γ : ℝ) (p u R N : ℕ)
    (E : (Fin p → SupportedCleanPairPayload f) → (Fin u → f.support) → Type*)
    [∀ z w, Fintype (E z w)]
    (hcard : ∀ z w, w ∈ supportedWordsWithinCost f u R → Nat.card (E z w) = N) :
    cleanPayloadFiberMass f γ p u R E = (N : ℝ) * leadingVariance γ f ^ p *
      (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) := by
  rw [cleanPayloadFiberMass_eq_sum_card]
  calc
    _ = ∑ z : Fin p → SupportedCleanPairPayload f,
        ∑ w ∈ supportedWordsWithinCost f u R,
          (N : ℝ) * (cleanPayloadWordWeight f γ p z * ∏ i, |f (w i).val|) := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w hw
      rw [hcard z w hw]
    _ = _ := cleanFiber_constant_product_sum f hf γ p u R N

theorem cleanPayloadFiberMass_nonneg (f : DerivationTree →₀ ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (p u R : ℕ)
    (E : (Fin p → SupportedCleanPairPayload f) → (Fin u → f.support) → Type*)
    [∀ z w, Fintype (E z w)] : 0 ≤ cleanPayloadFiberMass f γ p u R E := by
  apply Finset.sum_nonneg
  intro z _
  apply Finset.sum_nonneg
  intro w _
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (cleanPayloadWordWeight_nonneg f hγ p z)
    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))

/-- This is an explicit finite-fiber-cardinality input to algebra, not an
assumed overlap decoder or a claimed bound for a particular remainder fiber. -/
theorem cleanPayloadFiberMass_le_of_card (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {γ : ℝ} (hγ : 0 ≤ γ) (p u R N : ℕ)
    (E : (Fin p → SupportedCleanPairPayload f) → (Fin u → f.support) → Type*)
    [∀ z w, Fintype (E z w)]
    (hcard : ∀ z w, w ∈ supportedWordsWithinCost f u R → Nat.card (E z w) ≤ N) :
    cleanPayloadFiberMass f γ p u R E ≤ (N : ℝ) * leadingVariance γ f ^ p *
      (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|) := by
  rw [cleanPayloadFiberMass_eq_sum_card]
  calc
    _ ≤ ∑ z : Fin p → SupportedCleanPairPayload f,
        ∑ w ∈ supportedWordsWithinCost f u R,
          (N : ℝ) * (cleanPayloadWordWeight f γ p z * ∏ i, |f (w i).val|) := by
      apply Finset.sum_le_sum
      intro z _
      apply Finset.sum_le_sum
      intro w hw
      have hc : (Nat.card (E z w) : ℝ) ≤ N := by exact_mod_cast hcard z w hw
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg (cleanPayloadWordWeight_nonneg f hγ p z)
        (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
    _ = _ := cleanFiber_constant_product_sum f hf γ p u R N

/-- After summing actual whole clean payloads and all cost-constrained
unmatched words, retain both coefficient branches with their exact variance
powers. Neither normalization nor `V ≥ 1` is used. -/
theorem cleanPayloadFiberMass_sq_le_min (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {γ : ℝ} (hγ : 1 / 4 ≤ γ) (p u R N : ℕ)
    (E : (Fin p → SupportedCleanPairPayload f) → (Fin u → f.support) → Type*)
    [∀ z w, Fintype (E z w)]
    (hcard : ∀ z w, w ∈ supportedWordsWithinCost f u R → Nat.card (E z w) ≤ N) :
    cleanPayloadFiberMass f γ p u R E ^ 2 ≤
      min ((N : ℝ) ^ 2 * leadingVariance γ f ^ (2 * p) * finiteCoefficientL1 f ^ (2 * u))
        ((N : ℝ) ^ 2 * (wordCountEnvelope R : ℝ) ^ 2 * (8 : ℝ) ^ R *
          leadingVariance γ f ^ (2 * p + u)) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hm := cleanPayloadFiberMass_le_of_card f hf hγ0 p u R N E hcard
  have hs := pow_le_pow_left₀ (cleanPayloadFiberMass_nonneg f hγ0 p u R E) hm 2
  have hsq : cleanPayloadFiberMass f γ p u R E ^ 2 ≤
      (N : ℝ) ^ 2 * (leadingVariance γ f ^ p *
        (∑ w ∈ supportedWordsWithinCost f u R, ∏ i, |f (w i).val|)) ^ 2 := by
    calc
      _ ≤ _ := hs
      _ = _ := by ring
  have hword := supportedWord_paired_mass_sq_le_min f hf hγ p u R
  apply le_min
  · calc
      _ ≤ _ := hsq
      _ ≤ (N : ℝ) ^ 2 *
          (leadingVariance γ f ^ (2 * p) * finiteCoefficientL1 f ^ (2 * u)) :=
        mul_le_mul_of_nonneg_left (hword.trans (min_le_left _ _)) (sq_nonneg _)
      _ = _ := by ring
  · calc
      _ ≤ _ := hsq
      _ ≤ (N : ℝ) ^ 2 * ((wordCountEnvelope R : ℝ) ^ 2 * (8 : ℝ) ^ R *
          leadingVariance γ f ^ (2 * p + u)) :=
        mul_le_mul_of_nonneg_left (hword.trans (min_le_right _ _)) (sq_nonneg _)
      _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
