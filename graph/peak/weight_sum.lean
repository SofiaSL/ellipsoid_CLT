import graph.overlap.unreindex
import graph.block.peak_existence
import graph.peak.reconstruction_inverse
import graph.peak.two_reconstruction
import graph.peak.deletion
import graph.overlap.rough_count
import graph.hermite_geometry

/-!
# Weight sum

This module collects the following parts, each in its own section:

- `unreindex_steps`: Moving an actual fresh peak back into its original order
- `weight_bound`: The actual variance weight of a deleted ideal peak
- `weight_sum`: A weighted counting recurrence for actual matched peaks
-/

/-! ## `unreindex_steps` -/

section

/-!
# Moving an actual fresh peak back into its original order

An adjacent F/R peak has no other occurrence of any of its square classes or
of its nonreturned circle classes. Undoing a cyclic reindexing therefore
preserves F/R for this pair whenever its images occur in increasing order.
General F/R status under rotation is not asserted.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem insertion_lastAppearance_of_maximal
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k) (a : ι)
    (hmax : ∀ b, Quotient.mk r b = Quotient.mk r a → block b ≤ block a) :
    lastAppearance r block (Quotient.mk r a) = block a := by
  classical
  apply le_antisymm _ (le_lastAppearance r block a)
  have hm := Finset.max'_mem (appearanceBlocks r block (Quotient.mk r a))
    (appearanceBlocks_nonempty r block (Quotient.mk r a))
  obtain ⟨_, b, hb, hba⟩ := Finset.mem_filter.mp hm
  have hle : (block b).val ≤ (block a).val := hmax b hba
  change (lastAppearance r block (Quotient.mk r a)).val ≤ (block a).val
  simpa only [hb, lastAppearance] using hle

/-- Undoing a reindexing preserves F/R for a fresh matched pair whose images
are in increasing order, including an inserted final peak. -/
theorem adjacent_F_R_unreindex_steps {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (e : Equiv.Perm (Fin k)) (he : ∀ t, e (nextIndex t) = nextIndex (e t))
    (P : TraceOverlapPattern (fun t => (Cactus.encode (ts (e t))).toShape))
    (h : overlapMoment d P ≠ 0) (I J : Fin k) (hIJ : J.val = I.val + 1)
    (hF : FirstBlockStep P I) (hR : LastBlockStep P J) (horder : e I ≤ e J) :
    FirstBlockStep (TraceOverlapPattern.unreindex
      (τ := fun i => (Cactus.encode (ts i)).toShape) e he P) (e I) ∧
      LastBlockStep (TraceOverlapPattern.unreindex
        (τ := fun i => (Cactus.encode (ts i)).toShape) e he P) (e J) := by
  let p := TraceOverlapPattern.unreindex
    (τ := fun i => (Cactus.encode (ts i)).toShape) e he P
  have hp : p.reindex e he = P := TraceOverlapPattern.reindex_unreindex
    (τ := fun i => (Cactus.encode (ts i)).toShape) e he P
  obtain ⟨iso, hsq, hci⟩ := adjacent_F_R_reversed_iso (fun t => ts (e t)) d P h
    I J hIJ hF hR
  constructor
  · constructor
    · intro b
      apply firstAppearance_eq_of_minimal_occurrence
      rintro ⟨t, a⟩ ha
      obtain ⟨r, rfl⟩ := e.surjective t
      have hold : Quotient.mk (p.reindex e he).square ⟨r, a⟩ =
          Quotient.mk (p.reindex e he).square ⟨I, b⟩ := by
        apply (p.reindexSquareClassEquiv e he).injective
        exact ha
      rw [hp] at hold
      obtain hr | hr := adjacent_F_R_square_exclusive P I J hIJ hF hR b
        (iso.square b) (hsq b) r a hold
      · exact le_of_eq (congrArg e hr).symm
      · exact horder.trans (le_of_eq (congrArg e hr).symm)
    · intro b hb
      apply firstAppearance_eq_of_minimal_occurrence
      rintro ⟨t, a⟩ ha
      obtain ⟨r, rfl⟩ := e.surjective t
      have hold : Quotient.mk (p.reindex e he).circle ⟨r, a⟩ =
          Quotient.mk (p.reindex e he).circle ⟨I, b⟩ := by
        apply (p.reindexCircleClassEquiv e he).injective
        exact ha
      rw [hp] at hold
      obtain hr | hr := adjacent_F_R_circle_exclusive (fun t => ts (e t)) d P h
        I J hIJ hF hR b hb r a hold
      · exact le_of_eq (congrArg e hr).symm
      · exact horder.trans (le_of_eq (congrArg e hr).symm)
  · constructor
    · intro b
      apply insertion_lastAppearance_of_maximal
      rintro ⟨t, a⟩ ha
      obtain ⟨r, rfl⟩ := e.surjective t
      have hold : Quotient.mk (p.reindex e he).square ⟨r, a⟩ =
          Quotient.mk (p.reindex e he).square ⟨J, b⟩ := by
        apply (p.reindexSquareClassEquiv e he).injective
        exact ha
      rw [hp] at hold
      have htarget : Quotient.mk P.square ⟨J, b⟩ =
          Quotient.mk P.square ⟨I, iso.square.symm b⟩ :=
        (congrArg (fun v => Quotient.mk P.square ⟨J, v⟩)
          (iso.square.apply_symm_apply b)).symm.trans (hsq (iso.square.symm b))
      obtain hr | hr := adjacent_F_R_square_exclusive P I J hIJ hF hR
        (iso.square.symm b) b htarget r a (hold.trans htarget)
      · exact (le_of_eq (congrArg e hr)).trans horder
      · exact le_of_eq (congrArg e hr)
    · intro b hb
      apply insertion_lastAppearance_of_maximal
      rintro ⟨t, a⟩ ha
      obtain ⟨r, rfl⟩ := e.surjective t
      have hold : Quotient.mk (p.reindex e he).circle ⟨r, a⟩ =
          Quotient.mk (p.reindex e he).circle ⟨J, b⟩ := by
        apply (p.reindexCircleClassEquiv e he).injective
        exact ha
      rw [hp] at hold
      have htarget : Quotient.mk P.circle ⟨J, b⟩ =
          Quotient.mk P.circle ⟨I, iso.circle.symm b⟩ :=
        (congrArg (fun v => Quotient.mk P.circle ⟨J, v⟩)
          (iso.circle.apply_symm_apply b)).symm.trans (hci (iso.circle.symm b))
      have hnonleft : iso.circle.symm b ≠ (Cactus.encode (ts (e I))).toShape.left := by
        intro hh
        apply hb
        exact (iso.circle.apply_symm_apply b).symm.trans ((congrArg iso.circle hh).trans iso.left)
      obtain hr | hr := adjacent_F_R_circle_exclusive (fun t => ts (e t)) d P h
        I J hIJ hF hR (iso.circle.symm b) hnonleft r a (hold.trans htarget)
      · exact (le_of_eq (congrArg e hr)).trans horder
      · exact le_of_eq (congrArg e hr)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `weight_bound` -/

section

/-!
# The actual variance weight of a deleted ideal peak

The exact Gaussian factorization and retained injective-label count give the
removed graph's leading variance weight. This bound applies to each actual
matched peak, without assuming a matching enumeration.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

private theorem peak_normalization (t : DerivationTree) (d m : ℕ) (hd : 0 < d) :
    (m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost) * (Cactus.encode t).toShape.hermiteNorm d =
      (2 : ℝ) ^ t.leafCount * ((m : ℝ) / (d : ℝ) ^ 2) ^ t.cost := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have h := Cactus.encode_leading_normalization t d m hd
  have heq : ((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost + 1) *
      (Cactus.encode t).toShape.hermiteNorm d) / (d : ℝ) =
      (m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost) *
        (Cactus.encode t).toShape.hermiteNorm d := by
    rw [pow_add, pow_one]
    field_simp [hdR]
  rwa [heq] at h

/-- Removing a final matched peak costs at most its actual normalized
Hermite variance factor and keeps the shorter overlap's complete weight. -/
theorem overlapWeight_deleteFinalPeak_le {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    overlapWeight d m p ≤
      (2 : ℝ) ^ (ts (finalPeakSource n)).leafCount *
        ((m : ℝ) / (d : ℝ) ^ 2) ^ (ts (finalPeakSource n)).cost *
        overlapWeight d m (p.deleteFinalPeak ts d h hF hR) := by
  let r := p.deleteFinalPeak ts d h hF hR
  let t := ts (finalPeakSource n)
  have hlabels := deleteFinalPeak_label_count_le hn ts d m p h hF hR
  have hfactor := overlapMoment_deleteFinalPeak_factorization ts d p h hF hR
  have hr : 0 ≤ overlapMoment d r := overlapMoment_nonneg d r
  have hnorm : 0 ≤ (Cactus.encode t).toShape.hermiteNorm d := by
    rw [Cactus.encode_hermiteNorm]
    positivity
  unfold overlapWeight
  change (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
      (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p ≤
    (2 : ℝ) ^ t.leafCount * ((m : ℝ) / (d : ℝ) ^ 2) ^ t.cost *
      ((m.descFactorial (Nat.card (Quotient r.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient r.circle)) : ℝ) * overlapMoment d r)
  rw [hfactor]
  have hh := mul_le_mul_of_nonneg_right hlabels (mul_nonneg hr hnorm)
  calc
    _ ≤ ((m.descFactorial (Nat.card (Quotient r.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient r.circle)) : ℝ) *
        ((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost))) *
        (overlapMoment d r * (Cactus.encode t).toShape.hermiteNorm d) := hh
    _ = ((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost) *
        (Cactus.encode t).toShape.hermiteNorm d) *
        ((m.descFactorial (Nat.card (Quotient r.square)) : ℝ) *
          (d.descFactorial (Nat.card (Quotient r.circle)) : ℝ) * overlapMoment d r) := by ring
    _ = _ := by rw [peak_normalization t d m hd]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `weight_sum` -/

section

/-!
# A weighted counting recurrence for actual matched peaks

The actual deletion encoding is injective. Summing the per-pattern variance
bound therefore costs exactly the number of reversed graph isomorphisms,
while retaining the entire shorter overlap sum. No choice of a global matching
or nonideal decoder is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem sum_le_sum_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (e : α → β) (he : Function.Injective e) (F : α → ℝ) (G : β → ℝ)
    (hG : ∀ b, 0 ≤ G b) (hFG : ∀ a, F a ≤ G (e a)) :
    (∑ a, F a) ≤ ∑ b, G b := by
  classical
  calc
    _ ≤ ∑ a, G (e a) := Finset.sum_le_sum (fun a _ => hFG a)
    _ = ∑ b ∈ Finset.univ.image e, G b :=
      (Finset.sum_image (fun a _ b _ hab => he hab)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _ => hG b)

noncomputable local instance peak_weight_sumFintype0 {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) :
    Fintype (FinalPeakPattern ts d) := Fintype.ofFinite _

private noncomputable def finalPeakIsoEquiv {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) :
    FinalPeakIso ts ≃ BipartiteShape.Iso
      (Cactus.encode (ts (finalPeakSource n))).toShape
      (Cactus.encode (ts (finalPeakTarget n))).toShape where
  toFun e := e.trans ((Cactus.encode (ts (finalPeakTarget n))).transposeIso
    (Cactus.encode_boundarySymmetric _)).symm
  invFun e := e.trans ((Cactus.encode (ts (finalPeakTarget n))).transposeIso
    (Cactus.encode_boundarySymmetric _))
  left_inv e := by
    apply BipartiteShape.Iso.ext
    · apply Equiv.ext
      intro x
      exact ((Cactus.encode (ts (finalPeakTarget n))).transposeIso
        (Cactus.encode_boundarySymmetric _)).square.apply_symm_apply (e.square x)
    · apply Equiv.ext
      intro x
      exact ((Cactus.encode (ts (finalPeakTarget n))).transposeIso
        (Cactus.encode_boundarySymmetric _)).circle.apply_symm_apply (e.circle x)
  right_inv e := by
    apply BipartiteShape.Iso.ext
    · apply Equiv.ext
      intro x
      exact ((Cactus.encode (ts (finalPeakTarget n))).transposeIso
        (Cactus.encode_boundarySymmetric _)).square.symm_apply_apply (e.square x)
    · apply Equiv.ext
      intro x
      exact ((Cactus.encode (ts (finalPeakTarget n))).transposeIso
        (Cactus.encode_boundarySymmetric _)).circle.symm_apply_apply (e.circle x)

theorem finalPeakIso_card {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) :
    Nat.card (FinalPeakIso ts) = Fintype.card (BipartiteShape.Iso
      (Cactus.encode (ts (finalPeakSource n))).toShape
      (Cactus.encode (ts (finalPeakTarget n))).toShape) := by
  rw [Nat.card_congr (finalPeakIsoEquiv ts), Nat.card_eq_fintype_card]

/-- The complete sum of actual final F/R peak weights is at most the shorter
trace overlap sum times the correct graph covariance weight. -/
theorem sum_finalPeak_weight_le {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d m : ℕ} (hd : 0 < d) :
    (∑ p : FinalPeakPattern ts d, overlapWeight d m p.val) ≤
      (Nat.card (FinalPeakIso ts) : ℝ) *
        ((2 : ℝ) ^ (ts (finalPeakSource n)).leafCount *
          ((m : ℝ) / (d : ℝ) ^ 2) ^ (ts (finalPeakSource n)).cost) *
        ∑ r : TraceOverlapPattern
          (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape),
          overlapWeight d m r := by
  classical
  let B := TraceOverlapPattern
    (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape)
  let V := (2 : ℝ) ^ (ts (finalPeakSource n)).leafCount *
    ((m : ℝ) / (d : ℝ) ^ 2) ^ (ts (finalPeakSource n)).cost
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hsum := sum_le_sum_of_injective (finalPeakEncoding ts d)
    (finalPeakEncoding_injective hn ts d)
    (fun p : FinalPeakPattern ts d => overlapWeight d m p.val)
    (fun x : B × FinalPeakIso ts => V * overlapWeight d m x.1)
    (fun x => mul_nonneg hV (overlapWeight_nonneg d m x.1))
    (fun p => overlapWeight_deleteFinalPeak_le hn ts hd p.val
      p.property.1 p.property.2.1 p.property.2.2)
  apply hsum.trans_eq
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [Nat.card_eq_fintype_card]
  ring

/-- Under the actual aspect calibration, the complete deleted pair is paid
by exactly the covariance kernel used in `leadingVariance`. -/
theorem sum_finalPeak_weight_le_leadingCovariance {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d m : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    (∑ p : FinalPeakPattern ts d, overlapWeight d m p.val) ≤
      Cactus.leadingCovariance γ (ts (finalPeakSource n)) (ts (finalPeakTarget n)) *
        ∑ r : TraceOverlapPattern
          (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape),
          overlapWeight d m r := by
  simpa only [finalPeakIso_card, hγ, Cactus.leadingCovariance, mul_assoc] using
    sum_finalPeak_weight_le hn ts (m := m) hd

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
