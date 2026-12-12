import graph.block.peak_existence
import graph.peak.deletion
import graph.overlap.rough_count
import graph.peak.reconstruction_inverse
import graph.peak.weight_sum

/-!
# Two weight

This module collects the following parts, each in its own section:

- `rotation_steps`: An actual adjacent peak remains F/R after moving it to the end
- `two_weight`: The retained trace label in the two-block base case
-/

/-! ## `rotation_steps` -/

section

/-!
# An actual adjacent peak remains F/R after moving it to the end

Only the chosen pair is considered. Its source square classes and every source
circle class except its left boundary are exclusive to that pair. Consequently
none can appear before the new penultimate position. The last position is R
by its position in the trace.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- A reindexing sending the chosen actual adjacent peak to the final two
positions preserves F for that source. General F/R status is not claimed. -/
theorem adjacent_F_R_reindex_final_first {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin (n + 2))
    (hij : j.val = i.val + 1) (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (e : Equiv.Perm (Fin (n + 2)))
    (he : ∀ t, e (nextIndex t) = nextIndex (e t))
    (hsource : e (finalPeakSource n) = i) (htarget : e (finalPeakTarget n) = j) :
    FirstBlockStep (p.reindex e he) (finalPeakSource n) := by
  subst i
  subst j
  obtain ⟨iso, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h
    (e (finalPeakSource n)) (e (finalPeakTarget n)) hij hF hR
  constructor
  · intro b
    apply firstAppearance_eq_of_minimal_occurrence
    intro a ha
    obtain ⟨t, a⟩ := a
    have hold : Quotient.mk p.square ⟨e t, a⟩ =
        Quotient.mk p.square ⟨e (finalPeakSource n), b⟩ := by
      exact congrArg (p.reindexSquareClassEquiv e he) ha
    obtain ht | ht := adjacent_F_R_square_exclusive p _ _ hij hF hR b
      (iso.square b) (hsq b) (e t) a hold
    · exact le_of_eq (e.injective ht).symm
    · have ht' := e.injective ht
      change n ≤ t.val
      have hv := congrArg Fin.val ht'
      change t.val = n + 1 at hv
      omega
  · intro c hc
    apply firstAppearance_eq_of_minimal_occurrence
    intro a ha
    obtain ⟨t, a⟩ := a
    have hold : Quotient.mk p.circle ⟨e t, a⟩ =
        Quotient.mk p.circle ⟨e (finalPeakSource n), c⟩ := by
      exact congrArg (p.reindexCircleClassEquiv e he) ha
    obtain ht | ht := adjacent_F_R_circle_exclusive ts d p h
      (e (finalPeakSource n)) (e (finalPeakTarget n)) hij hF hR c hc (e t) a hold
    · exact le_of_eq (e.injective ht).symm
    · have ht' := e.injective ht
      change n ≤ t.val
      have hv := congrArg Fin.val ht'
      change t.val = n + 1 at hv
      omega

/-- The explicit cyclic peak rotation supplies the actual F/R hypotheses used
by final-peak deletion. -/
theorem peakRotation_final_steps {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin (n + 2))
    (hij : j.val = i.val + 1) (hF : FirstBlockStep p i) (hR : LastBlockStep p j) :
    FirstBlockStep (p.reindex (peakRotation i) (peakRotation_nextIndex i))
        (finalPeakSource n) ∧
      LastBlockStep (p.reindex (peakRotation i) (peakRotation_nextIndex i))
        (finalPeakTarget n) := by
  have hs : peakRotation i (finalPeakSource n) = i := peakRotation_penultimate i
  have hnext : nextIndex i = j := by
    apply Fin.ext
    change (i.val + 1) % (n + 2) = j.val
    rw [← hij, Nat.mod_eq_of_lt j.isLt]
  have ht : peakRotation i (finalPeakTarget n) = j :=
    (peakRotation_last i).trans hnext
  refine ⟨adjacent_F_R_reindex_final_first ts d p h i j hij hF hR
    (peakRotation i) (peakRotation_nextIndex i) hs ht, ?_⟩
  convert terminalBlock_last (k := n + 2) (by omega)
    (p.reindex (peakRotation i) (peakRotation_nextIndex i)) using 1
  apply Fin.ext
  change n + 1 = n + 2 - 1
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `two_weight` -/

section

/-!
# The retained trace label in the two-block base case

Two matched graphs identify all their vertex classes, but their shared root
circle is still free. The exact moment factorization and source-class
bijections therefore give `d` times one variance weight. This is the base of
the recursive weighted ideal-overlap encoding.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

private theorem twoCopy_quotient_card {α : Fin 2 → Type*}
    [Finite (α 0)] (r : Setoid (Σ i, α i)) (e : α 0 ≃ α 1)
    (hinj : ∀ a b : α 0, r.r ⟨0, a⟩ ⟨0, b⟩ → a = b)
    (hbridge : ∀ a, Quotient.mk r ⟨1, e a⟩ = Quotient.mk r ⟨0, a⟩) :
    Nat.card (Quotient r) = Nat.card (α 0) := by
  classical
  let f : α 0 → Quotient r := fun a => Quotient.mk r ⟨0, a⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact hinj a b (Quotient.exact hab)
    · intro C
      induction C using Quotient.inductionOn with
      | h a =>
        obtain ⟨i, a⟩ := a
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with hi | hi
        · subst i
          exact ⟨a, rfl⟩
        · subst i
          refine ⟨e.symm a, ?_⟩
          change Quotient.mk r ⟨0, e.symm a⟩ = Quotient.mk r ⟨1, a⟩
          exact (hbridge (e.symm a)).symm.trans (congrArg
            (fun b => Quotient.mk r ⟨1, b⟩) (e.apply_symm_apply a))
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- The two-block overlap retains exactly the vertices of either source
graph, including its root circle. -/
theorem overlap_two_class_cards (ts : Fin 2 → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    Nat.card (Quotient p.square) = (ts 0).cost ∧
      Nat.card (Quotient p.circle) = 2 * (ts 0).cost + 1 := by
  have hF := initialBlock_first (by decide : 0 < 2) p
  have hR := terminalBlock_last (by decide : 0 < 2) p
  obtain ⟨e, hs, hc⟩ := adjacent_F_R_reversed_iso ts d p h 0 1 (by norm_num) hF hR
  constructor
  · have hh := twoCopy_quotient_card p.square e.square (p.square_injective 0) hs
    rw [Nat.card_fin] at hh
    exact hh.trans (Cactus.encode_squares (ts 0))
  · have hh := twoCopy_quotient_card p.circle e.circle (p.circle_injective 0) hc
    rw [Nat.card_fin] at hh
    exact hh.trans (Cactus.encode_circles (ts 0))

/-- The Gaussian product for the actual two-block overlap is the source's
exact Hermite norm. -/
theorem overlapMoment_two_eq_hermiteNorm (ts : Fin 2 → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    overlapMoment d p = (Cactus.encode (ts 0)).toShape.hermiteNorm d := by
  have hF := initialBlock_first (by decide : 0 < 2) p
  have hR := terminalBlock_last (by decide : 0 < 2) p
  let q := p.deleteFinalPeak ts d h hF hR
  have : IsEmpty (Quotient q.square) :=
    ⟨fun C => Quotient.inductionOn C (fun a => Fin.elim0 a.1)⟩
  have hq : overlapMoment d q = 1 := by simp [overlapMoment]
  have hf := overlapMoment_deleteFinalPeak_factorization ts d p h hF hR
  change overlapMoment d p = overlapMoment d q *
    (Cactus.encode (ts 0)).toShape.hermiteNorm d at hf
  simpa only [hq, one_mul] using hf

/-- Each actual nonzero two-block weight is at most `d` times the leading
variance weight of its source. The sole free trace label is retained. -/
theorem overlapWeight_two_le (ts : Fin 2 → DerivationTree) {d m : ℕ}
    (hd : 0 < d)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    overlapWeight d m p ≤ d * ((2 : ℝ) ^ (ts 0).leafCount *
      ((m : ℝ) / (d : ℝ) ^ 2) ^ (ts 0).cost) := by
  obtain ⟨hs, hc⟩ := overlap_two_class_cards ts d p h
  have hmoment := overlapMoment_two_eq_hermiteNorm ts d p h
  have hnorm : 0 ≤ (Cactus.encode (ts 0)).toShape.hermiteNorm d := by
    rw [Cactus.encode_hermiteNorm]
    positivity
  have hlabels : (m.descFactorial (ts 0).cost : ℝ) *
      (d.descFactorial (2 * (ts 0).cost + 1) : ℝ) ≤
      (m : ℝ) ^ (ts 0).cost * (d : ℝ) ^ (2 * (ts 0).cost + 1) := by
    exact mul_le_mul (by exact_mod_cast Nat.descFactorial_le_pow m (ts 0).cost)
      (by exact_mod_cast Nat.descFactorial_le_pow d (2 * (ts 0).cost + 1))
      (by positivity) (by positivity)
  have hlead := Cactus.encode_leading_normalization (ts 0) d m hd
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have heq : (m : ℝ) ^ (ts 0).cost * (d : ℝ) ^ (2 * (ts 0).cost + 1) *
      (Cactus.encode (ts 0)).toShape.hermiteNorm d =
      d * ((2 : ℝ) ^ (ts 0).leafCount *
        ((m : ℝ) / (d : ℝ) ^ 2) ^ (ts 0).cost) := by
    calc
      _ = ((2 : ℝ) ^ (ts 0).leafCount *
          ((m : ℝ) / (d : ℝ) ^ 2) ^ (ts 0).cost) * d :=
        (div_eq_iff hdR).mp hlead
      _ = _ := by ring
  change (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
      (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p ≤ _
  rw [hs, hc, hmoment]
  exact (mul_le_mul_of_nonneg_right hlabels hnorm).trans_eq heq

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
