import graph.block.peak_existence
import graph.finite.allocation_composition_count
import graph.dimension_deficit
import graph.hermite_geometry

/-!
# Deletion

This module collects the following parts, each in its own section:

- `deletion`: Deleting an actual final adjacent F/R peak
- `deletion_circle`: Exact circle-class and dimension-deficit bookkeeping for peak deletion
- `deletion_moment`: Nonzero Gaussian moments survive actual peak deletion
- `deletion_factorization`: Exact Gaussian moment factorization across an actual adjacent peak
-/

/-! ## `deletion` -/

section

/-!
# Deleting an actual final adjacent F/R peak

The restricted equality partitions retain the first blocks. The reversed
boundary identification from the actual peak isomorphism closes the shorter
trace. Removed square classes are exactly the source peak's squares; its left
boundary survives when the retained prefix is nonempty.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev finalPeakSource (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩
abbrev finalPeakTarget (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

def prefixSquareOccurrence {n : ℕ} (τ : Fin (n + 2) → BipartiteShape) :
    SquareOccurrence (fun i : Fin n => τ (i.castAdd 2)) → SquareOccurrence τ :=
  fun a => ⟨a.1.castAdd 2, a.2⟩

def prefixCircleOccurrence {n : ℕ} (τ : Fin (n + 2) → BipartiteShape) :
    CircleOccurrence (fun i : Fin n => τ (i.castAdd 2)) → CircleOccurrence τ :=
  fun a => ⟨a.1.castAdd 2, a.2⟩

/-- The actual final peak can be removed from a trace overlap pattern. -/
noncomputable def TraceOverlapPattern.deleteFinalPeak {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0)
    (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape) where
  square := Setoid.comap (prefixSquareOccurrence (fun t => (Cactus.encode (ts t)).toShape)) p.square
  circle := Setoid.comap (prefixCircleOccurrence (fun t => (Cactus.encode (ts t)).toShape)) p.circle
  square_injective i b c hbc := p.square_injective (i.castAdd 2) b c hbc
  circle_injective i b c hbc := p.circle_injective (i.castAdd 2) b c hbc
  trace_boundary a := by
    change p.circle.r ⟨a.castAdd 2, _⟩ ⟨(nextIndex a).castAdd 2, _⟩
    by_cases hinter : a.val + 1 < n
    · have heq : (nextIndex a).castAdd 2 = nextIndex (a.castAdd 2) := by
        apply Fin.ext
        change (a.val + 1) % n = (a.val + 1) % (n + 2)
        rw [Nat.mod_eq_of_lt hinter, Nat.mod_eq_of_lt (by omega)]
      have hocc := congrArg (fun t : Fin (n + 2) =>
        (⟨t, (Cactus.encode (ts t)).toShape.left⟩ :
          CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape))) heq
      rw [hocc]
      exact p.trace_boundary (a.castAdd 2)
    · have ha : a.val + 1 = n := by have := a.isLt; omega
      have hnext : nextIndex (a.castAdd 2) = finalPeakSource n := by
        apply Fin.ext
        change (a.val + 1) % (n + 2) = n
        rw [ha, Nat.mod_eq_of_lt (by omega)]
      have hzero : nextIndex (finalPeakTarget n) = (nextIndex a).castAdd 2 := by
        apply Fin.ext
        change (n + 1 + 1) % (n + 2) = (a.val + 1) % n
        rw [show n + 1 + 1 = n + 2 by omega, ha, Nat.mod_self, Nat.mod_self]
      obtain ⟨e, _, hci⟩ := adjacent_F_R_reversed_iso ts d p h
        (finalPeakSource n) (finalPeakTarget n) rfl hF hR
      have hbefore := p.trace_boundary (a.castAdd 2)
      rw [hnext] at hbefore
      have hafter := p.trace_boundary (finalPeakTarget n)
      rw [hzero] at hafter
      have hpeak := hci (Cactus.encode (ts (finalPeakSource n))).toShape.left
      rw [e.left] at hpeak
      exact Quotient.exact ((Quotient.sound hbefore).trans
        (hpeak.symm.trans (Quotient.sound hafter)))

/-- Inclusion of the retained square classes into the original quotient. -/
noncomputable def retainedSquareClass {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Quotient (p.deleteFinalPeak ts d h hF hR).square → Quotient p.square :=
  Quotient.map (sa := (p.deleteFinalPeak ts d h hF hR).square) (sb := p.square)
    (prefixSquareOccurrence (fun t => (Cactus.encode (ts t)).toShape)) (fun {_ _} hab => hab)

/-- Inclusion of the retained circle classes into the original quotient. -/
noncomputable def retainedCircleClass {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Quotient (p.deleteFinalPeak ts d h hF hR).circle → Quotient p.circle :=
  Quotient.map (sa := (p.deleteFinalPeak ts d h hF hR).circle) (sb := p.circle)
    (prefixCircleOccurrence (fun t => (Cactus.encode (ts t)).toShape)) (fun {_ _} hab => hab)

@[simp] theorem retainedSquareClass_mk {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) (i : Fin n)
    (b : Fin (Cactus.encode (ts (i.castAdd 2))).toShape.squares) :
    retainedSquareClass ts d p h hF hR
      (Quotient.mk (p.deleteFinalPeak ts d h hF hR).square ⟨i, b⟩) =
      Quotient.mk p.square ⟨i.castAdd 2, b⟩ := rfl

@[simp] theorem retainedCircleClass_mk {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) (i : Fin n)
    (c : Fin (Cactus.encode (ts (i.castAdd 2))).toShape.circles) :
    retainedCircleClass ts d p h hF hR
      (Quotient.mk (p.deleteFinalPeak ts d h hF hR).circle ⟨i, c⟩) =
      Quotient.mk p.circle ⟨i.castAdd 2, c⟩ := rfl

theorem retainedSquareClass_injective {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Function.Injective (retainedSquareClass ts d p h hF hR) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      change Quotient.mk p.square
        (prefixSquareOccurrence (fun t => (Cactus.encode (ts t)).toShape) a) =
        Quotient.mk p.square
          (prefixSquareOccurrence (fun t => (Cactus.encode (ts t)).toShape) b) at hab
      apply Quotient.sound
      change p.square.r
        (prefixSquareOccurrence (fun t => (Cactus.encode (ts t)).toShape) a)
        (prefixSquareOccurrence (fun t => (Cactus.encode (ts t)).toShape) b)
      exact Quotient.exact hab

theorem retainedCircleClass_injective {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Function.Injective (retainedCircleClass ts d p h hF hR) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      change Quotient.mk p.circle
        (prefixCircleOccurrence (fun t => (Cactus.encode (ts t)).toShape) a) =
        Quotient.mk p.circle
          (prefixCircleOccurrence (fun t => (Cactus.encode (ts t)).toShape) b) at hab
      apply Quotient.sound
      change p.circle.r
        (prefixCircleOccurrence (fun t => (Cactus.encode (ts t)).toShape) a)
        (prefixCircleOccurrence (fun t => (Cactus.encode (ts t)).toShape) b)
      exact Quotient.exact hab

private theorem final_peak_square_times {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n))
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares)
    (t : Fin (n + 2)) (b' : Fin (Cactus.encode (ts t)).toShape.squares)
    (hb : Quotient.mk p.square ⟨t, b'⟩ =
      Quotient.mk p.square ⟨finalPeakSource n, b⟩) :
    t = finalPeakSource n ∨ t = finalPeakTarget n := by
  obtain ⟨e, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h
    (finalPeakSource n) (finalPeakTarget n) rfl hF hR
  exact adjacent_F_R_square_exclusive p _ _ rfl hF hR b (e.square b) (hsq b) t b' hb

/-- Deleting the last pair removes exactly one quotient square class for each
actual square of its source graph. -/
theorem deleteFinalPeak_square_card {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Nat.card (Quotient p.square) =
      Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).square) +
        (Cactus.encode (ts (finalPeakSource n))).toShape.squares := by
  classical
  let f := retainedSquareClass ts d p h hF hR
  let g (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) :=
    Quotient.mk p.square ⟨finalPeakSource n, b⟩
  have hg : Function.Injective g := by
    intro a b hab
    exact p.square_injective _ a b (Quotient.exact hab)
  have hdisjoint (C) (b) : f C ≠ g b := by
    induction C using Quotient.inductionOn with
    | h a =>
      intro hab
      obtain ht | ht := final_peak_square_times ts d p h hF hR b
        (a.1.castAdd 2) a.2 hab
      · have hv := congrArg Fin.val ht
        have := a.1.isLt
        change a.1.val = n at hv
        omega
      · have hv := congrArg Fin.val ht
        have := a.1.isLt
        change a.1.val = n + 1 at hv
        omega
  have hcover (C : Quotient p.square) : (∃ a, f a = C) ∨ (∃ b, g b = C) := by
    induction C using Quotient.inductionOn with
    | h a =>
      obtain ⟨t, b⟩ := a
      revert b
      refine Fin.addCases (m := n) (n := 2) (fun r b => ?_) (fun r b => ?_) t
      · exact Or.inl ⟨Quotient.mk _ ⟨r, b⟩, rfl⟩
      · fin_cases r
        · exact Or.inr ⟨b, rfl⟩
        · obtain ⟨e, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h
            (finalPeakSource n) (finalPeakTarget n) rfl hF hR
          right
          refine ⟨e.square.symm b, ?_⟩
          change Quotient.mk p.square ⟨finalPeakSource n, e.square.symm b⟩ =
            Quotient.mk p.square ⟨finalPeakTarget n, b⟩
          have he := hsq (e.square.symm b)
          exact he.symm.trans (congrArg
            (fun a => Quotient.mk p.square ⟨finalPeakTarget n, a⟩)
            (e.square.apply_symm_apply b))
  simpa only [Nat.card_fin] using nat_card_eq_add_of_injections_cover f g
    (retainedSquareClass_injective ts d p h hF hR) hg hdisjoint hcover

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deletion_circle` -/

section

/-! # Exact circle-class and dimension-deficit bookkeeping for peak deletion -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- With a nonempty prefix, the returned boundary of the deleted peak survives
as the first boundary of the actual shorter trace. -/
theorem final_peak_left_survives {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Quotient.mk p.circle ⟨finalPeakSource n,
      (Cactus.encode (ts (finalPeakSource n))).toShape.left⟩ =
    Quotient.mk p.circle ⟨(⟨0, hn⟩ : Fin n).castAdd 2,
      (Cactus.encode (ts ((⟨0, hn⟩ : Fin n).castAdd 2))).toShape.left⟩ := by
  have hret := adjacent_F_R_return_boundary ts d p h
    (finalPeakSource n) (finalPeakTarget n) rfl hF hR
  have hzero : nextIndex (finalPeakTarget n) = (⟨0, hn⟩ : Fin n).castAdd 2 := by
    apply Fin.ext
    change (n + 1 + 1) % (n + 2) = 0
    rw [show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
  have ht := p.trace_boundary (finalPeakTarget n)
  rw [hzero] at ht
  exact hret.trans (Quotient.sound ht)

/-- Exactly the source circles other than its surviving left boundary disappear. -/
theorem deleteFinalPeak_circle_card {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Nat.card (Quotient p.circle) =
      Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).circle) +
        2 * (ts (finalPeakSource n)).cost := by
  classical
  let B := {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles //
    c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left}
  let f := retainedCircleClass ts d p h hF hR
  let g (c : B) := Quotient.mk p.circle ⟨finalPeakSource n, c.val⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    exact p.circle_injective _ a.val b.val (Quotient.exact hab)
  have hdisjoint (C) (b : B) : f C ≠ g b := by
    induction C using Quotient.inductionOn with
    | h a =>
      intro hab
      obtain ht | ht := adjacent_F_R_circle_exclusive ts d p h
        (finalPeakSource n) (finalPeakTarget n) rfl hF hR b.val b.property
        (a.1.castAdd 2) a.2 hab
      · have hv := congrArg Fin.val ht
        have := a.1.isLt
        change a.1.val = n at hv
        omega
      · have hv := congrArg Fin.val ht
        have := a.1.isLt
        change a.1.val = n + 1 at hv
        omega
  let anchor : Quotient (p.deleteFinalPeak ts d h hF hR).circle :=
    Quotient.mk _ ⟨⟨0, hn⟩, (Cactus.encode (ts ((⟨0, hn⟩ : Fin n).castAdd 2))).toShape.left⟩
  have hanchor : f anchor = Quotient.mk p.circle ⟨finalPeakSource n,
      (Cactus.encode (ts (finalPeakSource n))).toShape.left⟩ :=
    (final_peak_left_survives hn ts d p h hF hR).symm
  have hcover (C : Quotient p.circle) : (∃ a, f a = C) ∨ (∃ b, g b = C) := by
    induction C using Quotient.inductionOn with
    | h a =>
      obtain ⟨t, c⟩ := a
      revert c
      refine Fin.addCases (m := n) (n := 2) (fun r c => ?_) (fun r c => ?_) t
      · exact Or.inl ⟨Quotient.mk _ ⟨r, c⟩, rfl⟩
      · fin_cases r
        · by_cases hc : c = (Cactus.encode (ts (finalPeakSource n))).toShape.left
          · left
            refine ⟨anchor, ?_⟩
            rw [hc]
            exact hanchor
          · exact Or.inr ⟨⟨c, hc⟩, rfl⟩
        · obtain ⟨e, _, hci⟩ := adjacent_F_R_reversed_iso ts d p h
            (finalPeakSource n) (finalPeakTarget n) rfl hF hR
          let b := e.circle.symm c
          have heq : Quotient.mk p.circle ⟨finalPeakSource n, b⟩ =
              Quotient.mk p.circle ⟨finalPeakTarget n, c⟩ := by
            exact (hci b).symm.trans (congrArg
              (fun a => Quotient.mk p.circle ⟨finalPeakTarget n, a⟩)
              (e.circle.apply_symm_apply c))
          by_cases hb : b = (Cactus.encode (ts (finalPeakSource n))).toShape.left
          · left
            exact ⟨anchor, hanchor.trans ((congrArg
              (fun a => Quotient.mk p.circle ⟨finalPeakSource n, a⟩) hb).symm.trans heq)⟩
          · right
            exact ⟨⟨b, hb⟩, heq⟩
  have hcard := nat_card_eq_add_of_injections_cover f g
    (retainedCircleClass_injective ts d p h hF hR) hg hdisjoint hcover
  have hB : Nat.card B = 2 * (ts (finalPeakSource n)).cost := by
    have hh : Fintype.card
        {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles |
          c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left} =
        2 * (ts (finalPeakSource n)).cost := by
      simpa only [Fintype.card_fin, Cactus.encode_circles, Nat.add_sub_cancel] using
        Set.card_ne_eq (Cactus.encode (ts (finalPeakSource n))).toShape.left
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card B = Fintype.card
          {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles |
            c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left} :=
        Fintype.card_congr (Equiv.refl _)
      _ = _ := hh
  rw [hB] at hcard
  exact hcard

/-- The two removed derivations have equal cost, through their actual graph isomorphism. -/
theorem final_peak_cost_eq {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    (ts (finalPeakSource n)).cost = (ts (finalPeakTarget n)).cost := by
  obtain ⟨e, _, _⟩ := adjacent_F_R_reversed_iso ts d p h
    (finalPeakSource n) (finalPeakTarget n) rfl hF hR
  simpa only [Fintype.card_fin, BipartiteShape.transpose,
    FramedShape.toShape_squares, Cactus.encode_squares] using
    Fintype.card_congr e.square

theorem final_peak_total_cost {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    (∑ t, (ts t).cost) = (∑ t : Fin n, (ts (t.castAdd 2)).cost) +
      2 * (ts (finalPeakSource n)).cost := by
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  have hc := final_peak_cost_eq ts d p h hF hR
  change _ + ((ts (finalPeakSource n)).cost + (ts (finalPeakTarget n)).cost) = _
  omega

/-- For a nonempty retained trace, removing a matched peak preserves the exact
integer dimension deficit. The two-block case is the separate covariance base. -/
theorem dimensionDeficit_deleteFinalPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    dimensionDeficit (fun t : Fin n => ts (t.castAdd 2)) (p.deleteFinalPeak ts d h hF hR) =
      dimensionDeficit ts p := by
  have hs := deleteFinalPeak_square_card ts d p h hF hR
  simp only [FramedShape.toShape_squares, Cactus.encode_squares] at hs
  have hc := deleteFinalPeak_circle_card hn ts d p h hF hR
  have ht := final_peak_total_cost ts d p h hF hR
  unfold dimensionDeficit
  rw [ht, hs, hc]
  push_cast
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deletion_moment` -/

section

/-!
# Nonzero Gaussian moments survive actual peak deletion

The retained square classes are disjoint from both removed blocks. Hence those
blocks contribute only factors one to every retained scalar coordinate. Exact
coordinate-product equality transfers every nonzero retained factor, and their
finite product remains nonzero.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private theorem retained_square_ne_source {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n))
    (s : Quotient (p.deleteFinalPeak ts d h hF hR).square)
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) :
    Quotient.mk p.square ⟨finalPeakSource n, b⟩ ≠ retainedSquareClass ts d p h hF hR s := by
  induction s using Quotient.inductionOn with
  | h a =>
    intro heq
    obtain ⟨e, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h
      (finalPeakSource n) (finalPeakTarget n) rfl hF hR
    have ht := adjacent_F_R_square_exclusive p (finalPeakSource n) (finalPeakTarget n)
      rfl hF hR b (e.square b) (hsq b) (a.1.castAdd 2) a.2 heq.symm
    rcases ht with ht | ht
    · have hv := congrArg Fin.val ht
      have := a.1.isLt
      change a.1.val = n at hv
      omega
    · have hv := congrArg Fin.val ht
      have := a.1.isLt
      change a.1.val = n + 1 at hv
      omega

private theorem retained_square_ne_target {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n))
    (s : Quotient (p.deleteFinalPeak ts d h hF hR).square)
    (b : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.squares) :
    Quotient.mk p.square ⟨finalPeakTarget n, b⟩ ≠ retainedSquareClass ts d p h hF hR s := by
  obtain ⟨e, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h
    (finalPeakSource n) (finalPeakTarget n) rfl hF hR
  have heq := hsq (e.square.symm b)
  have heq' : Quotient.mk p.square ⟨finalPeakTarget n, b⟩ =
      Quotient.mk p.square ⟨finalPeakSource n, e.square.symm b⟩ :=
    (congrArg (fun a => Quotient.mk p.square ⟨finalPeakTarget n, a⟩)
      (e.square.apply_symm_apply b)).symm.trans heq
  rw [heq']
  exact retained_square_ne_source ts d p h hF hR s _

/-- Every retained scalar coordinate has exactly the same Hermite product
integral before and after deleting the final matched pair. -/
theorem overlapCoordinateMoment_deleteFinalPeak {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n))
    (s : Quotient (p.deleteFinalPeak ts d h hF hR).square)
    (c : Quotient (p.deleteFinalPeak ts d h hF hR).circle) :
    overlapCoordinateMoment d p (retainedSquareClass ts d p h hF hR s)
      (retainedCircleClass ts d p h hF hR c) =
    overlapCoordinateMoment d (p.deleteFinalPeak ts d h hF hR) s c := by
  classical
  unfold overlapCoordinateMoment
  apply integral_congr_ae
  filter_upwards [] with x
  let F (t : Fin (n + 2)) : ℝ :=
    ∏ b : Fin (Cactus.encode (ts t)).toShape.squares,
      ∏ a : Fin (Cactus.encode (ts t)).toShape.circles,
        if Quotient.mk p.square ⟨t, b⟩ = retainedSquareClass ts d p h hF hR s ∧
          Quotient.mk p.circle ⟨t, a⟩ = retainedCircleClass ts d p h hF hR c
        then (sampleHermite d ((Cactus.encode (ts t)).toShape.index b a)).eval x else 1
  have hsource : F (finalPeakSource n) = 1 := by
    apply Finset.prod_eq_one
    intro b _
    have hb := retained_square_ne_source ts d p h hF hR s b
    exact Finset.prod_eq_one (fun _ _ => ite_eq_right (fun hh => hb hh.1))
  have htarget : F (finalPeakTarget n) = 1 := by
    apply Finset.prod_eq_one
    intro b _
    have hb := retained_square_ne_target ts d p h hF hR s b
    exact Finset.prod_eq_one (fun _ _ => ite_eq_right (fun hh => hb hh.1))
  change (∏ t, F t) = _
  rw [Fin.prod_univ_add, Fin.prod_univ_two]
  change (∏ t : Fin n, F (t.castAdd 2)) *
    (F (finalPeakSource n) * F (finalPeakTarget n)) = _
  rw [hsource, htarget, one_mul, mul_one]
  apply Finset.prod_congr rfl
  intro t _
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro a _
  have hs : (Quotient.mk p.square ⟨t.castAdd 2, b⟩ =
      retainedSquareClass ts d p h hF hR s) ↔
      Quotient.mk (p.deleteFinalPeak ts d h hF hR).square ⟨t, b⟩ = s :=
    (retainedSquareClass_injective ts d p h hF hR).eq_iff
      (a := Quotient.mk (p.deleteFinalPeak ts d h hF hR).square ⟨t, b⟩) (b := s)
  have hc : (Quotient.mk p.circle ⟨t.castAdd 2, a⟩ =
      retainedCircleClass ts d p h hF hR c) ↔
      Quotient.mk (p.deleteFinalPeak ts d h hF hR).circle ⟨t, a⟩ = c :=
    (retainedCircleClass_injective ts d p h hF hR).eq_iff
      (a := Quotient.mk (p.deleteFinalPeak ts d h hF hR).circle ⟨t, a⟩) (b := c)
  simp only [hs, hc]

/-- Nonzero actual Gaussian overlap is preserved by restriction to the retained
trace after deleting its final adjacent F/R peak. -/
theorem overlapMoment_deleteFinalPeak_ne_zero {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    overlapMoment d (p.deleteFinalPeak ts d h hF hR) ≠ 0 := by
  unfold overlapMoment
  apply Finset.prod_ne_zero_iff.mpr
  intro s _
  apply Finset.prod_ne_zero_iff.mpr
  intro c _
  change overlapCoordinateMoment d (p.deleteFinalPeak ts d h hF hR) s c ≠ 0
  have hold := overlapCoordinateMoment_ne_zero p h
    (retainedSquareClass ts d p h hF hR s) (retainedCircleClass ts d p h hF hR c)
  rw [overlapCoordinateMoment_deleteFinalPeak ts d p h hF hR s c] at hold
  exact hold

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deletion_factorization` -/

section

/-!
# Exact Gaussian moment factorization across an actual adjacent peak

The removed source square classes carry only their two matched Hermite
factors. All other coordinate factors are one. The square quotient splits as
the retained quotient plus those source squares, so its product factors exactly
into the retained moment and the source graph's intrinsic Hermite norm.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance peak_deletion_factorizationFintype0 {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance peak_deletion_factorizationFintype1 {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- A scalar coordinate inside an actual matched peak has exactly its squared
Hermite norm. -/
theorem adjacent_F_R_coordinateMoment {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (b : Fin (Cactus.encode (ts i)).toShape.squares)
    (e : Fin (Cactus.encode (ts i)).toShape.circles) :
    overlapCoordinateMoment d p (Quotient.mk p.square ⟨i, b⟩)
      (Quotient.mk p.circle ⟨i, e⟩) =
      (((Cactus.encode (ts i)).toShape.index b e).factorial : ℝ) *
        (1 / (d : ℝ)) ^ (Cactus.encode (ts i)).toShape.index b e := by
  classical
  obtain ⟨iso, hsq, hci⟩ := adjacent_F_R_reversed_iso ts d p h i j hij hF hR
  have hne : i ≠ j := by intro heq; have hv := congrArg Fin.val heq; omega
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (Cactus.encode (ts t)).toShape.squares,
        ∏ c : Fin (Cactus.encode (ts t)).toShape.circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
          Quotient.mk p.circle ⟨t, c⟩ = Quotient.mk p.circle ⟨i, e⟩
        then (sampleHermite d ((Cactus.encode (ts t)).toShape.index a c)).eval x else 1) =
      (sampleHermite d ((Cactus.encode (ts i)).toShape.index b e)).eval x *
        (sampleHermite d ((Cactus.encode (ts i)).toShape.index b e)).eval x := by
    rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hne]
    · rw [coordinateBlockProduct_eq d p i b e _ _ rfl rfl,
        coordinateBlockProduct_eq d p j (iso.square b) (iso.circle e)
          _ _ (hsq b) (hci e)]
      have hidx : (Cactus.encode (ts j)).toShape.index (iso.square b) (iso.circle e) =
          (Cactus.encode (ts i)).toShape.index b e := iso.edge b e
      rw [hidx]
    · intro t _ hti
      apply Finset.prod_eq_one
      intro a _
      have hs : Quotient.mk p.square ⟨t, a⟩ ≠ Quotient.mk p.square ⟨i, b⟩ := by
        intro ha
        exact (adjacent_F_R_square_exclusive p i j hij hF hR b
          (iso.square b) (hsq b) t a ha).elim hti.1 hti.2
      exact Finset.prod_eq_one (fun _ _ => ite_eq_right (fun hh => hs hh.1))
  unfold overlapCoordinateMoment
  simp_rw [hprod]
  simpa only [ite_true] using sampleHermite_orthogonal d
    (⟨(Cactus.encode (ts i)).toShape.index b e,
      by have := Cactus.encode_index_le_two (ts i) b e; omega⟩ : Fin 3)
    (⟨(Cactus.encode (ts i)).toShape.index b e,
      by have := Cactus.encode_index_le_two (ts i) b e; omega⟩ : Fin 3)

/-- Removed-square coordinates outside the source's circle classes contribute one. -/
theorem adjacent_F_R_coordinateMoment_outside {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (b : Fin (Cactus.encode (ts i)).toShape.squares) (c : Quotient p.circle)
    (hc : c ∉ Set.range (fun e : Fin (Cactus.encode (ts i)).toShape.circles =>
      Quotient.mk p.circle ⟨i, e⟩)) :
    overlapCoordinateMoment d p (Quotient.mk p.square ⟨i, b⟩) c = 1 := by
  classical
  obtain ⟨iso, hsq, hci⟩ := adjacent_F_R_reversed_iso ts d p h i j hij hF hR
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (Cactus.encode (ts t)).toShape.squares,
        ∏ e : Fin (Cactus.encode (ts t)).toShape.circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
          Quotient.mk p.circle ⟨t, e⟩ = c
        then (sampleHermite d ((Cactus.encode (ts t)).toShape.index a e)).eval x else 1) = 1 := by
    apply Finset.prod_eq_one
    intro t _
    apply Finset.prod_eq_one
    intro a _
    apply Finset.prod_eq_one
    intro e _
    by_cases hs : Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩
    · obtain ht | ht := adjacent_F_R_square_exclusive p i j hij hF hR b
        (iso.square b) (hsq b) t a hs
      · subst t
        have hce : Quotient.mk p.circle ⟨i, e⟩ ≠ c := by
          intro he
          exact hc ⟨e, he⟩
        simp only [hce, and_false, ite_false]
      · subst t
        have hce : Quotient.mk p.circle ⟨j, e⟩ ≠ c := by
          intro he
          refine hc ⟨iso.circle.symm e, ?_⟩
          have hi := hci (iso.circle.symm e)
          exact hi.symm.trans ((congrArg
            (fun a => Quotient.mk p.circle ⟨j, a⟩)
            (iso.circle.apply_symm_apply e)).trans he)
        simp only [hce, and_false, ite_false]
    · simp only [hs, false_and, ite_false]
  unfold overlapCoordinateMoment
  simp_rw [hprod]
  simp

/-- Each removed square row contributes precisely the product of its source
coordinate norms. -/
theorem adjacent_F_R_squareMoment {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : j.val = i.val + 1)
    (hF : FirstBlockStep p i) (hR : LastBlockStep p j)
    (b : Fin (Cactus.encode (ts i)).toShape.squares) :
    (∏ c : Quotient p.circle, overlapCoordinateMoment d p
      (Quotient.mk p.square ⟨i, b⟩) c) =
    ∏ e : Fin (Cactus.encode (ts i)).toShape.circles,
      (((Cactus.encode (ts i)).toShape.index b e).factorial : ℝ) *
        (1 / (d : ℝ)) ^ (Cactus.encode (ts i)).toShape.index b e := by
  classical
  symm
  apply Fintype.prod_of_injective
    (fun e : Fin (Cactus.encode (ts i)).toShape.circles => Quotient.mk p.circle ⟨i, e⟩)
  · intro a b hab
    exact p.circle_injective i a b (Quotient.exact hab)
  · intro c hc
    exact adjacent_F_R_coordinateMoment_outside ts d p h i j hij hF hR b c hc
  · intro e
    exact (adjacent_F_R_coordinateMoment ts d p h i j hij hF hR b e).symm

private theorem retained_square_ne_removed {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n))
    (s : Quotient (p.deleteFinalPeak ts d h hF hR).square)
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) :
    retainedSquareClass ts d p h hF hR s ≠
      Quotient.mk p.square ⟨finalPeakSource n, b⟩ := by
  induction s using Quotient.inductionOn with
  | h a =>
    intro heq
    obtain ⟨iso, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h
      (finalPeakSource n) (finalPeakTarget n) rfl hF hR
    have ht := adjacent_F_R_square_exclusive p (finalPeakSource n) (finalPeakTarget n)
      rfl hF hR b (iso.square b) (hsq b) (a.1.castAdd 2) a.2 heq
    rcases ht with ht | ht
    · have hv := congrArg Fin.val ht
      have := a.1.isLt
      change a.1.val = n at hv
      omega
    · have hv := congrArg Fin.val ht
      have := a.1.isLt
      change a.1.val = n + 1 at hv
      omega

private theorem retained_coordinateMoment_outside {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n))
    (s : Quotient (p.deleteFinalPeak ts d h hF hR).square) (c : Quotient p.circle)
    (hc : c ∉ Set.range (retainedCircleClass ts d p h hF hR)) :
    overlapCoordinateMoment d p (retainedSquareClass ts d p h hF hR s) c = 1 := by
  classical
  obtain ⟨iso, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h
    (finalPeakSource n) (finalPeakTarget n) rfl hF hR
  have hsource (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) :
      Quotient.mk p.square ⟨finalPeakSource n, b⟩ ≠ retainedSquareClass ts d p h hF hR s :=
    (retained_square_ne_removed ts d p h hF hR s b).symm
  have htarget (b : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.squares) :
      Quotient.mk p.square ⟨finalPeakTarget n, b⟩ ≠ retainedSquareClass ts d p h hF hR s := by
    have he := hsq (iso.square.symm b)
    have he' : Quotient.mk p.square ⟨finalPeakTarget n, b⟩ =
        Quotient.mk p.square ⟨finalPeakSource n, iso.square.symm b⟩ :=
      (congrArg (fun a => Quotient.mk p.square ⟨finalPeakTarget n, a⟩)
        (iso.square.apply_symm_apply b)).symm.trans he
    rw [he']
    exact hsource _
  have hprod (x : ℝ) :
      (∏ t, ∏ b : Fin (Cactus.encode (ts t)).toShape.squares,
        ∏ e : Fin (Cactus.encode (ts t)).toShape.circles,
        if Quotient.mk p.square ⟨t, b⟩ = retainedSquareClass ts d p h hF hR s ∧
          Quotient.mk p.circle ⟨t, e⟩ = c
        then (sampleHermite d ((Cactus.encode (ts t)).toShape.index b e)).eval x else 1) = 1 := by
    apply Finset.prod_eq_one
    intro t ht
    apply Finset.prod_eq_one
    intro b hb
    apply Finset.prod_eq_one
    intro e he
    clear ht hb he
    revert b e
    refine Fin.addCases (m := n) (n := 2) (fun r b e => ?_) (fun r b e => ?_) t
    · have hce : Quotient.mk p.circle ⟨r.castAdd 2, e⟩ ≠ c := by
        intro he
        exact hc ⟨Quotient.mk _ ⟨r, e⟩, he⟩
      exact ite_eq_right (fun hh => hce hh.2)
    · fin_cases r
      · exact ite_eq_right (fun hh => hsource b hh.1)
      · exact ite_eq_right (fun hh => htarget b hh.1)
  unfold overlapCoordinateMoment
  simp_rw [hprod]
  simp

/-- The full actual Gaussian overlap moment factors into the shorter trace
moment and the removed graph's exact Hermite norm. -/
theorem overlapMoment_deleteFinalPeak_factorization {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    overlapMoment d p = overlapMoment d (p.deleteFinalPeak ts d h hF hR) *
      (Cactus.encode (ts (finalPeakSource n))).toShape.hermiteNorm d := by
  classical
  let f := retainedSquareClass ts d p h hF hR
  let g (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) :=
    Quotient.mk p.square ⟨finalPeakSource n, b⟩
  have hmap : Function.Injective (Sum.elim f g) := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl ((retainedSquareClass_injective ts d p h hF hR) hab)
      | inr b => exact (retained_square_ne_removed ts d p h hF hR a b hab).elim
    | inr a =>
      cases b with
      | inl b => exact (retained_square_ne_removed ts d p h hF hR b a hab.symm).elim
      | inr b =>
        exact congrArg Sum.inr (p.square_injective _ a b (Quotient.exact hab))
  have hcard : Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).square ⊕
      Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) =
      Nat.card (Quotient p.square) := by
    rw [Nat.card_sum, Nat.card_fin]
    exact (deleteFinalPeak_square_card ts d p h hF hR).symm
  let E := Equiv.ofBijective (Sum.elim f g)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hmap, hcard⟩)
  let G (s : Quotient p.square) := ∏ c : Quotient p.circle, overlapCoordinateMoment d p s c
  have hsplit : overlapMoment d p =
      (∏ s : Quotient (p.deleteFinalPeak ts d h hF hR).square, G (f s)) *
        (∏ b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares, G (g b)) := by
    have heq := Fintype.prod_equiv E (fun a => G (E a)) G (fun _ => rfl)
    change (∏ a, G (Sum.elim f g a)) = overlapMoment d p at heq
    rw [Fintype.prod_sum_type] at heq
    exact heq.symm
  rw [hsplit]
  congr 1
  · unfold overlapMoment
    apply Finset.prod_congr rfl
    intro s _
    symm
    apply Fintype.prod_of_injective (retainedCircleClass ts d p h hF hR)
      (retainedCircleClass_injective ts d p h hF hR)
    · intro c hc
      exact retained_coordinateMoment_outside ts d p h hF hR s c hc
    · intro c
      exact (overlapCoordinateMoment_deleteFinalPeak ts d p h hF hR s c).symm
  · unfold BipartiteShape.hermiteNorm
    apply Finset.prod_congr rfl
    intro b _
    exact adjacent_F_R_squareMoment ts d p h (finalPeakSource n) (finalPeakTarget n)
      rfl hF hR b

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
