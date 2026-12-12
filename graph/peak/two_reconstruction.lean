import graph.peak.deletion

/-!
# Two reconstruction

This module collects the following parts, each in its own section:

- `label_count`: Finite label multiplicities after deleting a matched peak
- `reconstruction`: Reconstructing an actual peak overlap from its deletion and graph isomorphism
- `two_reconstruction`: Exact reconstruction of a two-block peak from its isomorphism
-/

/-! ## `label_count` -/

section

/-! # Finite label multiplicities after deleting a matched peak

The shorter trace retains its exact injective labeling count. Extending it
by the deleted graph uses at most a power of the ambient label counts. This
keeps the shorter trace's finite-label deficit rather than replacing every
remaining descending factorial by a power.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Appending labels to an injective labeling uses at most unrestricted
choices for each new label, even when the ambient set is too small. -/
theorem descFactorial_add_le (n a b : ℕ) :
    n.descFactorial (a + b) ≤ n.descFactorial a * n ^ b := by
  have heq := Nat.descFactorial_mul_descFactorial (n := n)
    (k := a) (m := a + b) (by omega)
  rw [Nat.add_sub_cancel_left] at heq
  rw [← heq, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow (n - a) b).trans
    (Nat.pow_le_pow_left (Nat.sub_le n a) b))

/-- The exact retained square and circle label factors persist after removal
of the final two matched blocks. -/
theorem deleteFinalPeak_label_count_le {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) ≤
      (m.descFactorial (Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).circle)) : ℝ) *
        ((m : ℝ) ^ (ts (finalPeakSource n)).cost *
          (d : ℝ) ^ (2 * (ts (finalPeakSource n)).cost)) := by
  have hs := deleteFinalPeak_square_card ts d p h hF hR
  simp only [FramedShape.toShape_squares, Cactus.encode_squares] at hs
  have hc := deleteFinalPeak_circle_card hn ts d p h hF hR
  rw [hs, hc]
  have hms : (m.descFactorial
      (Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).square) +
        (ts (finalPeakSource n)).cost) : ℝ) ≤
      (m.descFactorial (Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).square)) : ℝ) *
        (m : ℝ) ^ (ts (finalPeakSource n)).cost := by
    exact_mod_cast descFactorial_add_le m
      (Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).square))
      (ts (finalPeakSource n)).cost
  have hdc : (d.descFactorial
      (Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).circle) +
        2 * (ts (finalPeakSource n)).cost) : ℝ) ≤
      (d.descFactorial (Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).circle)) : ℝ) *
        (d : ℝ) ^ (2 * (ts (finalPeakSource n)).cost) := by
    exact_mod_cast descFactorial_add_le d
      (Nat.card (Quotient (p.deleteFinalPeak ts d h hF hR).circle))
      (2 * (ts (finalPeakSource n)).cost)
  have hm := mul_le_mul hms hdc (by positivity) (by positivity)
  nlinarith only [hm]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `reconstruction` -/

section

/-!
# Reconstructing an actual peak overlap from its deletion and graph isomorphism

Canonical labels place every retained vertex in its retained quotient class.
Removed vertices use the source graph's vertices; target vertices first move
back along the peak isomorphism. The returned left circle uses the retained
trace's first boundary. Their equality kernels recover the original pattern.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev FinalPeakIso {n : ℕ} (ts : Fin (n + 2) → Quantitative.DerivationTree) :=
  BipartiteShape.Iso (Cactus.encode (ts (finalPeakSource n))).toShape
    (Cactus.encode (ts (finalPeakTarget n))).toShape.transpose

private def peakSquareTailCode {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (r : Fin 2) :
    Fin (Cactus.encode (ts (Fin.natAdd n r))).toShape.squares →
      Quotient q.square ⊕ Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares := by
  refine Fin.cases ?_ ?_ r
  · exact fun b => Sum.inr b
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact fun b => Sum.inr (e.square.symm b)
    · intro j
      exact Fin.elim0 j

/-- Canonical square labels use the retained partition and the source square. -/
noncomputable def peakSquareCode {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) :
    SquareOccurrence (fun t => (Cactus.encode (ts t)).toShape) →
      Quotient q.square ⊕ Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares :=
  fun a => Fin.addCases
    (motive := fun t : Fin (n + 2) =>
      Fin (Cactus.encode (ts t)).toShape.squares →
        Quotient q.square ⊕ Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares)
    (fun i b => Sum.inl (Quotient.mk q.square ⟨i, b⟩))
    (peakSquareTailCode ts q e) a.1 a.2

@[simp] theorem peakSquareCode_prefix {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (i : Fin n)
    (b : Fin (Cactus.encode (ts (i.castAdd 2))).toShape.squares) :
    peakSquareCode ts q e ⟨i.castAdd 2, b⟩ = Sum.inl (Quotient.mk q.square ⟨i, b⟩) := by
  simp only [peakSquareCode, Fin.addCases_left]

@[simp] theorem peakSquareCode_source {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) :
    peakSquareCode ts q e ⟨finalPeakSource n, b⟩ = Sum.inr b := by
  change Fin.addCases
    (motive := fun t : Fin (n + 2) =>
      Fin (Cactus.encode (ts t)).toShape.squares →
        Quotient q.square ⊕ Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares)
    _ _ (Fin.natAdd n (0 : Fin 2)) b = _
  rw [Fin.addCases_right]
  rfl

@[simp] theorem peakSquareCode_target {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (b : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.squares) :
    peakSquareCode ts q e ⟨finalPeakTarget n, b⟩ = Sum.inr (e.square.symm b) := by
  change Fin.addCases
    (motive := fun t : Fin (n + 2) =>
      Fin (Cactus.encode (ts t)).toShape.squares →
        Quotient q.square ⊕ Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares)
    _ _ (Fin.natAdd n (1 : Fin 2)) b = _
  rw [Fin.addCases_right]
  rfl

/-- Canonical source-circle labels keep its left boundary in the retained trace. -/
noncomputable def peakSourceCircleCode {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles) :
    Quotient q.circle ⊕
      {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles //
        c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left} := by
  classical
  exact if hc : c = (Cactus.encode (ts (finalPeakSource n))).toShape.left then
    Sum.inl (Quotient.mk q.circle ⟨⟨0, hn⟩,
      (Cactus.encode (ts ((⟨0, hn⟩ : Fin n).castAdd 2))).toShape.left⟩)
  else Sum.inr ⟨c, hc⟩

private noncomputable def peakCircleTailCode {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (r : Fin 2) :
    Fin (Cactus.encode (ts (Fin.natAdd n r))).toShape.circles →
      Quotient q.circle ⊕
        {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles //
          c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left} := by
  refine Fin.cases ?_ ?_ r
  · exact peakSourceCircleCode hn ts q
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact fun c => peakSourceCircleCode hn ts q (e.circle.symm c)
    · intro j
      exact Fin.elim0 j

/-- Canonical circle labels include the surviving returned boundary. -/
noncomputable def peakCircleCode {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) :
    CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape) →
      Quotient q.circle ⊕
        {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles //
          c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left} :=
  fun a => Fin.addCases
    (motive := fun t : Fin (n + 2) =>
      Fin (Cactus.encode (ts t)).toShape.circles →
        Quotient q.circle ⊕
          {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles //
            c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left})
    (fun i c => Sum.inl (Quotient.mk q.circle ⟨i, c⟩))
    (peakCircleTailCode hn ts q e) a.1 a.2

@[simp] theorem peakCircleCode_prefix {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (i : Fin n)
    (c : Fin (Cactus.encode (ts (i.castAdd 2))).toShape.circles) :
    peakCircleCode hn ts q e ⟨i.castAdd 2, c⟩ = Sum.inl (Quotient.mk q.circle ⟨i, c⟩) := by
  simp only [peakCircleCode, Fin.addCases_left]

@[simp] theorem peakCircleCode_source {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles) :
    peakCircleCode hn ts q e ⟨finalPeakSource n, c⟩ = peakSourceCircleCode hn ts q c := by
  change Fin.addCases
    (motive := fun t : Fin (n + 2) =>
      Fin (Cactus.encode (ts t)).toShape.circles →
        Quotient q.circle ⊕
          {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles //
            c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left})
    _ _ (Fin.natAdd n (0 : Fin 2)) c = _
  rw [Fin.addCases_right]
  rfl

@[simp] theorem peakCircleCode_target {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (c : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.circles) :
    peakCircleCode hn ts q e ⟨finalPeakTarget n, c⟩ =
      peakSourceCircleCode hn ts q (e.circle.symm c) := by
  change Fin.addCases
    (motive := fun t : Fin (n + 2) =>
      Fin (Cactus.encode (ts t)).toShape.circles →
        Quotient q.circle ⊕
          {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles //
            c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left})
    _ _ (Fin.natAdd n (1 : Fin 2)) c = _
  rw [Fin.addCases_right]
  rfl

private theorem sumElim_injective {A B C : Type*} (f : A → C) (g : B → C)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ a b, f a ≠ g b) : Function.Injective (Sum.elim f g) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (hf hab)
    | inr b => exact (hd a b hab).elim
  | inr a =>
    cases b with
    | inl b => exact (hd b a hab.symm).elim
    | inr b => exact congrArg Sum.inr (hg hab)

private noncomputable def peakSquareClassMap {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    (Quotient (p.deleteFinalPeak ts d h hF hR).square ⊕
      Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) → Quotient p.square :=
  Sum.elim (retainedSquareClass ts d p h hF hR)
    (fun b => Quotient.mk p.square ⟨finalPeakSource n, b⟩)

private theorem peakSquareClassMap_injective {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Function.Injective (peakSquareClassMap ts d p h hF hR) := by
  apply sumElim_injective _ _ (retainedSquareClass_injective ts d p h hF hR)
  · intro a b hab
    exact p.square_injective _ a b (Quotient.exact hab)
  · intro C b
    induction C using Quotient.inductionOn with
    | h a =>
      intro heq
      obtain ⟨iso, hsq, _⟩ := adjacent_F_R_reversed_iso ts d p h
        (finalPeakSource n) (finalPeakTarget n) rfl hF hR
      obtain ht | ht := adjacent_F_R_square_exclusive p _ _ rfl hF hR b
        (iso.square b) (hsq b) (a.1.castAdd 2) a.2 heq
      · have hv := congrArg Fin.val ht
        have := a.1.isLt
        change a.1.val = n at hv
        omega
      · have hv := congrArg Fin.val ht
        have := a.1.isLt
        change a.1.val = n + 1 at hv
        omega

private noncomputable def peakCircleClassMap {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    (Quotient (p.deleteFinalPeak ts d h hF hR).circle ⊕
      {c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles //
        c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left}) → Quotient p.circle :=
  Sum.elim (retainedCircleClass ts d p h hF hR)
    (fun c => Quotient.mk p.circle ⟨finalPeakSource n, c.val⟩)

private theorem peakCircleClassMap_injective {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) :
    Function.Injective (peakCircleClassMap ts d p h hF hR) := by
  apply sumElim_injective _ _ (retainedCircleClass_injective ts d p h hF hR)
  · intro a b hab
    apply Subtype.ext
    exact p.circle_injective _ a.val b.val (Quotient.exact hab)
  · intro C b
    induction C using Quotient.inductionOn with
    | h a =>
      intro heq
      obtain ht | ht := adjacent_F_R_circle_exclusive ts d p h
        (finalPeakSource n) (finalPeakTarget n) rfl hF hR b.val b.property
        (a.1.castAdd 2) a.2 heq
      · have hv := congrArg Fin.val ht
        have := a.1.isLt
        change a.1.val = n at hv
        omega
      · have hv := congrArg Fin.val ht
        have := a.1.isLt
        change a.1.val = n + 1 at hv
        omega

private theorem peakSquareCode_class {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) (e : FinalPeakIso ts)
    (hsq : ∀ b, Quotient.mk p.square ⟨finalPeakTarget n, e.square b⟩ =
      Quotient.mk p.square ⟨finalPeakSource n, b⟩)
    (a : SquareOccurrence (fun t => (Cactus.encode (ts t)).toShape)) :
    peakSquareClassMap ts d p h hF hR
      (peakSquareCode ts (p.deleteFinalPeak ts d h hF hR) e a) = Quotient.mk p.square a := by
  obtain ⟨t, b⟩ := a
  revert b
  refine Fin.addCases (m := n) (n := 2) (fun r b => ?_) (fun r b => ?_) t
  · rw [peakSquareCode_prefix]
    rfl
  · fin_cases r
    · change peakSquareClassMap ts d p h hF hR
        (peakSquareCode ts (p.deleteFinalPeak ts d h hF hR) e ⟨finalPeakSource n, b⟩) =
          Quotient.mk p.square ⟨finalPeakSource n, b⟩
      rw [peakSquareCode_source ts (p.deleteFinalPeak ts d h hF hR) e b]
      rfl
    · change peakSquareClassMap ts d p h hF hR
        (peakSquareCode ts (p.deleteFinalPeak ts d h hF hR) e ⟨finalPeakTarget n, b⟩) =
          Quotient.mk p.square ⟨finalPeakTarget n, b⟩
      rw [peakSquareCode_target ts (p.deleteFinalPeak ts d h hF hR) e b]
      exact (hsq (e.square.symm b)).symm.trans (congrArg
        (fun a => Quotient.mk p.square ⟨finalPeakTarget n, a⟩)
        (e.square.apply_symm_apply b))

private theorem peakSourceCircleCode_class {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n))
    (c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles) :
    peakCircleClassMap ts d p h hF hR
      (peakSourceCircleCode hn ts (p.deleteFinalPeak ts d h hF hR) c) =
      Quotient.mk p.circle ⟨finalPeakSource n, c⟩ := by
  classical
  unfold peakSourceCircleCode
  split_ifs with hc
  · subst c
    exact (final_peak_left_survives hn ts d p h hF hR).symm
  · rfl

private theorem peakCircleCode_class {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) (e : FinalPeakIso ts)
    (hci : ∀ c, Quotient.mk p.circle ⟨finalPeakTarget n, e.circle c⟩ =
      Quotient.mk p.circle ⟨finalPeakSource n, c⟩)
    (a : CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape)) :
    peakCircleClassMap ts d p h hF hR
      (peakCircleCode hn ts (p.deleteFinalPeak ts d h hF hR) e a) = Quotient.mk p.circle a := by
  obtain ⟨t, c⟩ := a
  revert c
  refine Fin.addCases (m := n) (n := 2) (fun r c => ?_) (fun r c => ?_) t
  · rw [peakCircleCode_prefix]
    rfl
  · fin_cases r
    · change peakCircleClassMap ts d p h hF hR
        (peakCircleCode hn ts (p.deleteFinalPeak ts d h hF hR) e ⟨finalPeakSource n, c⟩) =
          Quotient.mk p.circle ⟨finalPeakSource n, c⟩
      rw [peakCircleCode_source hn ts (p.deleteFinalPeak ts d h hF hR) e c]
      exact peakSourceCircleCode_class hn ts d p h hF hR c
    · change peakCircleClassMap ts d p h hF hR
        (peakCircleCode hn ts (p.deleteFinalPeak ts d h hF hR) e ⟨finalPeakTarget n, c⟩) =
          Quotient.mk p.circle ⟨finalPeakTarget n, c⟩
      rw [peakCircleCode_target hn ts (p.deleteFinalPeak ts d h hF hR) e c]
      exact (peakSourceCircleCode_class hn ts d p h hF hR (e.circle.symm c)).trans
        ((hci (e.circle.symm c)).symm.trans (congrArg
          (fun a => Quotient.mk p.circle ⟨finalPeakTarget n, a⟩)
          (e.circle.apply_symm_apply c)))

/-- The square equality relation is exactly the kernel of its canonical labels. -/
theorem peakSquareCode_kernel {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) (e : FinalPeakIso ts)
    (hsq : ∀ b, Quotient.mk p.square ⟨finalPeakTarget n, e.square b⟩ =
      Quotient.mk p.square ⟨finalPeakSource n, b⟩)
    (a b : SquareOccurrence (fun t => (Cactus.encode (ts t)).toShape)) :
    p.square.r a b ↔ peakSquareCode ts (p.deleteFinalPeak ts d h hF hR) e a =
      peakSquareCode ts (p.deleteFinalPeak ts d h hF hR) e b := by
  constructor
  · intro hab
    apply peakSquareClassMap_injective ts d p h hF hR
    rw [peakSquareCode_class ts d p h hF hR e hsq a,
      peakSquareCode_class ts d p h hF hR e hsq b]
    exact Quotient.sound hab
  · intro hab
    have hh := congrArg (peakSquareClassMap ts d p h hF hR) hab
    rw [peakSquareCode_class ts d p h hF hR e hsq a,
      peakSquareCode_class ts d p h hF hR e hsq b] at hh
    exact Quotient.exact hh

/-- The circle equality relation is exactly the kernel of its canonical labels. -/
theorem peakCircleCode_kernel {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (hF : FirstBlockStep p (finalPeakSource n))
    (hR : LastBlockStep p (finalPeakTarget n)) (e : FinalPeakIso ts)
    (hci : ∀ c, Quotient.mk p.circle ⟨finalPeakTarget n, e.circle c⟩ =
      Quotient.mk p.circle ⟨finalPeakSource n, c⟩)
    (a b : CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape)) :
    p.circle.r a b ↔ peakCircleCode hn ts (p.deleteFinalPeak ts d h hF hR) e a =
      peakCircleCode hn ts (p.deleteFinalPeak ts d h hF hR) e b := by
  constructor
  · intro hab
    apply peakCircleClassMap_injective ts d p h hF hR
    rw [peakCircleCode_class hn ts d p h hF hR e hci a,
      peakCircleCode_class hn ts d p h hF hR e hci b]
    exact Quotient.sound hab
  · intro hab
    have hh := congrArg (peakCircleClassMap ts d p h hF hR) hab
    rw [peakCircleCode_class hn ts d p h hF hR e hci a,
      peakCircleCode_class hn ts d p h hF hR e hci b] at hh
    exact Quotient.exact hh

abbrev FinalPeakPattern {n : ℕ} (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) :=
  {p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape) //
    overlapMoment d p ≠ 0 ∧ FirstBlockStep p (finalPeakSource n) ∧
      LastBlockStep p (finalPeakTarget n)}

/-- The actual local graph isomorphism chosen from the checked peak theorem. -/
noncomputable def finalPeakIso {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) (p : FinalPeakPattern ts d) :
    FinalPeakIso ts :=
  Classical.choose (adjacent_F_R_reversed_iso ts d p.val p.property.1
    (finalPeakSource n) (finalPeakTarget n) rfl p.property.2.1 p.property.2.2)

/-- Complete reconstruction data for a final peak: the shorter overlap and its
actual reversed boundary graph isomorphism. -/
noncomputable def finalPeakEncoding {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) (p : FinalPeakPattern ts d) :
    TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape) ×
      FinalPeakIso ts :=
  (p.val.deleteFinalPeak ts d p.property.1 p.property.2.1 p.property.2.2, finalPeakIso ts d p)

/-- The deletion and actual peak isomorphism uniquely determine the original
overlap. This is an injection, so later counting may sum over all such pairs. -/
theorem finalPeakEncoding_injective {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) :
    Function.Injective (finalPeakEncoding ts d) := by
  intro p q hpq
  have hdelete := congrArg Prod.fst hpq
  have hiso := congrArg Prod.snd hpq
  have hp := Classical.choose_spec (adjacent_F_R_reversed_iso ts d p.val p.property.1
    (finalPeakSource n) (finalPeakTarget n) rfl p.property.2.1 p.property.2.2)
  have hq := Classical.choose_spec (adjacent_F_R_reversed_iso ts d q.val q.property.1
    (finalPeakSource n) (finalPeakTarget n) rfl q.property.2.1 q.property.2.2)
  apply Subtype.ext
  apply traceOverlapPattern_ext
  · apply Setoid.ext
    intro a b
    rw [peakSquareCode_kernel ts d p.val p.property.1 p.property.2.1 p.property.2.2
      (finalPeakIso ts d p) hp.1 a b,
      peakSquareCode_kernel ts d q.val q.property.1 q.property.2.1 q.property.2.2
        (finalPeakIso ts d q) hq.1 a b]
    change p.val.deleteFinalPeak ts d p.property.1 p.property.2.1 p.property.2.2 =
      q.val.deleteFinalPeak ts d q.property.1 q.property.2.1 q.property.2.2 at hdelete
    change finalPeakIso ts d p = finalPeakIso ts d q at hiso
    rw [hdelete, hiso]
  · apply Setoid.ext
    intro a b
    rw [peakCircleCode_kernel hn ts d p.val p.property.1 p.property.2.1 p.property.2.2
      (finalPeakIso ts d p) hp.2 a b,
      peakCircleCode_kernel hn ts d q.val q.property.1 q.property.2.1 q.property.2.2
        (finalPeakIso ts d q) hq.2 a b]
    change p.val.deleteFinalPeak ts d p.property.1 p.property.2.1 p.property.2.2 =
      q.val.deleteFinalPeak ts d q.property.1 q.property.2.1 q.property.2.2 at hdelete
    change finalPeakIso ts d p = finalPeakIso ts d q at hiso
    rw [hdelete, hiso]

/-- The actual final-peak overlap count is bounded by shorter overlaps times
actual boundary-reversing graph isomorphisms. -/
theorem finalPeakPattern_card_le {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) :
    Nat.card (FinalPeakPattern ts d) ≤
      Nat.card (TraceOverlapPattern
        (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape)) *
      Nat.card (FinalPeakIso ts) := by
  have hh := Nat.card_le_card_of_injective (finalPeakEncoding ts d)
    (finalPeakEncoding_injective hn ts d)
  simpa only [Nat.card_prod] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `two_reconstruction` -/

section

/-!
# Exact reconstruction of a two-block peak from its isomorphism

With only the two matched blocks, every circle class still belongs to the
source graph, including the retained trace root. The actual reversed graph
isomorphism therefore determines both complete equality partitions. This is
the two-block base of the peak encoding; it does not delete into an empty
unrooted overlap pattern.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private def twoBlockCode {α : Fin 2 → Type*} (e : α 0 ≃ α 1) :
    (Σ i, α i) → α 0 := fun a =>
  if hi : a.1 = 0 then hi ▸ a.2
  else e.symm ((Fin.eq_one_of_ne_zero a.1 hi) ▸ a.2)

private theorem twoBlockCode_class {α : Fin 2 → Type*} (e : α 0 ≃ α 1)
    (r : Setoid (Σ i, α i))
    (hmatch : ∀ a, Quotient.mk r ⟨1, e a⟩ = Quotient.mk r ⟨0, a⟩)
    (a : Σ i, α i) :
    Quotient.mk r a = Quotient.mk r ⟨0, twoBlockCode e a⟩ := by
  obtain ⟨i, a⟩ := a
  by_cases hi : i = 0
  · subst i
    simp [twoBlockCode]
  · have hi1 : i = 1 := Fin.eq_one_of_ne_zero i hi
    subst i
    simpa [twoBlockCode] using hmatch (e.symm a)

private theorem twoBlockCode_kernel {α : Fin 2 → Type*} (e : α 0 ≃ α 1)
    (r : Setoid (Σ i, α i))
    (hinj : ∀ a b, r.r ⟨0, a⟩ ⟨0, b⟩ → a = b)
    (hmatch : ∀ a, Quotient.mk r ⟨1, e a⟩ = Quotient.mk r ⟨0, a⟩)
    (a b : Σ i, α i) : r.r a b ↔ twoBlockCode e a = twoBlockCode e b := by
  constructor
  · intro hab
    apply hinj
    apply Quotient.exact
    exact (twoBlockCode_class e r hmatch a).symm.trans
      ((Quotient.sound hab).trans (twoBlockCode_class e r hmatch b))
  · intro hab
    apply Quotient.exact
    exact (twoBlockCode_class e r hmatch a).trans
      ((congrArg (fun c => Quotient.mk r ⟨0, c⟩) hab).trans
        (twoBlockCode_class e r hmatch b).symm)

/-- An actual quotient-consistent reversed graph isomorphism determines the
entire two-block overlap, including its boundary circle class. -/
theorem twoBlock_overlap_unique_of_iso
    (ts : Fin 2 → Quantitative.DerivationTree) (e : FinalPeakIso ts)
    (p q : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (hps : ∀ b, Quotient.mk p.square ⟨1, e.square b⟩ = Quotient.mk p.square ⟨0, b⟩)
    (hpc : ∀ c, Quotient.mk p.circle ⟨1, e.circle c⟩ = Quotient.mk p.circle ⟨0, c⟩)
    (hqs : ∀ b, Quotient.mk q.square ⟨1, e.square b⟩ = Quotient.mk q.square ⟨0, b⟩)
    (hqc : ∀ c, Quotient.mk q.circle ⟨1, e.circle c⟩ = Quotient.mk q.circle ⟨0, c⟩) :
    p = q := by
  apply traceOverlapPattern_ext
  · apply Setoid.ext
    intro a b
    rw [twoBlockCode_kernel
        (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) e.square p.square (p.square_injective 0) hps a b,
      twoBlockCode_kernel
        (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.squares) e.square q.square (q.square_injective 0) hqs a b]
  · apply Setoid.ext
    intro a b
    rw [twoBlockCode_kernel
        (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) e.circle p.circle (p.circle_injective 0) hpc a b,
      twoBlockCode_kernel
        (α := fun i : Fin 2 => Fin (Cactus.encode (ts i)).toShape.circles) e.circle q.circle (q.circle_injective 0) hqc a b]

/-- At the genuine two-block base, no shorter pattern is needed: the actual
isomorphism selected by the peak theorem is itself an injective encoding. -/
theorem finalPeakIso_two_injective
    (ts : Fin 2 → Quantitative.DerivationTree) (d : ℕ) :
    Function.Injective (finalPeakIso (n := 0) ts d) := by
  intro p q h
  have hp := Classical.choose_spec (adjacent_F_R_reversed_iso ts d p.val p.property.1
    (finalPeakSource 0) (finalPeakTarget 0) rfl p.property.2.1 p.property.2.2)
  have hq := Classical.choose_spec (adjacent_F_R_reversed_iso ts d q.val q.property.1
    (finalPeakSource 0) (finalPeakTarget 0) rfl q.property.2.1 q.property.2.2)
  apply Subtype.ext
  apply twoBlock_overlap_unique_of_iso ts (finalPeakIso ts d p) p.val q.val hp.1 hp.2
  · intro b
    change Quotient.mk q.val.square
      ⟨finalPeakTarget 0, (finalPeakIso ts d p).square b⟩ =
        Quotient.mk q.val.square ⟨finalPeakSource 0, b⟩
    rw [h]
    exact hq.1 b
  · intro c
    change Quotient.mk q.val.circle
      ⟨finalPeakTarget 0, (finalPeakIso ts d p).circle c⟩ =
        Quotient.mk q.val.circle ⟨finalPeakSource 0, c⟩
    rw [h]
    exact hq.2 c

/-- The two-block overlap multiplicity costs only the actual graph
isomorphism count, with no factorial choice of a peak. -/
theorem finalPeakPattern_two_card_le
    (ts : Fin 2 → Quantitative.DerivationTree) (d : ℕ) :
    Nat.card (FinalPeakPattern (n := 0) ts d) ≤ Nat.card (FinalPeakIso ts) :=
  Nat.card_le_card_of_injective (finalPeakIso (n := 0) ts d)
    (finalPeakIso_two_injective ts d)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
