import graph.peak.two_reconstruction

/-!
# Inserting a prescribed adjacent reversed-isomorphism peak

The public canonical codes define genuine equality partitions for every
shorter overlap and reversed graph isomorphism. Their kernels form an actual
trace overlap, whose inserted source is F and whose target is R. Restricting
the kernels to the prefix recovers the shorter overlap without a Gaussian
nonzero assumption. The actual deletion operation consequently recovers it
whenever the inserted Gaussian moment is nonzero.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private noncomputable def peakCircleAnchor {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape)) :
    Quotient q.circle :=
  Quotient.mk q.circle ⟨⟨0, hn⟩,
    (Cactus.encode (ts ((⟨0, hn⟩ : Fin n).castAdd 2))).toShape.left⟩

private theorem peakSourceCircleCode_left {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape)) :
    peakSourceCircleCode hn ts q (Cactus.encode (ts (finalPeakSource n))).toShape.left =
      Sum.inl (peakCircleAnchor hn ts q) := by
  unfold peakSourceCircleCode
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private theorem peakSourceCircleCode_nonleft {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (c : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles)
    (hc : c ≠ (Cactus.encode (ts (finalPeakSource n))).toShape.left) :
    peakSourceCircleCode hn ts q c = Sum.inr ⟨c, hc⟩ := by
  unfold peakSourceCircleCode
  split_ifs with h
  · exact (hc h).elim
  · rfl

private theorem peakSourceCircleCode_injective {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape)) :
    Function.Injective (peakSourceCircleCode hn ts q) := by
  intro a b h
  by_cases ha : a = (Cactus.encode (ts (finalPeakSource n))).toShape.left
  · by_cases hb : b = (Cactus.encode (ts (finalPeakSource n))).toShape.left
    · exact ha.trans hb.symm
    · subst a
      rw [peakSourceCircleCode_left, peakSourceCircleCode_nonleft hn ts q b hb] at h
      cases h
  · by_cases hb : b = (Cactus.encode (ts (finalPeakSource n))).toShape.left
    · subst b
      rw [peakSourceCircleCode_nonleft hn ts q a ha, peakSourceCircleCode_left] at h
      cases h
    · rw [peakSourceCircleCode_nonleft hn ts q a ha,
        peakSourceCircleCode_nonleft hn ts q b hb] at h
      exact congrArg Subtype.val (Sum.inr.inj h)

private theorem peakSquareCode_block_injective {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (i : Fin (n + 2)) :
    Function.Injective (fun b => peakSquareCode ts q e ⟨i, b⟩) := by
  refine Fin.addCases (m := n) (n := 2) (fun r => ?_) (fun r => ?_) i
  · intro b c h
    simp only [peakSquareCode_prefix, Sum.inl.injEq] at h
    exact q.square_injective r b c (Quotient.exact h)
  · fin_cases r
    · intro b c h
      change peakSquareCode ts q e ⟨finalPeakSource n, b⟩ =
        peakSquareCode ts q e ⟨finalPeakSource n, c⟩ at h
      simpa only [peakSquareCode_source, Sum.inr.injEq] using h
    · intro b c h
      change peakSquareCode ts q e ⟨finalPeakTarget n, b⟩ =
        peakSquareCode ts q e ⟨finalPeakTarget n, c⟩ at h
      apply e.square.symm.injective
      simpa only [peakSquareCode_target, Sum.inr.injEq] using h

private theorem peakCircleCode_block_injective {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (i : Fin (n + 2)) :
    Function.Injective (fun c => peakCircleCode hn ts q e ⟨i, c⟩) := by
  refine Fin.addCases (m := n) (n := 2) (fun r => ?_) (fun r => ?_) i
  · intro b c h
    simp only [peakCircleCode_prefix, Sum.inl.injEq] at h
    exact q.circle_injective r b c (Quotient.exact h)
  · fin_cases r
    · intro b c h
      change peakCircleCode hn ts q e ⟨finalPeakSource n, b⟩ =
        peakCircleCode hn ts q e ⟨finalPeakSource n, c⟩ at h
      apply peakSourceCircleCode_injective hn ts q
      simpa only [peakCircleCode_source] using h
    · intro b c h
      change peakCircleCode hn ts q e ⟨finalPeakTarget n, b⟩ =
        peakCircleCode hn ts q e ⟨finalPeakTarget n, c⟩ at h
      apply e.circle.symm.injective
      apply peakSourceCircleCode_injective hn ts q
      simpa only [peakCircleCode_target] using h

private theorem peakCircleCode_trace_boundary {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (i : Fin (n + 2)) :
    peakCircleCode hn ts q e ⟨i, (Cactus.encode (ts i)).toShape.right⟩ =
      peakCircleCode hn ts q e
        ⟨nextIndex i, (Cactus.encode (ts (nextIndex i))).toShape.left⟩ := by
  refine Fin.addCases (m := n) (n := 2) (fun r => ?_) (fun r => ?_) i
  · by_cases hinter : r.val + 1 < n
    · have heq : (nextIndex r).castAdd 2 = nextIndex (r.castAdd 2) := by
        apply Fin.ext
        change (r.val + 1) % n = (r.val + 1) % (n + 2)
        rw [Nat.mod_eq_of_lt hinter, Nat.mod_eq_of_lt (by omega)]
      have hocc := congrArg (fun t : Fin (n + 2) =>
        (⟨t, (Cactus.encode (ts t)).toShape.left⟩ :
          CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape))) heq
      rw [← hocc, peakCircleCode_prefix, peakCircleCode_prefix]
      exact congrArg Sum.inl (Quotient.sound (q.trace_boundary r))
    · have hlast : r.val + 1 = n := by have := r.isLt; omega
      have heq : nextIndex (r.castAdd 2) = finalPeakSource n := by
        apply Fin.ext
        change (r.val + 1) % (n + 2) = n
        rw [hlast, Nat.mod_eq_of_lt (by omega)]
      have hocc := congrArg (fun t : Fin (n + 2) =>
        (⟨t, (Cactus.encode (ts t)).toShape.left⟩ :
          CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape))) heq
      rw [hocc, peakCircleCode_prefix, peakCircleCode_source]
      rw [peakSourceCircleCode_left]
      apply congrArg Sum.inl
      have hzero : nextIndex r = (⟨0, hn⟩ : Fin n) := by
        apply Fin.ext
        change (r.val + 1) % n = 0
        rw [hlast, Nat.mod_self]
      have hoccq := congrArg (fun t : Fin n =>
        (⟨t, (Cactus.encode (ts (t.castAdd 2))).toShape.left⟩ :
          CircleOccurrence (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))) hzero
      exact (Quotient.sound (q.trace_boundary r)).trans
        (congrArg (Quotient.mk q.circle) hoccq)
  · fin_cases r
    · have heq : nextIndex (finalPeakSource n) = finalPeakTarget n := by
        apply Fin.ext
        change (n + 1) % (n + 2) = n + 1
        exact Nat.mod_eq_of_lt (by omega)
      have hocc := congrArg (fun t : Fin (n + 2) =>
        (⟨t, (Cactus.encode (ts t)).toShape.left⟩ :
          CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape))) heq
      change peakCircleCode hn ts q e
        ⟨finalPeakSource n, (Cactus.encode (ts (finalPeakSource n))).toShape.right⟩ =
          peakCircleCode hn ts q e ⟨nextIndex (finalPeakSource n),
            (Cactus.encode (ts (nextIndex (finalPeakSource n)))).toShape.left⟩
      rw [hocc, peakCircleCode_source, peakCircleCode_target]
      have he : e.circle.symm (Cactus.encode (ts (finalPeakTarget n))).toShape.left =
          (Cactus.encode (ts (finalPeakSource n))).toShape.right := by
        apply e.circle.injective
        exact (e.circle.apply_symm_apply _).trans e.right.symm
      rw [he]
    · have heq : nextIndex (finalPeakTarget n) = (⟨0, hn⟩ : Fin n).castAdd 2 := by
        apply Fin.ext
        change (n + 1 + 1) % (n + 2) = 0
        rw [show n + 1 + 1 = n + 2 by omega, Nat.mod_self]
      have hocc := congrArg (fun t : Fin (n + 2) =>
        (⟨t, (Cactus.encode (ts t)).toShape.left⟩ :
          CircleOccurrence (fun t => (Cactus.encode (ts t)).toShape))) heq
      change peakCircleCode hn ts q e
        ⟨finalPeakTarget n, (Cactus.encode (ts (finalPeakTarget n))).toShape.right⟩ =
          peakCircleCode hn ts q e ⟨nextIndex (finalPeakTarget n),
            (Cactus.encode (ts (nextIndex (finalPeakTarget n)))).toShape.left⟩
      rw [hocc, peakCircleCode_target, peakCircleCode_prefix]
      have he : e.circle.symm (Cactus.encode (ts (finalPeakTarget n))).toShape.right =
          (Cactus.encode (ts (finalPeakSource n))).toShape.left := by
        apply e.circle.injective
        exact (e.circle.apply_symm_apply _).trans e.left.symm
      rw [he]
      rw [peakSourceCircleCode_left]
      rfl

/-- Insert the prescribed complete reversed-isomorphism peak, without any
Gaussian nonzero or finite-label feasibility hypothesis. -/
noncomputable def TraceOverlapPattern.insertFinalPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) :
    TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape) where
  square := Setoid.ker (peakSquareCode ts q e)
  circle := Setoid.ker (peakCircleCode hn ts q e)
  square_injective i := peakSquareCode_block_injective ts q e i
  circle_injective i := peakCircleCode_block_injective hn ts q e i
  trace_boundary := peakCircleCode_trace_boundary hn ts q e

theorem firstAppearance_eq_of_minimal_occurrence
    {ι : Type*} [Fintype ι] {k : ℕ} (r : Setoid ι) (block : ι → Fin k) (a : ι)
    (hmin : ∀ b, Quotient.mk r b = Quotient.mk r a → block a ≤ block b) :
    firstAppearance r block (Quotient.mk r a) = block a := by
  classical
  apply le_antisymm (firstAppearance_le r block a)
  have hm := Finset.min'_mem (appearanceBlocks r block (Quotient.mk r a))
    (appearanceBlocks_nonempty r block (Quotient.mk r a))
  obtain ⟨_, b, hb, hba⟩ := Finset.mem_filter.mp hm
  have hle : (block a).val ≤ (block b).val := hmin b hba
  change (block a).val ≤ (firstAppearance r block (Quotient.mk r a)).val
  simpa only [hb, firstAppearance] using hle

/-- No retained block contains any newly inserted square class or newly
inserted nonleft source circle class. Thus the source is actually F. -/
theorem insertFinalPeak_first {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) :
    FirstBlockStep (q.insertFinalPeak hn ts e) (finalPeakSource n) := by
  constructor
  · intro b
    apply firstAppearance_eq_of_minimal_occurrence
    rintro ⟨i, c⟩ h
    have he := Quotient.exact h
    change peakSquareCode ts q e ⟨i, c⟩ =
      peakSquareCode ts q e ⟨finalPeakSource n, b⟩ at he
    clear h
    revert c
    refine Fin.addCases (m := n) (n := 2) (fun r c he => ?_) (fun r c he => ?_) i
    · simp only [peakSquareCode_prefix, peakSquareCode_source, Sum.inl_ne_inr] at he
    · change n ≤ n + r.val
      omega
  · intro b hb
    apply firstAppearance_eq_of_minimal_occurrence
    rintro ⟨i, c⟩ h
    have he := Quotient.exact h
    change peakCircleCode hn ts q e ⟨i, c⟩ =
      peakCircleCode hn ts q e ⟨finalPeakSource n, b⟩ at he
    clear h
    revert c
    refine Fin.addCases (m := n) (n := 2) (fun r c he => ?_) (fun r c he => ?_) i
    · simp only [peakCircleCode_prefix, peakCircleCode_source,
        peakSourceCircleCode_nonleft hn ts q b hb, Sum.inl_ne_inr] at he
    · change n ≤ n + r.val
      omega

/-- The inserted target is the last block, so all of its classes have their
last appearance there, independently of Gaussian nonzero conditions. -/
theorem insertFinalPeak_last {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) :
    LastBlockStep (q.insertFinalPeak hn ts e) (finalPeakTarget n) := by
  let p := q.insertFinalPeak hn ts e
  change LastBlockStep p (finalPeakTarget n)
  constructor
  · intro b
    apply le_antisymm
    · change (squareLast p ⟨finalPeakTarget n, b⟩).val ≤ n + 1
      have hh := (squareLast p ⟨finalPeakTarget n, b⟩).isLt
      omega
    · exact le_lastAppearance p.square Sigma.fst
        (⟨finalPeakTarget n, b⟩ : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape))
  · intro c _
    apply le_antisymm
    · change (circleLast p ⟨finalPeakTarget n, c⟩).val ≤ n + 1
      have hh := (circleLast p ⟨finalPeakTarget n, c⟩).isLt
      omega
    · exact le_lastAppearance p.circle Sigma.fst
        (⟨finalPeakTarget n, c⟩ : CircleOccurrence (fun i => (Cactus.encode (ts i)).toShape))

/-- Prefix equality partitions are recovered without any moment hypothesis. -/
theorem insertFinalPeak_square_prefix {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) :
    Setoid.comap (prefixSquareOccurrence (fun i => (Cactus.encode (ts i)).toShape))
      (q.insertFinalPeak hn ts e).square = q.square := by
  apply Setoid.ext
  intro a b
  change (peakSquareCode ts q e ⟨a.1.castAdd 2, a.2⟩ =
    peakSquareCode ts q e ⟨b.1.castAdd 2, b.2⟩) ↔ q.square.r a b
  simp only [peakSquareCode_prefix, Sum.inl.injEq, Quotient.eq]

/-- The corresponding unconditional circle-partition recovery. -/
theorem insertFinalPeak_circle_prefix {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) :
    Setoid.comap (prefixCircleOccurrence (fun i => (Cactus.encode (ts i)).toShape))
      (q.insertFinalPeak hn ts e).circle = q.circle := by
  apply Setoid.ext
  intro a b
  change (peakCircleCode hn ts q e ⟨a.1.castAdd 2, a.2⟩ =
    peakCircleCode hn ts q e ⟨b.1.castAdd 2, b.2⟩) ↔ q.circle.r a b
  simp only [peakCircleCode_prefix, Sum.inl.injEq, Quotient.eq]

/-- When the actual deletion's Gaussian hypothesis is available, deleting the
inserted peak returns exactly the prescribed shorter overlap. -/
theorem deleteFinalPeak_insertFinalPeak {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (h : overlapMoment d (q.insertFinalPeak hn ts e) ≠ 0) :
    (q.insertFinalPeak hn ts e).deleteFinalPeak ts d h
      (insertFinalPeak_first hn ts q e) (insertFinalPeak_last hn ts q e) = q := by
  apply traceOverlapPattern_ext
  · exact insertFinalPeak_square_prefix hn ts q e
  · exact insertFinalPeak_circle_prefix hn ts q e

end EllipsoidFitting.Graph.OriginalEstimatesProof
