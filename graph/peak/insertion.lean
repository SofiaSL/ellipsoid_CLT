import graph.peak.reconstruction_inverse
import graph.peak.deletion

/-!
# Insertion

This module collects the following parts, each in its own section:

- `insertion_moment`: Gaussian nonzero preservation under genuine peak insertion
- `insertion_equiv`: Completeness of actual peak reconstruction
-/

/-! ## `insertion_moment` -/

section

/-!
# Gaussian nonzero preservation under genuine peak insertion

The insertion's equality kernels give the retained coordinate products exactly.
A new source square sees only its two isomorphic Hermite factors. Their squared
norms are positive at positive dimension. This proves nonzero preservation
before invoking any deletion theorem that requires a nonzero inserted moment.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance peak_insertion_momentSquareFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance peak_insertion_momentCircleFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

private theorem insertion_coordinateBlockProduct {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (i : Fin k)
    (b : Fin (τ i).squares) (v : Fin (τ i).circles)
    (s : Quotient p.square) (c : Quotient p.circle)
    (hs : Quotient.mk p.square ⟨i, b⟩ = s) (hc : Quotient.mk p.circle ⟨i, v⟩ = c)
    (x : ℝ) :
    (∏ a : Fin (τ i).squares, ∏ w : Fin (τ i).circles,
      if Quotient.mk p.square ⟨i, a⟩ = s ∧ Quotient.mk p.circle ⟨i, w⟩ = c
      then (sampleHermite d ((τ i).index a w)).eval x else 1) =
      (sampleHermite d ((τ i).index b v)).eval x := by
  classical
  rw [Finset.prod_eq_single b]
  · rw [Finset.prod_eq_single v]
    · simp [hs, hc]
    · intro w _ hw
      have hne : Quotient.mk p.circle ⟨i, w⟩ ≠ c := by
        intro hh
        exact hw (p.circle_injective i w v (Quotient.exact (hh.trans hc.symm)))
      simp [hne]
    · simp
  · intro a _ ha
    have hne : Quotient.mk p.square ⟨i, a⟩ ≠ s := by
      intro hh
      exact ha (p.square_injective i a b (Quotient.exact (hh.trans hs.symm)))
    exact Finset.prod_eq_one (fun _ _ => by simp [hne])
  · simp

private theorem insert_square_match {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) :
    Quotient.mk (q.insertFinalPeak hn ts e).square ⟨finalPeakTarget n, e.square b⟩ =
      Quotient.mk (q.insertFinalPeak hn ts e).square ⟨finalPeakSource n, b⟩ := by
  let b' : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.squares := e.square b
  change Quotient.mk (q.insertFinalPeak hn ts e).square ⟨finalPeakTarget n, b'⟩ =
    Quotient.mk (q.insertFinalPeak hn ts e).square ⟨finalPeakSource n, b⟩
  apply Quotient.sound
  change peakSquareCode ts q e ⟨finalPeakTarget n, b'⟩ =
    peakSquareCode ts q e ⟨finalPeakSource n, b⟩
  rw [peakSquareCode_target, peakSquareCode_source]
  exact congrArg Sum.inr (e.square.symm_apply_apply b)

private theorem insert_circle_match {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (v : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles) :
    Quotient.mk (q.insertFinalPeak hn ts e).circle ⟨finalPeakTarget n, e.circle v⟩ =
      Quotient.mk (q.insertFinalPeak hn ts e).circle ⟨finalPeakSource n, v⟩ := by
  let v' : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.circles := e.circle v
  change Quotient.mk (q.insertFinalPeak hn ts e).circle ⟨finalPeakTarget n, v'⟩ =
    Quotient.mk (q.insertFinalPeak hn ts e).circle ⟨finalPeakSource n, v⟩
  apply Quotient.sound
  change peakCircleCode hn ts q e ⟨finalPeakTarget n, v'⟩ =
    peakCircleCode hn ts q e ⟨finalPeakSource n, v⟩
  rw [peakCircleCode_target, peakCircleCode_source]
  exact congrArg (peakSourceCircleCode hn ts q) (e.circle.symm_apply_apply v)

private theorem insert_square_exclusive {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares)
    (t : Fin (n + 2)) (a : Fin (Cactus.encode (ts t)).toShape.squares)
    (h : Quotient.mk (q.insertFinalPeak hn ts e).square ⟨t, a⟩ =
      Quotient.mk (q.insertFinalPeak hn ts e).square ⟨finalPeakSource n, b⟩) :
    t = finalPeakSource n ∨ t = finalPeakTarget n := by
  have hc := Quotient.exact h
  change peakSquareCode ts q e ⟨t, a⟩ =
    peakSquareCode ts q e ⟨finalPeakSource n, b⟩ at hc
  clear h
  revert a
  refine Fin.addCases (m := n) (n := 2) (fun r a hc => ?_) (fun r a hc => ?_) t
  · simp only [peakSquareCode_prefix, peakSquareCode_source, Sum.inl_ne_inr] at hc
  · fin_cases r
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The new source coordinates have their positive squared Hermite norms,
without assuming that the complete inserted moment is nonzero. -/
theorem overlapCoordinateMoment_insertFinalPeak_source {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares)
    (v : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles) :
    overlapCoordinateMoment d (q.insertFinalPeak hn ts e)
      (Quotient.mk _ ⟨finalPeakSource n, b⟩) (Quotient.mk _ ⟨finalPeakSource n, v⟩) =
      (((Cactus.encode (ts (finalPeakSource n))).toShape.index b v).factorial : ℝ) *
        (1 / (d : ℝ)) ^ (Cactus.encode (ts (finalPeakSource n))).toShape.index b v := by
  classical
  let p := q.insertFinalPeak hn ts e
  have hne : finalPeakSource n ≠ finalPeakTarget n := by
    intro hh
    have hv := congrArg Fin.val hh
    change n = n + 1 at hv
    omega
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (Cactus.encode (ts t)).toShape.squares,
        ∏ w : Fin (Cactus.encode (ts t)).toShape.circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨finalPeakSource n, b⟩ ∧
          Quotient.mk p.circle ⟨t, w⟩ = Quotient.mk p.circle ⟨finalPeakSource n, v⟩
        then (sampleHermite d ((Cactus.encode (ts t)).toShape.index a w)).eval x else 1) =
      (sampleHermite d ((Cactus.encode (ts (finalPeakSource n))).toShape.index b v)).eval x *
        (sampleHermite d ((Cactus.encode (ts (finalPeakSource n))).toShape.index b v)).eval x := by
    rw [Finset.prod_eq_mul_of_mem (finalPeakSource n) (finalPeakTarget n)
      (Finset.mem_univ _) (Finset.mem_univ _) hne]
    · rw [insertion_coordinateBlockProduct d p (finalPeakSource n) b v _ _ rfl rfl,
        insertion_coordinateBlockProduct d p (finalPeakTarget n) (e.square b) (e.circle v)
          _ _ (insert_square_match hn ts q e b) (insert_circle_match hn ts q e v)]
      have hidx : (Cactus.encode (ts (finalPeakTarget n))).toShape.index
          (e.square b) (e.circle v) =
          (Cactus.encode (ts (finalPeakSource n))).toShape.index b v := e.edge b v
      rw [hidx]
    · intro t _ hti
      apply Finset.prod_eq_one
      intro a _
      have hs : Quotient.mk p.square ⟨t, a⟩ ≠ Quotient.mk p.square ⟨finalPeakSource n, b⟩ := by
        intro ha
        exact (insert_square_exclusive hn ts q e b t a ha).elim hti.1 hti.2
      exact Finset.prod_eq_one (fun _ _ => ite_eq_right (fun hh => hs hh.1))
  calc
    _ = ∫ x : ℝ,
        (sampleHermite d ((Cactus.encode (ts (finalPeakSource n))).toShape.index b v)).eval x *
          (sampleHermite d ((Cactus.encode (ts (finalPeakSource n))).toShape.index b v)).eval x
        ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
      unfold overlapCoordinateMoment
      apply integral_congr_ae
      filter_upwards [] with x
      exact hprod x
    _ = _ := by
      simpa only [ite_true] using sampleHermite_orthogonal d
        (⟨(Cactus.encode (ts (finalPeakSource n))).toShape.index b v,
          by have := Cactus.encode_index_le_two (ts (finalPeakSource n)) b v; omega⟩ : Fin 3)
        (⟨(Cactus.encode (ts (finalPeakSource n))).toShape.index b v,
          by have := Cactus.encode_index_le_two (ts (finalPeakSource n)) b v; omega⟩ : Fin 3)

private theorem insert_source_coordinate_outside {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares)
    (c : Quotient (q.insertFinalPeak hn ts e).circle)
    (hc : c ∉ Set.range (fun v : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles =>
      Quotient.mk (q.insertFinalPeak hn ts e).circle ⟨finalPeakSource n, v⟩)) :
    overlapCoordinateMoment d (q.insertFinalPeak hn ts e)
      (Quotient.mk _ ⟨finalPeakSource n, b⟩) c = 1 := by
  classical
  let p := q.insertFinalPeak hn ts e
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (Cactus.encode (ts t)).toShape.squares,
        ∏ v : Fin (Cactus.encode (ts t)).toShape.circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨finalPeakSource n, b⟩ ∧
          Quotient.mk p.circle ⟨t, v⟩ = c
        then (sampleHermite d ((Cactus.encode (ts t)).toShape.index a v)).eval x else 1) = 1 := by
    apply Finset.prod_eq_one
    intro t _
    apply Finset.prod_eq_one
    intro a _
    apply Finset.prod_eq_one
    intro v _
    by_cases hs : Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨finalPeakSource n, b⟩
    · obtain ht | ht := insert_square_exclusive hn ts q e b t a hs
      · subst t
        have hce : Quotient.mk p.circle ⟨finalPeakSource n, v⟩ ≠ c :=
          fun he => hc ⟨v, he⟩
        exact ite_eq_right (fun hh => hce hh.2)
      · subst t
        have hce : Quotient.mk p.circle ⟨finalPeakTarget n, v⟩ ≠ c := by
          intro he
          refine hc ⟨e.circle.symm v, ?_⟩
          have hi := insert_circle_match hn ts q e (e.circle.symm v)
          exact hi.symm.trans ((congrArg
            (fun a => Quotient.mk p.circle ⟨finalPeakTarget n, a⟩)
            (e.circle.apply_symm_apply v)).trans he)
        exact ite_eq_right (fun hh => hce hh.2)
    · exact ite_eq_right (fun hh => hs hh.1)
  calc
    _ = ∫ _x : ℝ, (1 : ℝ) ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
      unfold overlapCoordinateMoment
      apply integral_congr_ae
      filter_upwards [] with x
      exact hprod x
    _ = _ := by simp

private theorem insert_source_coordinate_ne_zero {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts)
    (b : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares)
    (c : Quotient (q.insertFinalPeak hn ts e).circle) :
    overlapCoordinateMoment d (q.insertFinalPeak hn ts e)
      (Quotient.mk _ ⟨finalPeakSource n, b⟩) c ≠ 0 := by
  classical
  by_cases hc : c ∈ Set.range (fun v : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.circles =>
      Quotient.mk (q.insertFinalPeak hn ts e).circle ⟨finalPeakSource n, v⟩)
  · obtain ⟨v, rfl⟩ := hc
    rw [overlapCoordinateMoment_insertFinalPeak_source]
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hfac : 0 < (((Cactus.encode (ts (finalPeakSource n))).toShape.index b v).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos ((Cactus.encode (ts (finalPeakSource n))).toShape.index b v)
    exact ne_of_gt (mul_pos hfac (pow_pos (one_div_pos.mpr hd') _))
  · rw [insert_source_coordinate_outside hn ts d q e b c hc]
    exact one_ne_zero

private theorem insert_prefix_square_ne_source {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (r : Fin n)
    (b : Fin (Cactus.encode (ts (r.castAdd 2))).toShape.squares)
    (a : Fin (Cactus.encode (ts (finalPeakSource n))).toShape.squares) :
    Quotient.mk (q.insertFinalPeak hn ts e).square ⟨finalPeakSource n, a⟩ ≠
      Quotient.mk (q.insertFinalPeak hn ts e).square ⟨r.castAdd 2, b⟩ := by
  intro h
  have hc := Quotient.exact h
  change peakSquareCode ts q e ⟨finalPeakSource n, a⟩ =
    peakSquareCode ts q e ⟨r.castAdd 2, b⟩ at hc
  simp only [peakSquareCode_source, peakSquareCode_prefix, Sum.inr_ne_inl] at hc

private theorem insert_prefix_square_ne_target {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (r : Fin n)
    (b : Fin (Cactus.encode (ts (r.castAdd 2))).toShape.squares)
    (a : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.squares) :
    Quotient.mk (q.insertFinalPeak hn ts e).square ⟨finalPeakTarget n, a⟩ ≠
      Quotient.mk (q.insertFinalPeak hn ts e).square ⟨r.castAdd 2, b⟩ := by
  intro h
  have hc := Quotient.exact h
  change peakSquareCode ts q e ⟨finalPeakTarget n, a⟩ =
    peakSquareCode ts q e ⟨r.castAdd 2, b⟩ at hc
  simp only [peakSquareCode_target, peakSquareCode_prefix, Sum.inr_ne_inl] at hc

/-- Retained coordinates have unchanged Gaussian integrals, proved directly
from insertion's equality kernels rather than from a deletion hypothesis. -/
theorem overlapCoordinateMoment_insertFinalPeak_prefix {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (r t : Fin n)
    (b : Fin (Cactus.encode (ts (r.castAdd 2))).toShape.squares)
    (v : Fin (Cactus.encode (ts (t.castAdd 2))).toShape.circles) :
    overlapCoordinateMoment d (q.insertFinalPeak hn ts e)
      (Quotient.mk _ ⟨r.castAdd 2, b⟩) (Quotient.mk _ ⟨t.castAdd 2, v⟩) =
      overlapCoordinateMoment d q (Quotient.mk _ ⟨r, b⟩) (Quotient.mk _ ⟨t, v⟩) := by
  classical
  let p := q.insertFinalPeak hn ts e
  unfold overlapCoordinateMoment
  apply integral_congr_ae
  filter_upwards [] with x
  let F (i : Fin (n + 2)) : ℝ :=
    ∏ a : Fin (Cactus.encode (ts i)).toShape.squares,
      ∏ w : Fin (Cactus.encode (ts i)).toShape.circles,
        if Quotient.mk p.square ⟨i, a⟩ = Quotient.mk p.square ⟨r.castAdd 2, b⟩ ∧
          Quotient.mk p.circle ⟨i, w⟩ = Quotient.mk p.circle ⟨t.castAdd 2, v⟩
        then (sampleHermite d ((Cactus.encode (ts i)).toShape.index a w)).eval x else 1
  have hsource : F (finalPeakSource n) = 1 := by
    apply Finset.prod_eq_one
    intro a _
    exact Finset.prod_eq_one (fun _ _ => ite_eq_right (fun hh =>
      insert_prefix_square_ne_source hn ts q e r b a hh.1))
  have htarget : F (finalPeakTarget n) = 1 := by
    apply Finset.prod_eq_one
    intro a _
    exact Finset.prod_eq_one (fun _ _ => ite_eq_right (fun hh =>
      insert_prefix_square_ne_target hn ts q e r b a hh.1))
  change (∏ i, F i) = _
  rw [Fin.prod_univ_add, Fin.prod_univ_two]
  change (∏ i : Fin n, F (i.castAdd 2)) *
    (F (finalPeakSource n) * F (finalPeakTarget n)) = _
  rw [hsource, htarget, one_mul, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro w _
  have hs : (Quotient.mk p.square ⟨i.castAdd 2, a⟩ =
      Quotient.mk p.square ⟨r.castAdd 2, b⟩) ↔
      Quotient.mk q.square ⟨i, a⟩ = Quotient.mk q.square ⟨r, b⟩ := by
    rw [Quotient.eq]
    change (peakSquareCode ts q e ⟨i.castAdd 2, a⟩ =
      peakSquareCode ts q e ⟨r.castAdd 2, b⟩) ↔ _
    simp only [peakSquareCode_prefix, Sum.inl.injEq, Quotient.eq]
  have hc : (Quotient.mk p.circle ⟨i.castAdd 2, w⟩ =
      Quotient.mk p.circle ⟨t.castAdd 2, v⟩) ↔
      Quotient.mk q.circle ⟨i, w⟩ = Quotient.mk q.circle ⟨t, v⟩ := by
    rw [Quotient.eq]
    change (peakCircleCode hn ts q e ⟨i.castAdd 2, w⟩ =
      peakCircleCode hn ts q e ⟨t.castAdd 2, v⟩) ↔ _
    simp only [peakCircleCode_prefix, Sum.inl.injEq, Quotient.eq]
  simp only [hs, hc]

private theorem insert_prefix_coordinate_outside {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (r : Fin n)
    (b : Fin (Cactus.encode (ts (r.castAdd 2))).toShape.squares)
    (c : Quotient (q.insertFinalPeak hn ts e).circle)
    (hc : c ∉ Set.range (fun a : CircleOccurrence
        (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape) =>
      Quotient.mk (q.insertFinalPeak hn ts e).circle ⟨a.1.castAdd 2, a.2⟩)) :
    overlapCoordinateMoment d (q.insertFinalPeak hn ts e)
      (Quotient.mk _ ⟨r.castAdd 2, b⟩) c = 1 := by
  classical
  let p := q.insertFinalPeak hn ts e
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (Cactus.encode (ts t)).toShape.squares,
        ∏ v : Fin (Cactus.encode (ts t)).toShape.circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨r.castAdd 2, b⟩ ∧
          Quotient.mk p.circle ⟨t, v⟩ = c
        then (sampleHermite d ((Cactus.encode (ts t)).toShape.index a v)).eval x else 1) = 1 := by
    apply Finset.prod_eq_one
    intro t ht
    apply Finset.prod_eq_one
    intro a ha
    apply Finset.prod_eq_one
    intro v hv
    clear ht ha hv
    revert a v
    refine Fin.addCases (m := n) (n := 2) (fun i a v => ?_) (fun i a v => ?_) t
    · exact ite_eq_right (fun hh => hc ⟨⟨i, v⟩, hh.2⟩)
    · fin_cases i
      · exact ite_eq_right (fun hh => insert_prefix_square_ne_source hn ts q e r b a hh.1)
      · exact ite_eq_right (fun hh => insert_prefix_square_ne_target hn ts q e r b a hh.1)
  calc
    _ = ∫ _x : ℝ, (1 : ℝ) ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
      unfold overlapCoordinateMoment
      apply integral_congr_ae
      filter_upwards [] with x
      exact hprod x
    _ = _ := by simp

/-- A genuine prescribed peak insertion preserves nonzero Gaussian overlap at
positive dimension. The proof uses only direct coordinate products and the
shorter moment's nonzero condition. -/
theorem overlapMoment_insertFinalPeak_ne_zero {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (hq : overlapMoment d q ≠ 0) :
    overlapMoment d (q.insertFinalPeak hn ts e) ≠ 0 := by
  classical
  let p := q.insertFinalPeak hn ts e
  unfold overlapMoment
  apply Finset.prod_ne_zero_iff.mpr
  intro s hs
  apply Finset.prod_ne_zero_iff.mpr
  intro c hc
  clear hs hc
  change overlapCoordinateMoment d p s c ≠ 0
  induction s using Quotient.inductionOn with
  | h a =>
    obtain ⟨i, b⟩ := a
    revert b
    refine Fin.addCases (m := n) (n := 2) (fun r b => ?_) (fun r b => ?_) i
    · by_cases hc : c ∈ Set.range (fun a : CircleOccurrence
          (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape) =>
        Quotient.mk p.circle ⟨a.1.castAdd 2, a.2⟩)
      · obtain ⟨⟨t, v⟩, rfl⟩ := hc
        rw [overlapCoordinateMoment_insertFinalPeak_prefix]
        exact overlapCoordinateMoment_ne_zero q hq (Quotient.mk _ ⟨r, b⟩) (Quotient.mk _ ⟨t, v⟩)
      · rw [insert_prefix_coordinate_outside hn ts d q e r b c hc]
        exact one_ne_zero
    · fin_cases r
      · change overlapCoordinateMoment d p (Quotient.mk p.square ⟨finalPeakSource n, b⟩) c ≠ 0
        exact insert_source_coordinate_ne_zero hn ts hd q e b c
      · change overlapCoordinateMoment d p (Quotient.mk p.square ⟨finalPeakTarget n, b⟩) c ≠ 0
        have hs := insert_square_match hn ts q e (e.square.symm b)
        have hs' : Quotient.mk p.square ⟨finalPeakTarget n, b⟩ =
            Quotient.mk p.square ⟨finalPeakSource n, e.square.symm b⟩ :=
          (congrArg (fun a => Quotient.mk p.square ⟨finalPeakTarget n, a⟩)
            (e.square.apply_symm_apply b)).symm.trans hs
        rw [hs']
        exact insert_source_coordinate_ne_zero hn ts hd q e (e.square.symm b) c

/-- After the direct nonzero proof, the existing deletion factorization gives
the exact insertion recurrence without circular hypotheses. -/
theorem overlapMoment_insertFinalPeak_factorization {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (hq : overlapMoment d q ≠ 0) :
    overlapMoment d (q.insertFinalPeak hn ts e) = overlapMoment d q *
      (Cactus.encode (ts (finalPeakSource n))).toShape.hermiteNorm d := by
  have hp := overlapMoment_insertFinalPeak_ne_zero hn ts hd q e hq
  have hfact := overlapMoment_deleteFinalPeak_factorization ts d
    (q.insertFinalPeak hn ts e) hp (insertFinalPeak_first hn ts q e) (insertFinalPeak_last hn ts q e)
  rw [deleteFinalPeak_insertFinalPeak hn ts d q e hp] at hfact
  exact hfact

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `insertion_equiv` -/

section

/-!
# Completeness of actual peak reconstruction

At positive dimension, inserting a nonzero shorter overlap and a prescribed
reversed graph isomorphism gives a genuine final peak. The chosen local iso
recovers the prescribed one by within-block quotient injectivity. Thus actual
peak reconstruction is a bijection, with no assumed decoder certificate.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

abbrev NonzeroTraceOverlap {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (d : ℕ) :=
  {p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape) // overlapMoment d p ≠ 0}

noncomputable def insertedFinalPeakPattern {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (hq : overlapMoment d q ≠ 0) : FinalPeakPattern ts d :=
  ⟨q.insertFinalPeak hn ts e, overlapMoment_insertFinalPeak_ne_zero hn ts hd q e hq,
    insertFinalPeak_first hn ts q e, insertFinalPeak_last hn ts q e⟩

/-- The actual iso chosen from the inserted peak is the prescribed iso. -/
theorem finalPeakIso_insertedFinalPeakPattern {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (hq : overlapMoment d q ≠ 0) :
    finalPeakIso ts d (insertedFinalPeakPattern hn ts hd q e hq) = e := by
  let p := insertedFinalPeakPattern hn ts hd q e hq
  let f := finalPeakIso ts d p
  have hf := Classical.choose_spec (adjacent_F_R_reversed_iso ts d p.val p.property.1
    (finalPeakSource n) (finalPeakTarget n) rfl p.property.2.1 p.property.2.2)
  change (∀ b, Quotient.mk p.val.square ⟨finalPeakTarget n, f.square b⟩ =
      Quotient.mk p.val.square ⟨finalPeakSource n, b⟩) ∧
    (∀ v, Quotient.mk p.val.circle ⟨finalPeakTarget n, f.circle v⟩ =
      Quotient.mk p.val.circle ⟨finalPeakSource n, v⟩) at hf
  apply BipartiteShape.Iso.ext f e
  · apply Equiv.ext
    intro b
    have he : Quotient.mk p.val.square ⟨finalPeakTarget n, e.square b⟩ =
        Quotient.mk p.val.square ⟨finalPeakSource n, b⟩ := by
      let b' : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.squares := e.square b
      change Quotient.mk p.val.square ⟨finalPeakTarget n, b'⟩ =
        Quotient.mk p.val.square ⟨finalPeakSource n, b⟩
      apply Quotient.sound
      change peakSquareCode ts q e ⟨finalPeakTarget n, b'⟩ =
        peakSquareCode ts q e ⟨finalPeakSource n, b⟩
      rw [peakSquareCode_target, peakSquareCode_source]
      exact congrArg Sum.inr (e.square.symm_apply_apply b)
    exact p.val.square_injective (finalPeakTarget n) _ _
      (Quotient.exact ((hf.1 b).trans he.symm))
  · apply Equiv.ext
    intro v
    have he : Quotient.mk p.val.circle ⟨finalPeakTarget n, e.circle v⟩ =
        Quotient.mk p.val.circle ⟨finalPeakSource n, v⟩ := by
      let v' : Fin (Cactus.encode (ts (finalPeakTarget n))).toShape.circles := e.circle v
      change Quotient.mk p.val.circle ⟨finalPeakTarget n, v'⟩ =
        Quotient.mk p.val.circle ⟨finalPeakSource n, v⟩
      apply Quotient.sound
      change peakCircleCode hn ts q e ⟨finalPeakTarget n, v'⟩ =
        peakCircleCode hn ts q e ⟨finalPeakSource n, v⟩
      rw [peakCircleCode_target, peakCircleCode_source]
      exact congrArg (peakSourceCircleCode hn ts q) (e.circle.symm_apply_apply v)
    exact p.val.circle_injective (finalPeakTarget n) _ _
      (Quotient.exact ((hf.2 v).trans he.symm))

/-- Encoding after genuine insertion recovers both prescribed pieces. -/
theorem finalPeakEncoding_insertedFinalPeakPattern {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d)
    (q : TraceOverlapPattern (fun i : Fin n => (Cactus.encode (ts (i.castAdd 2))).toShape))
    (e : FinalPeakIso ts) (hq : overlapMoment d q ≠ 0) :
    finalPeakEncoding ts d (insertedFinalPeakPattern hn ts hd q e hq) = (q, e) := by
  apply Prod.ext
  · exact deleteFinalPeak_insertFinalPeak hn ts d q e
      (overlapMoment_insertFinalPeak_ne_zero hn ts hd q e hq)
  · exact finalPeakIso_insertedFinalPeakPattern hn ts hd q e hq

/-- The complete reconstruction map records an actually nonzero shorter
pattern, so its codomain is precisely the domain of genuine insertion. -/
noncomputable def finalPeakNonzeroEncoding {n : ℕ}
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) (p : FinalPeakPattern ts d) :
    NonzeroTraceOverlap (fun i : Fin n => ts (i.castAdd 2)) d × FinalPeakIso ts :=
  (⟨p.val.deleteFinalPeak ts d p.property.1 p.property.2.1 p.property.2.2,
    overlapMoment_deleteFinalPeak_ne_zero ts d p.val p.property.1 p.property.2.1 p.property.2.2⟩,
    finalPeakIso ts d p)

theorem finalPeakNonzeroEncoding_injective {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) (d : ℕ) :
    Function.Injective (finalPeakNonzeroEncoding ts d) := by
  intro p q hpq
  apply finalPeakEncoding_injective hn ts d
  apply Prod.ext
  · exact congrArg (fun z : NonzeroTraceOverlap (fun i : Fin n => ts (i.castAdd 2)) d ×
        FinalPeakIso ts => z.1.val) hpq
  · exact congrArg (fun z : NonzeroTraceOverlap (fun i : Fin n => ts (i.castAdd 2)) d ×
        FinalPeakIso ts => z.2) hpq

theorem finalPeakNonzeroEncoding_surjective {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d) :
    Function.Surjective (finalPeakNonzeroEncoding ts d) := by
  rintro ⟨q, e⟩
  refine ⟨insertedFinalPeakPattern hn ts hd q.val e q.property, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    exact deleteFinalPeak_insertFinalPeak hn ts d q.val e
      (overlapMoment_insertFinalPeak_ne_zero hn ts hd q.val e q.property)
  · exact finalPeakIso_insertedFinalPeakPattern hn ts hd q.val e q.property

/-- A genuine bijection, obtained from explicit insertion and checked
reconstruction, between all actual final peaks and their two pieces. -/
noncomputable def finalPeakNonzeroEquiv {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d) :
    FinalPeakPattern ts d ≃
      NonzeroTraceOverlap (fun i : Fin n => ts (i.castAdd 2)) d × FinalPeakIso ts :=
  Equiv.ofBijective (finalPeakNonzeroEncoding ts d)
    ⟨finalPeakNonzeroEncoding_injective hn ts d, finalPeakNonzeroEncoding_surjective hn ts hd⟩

theorem finalPeakPattern_card_eq {n : ℕ} (hn : 0 < n)
    (ts : Fin (n + 2) → Quantitative.DerivationTree) {d : ℕ} (hd : 0 < d) :
    Nat.card (FinalPeakPattern ts d) =
      Nat.card (NonzeroTraceOverlap (fun i : Fin n => ts (i.castAdd 2)) d) *
        Nat.card (FinalPeakIso ts) := by
  simpa only [Nat.card_prod] using Nat.card_congr (finalPeakNonzeroEquiv hn ts hd)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
