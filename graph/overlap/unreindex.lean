import graph.trace.overlap
import graph.exact_covariance
import graph.overlap.rough_count

/-!
# Unreindex

This module collects the following parts, each in its own section:

- `two_base`: The genuine two-block base of overlap-weight deletion
- `unreindex`: Inverting actual trace-pattern reindexing
-/

/-! ## `two_base` -/

section

/-!
# The genuine two-block base of overlap-weight deletion

A two-block closed trace is the covariance kernel times its root-label factor
`d`. This base retains that root. Deleting the last pair into the raw empty
`TraceOverlapPattern` would instead lose the root factor, because the empty
pattern has no circle occurrences.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

/-- Exact two-block overlap sum. The symmetry hypothesis converts the trace
product to the entrywise covariance convention. -/
theorem sum_overlapWeight_two_eq_covarianceKernel {d m : ℕ}
    (τ : Fin 2 → BipartiteShape)
    (hsym : ∀ v : Fin m → Fin d → ℝ, ((τ 1).matrix v).IsSymm)
    (hd : 0 < d) :
    (∑ p : TraceOverlapPattern τ, overlapWeight d m p) =
      (d : ℝ) * covarianceKernel (τ 0) (τ 1) d m := by
  have htrace (v : Fin m → Fin d → ℝ) :
      (List.ofFn (fun i => (τ i).matrix v)).prod.trace =
        ∑ i : Fin d, ∑ j : Fin d, (τ 0).matrix v i j * (τ 1).matrix v i j := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hfin : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := by decide
    rw [hfin, (hsym v).apply j i]
  have hint (i j : Fin d) : Integrable
      (fun v : Fin m → Fin d → ℝ => (τ 0).matrix v i j * (τ 1).matrix v i j)
      (gaussianSample d m) :=
    (((τ 0).matrix_isPolyFn i j).mul ((τ 1).matrix_isPolyFn i j)).integrable
  calc
    (∑ p : TraceOverlapPattern τ, overlapWeight d m p) =
        ∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun i => (τ i).matrix v)).prod.trace ∂gaussianSample d m :=
      (integral_matrixProduct_trace_overlap τ (by decide)).symm
    _ = ∫ v : Fin m → Fin d → ℝ,
        ∑ i : Fin d, ∑ j : Fin d,
          (τ 0).matrix v i j * (τ 1).matrix v i j ∂gaussianSample d m := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall htrace
    _ = ∑ i : Fin d, ∑ j : Fin d,
        ∫ v : Fin m → Fin d → ℝ,
          (τ 0).matrix v i j * (τ 1).matrix v i j ∂gaussianSample d m := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum _ (fun j _ => hint i j)
      · intro i _
        exact integrable_finsetSum _ (fun j _ => hint i j)
    _ = (d : ℝ) * covarianceKernel (τ 0) (τ 1) d m := by
      unfold covarianceKernel
      exact (mul_div_cancel₀ _ (show (d : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hd)).symm

/-- The complete actual two-cactus overlap sum is paid by one leading
covariance, including its root-circle label. -/
theorem sum_overlapWeight_two_encoded_le {d m : ℕ}
    (ts : Fin 2 → DerivationTree) (hd : 0 < d) {γ : ℝ}
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2) :
    (∑ p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape),
      overlapWeight d m p) ≤
      (d : ℝ) * Cactus.leadingCovariance γ (ts 0) (ts 1) := by
  have hsum := sum_overlapWeight_two_eq_covarianceKernel (d := d) (m := m)
    (fun i : Fin 2 => (Cactus.encode (ts i)).toShape)
    (fun v => Cactus.encode_matrix_isSymm (ts 1) v) hd
  calc
    _ = (d : ℝ) * covarianceKernel
        (Cactus.encode (ts 0)).toShape (Cactus.encode (ts 1)).toShape d m := hsum
    _ ≤ (d : ℝ) * Cactus.leadingCovariance γ (ts 0) (ts 1) :=
      mul_le_mul_of_nonneg_left
        (Cactus.covarianceKernel_encode_le_aspect (ts 0) (ts 1) d m hd hratio)
        (Nat.cast_nonneg _)

/-- Any selected family of actual two-block patterns, including the ideal
matched-peak patterns, satisfies the same base bound by Wick positivity. -/
theorem sum_overlapWeight_two_encoded_finset_le {d m : ℕ}
    (ts : Fin 2 → DerivationTree)
    (S : Finset (TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)))
    (hd : 0 < d) {γ : ℝ} (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2) :
    (∑ p ∈ S, overlapWeight d m p) ≤
      (d : ℝ) * Cactus.leadingCovariance γ (ts 0) (ts 1) := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun p _ _ => overlapWeight_nonneg d m p)).trans
  exact sum_overlapWeight_two_encoded_le ts hd hratio

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `unreindex` -/

section

/-!
# Inverting actual trace-pattern reindexing

Pullback along the inverse occurrence equivalence gives an actual inverse of
cyclic reindexing. Block and trace constraints are proved using surjectivity,
so no vertex cast is assumed to preserve them. Equality transport for tree
families isolates the single survivor-family equality used by peak insertion.
-/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Undo block reindexing by the inverse occurrence equivalences. -/
noncomputable def TraceOverlapPattern.unreindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i))
    (p : TraceOverlapPattern (fun i => τ (e i))) : TraceOverlapPattern τ where
  square := Setoid.comap (reindexSquareOccurrence τ e).symm p.square
  circle := Setoid.comap (reindexCircleOccurrence τ e).symm p.circle
  square_injective i b c h := by
    obtain ⟨j, rfl⟩ := e.surjective i
    let E := reindexSquareOccurrence τ e
    have hb : E.symm ⟨e j, b⟩ = ⟨j, b⟩ := E.symm_apply_apply ⟨j, b⟩
    have hc : E.symm ⟨e j, c⟩ = ⟨j, c⟩ := E.symm_apply_apply ⟨j, c⟩
    change p.square.r (E.symm ⟨e j, b⟩) (E.symm ⟨e j, c⟩) at h
    rw [hb, hc] at h
    exact p.square_injective j b c h
  circle_injective i b c h := by
    obtain ⟨j, rfl⟩ := e.surjective i
    let E := reindexCircleOccurrence τ e
    have hb : E.symm ⟨e j, b⟩ = ⟨j, b⟩ := E.symm_apply_apply ⟨j, b⟩
    have hc : E.symm ⟨e j, c⟩ = ⟨j, c⟩ := E.symm_apply_apply ⟨j, c⟩
    change p.circle.r (E.symm ⟨e j, b⟩) (E.symm ⟨e j, c⟩) at h
    rw [hb, hc] at h
    exact p.circle_injective j b c h
  trace_boundary i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    let E := reindexCircleOccurrence τ e
    have hb : E.symm ⟨e j, (τ (e j)).right⟩ = ⟨j, (τ (e j)).right⟩ :=
      E.symm_apply_apply ⟨j, (τ (e j)).right⟩
    have hc : E.symm ⟨nextIndex (e j), (τ (nextIndex (e j))).left⟩ =
        ⟨nextIndex j, (τ (e (nextIndex j))).left⟩ := by
      have hocc := congrArg (fun t : Fin k =>
        (⟨t, (τ t).left⟩ : CircleOccurrence τ)) (he j)
      rw [← hocc]
      exact E.symm_apply_apply ⟨nextIndex j, (τ (e (nextIndex j))).left⟩
    change p.circle.r (E.symm ⟨e j, (τ (e j)).right⟩)
      (E.symm ⟨nextIndex (e j), (τ (nextIndex (e j))).left⟩)
    rw [hb, hc]
    exact p.trace_boundary j

/-- Reindexing the inverse pullback recovers the given pattern exactly. -/
theorem TraceOverlapPattern.reindex_unreindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i))
    (p : TraceOverlapPattern (fun i => τ (e i))) :
    (TraceOverlapPattern.unreindex e he p).reindex e he = p := by
  apply traceOverlapPattern_ext
  · apply Setoid.ext
    intro a b
    let E := reindexSquareOccurrence τ e
    change p.square.r (E.symm (E a)) (E.symm (E b)) ↔ p.square.r a b
    rw [E.symm_apply_apply, E.symm_apply_apply]
  · apply Setoid.ext
    intro a b
    let E := reindexCircleOccurrence τ e
    change p.circle.r (E.symm (E a)) (E.symm (E b)) ↔ p.circle.r a b
    rw [E.symm_apply_apply, E.symm_apply_apply]

/-- Inverse pullback also recovers the original unpermuted pattern. -/
theorem TraceOverlapPattern.unreindex_reindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (e : Equiv.Perm (Fin k))
    (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    TraceOverlapPattern.unreindex e he (p.reindex e he) = p := by
  apply traceOverlapPattern_ext
  · apply Setoid.ext
    intro a b
    let E := reindexSquareOccurrence τ e
    change p.square.r (E (E.symm a)) (E (E.symm b)) ↔ p.square.r a b
    rw [E.apply_symm_apply, E.apply_symm_apply]
  · apply Setoid.ext
    intro a b
    let E := reindexCircleOccurrence τ e
    change p.circle.r (E (E.symm a)) (E (E.symm b)) ↔ p.circle.r a b
    rw [E.apply_symm_apply, E.apply_symm_apply]

theorem overlapMoment_unreindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i))
    (p : TraceOverlapPattern (fun i => τ (e i))) :
    overlapMoment d (TraceOverlapPattern.unreindex e he p) = overlapMoment d p := by
  have h := overlapMoment_reindex d (TraceOverlapPattern.unreindex e he p) e he
  rw [TraceOverlapPattern.reindex_unreindex] at h
  exact h.symm

theorem overlapWeight_unreindex {k : ℕ} {τ : Fin k → BipartiteShape}
    (d m : ℕ) (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i))
    (p : TraceOverlapPattern (fun i => τ (e i))) :
    overlapWeight d m (TraceOverlapPattern.unreindex e he p) = overlapWeight d m p := by
  have h := overlapWeight_reindex d m (TraceOverlapPattern.unreindex e he p) e he
  rw [TraceOverlapPattern.reindex_unreindex] at h
  exact h.symm

theorem dimensionDeficit_unreindex {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i))
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts (e i))).toShape)) :
    dimensionDeficit ts (TraceOverlapPattern.unreindex e he p) =
      dimensionDeficit (fun i => ts (e i)) p := by
  have h := dimensionDeficit_reindex ts (TraceOverlapPattern.unreindex e he p) e he
  rw [TraceOverlapPattern.reindex_unreindex] at h
  exact h.symm

/-- Transport a pattern across equality of its full tree family. -/
noncomputable def TraceOverlapPattern.transportTrees {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree}
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (h : ts = us) :
    TraceOverlapPattern (fun i => (Cactus.encode (us i)).toShape) := h ▸ p

theorem TraceOverlapPattern.transportTrees_heq {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree}
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (h : ts = us) :
    HEq (p.transportTrees h) p := by cases h; rfl

theorem overlapMoment_transportTrees {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree} (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (h : ts = us) :
    overlapMoment d (p.transportTrees h) = overlapMoment d p := by cases h; rfl

theorem dimensionDeficit_transportTrees {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree}
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) (h : ts = us) :
    dimensionDeficit us (p.transportTrees h) = dimensionDeficit ts p := by cases h; rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
