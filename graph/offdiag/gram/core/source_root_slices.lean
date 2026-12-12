import graph.offdiag.gram.original.singleton_mark_transport
import graph.offdiag.gram.core.source
import graph.offdiag.gram.core.path
import graph.offdiag.gram.canonical.clean_port_insert
import graph.offdiag.gram.pure.cycle_root_slices

/-!
# Source root slices

This module collects the following parts, each in its own section:

- `source_terminal_order`: The terminal source spine keeps its actual chronological cyclic order
- `path_raw_recovery`: Exact original raw-data recovery in a fixed literal insertion chart
- `source_root_slices`: Exact arbitrary-core cyclic source slicing
-/

/-! ## `source_terminal_order` -/

section

/-! # The terminal source spine keeps its actual chronological cyclic order

The composed original source embedding preserves cyclic order through
every recorded genuine interval and singleton chart. This is a statement
about original positions; it does not identify arbitrary histories with
independent sector fibers.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem GramCoreSourceNormalizationCode.terminalSourceEmbedding_cyclic_order {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) :
    GramCyclicOrderPreserving R.terminalSourceEmbedding := by
  induction R with
  | bare ell hell π i =>
    exact gramCyclicOrderPreserving_of_strictMono _ (fun _ _ h => h)
  | @leading k n hk a hn hn0 hq P child ih =>
    exact gramCyclicOrderPreserving_comp child.terminalSourceEmbedding
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) ih
      (gramLocalCyclicEdge_preserves_cyclic_order hk _ _)
  | @unit k n hk a hn hq P i π child ih =>
    have h := gramCyclicOrderPreserving_comp child.terminalSourceEmbedding
      (gramOriginalSingletonRetainedEdge hq i) ih
      (gramOriginalSingletonRetainedEdge_preserves_cyclic_order hq i)
    exact gramCyclicOrderPreserving_comp
      (child.terminalSourceEmbedding.trans (gramOriginalSingletonRetainedEdge hq i))
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) h
      (gramLocalCyclicEdge_preserves_cyclic_order hk _ _)
  | singleton hk i π child ih =>
    exact gramCyclicOrderPreserving_comp child.terminalSourceEmbedding
      (gramOriginalSingletonRetainedEdge hk i) ih
      (gramOriginalSingletonRetainedEdge_preserves_cyclic_order hk i)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_raw_recovery` -/

section

/-! # Exact original raw-data recovery in a fixed literal insertion chart

The two actual new edges determine the port permutation, and all retained
old original mates determine the old raw matching. Layout and endpoint-side
chart are fixed. No unrestricted structural-unit surjectivity is asserted.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramCorePathInsert_old_recover {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π σ : Equiv.Perm (Fin 2)) (P Q : GramRawPairing k)
    (h : gramCorePathInsert L s π P=gramCorePathInsert L s σ Q) : P=Q := by
  apply Wick.Pairing.ext
  intro x
  apply (gramCorePathOldSlot L).injective
  have hh := congrArg (fun R : GramRawPairing (k+2) => R.val (gramCorePathOldSlot L x)) h
  rw [gramCorePathInsert_old,gramCorePathInsert_old] at hh
  exact hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_root_slices` -/

section

/-! # Exact arbitrary-core cyclic source slicing

The source count is the literal number of outgoing original core ports.
No empty attachment or parity condition is imposed. The deficit multiplier
is retained inside the signed weight, and the double count includes
periodic original configurations without a free-action hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A cyclic-invariant weight may carry signed data in addition to the
actual finite-label Wick weight. -/
theorem gram_actual_cyclic_invariant_weight_root_count {k : ℕ} [NeZero k]
    (marks : GramMinimalConfiguration k → Finset (Fin k)) (hm : GramCyclicMarks marks)
    (w : GramMinimalConfiguration k → ℝ)
    (hw : ∀ (A : GramMinimalConfiguration k) (s : Fin k),w (gramMinimalRotate s A)=w A) :
    (∑ A : GramMinimalConfiguration k,(marks A).card*w A)=
      (k : ℝ)*∑ A : GramMinimalConfiguration k,
        if (0 : Fin k)∈marks A then w A else 0 := by
  have heach (s : Fin k) :
      (∑ A : GramMinimalConfiguration k,if s∈marks A then w A else 0)=
        ∑ A : GramMinimalConfiguration k,
          if (0 : Fin k)∈marks A then w A else 0 := by
    calc
      _=∑ A : GramMinimalConfiguration k,
          if (0 : Fin k)∈marks (gramMinimalRotate s A)
          then w (gramMinimalRotate s A) else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        rw [hw]
        simp only [←hm A s]
      _=_ := Equiv.sum_comp (gramMinimalRotate s)
        (fun A : GramMinimalConfiguration k => if (0 : Fin k)∈marks A then w A else 0)
  calc
    _=∑ A : GramMinimalConfiguration k,∑ s : Fin k,
        if s∈marks A then w A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [←Finset.sum_filter]
      simp
    _=∑ s : Fin k,∑ A : GramMinimalConfiguration k,
        if s∈marks A then w A else 0 := Finset.sum_comm
    _=∑ _s : Fin k,∑ A : GramMinimalConfiguration k,
        if (0 : Fin k)∈marks A then w A else 0 :=
      Finset.sum_congr rfl (fun s _ => heach s)
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def GramCoreSourceCardSlice {k : ℕ} (q : ℕ) (p : GramWickPattern k) : Prop :=
  (gramIntrinsicCoreSourcePorts p).card=q

theorem gramCoreSourceCardSlice_cyclic {k : ℕ} (q : ℕ)
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    GramCoreSourceCardSlice q (p.cyclicReindex e) ↔ GramCoreSourceCardSlice q p := by
  unfold GramCoreSourceCardSlice
  rw [gramIntrinsicCoreSourcePorts_cyclic_card p W e he]

noncomputable def gramCoreCardSliceSourceMarks {k : ℕ} (q : ℕ)
    (A : GramMinimalConfiguration k) : Finset (Fin k) :=
  if GramCoreSourceCardSlice q A.1 then gramIntrinsicCoreSourcePorts A.1 else ∅

theorem gramCoreCardSliceSourceMarks_cyclic {k : ℕ} [NeZero k] (q : ℕ) :
    GramCyclicMarks (gramCoreCardSliceSourceMarks (k := k) q) := by
  intro A s
  have hP : GramCoreSourceCardSlice q (gramMinimalRotate s A).1 ↔
      GramCoreSourceCardSlice q A.1 := by
    change GramCoreSourceCardSlice q (A.1.cyclicReindex (finCycle s)) ↔ _
    exact gramCoreSourceCardSlice_cyclic q A.1 A.2.val (finCycle s) (finCycle_nextIndex s)
  by_cases h : GramCoreSourceCardSlice q A.1
  · simp only [gramCoreCardSliceSourceMarks,ite_eq_left h,ite_eq_left (hP.mpr h)]
    exact gramIntrinsicCoreSourcePorts_rotate A s
  · simp only [gramCoreCardSliceSourceMarks,ite_eq_right h,ite_eq_right (fun h' => h (hP.mp h')),
      Finset.notMem_empty]

/-- Every signed function of the actual generated deficit is preserved
by the literal cyclic reindexing of the original mate configuration. -/
theorem gramMinimalRotate_deficit_colorWeight {k : ℕ} (Φ : ℤ → ℝ)
    (A : GramMinimalConfiguration k) (s : Fin k) (d m : ℕ) :
    Φ (gramDimensionDeficit (gramMinimalRotate s A).1)*
        gramMinimalColorWeight (gramMinimalRotate s A) d m=
      Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m := by
  rw [gramMinimalRotate_colorWeight]
  change Φ (gramDimensionDeficit (A.1.cyclicReindex (finCycle s)))*_= _
  rw [gramDimensionDeficit_cyclicReindex]

/-- Exact rooted/unrooted identity on each actual source-cardinality
slice, with an arbitrary signed deficit multiplier. -/
theorem gramCoreCardSlice_exact_root_count {k : ℕ} [NeZero k]
    (q d m : ℕ) (Φ : ℤ → ℝ) :
    (q : ℝ)*(∑ A : GramMinimalConfiguration k,
      if GramCoreSourceCardSlice q A.1 then
        Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0)=
      (k : ℝ)*(∑ A : GramMinimalConfiguration k,
        if GramCoreSourceCardSlice q A.1 ∧ (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1 then
          Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0) := by
  have h := gram_actual_cyclic_invariant_weight_root_count
    (gramCoreCardSliceSourceMarks (k := k) q) (gramCoreCardSliceSourceMarks_cyclic q)
    (fun A => Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m)
    (fun A s => gramMinimalRotate_deficit_colorWeight Φ A s d m)
  calc
    _=∑ A : GramMinimalConfiguration k,
        (gramCoreCardSliceSourceMarks q A).card*
          (Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : GramCoreSourceCardSlice q A.1
      · have hc : (gramIntrinsicCoreSourcePorts A.1).card=q := hA
        simp only [gramCoreCardSliceSourceMarks,ite_eq_left hA,hc]
      · simp only [gramCoreCardSliceSourceMarks,ite_eq_right hA,Finset.card_empty,
          Nat.cast_zero,zero_mul,mul_zero]
    _=_ := by
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : GramCoreSourceCardSlice q A.1 <;>
        simp [gramCoreCardSliceSourceMarks,hA]

/-- Division is only by the genuine positive original source count. -/
theorem gramCoreCardSlice_weight_eq_rooted {k : ℕ} [NeZero k]
    (q d m : ℕ) (hq : 0 < q) (Φ : ℤ → ℝ) :
    (∑ A : GramMinimalConfiguration k,
      if GramCoreSourceCardSlice q A.1 then
        Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0)=
      ((k : ℝ)/(q : ℝ))*(∑ A : GramMinimalConfiguration k,
        if GramCoreSourceCardSlice q A.1 ∧ (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1 then
          Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0) := by
  have hden : (q : ℝ)≠0 := by exact_mod_cast (by omega : q≠0)
  apply mul_left_cancel₀ hden
  calc
    _=(k : ℝ)*(∑ A : GramMinimalConfiguration k,
        if GramCoreSourceCardSlice q A.1 ∧ (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1 then
          Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0) :=
      gramCoreCardSlice_exact_root_count q d m Φ
    _=_ := by field_simp [hden]

end EllipsoidFitting.Graph.CompressedLiftGram

end
