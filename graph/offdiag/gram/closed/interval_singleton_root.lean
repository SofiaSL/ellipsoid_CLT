import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.glued.sample
import graph.offdiag.gram.glued.coordinate_supports
import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Interval singleton root

This module collects the following parts, each in its own section:

- `interval_exterior_minimal`: A literal exterior of a generated closed word is generated
- `interval_singleton_root`: An actual closed-interval root of endpoint degree at most two is singleton
-/

/-! ## `interval_exterior_minimal` -/

section

/-! # A literal exterior of a generated closed word is generated

Both exterior kernels are recovered from the original colored matching.
The injective exterior quotient maps rule out extra coalescences; the
exterior is never replaced by a pattern carrying independent kernels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramLocalExteriorPairing_minimal {k n : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
    (hn : n≤ k) (hn0 : 0< n) (hq0 : 0< k-n)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) :
    gramMinimalPattern (gramLocalExteriorPairing p W hk a hn hclose hclosed)=
      gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) := by
  let P := gramLocalClosedPairing p W hk a hn hclose hclosed
  let Q := gramLocalExteriorPairing p W hk a hn hclose hclosed
  have hraw : gramClosedIntervalGlue hk a hn P.val Q.val=W.val :=
    gramClosedIntervalGlue_restrictions_eq hk a hn W.val hclosed
  have hc : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P.val Q.val)).r
      (gramChronologicalEdgeAt hk a n) a := by
    rw [hraw]
    change (gramMinimalPattern W).sample.r _ _
    rw [hmin]
    exact hclose
  apply GramWickPattern.ext
  · apply le_antisymm (gramSampleSetoid_le Q)
    intro i j hij
    apply Quotient.exact
    apply gramGluedSampleExteriorClass_injective hk a hn hn0 hq0 P.val Q.val hc
    change Quotient.mk (gramSampleSetoid (gramClosedIntervalGlue hk a hn P.val Q.val))
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i)=
      Quotient.mk (gramSampleSetoid (gramClosedIntervalGlue hk a hn P.val Q.val))
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) j)
    apply Quotient.sound
    rw [hraw]
    change (gramMinimalPattern W).sample.r _ _
    rw [hmin]
    exact hij
  · apply le_antisymm (gramCoordinateSetoid_le Q)
    intro i j hij
    apply Quotient.exact
    apply (gramGluedExteriorCoordinateClass hk a hn P.val Q.val).injective
    rw [gramGluedExteriorCoordinateClass_mk,gramGluedExteriorCoordinateClass_mk]
    apply Quotient.sound
    rw [hraw]
    change (gramMinimalPattern W).coordinate.r _ _
    rw [hmin]
    exact hij

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_singleton_root` -/

section

/-! # An actual closed-interval root of endpoint degree at most two is singleton -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance closedSingletonQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramLocalClosedSampleClass {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (b : Fin k) (hn : n≤ k) :
    Quotient (gramLocalClosedPattern p hk b hn).sample ↪ Quotient p.sample where
  toFun := Quotient.map (gramLocalCyclicEdge hk b hn) (fun _ _ h => h)
  inj' := by
    intro A B
    refine Quotient.inductionOn₂ A B ?_
    intro i j h
    change Quotient.mk p.sample (gramLocalCyclicEdge hk b hn i)=
      Quotient.mk p.sample (gramLocalCyclicEdge hk b hn j) at h
    have hij : p.sample.r (gramLocalCyclicEdge hk b hn i) (gramLocalCyclicEdge hk b hn j) :=
      Quotient.exact h
    exact Quotient.sound hij

@[simp] theorem gramLocalClosedSampleClass_mk {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (b : Fin k) (hn : n≤ k) (i : Fin n) :
    gramLocalClosedSampleClass p hk b hn (Quotient.mk _ i)=
      Quotient.mk p.sample (gramLocalCyclicEdge hk b hn i) := rfl

 theorem gramLocalClosedSampleDegree {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (b : Fin k) (hn : n≤ k)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk b n) b)
    (C : Quotient (gramLocalClosedPattern p hk b hn).sample) :
    gramSampleDegree p (gramLocalCyclicEdges hk b hn) (gramLocalClosedSampleClass p hk b hn C)=
      gramSampleDegree (gramLocalClosedPattern p hk b hn) Finset.univ C := by
  apply gramSampleDegree_embedding_image (gramLocalClosedPattern p hk b hn) p
    (gramLocalCyclicEdge hk b hn) (gramLocalClosedSampleClass p hk b hn)
    (gramLocalClosedSampleClass p hk b hn).injective
  · intro i
    rfl
  · intro i
    exact Quotient.sound (gramLocalCyclicEdge_next_sample p hk b hn hclose i)

 theorem gramLocalClosedInterval_root_singleton {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (b : Fin k) (hn : n≤ k) (hn0 : 0< n)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk b n) b)
    (hdegree : gramSampleDegree p (gramLocalCyclicEdges hk b hn) (Quotient.mk p.sample b)≤2) :
    ∀j : Fin n,(gramLocalClosedPattern p hk b hn).sample.r (⟨0,hn0⟩ : Fin n) j → j=⟨0,hn0⟩ := by
  let q := gramLocalClosedPattern p hk b hn
  let z : Fin n := ⟨0,hn0⟩
  let C : Quotient q.sample := Quotient.mk q.sample z
  have hroot : gramLocalClosedSampleClass p hk b hn C=Quotient.mk p.sample b := by
    change Quotient.mk p.sample (gramChronologicalEdgeAt hk b 0)=_
    rw [gramChronologicalEdgeAt_zero]
  have hd := gramLocalClosedSampleDegree p hk b hn hclose C
  rw [hroot,gramSampleDegree_univ_eq_twice_positions] at hd
  change gramSampleDegree p (gramLocalCyclicEdges hk b hn) (Quotient.mk p.sample b)=
    2*(gramSamplePositions q C).card at hd
  have hz : z∈gramSamplePositions q C := (mem_gramSamplePositions q C z).mpr rfl
  have hp := Finset.card_pos.mpr ⟨z,hz⟩
  have hc : (gramSamplePositions q C).card=1 := by omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  have hzi : z=i := by rw [hi] at hz;exact Finset.mem_singleton.mp hz
  intro j hj
  have hm : j∈gramSamplePositions q C :=
    (mem_gramSamplePositions q C j).mpr (Quotient.sound (q.sample.symm hj))
  rw [hi] at hm
  exact (Finset.mem_singleton.mp hm).trans hzi.symm

/-- The actual generated kernel is finer than the pulled-back kernel, so
an original singleton stays singleton without assuming exterior minimality. -/
 theorem gramLocalClosedPairing_generated_root_singleton {k n : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (b : Fin k) (hn : n≤ k) (hn0 : 0< n)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk b n) b)
    (hdegree : gramSampleDegree p (gramLocalCyclicEdges hk b hn) (Quotient.mk p.sample b)≤2)
    (V : GramPatternPairing (gramLocalClosedPattern p hk b hn)) :
    ∀j : Fin n,(gramSampleSetoid V.val).r (⟨0,hn0⟩ : Fin n) j → j=⟨0,hn0⟩ := by
  intro j hj
  exact gramLocalClosedInterval_root_singleton p hk b hn hn0 hclose hdegree j
    (gramSampleSetoid_le V hj)

end EllipsoidFitting.Graph.CompressedLiftGram

end
