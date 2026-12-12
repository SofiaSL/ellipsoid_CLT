import graph.offdiag.gram.local.generated_interval
import graph.offdiag.gram.adjacent_closed_intervals

/-!
# Interval

This module collects the following parts, each in its own section:

- `interval_algebra`: Actual leading interval restrictions are hereditary and concatenate. All patterns below are the genuine generated minima of the original restricted raw matching. No endpoint or local-kernel equality i
- `interval_overlap`: Genuine overlapping leading original intervals merge. A closed interval beginning inside a second closed interval cuts a closed prefix from it. Heredity makes that prefix leading, and actual adjacent 
-/

/-! ## `interval_algebra` -/

section

/-! Actual leading interval restrictions are hereditary and concatenate.
All patterns below are the genuine generated minima of the original
restricted raw matching. No endpoint or local-kernel equality is supplied. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramLocalGeneratedInterval_append_zero_deficit {k N n : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (hN : N ≤ k) (hn : n ≤ N) (hn0 : 0 < n) (hnlt : n < N)
    (hfirst : GramLocalIntervalMateClosed hk a (hn.trans hN) W.val)
    (htail : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a n)
      ((Nat.sub_le N n).trans hN) W.val)
    (hδfirst : gramDimensionDeficit
      (gramLocalGeneratedIntervalPattern p W hk a (hn.trans hN) hfirst)=0)
    (hδtail : gramDimensionDeficit
      (gramLocalGeneratedIntervalPattern p W hk (gramChronologicalEdgeAt hk a n)
        ((Nat.sub_le N n).trans hN) htail)=0) :
    gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk a hN
      (gramLocalIntervalMateClosed_append hk a hN hn W.val hfirst htail))=0 := by
  have hN0 : 0 < N := by omega
  have hq0 : 0 < N-n := by omega
  let hfull := gramLocalIntervalMateClosed_append hk a hN hn W.val hfirst htail
  let L := gramLocalGeneratedIntervalPairing p W hk a (hn.trans hN) hfirst
  let V := gramLocalGeneratedIntervalPairing p W hk (gramChronologicalEdgeAt hk a n)
    ((Nat.sub_le N n).trans hN) htail
  have hraw : gramClosedIntervalGlue hN0 ⟨0,hN0⟩ hn L.val V.val=
      gramLocalClosedRawPairing hk a hN W.val hfull :=
    gramLocalClosedRawPairing_append hk a hN0 hN hn hnlt W.val hfull hfirst htail
  have hpattern : gramClosedIntervalGluedPattern hN0 ⟨0,hN0⟩ hn
      (gramLocalGeneratedIntervalPattern p W hk a (hn.trans hN) hfirst)
      (gramLocalGeneratedIntervalPattern p W hk (gramChronologicalEdgeAt hk a n)
        ((Nat.sub_le N n).trans hN) htail) L V=
      gramLocalGeneratedIntervalPattern p W hk a hN hfull := by
    apply GramWickPattern.ext
    · change gramSampleSetoid (gramClosedIntervalGlue hN0 ⟨0,hN0⟩ hn L.val V.val)=
        gramSampleSetoid (gramLocalClosedRawPairing hk a hN W.val hfull)
      rw [hraw]
    · change gramCoordinateSetoid (gramClosedIntervalGlue hN0 ⟨0,hN0⟩ hn L.val V.val)=
        gramCoordinateSetoid (gramLocalClosedRawPairing hk a hN W.val hfull)
      rw [hraw]
  have h := gramClosedIntervalGluedPattern_deficit_of_zero_deficit hN0 ⟨0,hN0⟩ hn hn0 hq0
    (gramLocalGeneratedIntervalPattern p W hk a (hn.trans hN) hfirst)
    (gramLocalGeneratedIntervalPattern p W hk (gramChronologicalEdgeAt hk a n)
      ((Nat.sub_le N n).trans hN) htail) L V hδfirst
  rw [hpattern] at h
  rw [h,gramLocalGeneratedInterval_minimal,hδtail]

 theorem gramLocalGeneratedInterval_nested_zero_deficit {k N n : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (hN : N ≤ k) (hN0 : 0 < N) (b : Fin N) (hn : n ≤ N)
    (hn0 : 0 < n) (hbound : b.val+n ≤ N)
    (hfull : GramLocalIntervalMateClosed hk a hN W.val)
    (hsmall : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a b.val)
      (hn.trans hN) W.val)
    (hδ : gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk a hN hfull)=0) :
    gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk
      (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) hsmall)=0 := by
  let L := gramLocalGeneratedIntervalPairing p W hk a hN hfull
  have hinner : GramLocalIntervalMateClosed hN0 b hn L.val :=
    gramLocalIntervalMateClosed_nested_of_original hk hN0 a hN b hn hbound W.val hfull hsmall
  have hraw : gramLocalClosedRawPairing hN0 b hn L.val hinner=
      gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) W.val hsmall :=
    gramLocalClosedRawPairing_nested hk hN0 a hN b hn hbound W.val hfull hinner hsmall
  have hpattern : gramLocalGeneratedIntervalPattern
      (gramLocalGeneratedIntervalPattern p W hk a hN hfull) L hN0 b hn hinner=
      gramLocalGeneratedIntervalPattern p W hk
        (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) hsmall := by
    apply GramWickPattern.ext
    · change gramSampleSetoid (gramLocalClosedRawPairing hN0 b hn L.val hinner)=
        gramSampleSetoid (gramLocalClosedRawPairing hk
          (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) W.val hsmall)
      rw [hraw]
    · change gramCoordinateSetoid (gramLocalClosedRawPairing hN0 b hn L.val hinner)=
        gramCoordinateSetoid (gramLocalClosedRawPairing hk
          (gramChronologicalEdgeAt hk a b.val) (hn.trans hN) W.val hsmall)
      rw [hraw]
  rw [←hpattern]
  exact gramLeadingClosedInterval_generated_deficit
    (gramLocalGeneratedIntervalPattern p W hk a hN hfull) L hN0 hδ b hn hn0 hinner

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_overlap` -/

section

/-! Genuine overlapping leading original intervals merge. A closed
interval beginning inside a second closed interval cuts a closed prefix
from it. Heredity makes that prefix leading, and actual adjacent gluing
reconstructs the leading union. All endpoints retain original chronology. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramLocalCyclicEdges_shift_mem_at {k r s : ℕ} (hk : 0 < k)
    (a : Fin k) (hrs : r+s ≤ k) (j : Fin k) :
    gramChronologicalEdgeAt hk a j.val ∈
      gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a r) (by omega : s ≤ k) ↔
        r ≤ j.val ∧ j.val < r+s := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a r) i.val=
      gramChronologicalEdgeAt hk a j.val at hi
    rw [gramChronologicalEdgeAt_add] at hi
    have hi' := i.isLt
    have hh : (⟨r+i.val,by omega⟩ : Fin k)=j :=
      gramChronologicalEdgeAt_injective hk a hi
    have hv := congrArg (fun z : Fin k => z.val) hh
    change r+i.val=j.val at hv
    omega
  · rintro ⟨hr,hj⟩
    refine Finset.mem_image.mpr ⟨⟨j.val-r,by omega⟩,Finset.mem_univ _,?_⟩
    change gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a r) (j.val-r)=_
    rw [gramChronologicalEdgeAt_add,Nat.add_sub_of_le hr]

 theorem gramLocalCyclicEdges_overlap_difference {k N r s : ℕ}
    (hk : 0 < k) (a : Fin k) (hN : N ≤ k) (hrN : r ≤ N)
    (hNr : N ≤ r+s) (hrs : r+s ≤ k) :
    gramLocalCyclicEdges hk a hN \
      gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a r) (by omega : s ≤ k)=
      gramLocalCyclicEdges hk a (hrN.trans hN) := by
  ext e
  obtain ⟨j,hj⟩ := (gramChronologicalIndexEquiv hk a).surjective e
  change gramChronologicalEdgeAt hk a j.val=e at hj
  rw [←hj,Finset.mem_sdiff,gramLocalCyclicEdges_mem_at hk a hN,
    gramLocalCyclicEdges_shift_mem_at hk a hrs,
    gramLocalCyclicEdges_mem_at hk a (hrN.trans hN)]
  omega

 theorem gramLocalIntervalMateClosed_overlap_prefix {k N r s : ℕ}
    (hk : 0 < k) (a : Fin k) (hN : N ≤ k) (hrN : r ≤ N)
    (hNr : N ≤ r+s) (hrs : r+s ≤ k) (P : GramRawPairing k)
    (hfirst : GramLocalIntervalMateClosed hk a hN P)
    (hsecond : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a r)
      (by omega : s ≤ k) P) :
    GramLocalIntervalMateClosed hk a (hrN.trans hN) P := by
  have hdiff : GramEdgeMateClosed P
      (gramLocalCyclicEdges hk a hN \
        gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a r) (by omega : s ≤ k)) := by
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_sdiff.mpr ⟨hfirst z hz₁,?_⟩
    intro hm
    have hh := hsecond (P.val z) hm
    rw [P.property.1] at hh
    exact hz₂ hh
  rw [gramLocalCyclicEdges_overlap_difference hk a hN hrN hNr hrs] at hdiff
  exact hdiff

 theorem gramLocalIntervalMateClosed_overlap_union {k N r s : ℕ}
    (hk : 0 < k) (a : Fin k) (hN : N ≤ k) (hrN : r ≤ N)
    (hNr : N ≤ r+s) (hrs : r+s ≤ k) (P : GramRawPairing k)
    (hfirst : GramLocalIntervalMateClosed hk a hN P)
    (hsecond : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a r)
      (by omega : s ≤ k) P) : GramLocalIntervalMateClosed hk a hrs P := by
  have hprefix := gramLocalIntervalMateClosed_overlap_prefix hk a hN hrN hNr hrs P hfirst hsecond
  have htail : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a r)
      ((Nat.sub_le (r+s) r).trans hrs) P := by
    simpa only [Nat.add_sub_cancel_left] using hsecond
  exact gramLocalIntervalMateClosed_append hk a hrs (by omega : r ≤ r+s) P hprefix htail

 theorem gramLocalGeneratedInterval_overlap_zero_deficit {k N r U : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k) (a : Fin k)
    (hN : N ≤ k) (hr0 : 0 < r) (hrN : r < N) (hNU : N ≤ U) (hU : U ≤ k)
    (hfirst : GramLocalIntervalMateClosed hk a hN W.val)
    (hsecond : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a r)
      ((Nat.sub_le U r).trans hU) W.val)
    (hunion : GramLocalIntervalMateClosed hk a hU W.val)
    (hδfirst : gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk a hN hfirst)=0)
    (hδsecond : gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk
      (gramChronologicalEdgeAt hk a r) ((Nat.sub_le U r).trans hU) hsecond)=0) :
    gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk a hU hunion)=0 := by
  have hN0 : 0 < N := by omega
  have hrU : r ≤ U := by omega
  have hprefix := gramLocalIntervalMateClosed_overlap_prefix hk a hN (Nat.le_of_lt hrN)
    (by omega : N ≤ r+(U-r)) (by omega : r+(U-r) ≤ k) W.val hfirst hsecond
  have hprefix' : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a 0)
      ((Nat.le_of_lt hrN).trans hN) W.val := by
    simpa only [gramChronologicalEdgeAt_zero] using hprefix
  have hδprefix := gramLocalGeneratedInterval_nested_zero_deficit p W hk a hN hN0
    (⟨0,hN0⟩ : Fin N) (Nat.le_of_lt hrN) hr0 (by simp;omega) hfirst hprefix' hδfirst
  simp only [gramChronologicalEdgeAt_zero] at hδprefix
  exact gramLocalGeneratedInterval_append_zero_deficit p W hk a hU hrU hr0
    (by omega : r < U) hprefix hsecond hδprefix hδsecond

end EllipsoidFitting.Graph.CompressedLiftGram

end
