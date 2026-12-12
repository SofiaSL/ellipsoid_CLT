import graph.offdiag.gram.mate.endpoint_pair_weight
import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.one_edge_loop_weight
import graph.offdiag.gram.rooted.local_word_family

/-!
# Word glue

This module collects the following parts, each in its own section:

- `closed_interval_boundary`: A literal mate-closed consecutive interval of an actual leading word has equal sample endpoints. Both complementary original arcs give paths in edge-disjoint incidence restrictions of the actual leadi
- `interval_hereditary`: A mate-closed consecutive original interval of a genuine leading word is itself leading after taking its actual generated minimum. Boundary closure follows from the actual incidence tree. The two true
- `word_glue`: Genuine leading raw words concatenate with exact rooted weight
-/

/-! ## `closed_interval_boundary` -/

section

/-! A literal mate-closed consecutive interval of an actual leading word
has equal sample endpoints. Both complementary original arcs give paths
in edge-disjoint incidence restrictions of the actual leading tree. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem next_iterate_eq_chronological {k : ℕ} (hk : 0 < k)
    (a : Fin k) (n : ℕ) : (nextIndex^[n]) a=gramChronologicalEdgeAt hk a n := by
  induction n with
  | zero => exact (gramChronologicalEdgeAt_zero hk a).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,gramChronologicalEdgeAt_next]

 theorem gramMateClosedIncidenceGraph_chronological_reachable {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (F : Finset (Fin k)) (hF : GramEdgeMateClosed W.val F) (a : Fin k) (n : ℕ)
    (ha : ∀ j < n,gramChronologicalEdgeAt hk a j ∈ F) :
    (gramMateClosedIncidenceGraph p F).Reachable (.inl (Quotient.mk p.sample a))
      (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a n))) := by
  simpa only [next_iterate_eq_chronological hk] using
    gramMateClosedIncidenceGraph_arc_reachable p W hcoord F hF a n
      (fun j hj => (next_iterate_eq_chronological hk a j).symm ▸ ha j hj)

 theorem gramLeadingClosedInterval_boundary {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0)
    (a : Fin k) (hn : n ≤ k)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) :
    p.sample.r (gramChronologicalEdgeAt hk a n) a := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate :=
    congrArg GramWickPattern.coordinate (gramMinimalPattern_eq_of_zero_deficit p W hk hδ)
  let F := gramLocalCyclicEdges hk a hn
  have hF : GramEdgeMateClosed W.val F := hclosed
  have hleft := gramMateClosedIncidenceGraph_chronological_reachable p W hcoord hk F hF a n
    (fun j hj => Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩)
  have hright := gramMateClosedIncidenceGraph_chronological_reachable p W hcoord hk
    (Finset.univ\F) (gramEdgeMateClosed_complement W.val F hF)
    (gramChronologicalEdgeAt hk a n) (k-n) (by
      intro j hj
      rw [←gramLocalCyclicComplementEdges hk a hn]
      exact Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩)
  rw [gramChronologicalEdgeAt_add,Nat.add_sub_of_le hn,gramChronologicalEdgeAt_period] at hright
  have heq := gramLeadingMateClosed_two_sided_endpoints_eq p W hk hδ F
    (Quotient.mk p.sample a) (Quotient.mk p.sample (gramChronologicalEdgeAt hk a n))
    hleft hright.symm
  exact Quotient.exact heq.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_hereditary` -/

section

/-! A mate-closed consecutive original interval of a genuine leading word
is itself leading after taking its actual generated minimum. Boundary
closure follows from the actual incidence tree. The two true restrictions
have additive nonnegative deficits, forcing each deficit to vanish. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramLeadingClosedIntervalPairing {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0)
    (a : Fin k) (hn : n ≤ k)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) :
    GramPatternPairing (gramLocalClosedPattern p hk a hn) :=
  gramLocalClosedPairing p W hk a hn (gramLeadingClosedInterval_boundary p W hk hδ a hn hclosed) hclosed

 theorem gramLeadingClosedIntervalPairing_raw {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0)
    (a : Fin k) (hn : n ≤ k)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) :
    (gramLeadingClosedIntervalPairing p W hk hδ a hn hclosed).val=
      gramLocalClosedRawPairing hk a hn W.val hclosed := rfl

 theorem gramLeadingClosedInterval_minimal_zero_deficit {k n : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) :
    gramDimensionDeficit (gramMinimalPattern
      (gramLeadingClosedIntervalPairing p W hk hδ a hn hclosed))=0 := by
  have hmin : gramMinimalPattern W=p := gramMinimalPattern_eq_of_zero_deficit p W hk hδ
  have hclose := gramLeadingClosedInterval_boundary p W hk hδ a hn hclosed
  change gramDimensionDeficit (gramMinimalPattern
    (gramLocalClosedPairing p W hk a hn hclose hclosed))=0
  by_cases hnk : n=k
  · subst n
    rw [gramLocalClosedPairing_full_minimal p W hmin hk a hclose hclosed,
      gramLocalClosedPattern_full_deficit,hδ]
  · have hq : 0 < k-n := by omega
    let L := gramLocalClosedPairing p W hk a hn hclose hclosed
    let V := gramLocalExteriorPairing p W hk a hn hclose hclosed
    have hraw : gramClosedIntervalGlue hk a hn L.val V.val=W.val :=
      gramClosedIntervalGlue_restrictions_eq hk a hn W.val hclosed
    have hjoin : (gramSampleSetoid (gramClosedIntervalGlue hk a hn L.val V.val)).r
        (gramChronologicalEdgeAt hk a n) a := by
      rw [hraw]
      change (gramMinimalPattern W).sample.r (gramChronologicalEdgeAt hk a n) a
      rw [hmin]
      exact hclose
    have hpattern : gramClosedIntervalGluedPattern hk a hn
        (gramLocalClosedPattern p hk a hn)
        (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) L V=p := by
      apply GramWickPattern.ext
      · change gramSampleSetoid (gramClosedIntervalGlue hk a hn L.val V.val)=p.sample
        rw [hraw]
        exact congrArg GramWickPattern.sample hmin
      · change gramCoordinateSetoid (gramClosedIntervalGlue hk a hn L.val V.val)=p.coordinate
        rw [hraw]
        exact congrArg GramWickPattern.coordinate hmin
    have hadd := gramClosedIntervalGluedPattern_deficit_add hk a hn hn0 hq
      (gramLocalClosedPattern p hk a hn)
      (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) L V hjoin
    rw [hpattern,hδ] at hadd
    have hL := gram_dimension_deficit_nonneg (gramMinimalPattern L) (gramMinimalPairing L) hn0
    have hV := gram_dimension_deficit_nonneg (gramMinimalPattern V) (gramMinimalPairing V) hq
    change gramDimensionDeficit (gramMinimalPattern L)=0
    omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `word_glue` -/

section

/-! # Genuine leading raw words concatenate with exact rooted weight

Two positive generated zero-deficit words glue on any literal original
interval chart to a generated zero-deficit word. Raw reconstruction is
exact and the shared root label is counted once. The empty suffix is
handled as M0 separately, without an empty cyclic sample class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramLeadingWordGlue {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (P : GramZeroDefectSlice n) (Q : GramZeroDefectSlice (k-n)) : GramZeroDefectSlice k :=
  ⟨gramClosedIntervalGluedMinimalConfiguration hk a hn
    P.val.1 Q.val.1 P.val.2.val Q.val.2.val,
    (gramClosedIntervalGluedPattern_deficit_of_minimal_exterior hk a hn hn0 hq
      P.val.1 Q.val.1 P.val.2.val Q.val.2.val P.property Q.val.2.property).trans Q.property⟩

 @[simp] theorem gramLeadingWordGlue_raw {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (P : GramZeroDefectSlice n) (Q : GramZeroDefectSlice (k-n)) :
    gramMinimalConfigurationRaw (gramLeadingWordGlue hk a hn hn0 hq P Q).val =
      gramClosedIntervalGlue hk a hn (gramMinimalConfigurationRaw P.val)
        (gramMinimalConfigurationRaw Q.val) := rfl

 theorem gramLeadingWordGlue_rooted_weight {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (P : GramZeroDefectSlice n) (Q : GramZeroDefectSlice (k-n))
    (d m : ℕ) (hm : 0 < m) :
    gramRootedGeneratedColorWeight
      (gramMinimalConfigurationRaw (gramLeadingWordGlue hk a hn hn0 hq P Q).val) hk d m =
      gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw P.val) hn0 d m *
        gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw Q.val) hq d m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he := gramClosedIntervalGeneratedColorWeight_of_zero_deficit (d := d) (m := m)
    hk a hn hn0 hq P.val.1 P.val.2.val P.property (gramMinimalConfigurationRaw Q.val)
  apply mul_left_cancel₀ hm0
  calc
    _ = gramGeneratedColorWeight
        (gramMinimalConfigurationRaw (gramLeadingWordGlue hk a hn hn0 hq P Q).val) d m :=
      (gramGeneratedColorWeight_eq_m_mul_rooted _ hk d m).symm
    _ = gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw P.val) hn0 d m *
        gramGeneratedColorWeight (gramMinimalConfigurationRaw Q.val) d m := by
      rw [gramLeadingWordGlue_raw]
      exact he
    _ = _ := by
      rw [gramGeneratedColorWeight_eq_m_mul_rooted _ hq d m]
      ring

/-- Raw equality with a genuine leading concatenation is enough to recover
its actual generated zero-deficit minimum; no coarser kernel is supplied. -/
 theorem gramLeadingWordGlue_generated_deficit {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (P : GramZeroDefectSlice n) (Q : GramZeroDefectSlice (k-n))
    (R : GramRawPairing k)
    (hR : R = gramClosedIntervalGlue hk a hn (gramMinimalConfigurationRaw P.val)
      (gramMinimalConfigurationRaw Q.val)) :
    2*(k : ℤ)+2-(2*(Nat.card (Quotient (gramSampleSetoid R)) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid R)) : ℤ)) = 0 := by
  have h := (gramLeadingWordGlue hk a hn hn0 hq P Q).property
  have hm := (gramLeadingWordGlue hk a hn hn0 hq P Q).val.2.property
  have hs := congrArg GramWickPattern.sample hm
  have hc := congrArg GramWickPattern.coordinate hm
  change gramSampleSetoid (gramMinimalConfigurationRaw
    (gramLeadingWordGlue hk a hn hn0 hq P Q).val) = _ at hs
  change gramCoordinateSetoid (gramMinimalConfigurationRaw
    (gramLeadingWordGlue hk a hn hn0 hq P Q).val) = _ at hc
  unfold gramDimensionDeficit at h
  rw [←hs,←hc,gramLeadingWordGlue_raw] at h
  simpa only [hR] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end
