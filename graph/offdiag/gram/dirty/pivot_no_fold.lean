import graph.offdiag.gram.fresh.core_source_ports
import graph.offdiag.gram.fresh.clean_attachments
import graph.offdiag.gram.all.core

/-!
# Pivot no fold

This module collects the following parts, each in its own section:

- `singleton_erasure`: Genuine noncovered singleton contraction, including the loop branch
- `pivot_no_fold`: The actual long dirty pivot cannot collapse to a loop
-/

/-! ## `singleton_erasure` -/

section

/-! # Genuine noncovered singleton contraction, including the loop branch

The old last edge is proved dirty by exact covered/dirty reflection through
the actual singleton reinsertion. No dirty-old premise is supplied. The
nonloop branch is the actual three-incidence subdivision, in reverse; the
collapsed-loop branch remains explicit and is not given a false subdivision
or attachment-stability conclusion.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance dirtySingletonQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dirtySingletonCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j→ j=Fin.last (n+1))
variable (hncovered : Fin.last (n+1)∉gramIntrinsicCoveredEdges (gramMinimalPattern W))
include hncovered

/-- Dirty status of the actual outgoing original edge is a derived input
for the old graph classification, not an assumption about the erased word. -/
theorem gramDirtySingletonErased_last_dirty :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramFreshSingletonErasedPattern p W hsingle) := by
  have hglobal : Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hncovered⟩
  have hnew : Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges
      (gramFreshInsertedPattern (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)) := by
    rw [gramFreshSingletonErasedPattern_reinsert p W hsingle]
    exact hglobal
  exact (gramFreshDirtyEdge_new_iff (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)).mp hnew

/-- This predicate is deliberately not inferred from core degree two. -/
def GramDirtySingletonErasedNonloop : Prop :=
  Quotient.mk (gramFreshSingletonErasedPattern p W hsingle).sample (Fin.last n)≠
    Quotient.mk (gramFreshSingletonErasedPattern p W hsingle).sample (0 : Fin (n+1))

/-- A genuine collapsed old loop remains an explicit alternative, covering
short cycles as well as loops attached to a larger marked base. -/
theorem gramDirtySingletonErased_loop_or_nonloop :
    Quotient.mk (gramFreshSingletonErasedPattern p W hsingle).sample (Fin.last n)=
      Quotient.mk (gramFreshSingletonErasedPattern p W hsingle).sample (0 : Fin (n+1)) ∨
        GramDirtySingletonErasedNonloop p W hsingle := by
  exact Classical.em _

/-- The actual full graph is the precise old nonloop subdivision. -/
noncomputable def gramDirtySingletonErasedGraphIso
    (hne : GramDirtySingletonErasedNonloop p W hsingle) :
    graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramFreshSingletonErasedPattern p W hsingle))
      (Sum.inr (gramFreshOldDirtyBlock (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle)
        (gramDirtySingletonErased_last_dirty p W hsingle hncovered)) :
          GramIntrinsicDamagedVertex (gramFreshSingletonErasedPattern p W hsingle))
      (Sum.inl (Quotient.mk (gramFreshSingletonErasedPattern p W hsingle).sample (0 : Fin (n+1)))) ≃g
        gramIntrinsicDamagedGraph (gramMinimalPattern W) := by
  let e := gramFreshDirtyGraphIso (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
    (gramDirtySingletonErased_last_dirty p W hsingle hncovered) hne
  exact (congrArg (fun r : GramWickPattern (n+2) =>
    graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramFreshSingletonErasedPattern p W hsingle))
      (Sum.inr (gramFreshOldDirtyBlock (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle)
        (gramDirtySingletonErased_last_dirty p W hsingle hncovered)) :
          GramIntrinsicDamagedVertex (gramFreshSingletonErasedPattern p W hsingle))
      (Sum.inl (Quotient.mk (gramFreshSingletonErasedPattern p W hsingle).sample (0 : Fin (n+1)))) ≃g
        gramIntrinsicDamagedGraph r)
      (gramFreshSingletonErasedPattern_reinsert p W hsingle)).mp e

/-- Both inserted degree-two vertices remain explicit in the actual core. -/
noncomputable def gramDirtySingletonErasedCoreGraphIso
    (hne : GramDirtySingletonErasedNonloop p W hsingle) :
    graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramFreshSingletonErasedPattern p W hsingle))
      (gramFreshDirtyOldBlockCore (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle)
        (gramDirtySingletonErased_last_dirty p W hsingle hncovered))
      (gramFreshDirtyOldTargetCore (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle)
        (gramDirtySingletonErased_last_dirty p W hsingle hncovered) hne) ≃g
          gramIntrinsicCoreGraph (gramMinimalPattern W) := by
  let e := gramFreshDirtyCoreGraphIso (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
    (gramDirtySingletonErased_last_dirty p W hsingle hncovered) hne
  exact (congrArg (fun r : GramWickPattern (n+2) =>
    graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramFreshSingletonErasedPattern p W hsingle))
      (gramFreshDirtyOldBlockCore (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle)
        (gramDirtySingletonErased_last_dirty p W hsingle hncovered))
      (gramFreshDirtyOldTargetCore (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle)
        (gramDirtySingletonErased_last_dirty p W hsingle hncovered) hne) ≃g
          gramIntrinsicCoreGraph r)
      (gramFreshSingletonErasedPattern_reinsert p W hsingle)).mp e

/-- Exactly the enriched attachment tags survive the nonloop contraction. -/
noncomputable def gramDirtySingletonErasedAttachmentEquiv
    (hne : GramDirtySingletonErasedNonloop p W hsingle) :
    gramIntrinsicCoreAttachments (gramFreshSingletonErasedPattern p W hsingle) ≃
      gramIntrinsicCoreAttachments (gramMinimalPattern W) := by
  let e := gramFreshDirtyCoreAttachmentEquiv (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
    (gramDirtySingletonErased_last_dirty p W hsingle hncovered) hne
  exact (congrArg (fun r : GramWickPattern (n+2) =>
    gramIntrinsicCoreAttachments (gramFreshSingletonErasedPattern p W hsingle) ≃
      gramIntrinsicCoreAttachments r)
      (gramFreshSingletonErasedPattern_reinsert p W hsingle)).mp e

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pivot_no_fold` -/

section

/-! # The actual long dirty pivot cannot collapse to a loop

The original singleton has a genuine incoming dirty edge supplied by its
Wick endpoint fiber. If its predecessor and successor samples coincided,
the actual two dirty blocks and two samples would form a four-cycle.
That traps their literal dart component, contradicting its length >4.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance dirtyPivotNoFoldQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dirtyPivotNoFoldCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private theorem dirtyPivot_same_target_component {k : ℕ} (p : GramWickPattern k)
    (d e : GramIntrinsicCoreDart p) (ht : d.snd=e.snd)
    (hn : d.snd∉gramIntrinsicCoreAttachments p) :
    Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d=
      Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid e := by
  have hrev : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d.symm=
      Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid e.symm := by
    by_cases h : d.symm=e.symm
    · exact congrArg (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid) h
    · exact Quotient.sound (show (gramIntrinsicCoreDartGraph p).Adj d.symm e.symm from
        ⟨h,Or.inr ⟨ht,hn⟩⟩).reachable
  exact (gramIntrinsicCoreDart_class_symm p d).symm.trans
    (hrev.trans (gramIntrinsicCoreDart_class_symm p e))

namespace GramDirtyLongStripPivot
variable {k : ℕ} {p : GramWickPattern k} {C : GramIntrinsicCoreSegmentClass p}
  (D : GramDirtyLongStripPivot p C) (W : GramPatternPairing p)
include W

/-- The incoming original edge is derived from the actual second dirty
endpoint and the genuine original singleton predicate. -/
 theorem predecessor_dirty : gramPrevIndex D.index∈gramIntrinsicDirtyOriginalEdges p := by
  let x := D.incidence.dart.snd
  let S := D.incidence.sample
  have hx : x.val=Sum.inl S := D.incidence.target
  have ha : gramSampleEndpointClass p (D.index,0)=S := D.sample_eq
  obtain ⟨b,hb,hsb,hbe,_⟩ := gramIntrinsicCoreSample_two_dirty_endpoints p W x S hx
    D.incidence.target_unmarked (D.index,0) D.outgoing_dirty ha
  have hnext : nextIndex b.1=D.index := by
    by_cases hu : b.2=0
    · have hclass : Quotient.mk p.sample b.1=Quotient.mk p.sample D.index := by
        simpa only [gramSampleEndpointClass,ite_eq_left hu] using hsb.trans D.sample_eq.symm
      have he := D.singleton b.1 (p.sample.symm (Quotient.exact hclass))
      exact False.elim (hbe he)
    · have hclass : Quotient.mk p.sample (nextIndex b.1)=Quotient.mk p.sample D.index := by
        simpa only [gramSampleEndpointClass,ite_eq_right hu] using hsb.trans D.sample_eq.symm
      exact D.singleton _ (p.sample.symm (Quotient.exact hclass))
  have he : b.1=gramPrevIndex D.index :=
    traceNextIndex_injective (hnext.trans (gram_next_prev D.index).symm)
  exact he ▸ hb

/-- Exact original predecessor/successor separation at the selected
long-component dirty pivot. A shorter component may genuinely fold. -/
 theorem predecessor_successor_sample_ne (hk : 2 ≤ k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) :
    Quotient.mk p.sample (gramPrevIndex D.index)≠Quotient.mk p.sample (nextIndex D.index) := by
  let x := D.incidence.dart.snd
  let S := D.incidence.sample
  let T := Quotient.mk p.sample (nextIndex D.index)
  let t : GramIntrinsicCoreVertex p := ⟨Sum.inl T,hfull _⟩
  let e : gramIntrinsicDirtyOriginalEdges p := ⟨D.index,D.outgoing_dirty⟩
  let f : gramIntrinsicDirtyOriginalEdges p := ⟨gramPrevIndex D.index,D.predecessor_dirty W⟩
  let n := gramIntrinsicCoreDirtyBlockVertex p e
  let b := gramIntrinsicCoreDirtyBlockVertex p f
  have hx : x.val=Sum.inl S := D.incidence.target
  have hxa : gramSampleEndpointClass p (D.index,0)=S := D.sample_eq
  have hxb : gramSampleEndpointClass p (gramPrevIndex D.index,1)=S := by
    change Quotient.mk p.sample (nextIndex (gramPrevIndex D.index))=S
    rw [gram_next_prev]
    exact D.sample_eq
  have hxn : (gramIntrinsicCoreGraph p).Adj x n :=
    gramIntrinsicCoreSample_dirty_endpoint_neighbor p x S hx (D.index,0) D.outgoing_dirty hxa
  have hxb' : (gramIntrinsicCoreGraph p).Adj x b :=
    gramIntrinsicCoreSample_dirty_endpoint_neighbor p x S hx (gramPrevIndex D.index,1)
      (D.predecessor_dirty W) hxb
  have htn : (gramIntrinsicCoreGraph p).Adj t n := by
    change T∈gramActiveSamples p {D.index}
    exact (mem_gramActiveSamples p _ _).mpr
      (gramSampleDegree_target_pos p {D.index} D.index (Finset.mem_singleton_self _))
  have htx : t≠x := by
    intro h
    have hh := congrArg Subtype.val h
    change Sum.inl T=x.val at hh
    rw [hx] at hh
    have hTS : T=S := Sum.inl.inj hh
    have hn := gramIntrinsicCoreSample_dirty_endpoint_not_loop p x S hx
      D.incidence.target_unmarked (D.index,0) D.outgoing_dirty hxa
    exact hn (D.sample_eq.trans hTS.symm)
  have hnb : n≠b := by
    intro h
    have he := congrArg Subtype.val (gramIntrinsicCoreDirtyBlockVertex_injective p h)
    exact gramPrevIndex_ne_self hk D.index he.symm
  let d : GramIntrinsicCoreDart p := ⟨(n,x),hxn.symm⟩
  have hcomponent : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d=C := by
    exact (dirtyPivot_same_target_component p d D.incidence.dart rfl
      D.incidence.target_unmarked).trans D.incidence.component
  have hlong' : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid d)) := by
    rw [hcomponent]
    exact hlong
  have hfold := gramIntrinsicCoreSegment_long_chain_no_fold p t n x b htn hxn.symm hxb'
    htx hnb hlong'
  intro hsame
  apply hfold
  change T∈gramActiveSamples p {gramPrevIndex D.index}
  have hp := (mem_gramActiveSamples p {gramPrevIndex D.index}
    (Quotient.mk p.sample (gramPrevIndex D.index))).mpr
      (gramSampleDegree_source_pos p {gramPrevIndex D.index} (gramPrevIndex D.index)
        (Finset.mem_singleton_self _))
  change Quotient.mk p.sample (gramPrevIndex D.index)=T at hsame
  exact hsame ▸ hp

end GramDirtyLongStripPivot
end EllipsoidFitting.Graph.CompressedLiftGram

end
