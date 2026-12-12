import graph.offdiag.gram.intrinsic.segment
import graph.offdiag.gram.intrinsic.segment_tagged_ports
import graph.offdiag.gram.intrinsic.dirty_strip_outgoing
import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.dirty.root_segment_domain

/-!
# Dirty boundary pivot

This module collects the following parts, each in its own section:

- `boundary_chain`: The first three actual physical incidences at a marked boundary
- `dirty_boundary_singleton`: A true original singleton at the dirty tagged boundary
- `dirty_boundary_pivot`: Genuine dirty pivot at the supplied original marked boundary
-/

/-! ## `boundary_chain` -/

section

/-! # The first three actual physical incidences at a marked boundary

The supplied boundary is obtained from a genuine attachment tag. Darts2
and4 are computed from its true whole-component path, not recorded as new
pivot indices. Literal reversal and turn generators prove the incidences
join, their middle vertices are unmarked, and opposite vertices differ.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramMarkedBoundarySecondDart {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) : GramIntrinsicCoreDart p :=
  (gramIntrinsicWholeSegmentPath p b).getVert 2

noncomputable def gramMarkedBoundaryThirdDart {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p) : GramIntrinsicCoreDart p :=
  (gramIntrinsicWholeSegmentPath p b).getVert 4

/-- These are properties of the actual computed first incidences; no
path, next-neighbor or component-cover hypothesis is an input. -/
theorem gramMarkedBoundary_first_three {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicCoreBoundaryDart p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (gramIntrinsicCoreBoundarySegmentProjection p b))) :
    (gramMarkedBoundarySecondDart p b).fst=b.val.snd ∧
    (gramMarkedBoundaryThirdDart p b).fst=(gramMarkedBoundarySecondDart p b).snd ∧
    b.val.snd∉gramIntrinsicCoreAttachments p ∧
    (gramMarkedBoundarySecondDart p b).snd∉gramIntrinsicCoreAttachments p ∧
    b.val.fst≠(gramMarkedBoundarySecondDart p b).snd ∧
    b.val.snd≠(gramMarkedBoundaryThirdDart p b).snd ∧
    Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
      (gramMarkedBoundarySecondDart p b)=gramIntrinsicCoreBoundarySegmentProjection p b := by
  let w := gramIntrinsicWholeSegmentPath p b
  have hp := gramIntrinsicWholeSegmentPath_properties p b
  have hl := gramIntrinsicWholeSegmentPath_length_add_one p b
  have hlen : 8 < w.length := by
    change w.length+1=2*Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (gramIntrinsicCoreBoundarySegmentProjection p b)) at hl
    omega
  have h1 : w.getVert 1=b.val.symm := by
    have h := gramIntrinsicWholeSegmentPath_reversal_positions p b 0 (by omega)
    simpa only [Nat.mul_zero,Nat.zero_add,SimpleGraph.Walk.getVert_zero] using h
  have h3 : w.getVert 3=(w.getVert 2).symm := by
    exact gramIntrinsicWholeSegmentPath_reversal_positions p b 1 (by omega)
  have hturn1 : (w.getVert 2).fst=b.val.snd := by
    have ha := w.adj_getVert_succ (show 1 < w.length from by omega)
    rcases ha.2 with h|⟨h,_⟩
    · rw [h1,SimpleGraph.Dart.symm_symm] at h
      have hi := hp.1.getVert_injOn (show 2 ≤ w.length from by omega)
        (show 0 ≤ w.length from by omega) (h.trans (SimpleGraph.Walk.getVert_zero w).symm)
      omega
    · rw [h1] at h
      exact h.symm
  have hturn2 : (w.getVert 4).fst=(w.getVert 2).snd := by
    have ha := w.adj_getVert_succ (show 3 < w.length from by omega)
    rcases ha.2 with h|⟨h,_⟩
    · rw [h3,SimpleGraph.Dart.symm_symm] at h
      have hi := hp.1.getVert_injOn (show 4 ≤ w.length from by omega)
        (show 2 ≤ w.length from by omega) h
      omega
    · rw [h3] at h
      exact h.symm
  have hn1 : b.val.snd∉gramIntrinsicCoreAttachments p := by
    have h := hp.2.2.1 1 (by omega) (by omega)
    rw [h1] at h
    exact h
  have hn2 : (w.getVert 2).snd∉gramIntrinsicCoreAttachments p := by
    have h := hp.2.2.1 3 (by omega) (by omega)
    rw [h3] at h
    exact h
  have hne0 : b.val.fst≠(w.getVert 2).snd := by
    intro h
    exact hn2 (h ▸ b.property)
  have hne1 : b.val.snd≠(w.getVert 4).snd := by
    intro h
    have hd : w.getVert 4=(w.getVert 2).symm := by
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · exact hturn2
      · exact h.symm.trans hturn1.symm
    have ha := (w.adj_getVert_succ (show 3 < w.length from by omega)).1
    exact ha (h3.trans hd.symm)
  have hcomponent : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
      (w.getVert 2)=gramIntrinsicCoreBoundarySegmentProjection p b := by
    exact Quotient.sound ((hp.2.2.2 _).mp (w.getVert_mem_support 2)).symm
  exact ⟨hturn1,hturn2,hn1,hn2,hne0,hne1,hcomponent⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_boundary_singleton` -/

section

/-! # A true original singleton at the dirty tagged boundary

The sample to erase is computed from the first two inner vertices of the
actual tagged whole-path chain. Full all-core degree, actual dirty mate
fibers and original chronology derive its singleton and dirty outgoing
edge. No pivot address or sample-kernel premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramMarkedDirtyBoundarySample {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) : GramIntrinsicCoreVertex p :=
  let d := gramIntrinsicTaggedCorePortBoundary p z
  match d.val.snd.val with
  | .inl _ => d.val.snd
  | .inr _ => (gramMarkedBoundarySecondDart p d).snd

/-- Actual dirty tagged boundaries of long strips determine the sample
and its unique original occurrence; neither is stored in the record. -/
theorem exists_gramMarkedDirtyBoundary_singleton {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (z : GramIntrinsicTaggedCorePort p)
    (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)))) :
    ∃ i : Fin k,
      (gramMarkedDirtyBoundarySample p z).val=Sum.inl (Quotient.mk p.sample i) ∧
      gramMarkedDirtyBoundarySample p z∉gramIntrinsicCoreAttachments p ∧
      (∀j,p.sample.r i j→ j=i) ∧ i∈gramIntrinsicDirtyOriginalEdges p := by
  let d := gramIntrinsicTaggedCorePortBoundary p z
  let d2 := gramMarkedBoundarySecondDart p d
  let a := gramIntrinsicTaggedCorePort_original z
  let S0 := gramSampleEndpointClass p a
  let e : gramIntrinsicDirtyOriginalEdges p := ⟨a.1,hd⟩
  obtain ⟨h2,h4,hn1,hn2,hne0,hne1,hcomp⟩ := gramMarkedBoundary_first_three p d hlong
  have hblock : gramIntrinsicDamagedBlockOfEdge p a.1=Sum.inr e :=
    gramIntrinsicDamagedBlock_mem_unique p W a.1 _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p a.1) (Finset.mem_singleton_self _)
  have hedge := gramIntrinsicTaggedCorePortBoundary_edge p z
  change s(Sum.inl S0,Sum.inr (gramIntrinsicDamagedBlockOfEdge p a.1))=
    s(d.val.fst.val,d.val.snd.val) at hedge
  rw [hblock] at hedge
  rcases Sym2.eq_iff.mp hedge with ⟨hs0,hn0⟩|⟨hx0,hb0⟩
  · have hn : d.val.snd.val=Sum.inr (Sum.inr e) := hn0.symm
    have hnx : (gramIntrinsicCoreGraph p).Adj d.val.snd d2.snd := by
      have h := d2.adj
      rw [h2] at h
      exact h
    have hxLabel : ∃X : Quotient p.sample,d2.snd.val=Sum.inl X := by
      rcases hx : d2.snd.val with X|b
      · exact ⟨X,rfl⟩
      · have h := hnx
        change (gramIntrinsicDamagedGraph p).Adj d.val.snd.val d2.snd.val at h
        rw [hn,hx] at h
        exact False.elim h
    obtain ⟨X,hx⟩ := hxLabel
    have heCore : d.val.snd=gramIntrinsicCoreDirtyBlockVertex p e := Subtype.ext hn
    have he : (gramIntrinsicCoreGraph p).Adj d2.snd (gramIntrinsicCoreDirtyBlockVertex p e) := by
      rw [←heCore]
      exact hnx.symm
    have hdX : (gramIntrinsicDamagedGraph p).degree (Sum.inl X)=2 := by
      have h := gramAllCore_unmarked_full_degree p hfull d2.snd hn2
      rw [hx] at h
      rw [←SimpleGraph.ncard_neighborSet] at h ⊢
      exact h
    obtain ⟨i,hi,hsingle,hdirty⟩ := gramIntrinsicDirtyStripSample_original_dirty_singleton
      p W d2.snd X hx hn2 e he (by convert hdX)
    have hv : gramMarkedDirtyBoundarySample p z=d2.snd := by
      change (match d.val.snd.val with | .inl _ => d.val.snd | .inr _ => d2.snd)=d2.snd
      rw [hn]
    refine ⟨i,?_,?_,hsingle,hdirty⟩
    · rw [hv]
      exact hx.trans (congrArg Sum.inl hi.symm)
    · rw [hv]
      exact hn2
  · have hx : d.val.snd.val=Sum.inl S0 := hx0.symm
    have heCore : d.val.fst=gramIntrinsicCoreDirtyBlockVertex p e := Subtype.ext hb0.symm
    have he : (gramIntrinsicCoreGraph p).Adj d.val.snd (gramIntrinsicCoreDirtyBlockVertex p e) := by
      rw [←heCore]
      exact d.val.adj.symm
    have hdX : (gramIntrinsicDamagedGraph p).degree (Sum.inl S0)=2 := by
      have h := gramAllCore_unmarked_full_degree p hfull d.val.snd hn1
      rw [hx] at h
      rw [←SimpleGraph.ncard_neighborSet] at h ⊢
      exact h
    obtain ⟨i,hi,hsingle,hdirty⟩ := gramIntrinsicDirtyStripSample_original_dirty_singleton
      p W d.val.snd S0 hx hn1 e he (by convert hdX)
    have hv : gramMarkedDirtyBoundarySample p z=d.val.snd := by
      change (match d.val.snd.val with | .inl _ => d.val.snd | .inr _ => d2.snd)=d.val.snd
      rw [hx]
    refine ⟨i,?_,?_,hsingle,hdirty⟩
    · rw [hv]
      exact hx.trans (congrArg Sum.inl hi.symm)
    · rw [hv]
      exact hn1

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_boundary_pivot` -/

section

/-! # Genuine dirty pivot at the supplied original marked boundary

The original first-three chain and its computed singleton determine an
internal block/sample incidence of the same actual component. Existing
four-cycle exclusion then proves the true erased old word is nonloop;
it is not an additional inverse premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
variable (z : GramIntrinsicTaggedCorePort p)
variable (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p)
variable (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
  (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z))))
include W hfull hd hlong

 theorem exists_gramMarkedDirtyBoundaryPivot :
    ∃D : GramDirtyLongStripPivot p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)),
      D.incidence.dart.snd=gramMarkedDirtyBoundarySample p z := by
  let d := gramIntrinsicTaggedCorePortBoundary p z
  let d2 := gramMarkedBoundarySecondDart p d
  let a := gramIntrinsicTaggedCorePort_original z
  let S0 := gramSampleEndpointClass p a
  let e : gramIntrinsicDirtyOriginalEdges p := ⟨a.1,hd⟩
  obtain ⟨h2,h4,hn1,hn2,hne0,hne1,hcomp⟩ := gramMarkedBoundary_first_three p d hlong
  obtain ⟨i,hi,hv,hsingle,hdirty⟩ :=
    exists_gramMarkedDirtyBoundary_singleton p W hfull z hd hlong
  have hblock : gramIntrinsicDamagedBlockOfEdge p a.1=Sum.inr e :=
    gramIntrinsicDamagedBlock_mem_unique p W a.1 _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p a.1) (Finset.mem_singleton_self _)
  have hedge := gramIntrinsicTaggedCorePortBoundary_edge p z
  change s(Sum.inl S0,Sum.inr (gramIntrinsicDamagedBlockOfEdge p a.1))=
    s(d.val.fst.val,d.val.snd.val) at hedge
  rw [hblock] at hedge
  rcases Sym2.eq_iff.mp hedge with ⟨hs0,hn0⟩|⟨hx0,hb0⟩
  · have hn : d.val.snd.val=Sum.inr (Sum.inr e) := hn0.symm
    have hvEq : gramMarkedDirtyBoundarySample p z=d2.snd := by
      change (match d.val.snd.val with | .inl _ => d.val.snd | .inr _ => d2.snd)=d2.snd
      rw [hn]
    have hx : d2.snd.val=Sum.inl (Quotient.mk p.sample i) := by
      rw [←hvEq]
      exact hi
    let I : GramInternalBlockSampleDart p
        (gramIntrinsicCoreBoundarySegmentProjection p d) :=
      ⟨d2,Sum.inr e,Quotient.mk p.sample i,
        (congrArg Subtype.val h2).trans hn,hx,hcomp,
        by rw [h2];exact hn1,hn2⟩
    exact ⟨⟨I,e,rfl,i,rfl,hsingle,hdirty⟩,hvEq.symm⟩
  · have hx0' : d.val.snd.val=Sum.inl S0 := hx0.symm
    have hvEq : gramMarkedDirtyBoundarySample p z=d.val.snd := by
      change (match d.val.snd.val with | .inl _ => d.val.snd | .inr _ => d2.snd)=d.val.snd
      rw [hx0']
    have hx : d.val.snd.val=Sum.inl (Quotient.mk p.sample i) := by
      rw [←hvEq]
      exact hi
    have heCore : d.val.fst=gramIntrinsicCoreDirtyBlockVertex p e := Subtype.ext hb0.symm
    have he : (gramIntrinsicCoreGraph p).Adj d.val.snd (gramIntrinsicCoreDirtyBlockVertex p e) := by
      rw [←heCore]
      exact d.val.adj.symm
    have hng : (gramIntrinsicCoreGraph p).Adj d.val.snd d2.snd := by
      have h := d2.adj
      rw [h2] at h
      exact h
    obtain ⟨f,hf⟩ := gramIntrinsicCoreSample_neighbors_dirty_of_one p W
      d.val.snd (Quotient.mk p.sample i) hx hn1 e he d2.snd hng
    let I : GramInternalBlockSampleDart p
        (gramIntrinsicCoreBoundarySegmentProjection p d) :=
      ⟨d2.symm,Sum.inr f,Quotient.mk p.sample i,hf,
        (congrArg Subtype.val h2).trans hx,
        (gramIntrinsicCoreDart_class_symm p d2).trans hcomp,
        hn2,by change d2.fst∉gramIntrinsicCoreAttachments p;rw [h2];exact hn1⟩
    exact ⟨⟨I,f,rfl,i,rfl,hsingle,hdirty⟩,h2.trans hvEq.symm⟩

 noncomputable def gramMarkedDirtyBoundaryPivot :
    GramDirtyLongStripPivot p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)) :=
  Classical.choose (exists_gramMarkedDirtyBoundaryPivot p W hfull z hd hlong)

 theorem gramMarkedDirtyBoundaryPivot_sample :
    (gramMarkedDirtyBoundaryPivot p W hfull z hd hlong).incidence.dart.snd=
      gramMarkedDirtyBoundarySample p z :=
  Classical.choose_spec (exists_gramMarkedDirtyBoundaryPivot p W hfull z hd hlong)

end

/-- The actual marked-boundary singleton inverse has a genuine nonloop
old minimum because its original physical component is long. -/
theorem gramMarkedDirtyBoundaryPivot_erased_nonloop {n : ℕ}
    (A : GramMinimalConfiguration (n+2))
    (hfull : ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v)
    (z : GramIntrinsicTaggedCorePort A.1)
    (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges A.1)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge A.1
      (gramIntrinsicCoreBoundarySegmentProjection A.1 (gramIntrinsicTaggedCorePortBoundary A.1 z)))) :
    let D := gramMarkedDirtyBoundaryPivot A.1 A.2.val hfull z hd hlong
    GramCyclicDirtySingletonNonloop A.1 A.2.val D.index D.singleton :=
  (gramMarkedDirtyBoundaryPivot A.1 A.2.val hfull z hd hlong).erased_nonloop A.2.val hfull hlong

end EllipsoidFitting.Graph.CompressedLiftGram

end
